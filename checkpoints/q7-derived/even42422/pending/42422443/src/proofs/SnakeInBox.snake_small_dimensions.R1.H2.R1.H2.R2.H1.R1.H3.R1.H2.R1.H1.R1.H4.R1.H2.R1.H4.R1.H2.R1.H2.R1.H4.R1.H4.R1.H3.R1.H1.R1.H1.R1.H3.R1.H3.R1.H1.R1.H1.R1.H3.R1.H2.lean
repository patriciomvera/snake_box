import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751809) (lf 8191246169420499304480) (lf 57349)) (node (lf 89464347826477860678582280) (lf 963886881576763476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197695665) (lf 1080987070233313366) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 8560027915313891016712) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3424565) (lf 8707709976285125509168) (lf 1206988891270258698)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 12616958003) (lf 1827023) (lf 1827023)) (node (lf 139104127639781) (lf 6051252709085342334988) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 120409073901723) (lf 3408231) (lf 1071986461069115472) (lf 120409073901723)) (node (lf 417815) (lf 9371900836136794882072) (lf 417815) (lf 417815)) (node (lf 14698569883) (lf 135800692539428) (lf 14698569883) (lf 14698569883)) (node (lf 2056419) (lf 122056126218266) (lf 2056419) (lf 2056419))) (node (node (lf 88521357631641) (lf 954870333855924252) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557187741) (lf 1026930677881012270) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338081) (lf 1112519964609069148) (lf 6510338081) (lf 6510338081)) (node (lf 68727732019261) (lf 140753058660456) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8781650066171335786528) (lf 1597587)) (node (lf 128105521160329) (lf 1144037463741677664) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 9127223304) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 891787498379329544) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3309885) (lf 8781650074967428808752) (lf 14161207443)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (node (lf 696403) (lf 15838666860) (lf 696403) (lf 696403)) (node (lf 13503584176538450182222) (lf 8191093036038052151308) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51131384569869) (lf 3539315) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825639465) (lf 1026930676673052700) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 990888681219186736) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 96768029491236) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1008913530189774888) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 9298167921729048674362) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 6051162634893771505672) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224653501) (lf 8781388854094412939290) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3293453) (lf 8117414159328276348964) (lf 2617319431)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 15570903176) (lf 9395658764) (lf 15570903176) (lf 15570903176)) (node (lf 132506789159081) (lf 8560289124092278980616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429708439) (lf 3227975) (lf 999907975236288582) (lf 14429708439)) (node (lf 106114751766697) (lf 125358553464916) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 990890334647713818) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762365821102) (lf 8117459182130410602508) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8117414157133615939724) (lf 3211649) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 9371810772940340330536) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 1062958375723958342) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040055) (lf 130853695766576) (lf 2040055) (lf 2040055))) (node (node (lf 99517413499043) (lf 109964250480692) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 1008922878186094676) (lf 12953575583) (lf 12953575583)) (node (lf 6778806309) (lf 108860778528776) (lf 6778806309) (lf 6778806309)) (node (lf 141304358887647) (lf 1044919782925271066) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188972293469052932) (lf 3227941) (lf 1071946878650286116) (lf 1188972293469052932)) (node (lf 11611185293) (lf 16107405340) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398220994) (lf 76973800554508) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941739) (lf 9395896332) (lf 1941739) (lf 1941739))) (node (node (lf 828750302635278472) (lf 3227993) (lf 9445777909713082318918) (lf 828750302635278472)) (node (lf 1532083) (lf 136354743648356) (lf 1532083) (lf 1532083)) (node (lf 1549291054145634328) (lf 98417028759584) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153054011731804336) (lf 9445723834631716569100) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10671579287) (lf 15302418532) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860085) (lf 8486367059599694495788) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 129749620490291) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849851) (lf 14764703824) (lf 8523849851) (lf 8523849851))) (node (node (lf 11342766243) (lf 1008913531800387648) (lf 11342766243) (lf 11342766243)) (node (lf 70922862534689) (lf 1035953272043389028) (lf 70922862534689) (lf 70922862534689)) (node (lf 1099005867797004452) (lf 8781343808202534502408) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70927023611969) (lf 8560027928508030550048) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 155655) (lf 141303956250849) (lf 9445624766435030515744) (lf 155655)) (node (lf 97318121824393) (lf 131955624009812) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 1117024664016584800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 6936768480020026228744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112161729912964) (lf 3359031) (lf 8560181059691454447664) (lf 112161729912964)) (node (lf 1360147564766552102) (lf 136350985551916) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 22549241934) (lf 1466448) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091565) (lf 720652911562194956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983818403986) (lf 3178861) (lf 8707863122861712195676) (lf 981886983818403986)) (node (lf 1515687) (lf 9150593950447406153752) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 999889283538378788) (lf 68725987057755) (lf 68725987057755)) (node (lf 1859763) (lf 140747824168986) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954585) (lf 1135014318951071772) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399599773) (lf 8265006135112823734324) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321745) (lf 1153043562411065438) (lf 6510321745) (lf 6510321745)) (node (lf 70926889361469) (lf 6936696432321592819738) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 872488965) (lf 3383707) (lf 9445777888822361391136) (lf 872488965)) (node (lf 8560118005452542083208) (lf 1117018065000661092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229558850871302) (lf 806241099449761800) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132506789404873) (lf 8781541966586139164680) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080579607) (lf 3440961) (lf 8117459208518689669180) (lf 2080579607)) (node (lf 35737416622125) (lf 16107700288) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852499029) (lf 17180917811) (lf 7852499029) (lf 7852499029)) (node (lf 132507192090855) (lf 9445471633052583362572) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 103914654638235) (lf 3449251) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 8264898036627138740254) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218701) (lf 1112519961656279088) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712114389) (lf 120957285662756) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368227) (lf 1135014319756378152) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 131954818678848) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 630578719991365640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104664395965) (lf 8117360110635189665818) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122439) (lf 3244315) (lf 8781496945983028166692) (lf 1122439)) (node (lf 33538393350157) (lf 125354526933016) (lf 33538393350157) (lf 33538393350157)) (node (lf 876635) (lf 720652909616037900) (lf 876635) (lf 876635)) (node (lf 8855486620552901755048) (lf 8707908112678497615880) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 18143619768329) (lf 3162443) (lf 1153030364848586822) (lf 18143619768329)) (node (lf 864788446912544936) (lf 123159664394326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553853078) (lf 1044919782925033498) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419363565) (lf 8781541968785162420236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 52229017165851) (lf 13087522846) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 8412724196293774934056) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 1112519963132674118) (lf 69825364418591) (lf 69825364418591)) (node (lf 2039929) (lf 120958896275516) (lf 2039929) (lf 2039929))) (node (node (lf 125906229469349) (lf 1116999922052169780) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 1144030867007455316) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (node (lf 140203773386943) (lf 8191345245313766752282) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 8707854084876131860516) (lf 110512261243017)) (node (lf 15906218125) (lf 116558836432926) (lf 15906218125) (lf 15906218125)) (node (lf 129757137707148) (lf 1044933529236733964) (lf 129757137707148) (lf 129757137707148)) (node (lf 1925347) (lf 129751768203276) (lf 1925347) (lf 1925347))) (node (node (lf 50029859676187) (lf 3277149) (lf 999920069864292432) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 17047617662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 1044923081459916832) (lf 6241869851) (lf 6241869851)) (node (lf 1007715) (lf 8707908114877520871436) (lf 1007715) (lf 1007715))) (node (node (lf 14966841503) (lf 16644595832) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311917) (lf 1026930677746794540) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 130849266335795) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114833147) (lf 15972810832) (lf 17114833147) (lf 17114833147))) (node (node (lf 15503515811) (lf 1116999922857476160) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288241696) (lf 1144039663100477540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029942616163) (lf 8117288043145546956808) (lf 61029942616163) (lf 61029942616163)) (node (lf 70926620958785) (lf 7305703374689027883040) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700960) (lf 1062937480238071840) (lf 1106053)) (node (lf 97318121808009) (lf 1117010368419266646) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 9372063005305799114848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498665) (lf 8191147077034557440008) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13825720454) (lf 3522871) (lf 999895880608383024) (lf 13825720454)) (node (lf 16040468655) (lf 13423247412) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 14765416540) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 8707583855704349605900) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 33537319477275) (lf 3309933) (lf 8781713149551467921500) (lf 33537319477275)) (node (lf 1466519) (lf 900818891990007836) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 1112518861339328548) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389599349) (lf 108862389141536) (lf 8389599349) (lf 8389599349))) (node (node (lf 123708011454617) (lf 109964250300446) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 1135017069340753972) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 1153049059969204328) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658288700) (lf 8707583863400931000346) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 106501) (lf 3227913) (lf 7305703376888051138596) (lf 106501)) (node (lf 12550791341) (lf 1117019164512288870) (lf 12550791341) (lf 12550791341)) (node (lf 8486430125394151096454) (lf 1112492471180820488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 1062924286098538504) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5838725143) (lf 3178821) (lf 8781541995173441486908) (lf 5838725143)) (node (lf 1369121227842879528) (lf 15034024032) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16376307922) (lf 738675004706947098) (lf 16376307922) (lf 16376307922)) (node (lf 132507192058031) (lf 8191147079233580695564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121508719730843) (lf 3219847) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526453) (lf 1080987066475216926) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 1112518862949941308) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549813) (lf 130852890460196) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894308389) (lf 1116999921515298860) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 9150593972437638709312) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 8707493781512778776584) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 8707709964190497603610) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1237127) (lf 3440927) (lf 8560181053094384680996) (lf 1237127)) (node (lf 59927477723173) (lf 94568469331996) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794253) (lf 806234502648332300) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 9445795890026731372552) (lf 7449976939) (lf 7449976939))) (node (node (lf 2214797321) (lf 3342667) (lf 8781641079862801956934) (lf 2214797321)) (node (lf 1080969475564880040) (lf 139652339056726) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839167513) (lf 1153006175592538138) (lf 5839167513) (lf 5839167513)) (node (lf 141303419363505) (lf 1044912086343876620) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572614550798358) (lf 13087703092) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424395685918) (lf 120954265763920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 136905641238713) (lf 130854501072956) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412490009117514285188) (lf 109964250529850) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 131955758268502) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 6051225685288554807304) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881518900173848766) (lf 9445723842328297963546) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7379454317793297612932) (lf 3457327) (lf 8707863092075386617892) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 138549069316126) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 10737836064) (lf 7449747535) (lf 7449747535)) (node (lf 59930565189677) (lf 6051225687487578062860) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590957988797898440714) (lf 3244383) (lf 1153042459476590672) (lf 85232590957988797898440714)) (node (lf 134702859460773) (lf 963880281621315608) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255135771) (lf 846766893926080548) (lf 8255135771) (lf 8255135771)) (node (lf 2056437) (lf 9445804899425009385484) (lf 2056437) (lf 2056437))) (node (node (lf 35736342732825) (lf 878307490654584856) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570745373) (lf 1135017068803883052) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 140749501890640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816747) (lf 129757136912476) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663433) (lf 117661167542358) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 139654084493438) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 8781370829800298774536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002353) (lf 8560081971703559094304) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 8707854082677108604960) (lf 1204359)) (node (lf 128104447385737) (lf 1035951072684589152) (lf 128104447385737) (lf 128104447385737)) (node (lf 21744091220) (lf 135800021213210) (lf 21744091220) (lf 21744091220)) (node (lf 1621353597059760168) (lf 8117414143935113560072) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1204243) (lf 3506491) (lf 8191345257408394657840) (lf 1204243)) (node (lf 1433767) (lf 13423296570) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 15570722920) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 6936714439023520940044) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51131384569883) (lf 3482023) (lf 9445804944504986124382) (lf 51131384569883)) (node (lf 2023591) (lf 8265006121918684200988) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 1153057305299779620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566565) (lf 127554087092256) (lf 8389566565) (lf 8389566565))) (node (node (lf 1008911880453079196) (lf 1144021518340046878) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472861) (lf 1135017069743407162) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838113) (lf 1153057310265835630) (lf 8657838113) (lf 8657838113)) (node (lf 139105067180221) (lf 8117306067439661121562) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 128654538801314) (lf 139654084452478) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490503816) (lf 1112518859460280328) (lf 13490503816) (lf 13490503816)) (node (lf 136904835899561) (lf 8560280116893024223240) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429659287) (lf 3293509) (lf 8707908141265799938108) (lf 14429659287)) (node (lf 132503030849709) (lf 16913072252) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376054855) (lf 84667764465690) (lf 6376054855) (lf 6376054855)) (node (lf 140203773452463) (lf 8117414146134136815628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719730829) (lf 3441021) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 8264952085320225423400) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 135802974240838) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 991351) (lf 120958090969136) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044026257412) (lf 1035935128356700206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 9298194946625347829824) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 87970057289736) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726655) (lf 8707755000186771390490) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1122313) (lf 3244321) (lf 990882084149657636) (lf 1122313)) (node (lf 12685025453) (lf 13423050780) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 846775145632071692) (lf 1925327) (lf 1925327)) (node (lf 8255299691) (lf 90169349013516) (lf 8255299691) (lf 8255299691))) (node (node (lf 828750302635278472) (lf 3260753) (lf 8781650087062056714310) (lf 828750302635278472)) (node (lf 483379) (lf 136354475212896) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 846764694902824992) (lf 8120967253) (lf 8120967253)) (node (lf 141303419314353) (lf 8191345237617185357836) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122606352326811) (lf 1638595) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 1080962878158569516) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 135804584968272) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284664) (lf 122059079008326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 1026943873765376096) (lf 35738222010417) (lf 35738222010417)) (node (lf 134705812644005) (lf 693629114774667272) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841377) (lf 7305649331493499338784) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 221195) (lf 3260721) (lf 9445777891021384646692) (lf 221195)) (node (lf 130304812884133) (lf 16107503656) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 16577232932) (lf 14966972615) (lf 14966972615)) (node (lf 1639370194860933164) (lf 8191048000041778364428) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 120407194837147) (lf 3375461) (lf 1153043558988234832) (lf 120407194837147)) (node (lf 1098979476296319140) (lf 7896161310237346398232) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 1112497970618089508) (lf 14832853147) (lf 14832853147)) (node (lf 2056439) (lf 103364428267546) (lf 2056439) (lf 2056439))) (node (node (lf 10625756950164884652056) (lf 1116999920173121560) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714816837451367415836) (lf 9298167914032467279916) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329693) (lf 1044956066809086003) (lf 70925010329693) (lf 70925010329693)) (node (lf 9372081034554964132026) (lf 129757271130206) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 31339370061833) (lf 16107765955) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557105825) (lf 9150548947436481200212) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608643271) (lf 7305649318299359805448) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 8117414157129253093408) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 90117) (lf 141304224686305) (lf 8560181050895361425440) (lf 90117)) (node (lf 97318121824421) (lf 1008922877850550356) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695649) (lf 9150593984532266614870) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 8707601867903835865096) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3473717) (lf 891809488611885104) (lf 9887652997285959254020)) (node (lf 61027123601455) (lf 117659287601196) (lf 61027123601455) (lf 61027123601455)) (node (lf 1958095) (lf 12617932860) (lf 1958095) (lf 1958095)) (node (lf 139104127639725) (lf 6493974566855176880140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 837756402579759250) (lf 3457383) (lf 1153051255569743952) (lf 837756402579759250)) (node (lf 93696104730989123072213014) (lf 8265105198911463276568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 990882084149420068) (lf 16846119067) (lf 16846119067)) (node (lf 2056403) (lf 127553684439066) (lf 2056403) (lf 2056403))) (node (node (lf 106113677910173) (lf 963877533110681628) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 1080987067548958766) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 1153042459476590643) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889558109) (lf 130857722298476) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1597603) (lf 3318163) (lf 9445732852826087604256) (lf 1597603)) (node (lf 6789194545579406164104) (lf 1035953271707844708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 56630687948871) (lf 9127780360) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659657) (lf 8117459179931387346952) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161240211) (lf 3326269) (lf 8707908134668730171440) (lf 14161240211)) (node (lf 16040583343) (lf 13423345728) (lf 16040583343) (lf 16040583343)) (node (lf 6241820755) (lf 16577822828) (lf 6241820755) (lf 6241820755)) (node (lf 13503516619794991923246) (lf 8560027917512914272268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10478164998020239958042) (lf 3252619) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825639449) (lf 1135017067730141212) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 999895880608145456) (lf 139103053766813) (lf 139103053766813)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 954873085050912832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 6493884492663606050824) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224522429) (lf 9445471640749164757018) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3326221) (lf 8191201135623248773156) (lf 4764803079)) (node (lf 33538393350181) (lf 105563317338136) (lf 33538393350181) (lf 33538393350181)) (node (lf 745551) (lf 12013633548) (lf 745551) (lf 745551)) (node (lf 136904835670185) (lf 8707863076682223829000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3260743) (lf 1044943972181082182) (lf 14429642887)) (node (lf 132503030833321) (lf 16107864148) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951430) (lf 1112510064575086618) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762097385646) (lf 8191246158425383026700) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 990895282651873420) (lf 3309953) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622809) (lf 1008916278968844328) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 1112518863621029958) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089207) (lf 140749300564016) (lf 2089207) (lf 2089207))) (node (node (lf 125906229436579) (lf 954870335466537012) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 131955624050772) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 9127460872) (lf 7315726437) (lf 7315726437)) (node (lf 141304358887615) (lf 1062934181703188506) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110511187370119) (lf 3309861) (lf 1153011673150914596) (lf 110511187370119)) (node (lf 15906218149) (lf 136349911810076) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 135799081926668) (lf 15906611405) (lf 15906611405)) (node (lf 16040943843) (lf 120955675049996) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165808427144) (lf 3178845) (lf 8781713137456840015942) (lf 101165808427144)) (node (lf 1466531) (lf 16108011622) (lf 1466531) (lf 1466531)) (node (lf 1549304248956272664) (lf 990879885126164512) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153054011597586608) (lf 8560289126291302236172) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12819095707) (lf 15436636262) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 1080969475228434476) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 129754385449040) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389615707) (lf 14898937936) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745435815) (lf 1026927930309902400) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 131956697792612) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260004) (lf 6936696422425988169736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590881) (lf 8707601881097975398432) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 286727) (lf 141303956250817) (lf 990879885126402080) (lf 286727)) (node (lf 128104984289447) (lf 1117009268907638868) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545760) (lf 1135039062526099552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112161730035853) (lf 3408183) (lf 8781541988576371720240) (lf 112161730035853)) (node (lf 11879702695) (lf 13423198254) (lf 11879702695) (lf 11879702695)) (node (lf 184724396580942) (lf 974928) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590605) (lf 8117288045344570212364) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 981886983952621714) (lf 3195245) (lf 8781650099156684619868) (lf 981886983952621714)) (node (lf 1515671) (lf 9371954879332323426328) (lf 1515671) (lf 1515671)) (node (lf 51133398294557) (lf 999897534573559844) (lf 51133398294557) (lf 51133398294557)) (node (lf 1728691) (lf 90170691190816) (lf 1728691) (lf 1728691))) (node (node (lf 123708011454623) (lf 1144021518205829148) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 9371810779537410097204) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 1153057309192093790) (lf 8657838173) (lf 8657838173)) (node (lf 68726792364093) (lf 7305631313796454940698) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3424519) (lf 8781713116566119088160) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 1135032463510175844) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468229559387742214) (lf 1112485874110955528) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132506789404841) (lf 990866690986868744) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5838675991) (lf 3473729) (lf 8191246184813662093372) (lf 5838675991)) (node (lf 35737416622121) (lf 138551351017536) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 17181335680) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735787) (lf 7305703363693911605260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121506840682651) (lf 3473785) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825541145) (lf 131954818400286) (lf 3825541145) (lf 3825541145)) (node (lf 123709890863261) (lf 990895278289027123) (lf 123709890863261) (lf 123709890863261)) (node (lf 16712114357) (lf 122056797306916) (lf 16712114357) (lf 16712114357))) (node (node (lf 1859747) (lf 878307491996762156) (lf 1859747) (lf 1859747)) (node (lf 4362592303) (lf 1144024269400817728) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668512) (lf 8117197971152999383048) (lf 140752589668512) (lf 140752589668512)) (node (lf 139104127525053) (lf 8191147086930162090010) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 891802891542118436) (lf 10134560903)) (node (lf 59927477755949) (lf 16107372568) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972554) (lf 720652914179440652) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9150634525732254580904) (lf 8781695088973470040072) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214797335) (lf 3195211) (lf 8191345269503022563398) (lf 2214797335)) (node (lf 8855301943827497320616) (lf 16107880534) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798001593970114710) (lf 1071941381091909658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 9445624755439914237964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52229017165847) (lf 13087604776) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665754) (lf 9298167911833444024360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1153057307581481030) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131113) (lf 122058407919676) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229436549) (lf 1135014320561684532) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 1008923977697722454) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (node (lf 9445881521099734106334) (lf 8560280126788628873242) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 756688309476966532) (lf 3522857) (lf 8781641061171104284708) (lf 756688309476966532)) (node (lf 103915728511141) (lf 117658348077086) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1071955127001006092) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 130851279847436) (lf 2056427) (lf 2056427))) (node (node (lf 85231410240267290920763402) (lf 3342685) (lf 1044956066809086032) (lf 85231410240267290920763402)) (node (lf 11363716799950966136882) (lf 138555109113976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376087635) (lf 1071944679626792992) (lf 6376087635) (lf 6376087635)) (node (lf 1007667) (lf 8781695091172493295628) (lf 1007667) (lf 1007667))) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 1035937877001551916) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 130853897093200) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599019) (lf 17180917840) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288176160) (lf 131956832010342) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 61029942616135) (lf 8191075019440519381000) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421270592) (lf 792721500716531744) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 1071944679627030560) (lf 1204357)) (node (lf 128104984289445) (lf 1135024766928781398) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 9372081019704308629600) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 8707655911099364409352) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13825851526) (lf 3359035) (lf 1044931877553176624) (lf 13825851526)) (node (lf 11879702695) (lf 16107601972) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 14898937907) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 8781370831999322030092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 51129505521691) (lf 3211631) (lf 8707908159957497610334) (lf 51129505521691)) (node (lf 1564839) (lf 1080962877084827676) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 1071955128611618852) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131109) (lf 10738073632) (lf 8121131109) (lf 8121131109))) (node (node (lf 864779649745649816) (lf 954870333990141982) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472885) (lf 9298167918430513791028) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 1153057309863182440) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792886373586534460) (lf 6493992588950267789338) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 303109) (lf 3260681) (lf 792723699739787300) (lf 303109)) (node (lf 15772016813) (lf 1135033563021803622) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489704943750) (lf 74772159815688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 1071931485487497224) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268893331) (lf 3195205) (lf 8707854098070271393852) (lf 10268893331)) (node (lf 1369129474381430828) (lf 15436677222) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134155184283858) (lf 1112479278249050138) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735759) (lf 8560081960708442816524) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 103914654638221) (lf 3375485) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 1080990365010149406) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 1071960072789655603) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547861) (lf 103365904662576) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 9298167925027583557696) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 8781280757807751200776) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 8781496940485470027802) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1368199) (lf 3490079) (lf 8707755005684329529380) (lf 1368199)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925325) (lf 738667312688955404) (lf 1925325) (lf 1925325)) (node (lf 7315742819) (lf 9445804897225986129928) (lf 7315742819) (lf 7315742819))) (node (node (lf 3825475609) (lf 3178833) (lf 9445723866517553774662) (lf 3825475609)) (node (lf 1080969475564863656) (lf 125359358771296) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120967255) (lf 738678303241830432) (lf 8120967255) (lf 8120967255)) (node (lf 141303419347177) (lf 1062926485121794060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10551960982613844549654) (lf 13087752250) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325083) (lf 900815594528817196) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862875) (lf 135804450734160) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303956185273) (lf 140750105870396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412526037914533249156) (lf 1035935129162006586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356260913) (lf 1117010368754810966) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307497681061) (lf 6493947543058389352456) (lf 130307497681061) (lf 130307497681061)) (node (lf 9408965512754617893054) (lf 8781650062872800903194) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 900812294652502150) (lf 3178801) (lf 8781650068370359042084) (lf 900812294652502150)) (node (lf 130304812916909) (lf 139648580960286) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 12013797408) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 6936669403027247153164) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 85232590957989897410068490) (lf 3277151) (lf 1044957166320730192) (lf 85232590957989897410068490)) (node (lf 846777897163571364) (lf 1008916277895102488) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967087323) (lf 1112492473059868708) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 87971265249306) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293661) (lf 109964250251288) (lf 53330676293661) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 1144024268058640428) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 140746079264848) (lf 1843297) (lf 1843297)) (node (lf 17114816731) (lf 130856648556636) (lf 17114816731) (lf 17114816731))) (node (node (lf 26940786647049) (lf 123158725681248) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 1144050658216755320) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214755541699262988326) (lf 9445453616455050592264) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002305) (lf 8707655924293503942688) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 8781641058972081029152) (lf 1335431)) (node (lf 101716705222793) (lf 131956429316192) (lf 101716705222793) (lf 101716705222793)) (node (lf 21743960068) (lf 135800423866400) (lf 21743960068) (lf 21743960068)) (node (lf 1621361843598311464) (lf 8191201120230085984264) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1812127763) (lf 3522875) (lf 8707854091473201627184) (lf 1812127763)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 16577790056) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477261) (lf 3359091) (lf 9445795942803289505896) (lf 33537319477261)) (node (lf 2023575) (lf 8486367050803601473564) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 846773490995847216) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566549) (lf 129753110380576) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008911880453079192) (lf 878307491728326696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103915996946589) (lf 8412670162993851039802) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010214945) (lf 76974940848136) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067049149) (lf 8191093043734633545754) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 90169349832837) (lf 3195149) (lf 8707655926492527198244) (lf 90169349832837)) (node (lf 128655344124076) (lf 1135043458626453624) (lf 128655344124076) (lf 128655344124076)) (node (lf 127556839325832) (lf 1071955126732570632) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108474212521) (lf 8707854069482969071624) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 3342661) (lf 8781695117560772362300) (lf 10671546515)) (node (lf 106114751783081) (lf 17047289982) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 98416626106394) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762366017742) (lf 8191201122429109239820) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 846764701413228684) (lf 3539325) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 7822257249148155150376) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 990900781685899334) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1040503) (lf 122057602613296) (lf 1040503) (lf 1040503))) (node (node (lf 88255274414894044227608580) (lf 1116999921649516590) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 9371981922920320254016) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 90169080578056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 69827243663455) (lf 8781541976481743814682) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1188963496369373188) (lf 3277089) (lf 999889283538616356) (lf 1188963496369373188)) (node (lf 11879686285) (lf 116558702215196) (lf 11879686285) (lf 11879686285)) (node (lf 1794243) (lf 891811141905858572) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 87971199107208) (lf 3293521) (lf 9445732873716808532038) (lf 87971199107208)) (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (node (lf 6510256153) (lf 1112492472791433248) (lf 6510256153) (lf 6510256153)) (node (lf 1153054011731837160) (lf 8560280119092047478796) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805829783) (lf 14228676692) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026805) (lf 1080966176693501996) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 127550328799283) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933496) (lf 129755660517446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3154452519) (lf 109964250579008) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 131956429357152) (lf 35738221944865) (lf 35738221944865)) (node (lf 134706081079461) (lf 8117261021547782684680) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841345) (lf 738678305187987488) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155085) (lf 3309873) (lf 9445795905419894161444) (lf 1155085)) (node (lf 130303739076749) (lf 139649252048936) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 11811577904) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517228) (lf 8707556834106585333772) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 102814874558611) (lf 3391845) (lf 1062977062656868432) (lf 102814874558611)) (node (lf 1098981675319574692) (lf 8265096191712208519192) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070931) (lf 90165322604580) (lf 14967070931) (lf 14967070931)) (node (lf 2023651) (lf 108861986488346) (lf 2023651) (lf 2023651))) (node (node (lf 10625756967207516225564) (lf 878288799225069596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899516968988) (lf 1080989266438029356) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051105) (lf 1112516666074136668) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 130856782774366) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128457) (lf 136352865214584) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197728433) (lf 9150593983432754987092) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777095) (lf 738665111048454152) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358904001) (lf 8781496943784004911136) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 8707755003485306273824) (lf 155653)) (node (lf 92919941079177) (lf 1026937276360065108) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197630113) (lf 1080990368768245846) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 8781388844198808289288) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 94568470126724) (lf 3506485) (lf 8117459201921619902512) (lf 94568470126724)) (node (lf 1360121175547961382) (lf 123156845821996) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 184724396580942) (lf 16577429564) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091621) (lf 6936696424625011425292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 981871590655615122) (lf 3539303) (lf 1153052355081388112) (lf 981871590655615122)) (node (lf 1515699) (lf 9150548914451132366872) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 990882085961695268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056371) (lf 129752707727386) (lf 2056371) (lf 2056371))) (node (node (lf 123705863954589) (lf 131954482839580) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399665309) (lf 900822192135553076) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 1071978764487606323) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889492573) (lf 140753327095916) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 873787397950718084) (lf 3416479) (lf 8707908125872637149216) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 131956696973323) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229559387799623) (lf 806234502379896840) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 128108608659625) (lf 8191246156226359771144) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 945853788618670227) (lf 3350935) (lf 8781695110963702595632) (lf 945853788618670227)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 15973376110) (lf 761941) (lf 761941)) (node (lf 13503584176538449985582) (lf 8707601870102859120652) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10478164998020239958028) (lf 3408249) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8120639541) (lf 9372080982320913285148) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 1112516663121346608) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980582645) (lf 108862657576996) (lf 16980582645) (lf 16980582645))) (node (node (lf 1351843) (lf 131954482937896) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 1008916280579457088) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668572) (lf 6936606350433440595976) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664527069) (lf 7305703371390492999706) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3162395) (lf 8560136017098110894116) (lf 4765048839)) (node (lf 26941055082509) (lf 13423018008) (lf 26941055082509) (lf 26941055082509)) (node (lf 876623) (lf 9396215820) (lf 876623) (lf 876623)) (node (lf 9150666052579048063176) (lf 8781650052977196253192) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7895918115861830975622) (lf 3293511) (lf 1062958370958999622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 136353669906516) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 999883785980239898) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372022478413690945710) (lf 8560181039900245147660) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 990895282853224588) (lf 13087473688) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9150449853405299277976) (lf 1026930677478359080) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 1071965570347876403) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023655) (lf 108864268189756) (lf 2023655) (lf 2023655))) (node (node (lf 99517413531813) (lf 1008913530995081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 1117009269243183188) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971941) (lf 120955406614536) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204578824415) (lf 1071941381092147226) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110511187370117) (lf 3375401) (lf 8191345250811324891172) (lf 110511187370117)) (node (lf 12684992653) (lf 138548935098396) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 999897532962947084) (lf 14832738445) (lf 14832738445)) (node (lf 16846282987) (lf 122055186694156) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269787) (lf 3195229) (lf 9445795924111591833670) (lf 1269787)) (node (lf 1466515) (lf 16644964472) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 990890335050367008) (lf 1794139) (lf 1794139)) (node (lf 974965) (lf 8781650055176219508748) (lf 974965) (lf 974965))) (node (node (lf 14966579355) (lf 1966091) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977645) (lf 9371810775139363586092) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 129750358917200) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615675) (lf 15570108496) (lf 8389615675) (lf 8389615675))) (node (node (lf 15503532199) (lf 1035935129564659776) (lf 15503532199) (lf 15503532199)) (node (lf 96716463925156082222497824) (lf 1117018065336205412) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099008067021611172) (lf 7305631303900850290696) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889590849) (lf 8781388857392947822624) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 999887084515360800) (lf 286739)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 1144046261780856928) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908841) (lf 792708306576998408) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707908) (lf 3424567) (lf 9445624775231123537968) (lf 918828892453707908)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 2023504) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127393965) (lf 8191075021639542636556) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 3244397) (lf 9445732885811436437596) (lf 1286173)) (node (lf 1564851) (lf 9372062965723380514840) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 1112511164757819428) (lf 68725987057749) (lf 68725987057749)) (node (lf 9224480056518695862450) (lf 96767761055776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677893785) (lf 878300893987373086) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021021) (lf 954873084245606452) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321697) (lf 1071984266676387944) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672658419804) (lf 720660608143589402) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 73733) (lf 3178761) (lf 9445804910420125663264) (lf 73733)) (node (lf 8560118009301034107016) (lf 1144039662764933220) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486466157489772093634) (lf 846751500763291656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 999873890375827464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080563219) (lf 3522881) (lf 8560181066288524214332) (lf 2080563219)) (node (lf 35737416605737) (lf 14228717652) (lf 35737416605737) (lf 35737416605737)) (node (lf 14765695186) (lf 17181892736) (lf 14765695186) (lf 14765695186)) (node (lf 132507192090799) (lf 792710505600253964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 103914386186381) (lf 3539321) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639529) (lf 9150539910550412492830) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 999902477677985843) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549861) (lf 127554355527716) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1035935128222482476) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 9298122889031309770816) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 8190984947447971807240) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345131196) (lf 8781442897289941483546) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 8117459195324550135844) (lf 11208302727)) (node (lf 59926672416781) (lf 138548666662936) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695949) (lf 1112477078286237708) (lf 1695949) (lf 1695949)) (node (lf 9150666052578913616040) (lf 9445777875628221857800) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1677910025) (lf 3244363) (lf 8560280150977884684358) (lf 1677910025)) (node (lf 1080961229026328744) (lf 136353804124246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510272597) (lf 1071955127940530202) (lf 6510272597) (lf 6510272597)) (node (lf 141303419363561) (lf 990868890010124300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52231030448159) (lf 13087637548) (lf 52231030448159) (lf 52231030448159)) (node (lf 12819341499) (lf 1080989266169593896) (lf 12819341499) (lf 12819341499)) (node (lf 105784551419033653416149022) (lf 120952453726259) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658034793) (lf 127555966140476) (lf 8658034793) (lf 8658034793))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1026938376207237206) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106302) (lf 8707854079378573721626) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 900803497552822404) (lf 3359023) (lf 9445723847825856102436) (lf 900803497552822404)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1153019920293822476) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 140746884644876) (lf 1941613) (lf 1941613))) (node (node (lf 85232590831888008332066826) (lf 3162463) (lf 1062970465587003472) (lf 85232590831888008332066826)) (node (lf 11363716797751741530148) (lf 9371810764144247308312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8255168603) (lf 1112519960582537248) (lf 8255168603) (lf 8255168603)) (node (lf 111830139851395718072385586) (lf 9445777877827245113356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 131954818514988) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 135805658841168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599003) (lf 122060555403356) (lf 16980599003) (lf 16980599003))) (node (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 136355549610104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808365639) (lf 8560009900915381501960) (lf 61029808365639) (lf 61029808365639)) (node (lf 14167680482238152835136) (lf 8117360113933724549152) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 1153009474127659040) (lf 1335429)) (node (lf 101716168319113) (lf 1144031966183538774) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 1144046262183510118) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 8781442887394336833544) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13825851550) (lf 3391803) (lf 1062946276331094064) (lf 13825851550)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 14899634270) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 9445453618654073847820) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 33537051025421) (lf 3285391) (lf 8781695136252470034526) (lf 33537051025421)) (node (lf 1564823) (lf 900822190524940316) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 1112519960850972708) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131093) (lf 120957017227296) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008894837821505688) (lf 131954482855966) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557073053) (lf 8265006138411358617658) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838161) (lf 1071986465699643500) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768221) (lf 7305649328194964455450) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 8117360116132747804708) (lf 9463472261)) (node (lf 12550774947) (lf 136355549569144) (lf 12550774947) (lf 12550774947)) (node (lf 128106595147913) (lf 74774777298952) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1152996279988125704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671562903) (lf 3227973) (lf 8781641074365243818044) (lf 10671562903)) (node (lf 1369129474381414440) (lf 1966280) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16376365269) (lf 792718200235491354) (lf 16376365269) (lf 16376365269)) (node (lf 140203907735727) (lf 8781442889593360089100) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121506840682637) (lf 3391869) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 8264916056523206393896) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 1112519962461585468) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443547829) (lf 108863462883376) (lf 16443547829) (lf 16443547829))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 9445363544462503018504) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 891797393983979546) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3178785) (lf 8781541981979301953572) (lf 1630343)) (node (lf 59927477723149) (lf 102265050841116) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 806241099718197260) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 84671790792716) (lf 8255283307) (lf 8255283307))) (node (node (lf 88520954929289) (lf 3211601) (lf 8560289158177139441734) (lf 88520954929289)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 1112479278651703328) (lf 6510272537) (lf 6510272537)) (node (lf 132507057856689) (lf 1071933684510752780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357615255) (lf 13087801408) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 900818893063749676) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195679) (lf 122052099571763) (lf 123710025195679) (lf 123710025195679)) (node (lf 1153058410315284712) (lf 13288210502) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412526040113556504708) (lf 131954483085370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260897) (lf 1135024767264325718) (lf 35738356260897) (lf 35738356260897)) (node (lf 134706081112293) (lf 6936669400828223897608) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 8781713113267584204826) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294652502148) (lf 3211569) (lf 8707908128071660404772) (lf 900812294652502148)) (node (lf 130304007577741) (lf 123156577386536) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 16577200160) (lf 7449731143) (lf 7449731143)) (node (lf 68726792429613) (lf 693631313797922828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87421711769747) (lf 3318163) (lf 1062971565098647632) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 131954818351128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 891802890870874148) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 90170288537626) (lf 2007251) (lf 2007251))) (node (node (lf 53330676293657) (lf 954870333587488792) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919687724) (lf 9298113870836938735660) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510338141) (lf 140754065293392) (lf 6510338141) (lf 6510338141)) (node (lf 17114816699) (lf 140752253354076) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128485) (lf 125357748936804) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744801) (lf 8265105231896812109908) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563297027211302) (lf 6493992579054663139336) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358969585) (lf 8781442900588476366880) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 9445723845626832846880) (lf 1597575)) (node (lf 128105521225897) (lf 1117015865977405536) (lf 128105521225897) (lf 128105521225897)) (node (lf 21744091140) (lf 806221308240166920) (lf 21744091140) (lf 21744091140)) (node (lf 1621361843598295080) (lf 8560136001704948105224) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 5570256915) (lf 3178813) (lf 8781641067768174051376) (lf 5570256915)) (node (lf 1564847) (lf 123157785346106) (lf 1564847) (lf 1564847)) (node (lf 8043744303020015894674) (lf 15838576691) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438324327) (lf 738667310071709708) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51129505521677) (lf 3391859) (lf 9445804950002544263272) (lf 51129505521677)) (node (lf 9076653869361316282518) (lf 1080969474154692636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 96762392371248) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566517) (lf 130852622024736) (lf 8389566517) (lf 8389566517))) (node (node (lf 1008911880453062808) (lf 109964250382376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971869) (lf 9150539925943575281722) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 5682227753418909384712) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 8560027925209495666714) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3244301) (lf 8781442902787499622436) (lf 1105927)) (node (lf 128655344107682) (lf 1144050657881211000) (lf 128655344107682) (lf 128655344107682)) (node (lf 127556839325832) (lf 1153019920025387016) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 8781641045777941495816) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429642899) (lf 3162439) (lf 8781713131959281877052) (lf 14429642899)) (node (lf 132503030849705) (lf 117661971955796) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 135800021450778) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372026984762366017710) (lf 8781496932788888633356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 990879889489084556) (lf 3383707) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711688377) (lf 8265006128515753967656) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 1112510067527876678) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 974951) (lf 127555160834096) (lf 974951) (lf 974951))) (node (node (lf 95119098552483) (lf 1135014320159031342) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 1117024661869101120) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (node (lf 69826438225983) (lf 990876586591518746) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1188972292462395396) (lf 3293473) (lf 1044925280483409956) (lf 1188972292462395396)) (node (lf 15906250925) (lf 123155772080156) (lf 15906250925) (lf 15906250925)) (node (lf 1925315) (lf 1112497969007476748) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 103363488743436) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165808427158) (lf 3342673) (lf 8707908146763358076998) (lf 101165808427158)) (node (lf 417811) (lf 139653010145376) (lf 417811) (lf 417811)) (node (lf 8120868889) (lf 1112497970349654048) (lf 8120868889) (lf 8120868889)) (node (lf 1085498367919587504) (lf 8707854071681992327180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819112095) (lf 14362894422) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311931) (lf 900825490133614636) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 127555362160720) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315186360) (lf 130855172161606) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567473) (lf 1117015866312949856) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 8191047997842755108872) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808609) (lf 8117306070738196004896) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1206980094170578948) (lf 3375413) (lf 9445804912619148918820) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 105564659515436) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695943) (lf 12013928496) (lf 1695943) (lf 1695943)) (node (lf 1639378441399468076) (lf 8781343810401557757964) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 120409073885339) (lf 3457381) (lf 1071984262045827152) (lf 120409073885339)) (node (lf 516147) (lf 8412670144302153367576) (lf 516147) (lf 516147)) (node (lf 16846151899) (lf 98417297195044) (lf 16846151899) (lf 16846151899)) (node (lf 2023635) (lf 10335420442) (lf 2023635) (lf 2023635))) (node (node (lf 10625756967207516225560) (lf 878300893853155356) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557187765) (lf 1144046258291195948) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 1071977664975962163) (lf 6510338129) (lf 6510338129)) (node (lf 70926889607277) (lf 129757942218856) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 89464347826477860678582308) (lf 138551888470140) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197728417) (lf 9371954912317672259668) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777063) (lf 8117306057544056471560) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 891800692518862880) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 90119) (lf 141304224555201) (lf 8781541979780278698016) (lf 90119)) (node (lf 128104447402149) (lf 1035944475614822484) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 1080990369439334496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076843046387410583718) (lf 9445471630853560107016) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112160656171140) (lf 3522869) (lf 8191246178216592326704) (lf 112160656171140)) (node (lf 11142328850567662002214) (lf 16107536428) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 655411) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823917) (lf 7305631306099873546252) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981886983952629915) (lf 3309929) (lf 8560289170271767347292) (lf 981886983952629915)) (node (lf 1564857) (lf 9371909843336049639448) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 1112510065246175268) (lf 1810525) (lf 1810525)) (node (lf 1859795) (lf 130852219371546) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910169) (lf 1116999920441557020) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021045) (lf 8264979113515059462196) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 1112519964743286878) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492541) (lf 140753461313646) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8781695102167609573408) (lf 1089541)) (node (lf 8560081976655523119240) (lf 131956697751652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762757849094) (lf 738665113665699848) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803303) (lf 8707754990291166740488) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3408193) (lf 8781713125362212110384) (lf 1237015)) (node (lf 26941189365801) (lf 125357211287616) (lf 26941189365801) (lf 26941189365801)) (node (lf 958549) (lf 16577839214) (lf 958549) (lf 958549)) (node (lf 13503584176538181550126) (lf 8781388846397831544844) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 7822176178857304195102) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 1071955129416925232) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114405) (lf 11006509092) (lf 16712114405) (lf 16712114405))) (node (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 1026930679088971840) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 7305541231908302716936) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 792718202181648410) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9666409167489918369799) (lf 3195163) (lf 8707709969688055742500) (lf 9666409167489918369799)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 647179) (lf 16577036300) (lf 647179) (lf 647179)) (node (lf 9150666052579048063144) (lf 9445732839631948070920) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1253401) (lf 3342663) (lf 1071965570347958342) (lf 1253401)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108003719927611542) (lf 1112511164086730778) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192107241) (lf 8707754992490189996044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 13087506460) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 131954818482216) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1071965574978715718) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023639) (lf 12617121852) (lf 2023639) (lf 2023639))) (node (node (lf 95119098552453) (lf 131954483036212) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 1135023667752697940) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 122054918258696) (lf 7047258149) (lf 7047258149)) (node (lf 140204578824383) (lf 1153006175592775706) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261111941) (lf 3408169) (lf 8560280132286187012132) (lf 110512261111941)) (node (lf 15906349229) (lf 139648446742556) (lf 15906349229) (lf 15906349229)) (node (lf 15906480269) (lf 1112511163147206668) (lf 15906480269) (lf 15906480269)) (node (lf 1958123) (lf 127552744914956) (lf 1958123) (lf 1958123))) (node (node (lf 32437673631771) (lf 3244381) (lf 9445804931310846591046) (lf 32437673631771)) (node (lf 1482805) (lf 16913399932) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 999887084515123232) (lf 6376104027) (lf 6376104027)) (node (lf 958515) (lf 9445732841830971326476) (lf 958515) (lf 958515))) (node (node (lf 14966579351) (lf 1966275) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311925) (lf 954873083708735532) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 135805524607056) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833435) (lf 15838576720) (lf 8523833435) (lf 8523833435))) (node (node (lf 11745419427) (lf 131954483134528) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1135032463845720164) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 720650712538939400) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 9445471644047699640352) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 9518673074317735018500) (lf 141303419248833) (lf 1044923081460154400) (lf 9518673074317735018500)) (node (lf 101716705222821) (lf 131955758227542) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 9298276029010826690656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 8117360100739585015816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11678236806) (lf 3473719) (lf 990888681219424304) (lf 11678236806)) (node (lf 1450159) (lf 105565196386356) (lf 1450159) (lf 1450159)) (node (lf 22549364817) (lf 14764703795) (lf 22549364817) (lf 22549364817)) (node (lf 9298240007368016167116) (lf 8560009903114404757516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18143888236557) (lf 3260781) (lf 8781695135152958406748) (lf 18143888236557)) (node (lf 1466535) (lf 9297942725255005323292) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 1112516662316040228) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007157) (lf 103364830920736) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454621) (lf 878307491057238046) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 131954818580532) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 1112519965414375528) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658419772) (lf 8117288053041151606810) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 6936768495413189017636) (lf 2483134469)) (node (lf 11745468579) (lf 131956831969382) (lf 11745468579) (lf 11745468579)) (node (lf 7896134315035445444742) (lf 846751504722788360) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 1044909887320621064) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080563207) (lf 3547567) (lf 8707755018878469062716) (lf 2080563207)) (node (lf 11215908654132681343016) (lf 14362935382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134155184283858) (lf 720660606197432346) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735783) (lf 8117360102938608271372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639513) (lf 8412724190796216795166) (lf 8120639513) (lf 8120639513)) (node (lf 121510330736797) (lf 1044938474622779443) (lf 121510330736797) (lf 121510330736797)) (node (lf 16980549845) (lf 129753378816036) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528357437477) (lf 131954482970668) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 1080987068756918336) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 8559919828922833928200) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513899808129212) (lf 8117414153830718210074) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 8191246171619522560036) (lf 13355786375)) (node (lf 33538124849165) (lf 92369446043676) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679555) (lf 738667308125552652) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 8781713103371979554824) (lf 1925227) (lf 1925227))) (node (node (lf 31338296188937) (lf 3293515) (lf 8707854103567829532742) (lf 31338296188937)) (node (lf 1080969475564880044) (lf 138552827412566) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120885333) (lf 1112519960179884058) (lf 8120885333) (lf 8120885333)) (node (lf 132507192074417) (lf 999876089399083020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551816850933027127318) (lf 13087653934) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12685107355) (lf 9298275998224501112872) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 120958292295760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 113643749955258445950943288) (lf 129754989428796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8412526040113757855906) (lf 878307492936286266) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 1035945575461994582) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 140746616209416) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099733975230) (lf 8781641055673546145818) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812293645844612) (lf 3440943) (lf 8560289139485441769508) (lf 900812293645844612)) (node (lf 130304007577765) (lf 136350046027806) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 10335182874) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478821) (lf 5903651734897633214476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85232590957989897477251082) (lf 3211615) (lf 1071977664975962192) (lf 85232590957989897477251082)) (node (lf 103916265447589) (lf 954873082366558232) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 806241101328810020) (lf 6376087579) (lf 6376087579)) (node (lf 2023669) (lf 8781713105571002810380) (lf 2023669) (lf 2023669))) (node (node (lf 18144022470681) (lf 878287699444989976) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 1117002670294368300) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 140746078945331) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980598971) (lf 127558113624156) (lf 16980598971) (lf 16980598971))) (node (node (lf 1384489) (lf 116561655914580) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 138554572865660) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 8707583853505326350344) (lf 61029808136231) (lf 61029808136231)) (node (lf 14167680481138641207360) (lf 8191147090228696973344) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 1597573) (lf 9482770506746634698944) (lf 8191345248612301635616) (lf 1597573)) (node (lf 128105521160357) (lf 1026943873429831776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 1135043461646352504) (lf 1859779) (lf 1859779)) (node (lf 1621361843598311524) (lf 7305757404690416893960) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 113261375897734) (lf 3440955) (lf 1071953475720052784) (lf 113261375897734)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 15570108467) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 6493992581253686394892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51129237069837) (lf 3309935) (lf 8781713150650979549278) (lf 51129237069837)) (node (lf 2023615) (lf 7896071240443822080028) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 1153019921904435236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131061) (lf 122056528871456) (lf 8121131061) (lf 8121131061))) (node (node (lf 8265006124671624773784) (lf 1116999920575774750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 131954818629690) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510223393) (lf 1153057310131617900) (lf 6510223393) (lf 6510223393)) (node (lf 139105067180253) (lf 738675006653104154) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 8191147092427720228900) (lf 11074084997)) (node (lf 102266259734690) (lf 138554572824700) (lf 102266259734690) (lf 102266259734690)) (node (lf 15570903238) (lf 1112516660436992008) (lf 15570903238) (lf 15570903238)) (node (lf 136904835899593) (lf 8191345235418162102280) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3260741) (lf 8781650081564498575420) (lf 10268893319)) (node (lf 106114751783085) (lf 16644636792) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 846761396367941658) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 7305757406889440149516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 121508719763613) (lf 3416479) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 8264925063722461151272) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 108857020432435) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443416757) (lf 11811815472) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274378863047984037892) (lf 109964250431534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1080989267780206656) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 84671522357256) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726687) (lf 8117459189826991996954) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355901063) (lf 3211553) (lf 9445624768634053771300) (lf 13355901063)) (node (lf 11879686309) (lf 105563585773596) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 846753699786547212) (lf 1794255) (lf 1794255)) (node (lf 7449960547) (lf 87970325725196) (lf 7449960547) (lf 7449960547))) (node (node (lf 101715631349897) (lf 3244369) (lf 8707863110767084290118) (lf 101715631349897)) (node (lf 434227) (lf 16107962464) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 792721498770374688) (lf 8120885273) (lf 8120885273)) (node (lf 141303419347121) (lf 1152998479011381260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805829787) (lf 1638411) (lf 10805829787) (lf 10805829787)) (node (lf 9224227824150620029082) (lf 8264952087519248678956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 122057803939920) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812360888) (lf 120959567364166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8412526040113757855876) (lf 1135014320964337722) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 1144031966519083094) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132901) (lf 7305604282303086018568) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841401) (lf 6493992592248802672672) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 106507) (lf 3244337) (lf 8781695104366632828964) (lf 106507)) (node (lf 103915460010125) (lf 125355600674856) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 11006271524) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517284) (lf 8117261023746805940236) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 102815008792731) (lf 3514795) (lf 1071978764487606352) (lf 102815008792731)) (node (lf 1098981675520925874) (lf 1117002668952191000) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846135515) (lf 891811143516471332) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 10625612834976808796184) (lf 131954482806808) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899919622172) (lf 1080987067414741036) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 1112511168515915868) (lf 53332690051153) (lf 53332690051153)) (node (lf 16846119099) (lf 127558247841886) (lf 16846119099) (lf 16846119099))) (node (node (lf 57727112224777) (lf 126457260564582) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 8412679184486756958292) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 6936714436824497684488) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969537) (lf 7305757417884556427296) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 8707863089876363362336) (lf 1335443)) (node (lf 128104984289417) (lf 1135030264486920288) (lf 128104984289417) (lf 128104984289417)) (node (lf 178127595274244) (lf 1112466082901360648) (lf 178127595274244) (lf 178127595274244)) (node (lf 132506789404901) (lf 8781496930589865377800) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3277117) (lf 8560289146082511536176) (lf 10403111059)) (node (lf 1958063) (lf 136351925076026) (lf 1958063) (lf 1958063)) (node (lf 1744981) (lf 15839158380) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 8117306059743079727116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51131384602653) (lf 3473779) (lf 9445804952201567518828) (lf 51131384602653)) (node (lf 4362543157) (lf 1008916278163537948) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218715) (lf 135801497845808) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852564565) (lf 140748226822176) (lf 7852564565) (lf 7852564565))) (node (node (lf 1335331) (lf 954870334661230632) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 1080987068354265146) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212065) (lf 5903588682303826657288) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653533) (lf 8707601877799440515098) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3260685) (lf 7305757420083579682852) (lf 1543577607)) (node (lf 128655344124066) (lf 1144052856904466556) (lf 128655344124066) (lf 128655344124066)) (node (lf 127556839325832) (lf 1153057303420731400) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803241) (lf 9445723832432693313544) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546503) (lf 3211591) (lf 990900775847329862) (lf 10671546503)) (node (lf 132504104607919) (lf 123159530176596) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 990876586591281178) (lf 122609976631495) (lf 122609976631495)) (node (lf 8855513644349823500462) (lf 891789697402585100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 990895282853224602) (lf 3408255) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416524441) (lf 9150449844055423057960) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 1112516664597741638) (lf 1826911) (lf 1826911)) (node (lf 974935) (lf 129754184122416) (lf 974935) (lf 974935))) (node (node (lf 99517145063587) (lf 878307492533633076) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 1135039060378615872) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 103363220307976) (lf 7315693667) (lf 7315693667)) (node (lf 115457138711704186634616894) (lf 999883785980477466) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188972293469052934) (lf 3326241) (lf 1062939679261327396) (lf 1188972293469052934)) (node (lf 12684992677) (lf 125354795368476) (lf 12684992677) (lf 12684992677)) (node (lf 1925339) (lf 98415686582284) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 108861046964236) (lf 16846266603) (lf 16846266603))) (node (node (lf 101165338640520) (lf 3211609) (lf 8781695123058330501190) (lf 101165338640520)) (node (lf 1482931) (lf 16107995236) (lf 1482931) (lf 1482931)) (node (lf 8120967193) (lf 87966299349024) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011731837104) (lf 8781641047976964751372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14966595743) (lf 15033983072) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504349) (lf 8265006130714777223212) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 135805256138832) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056315) (lf 140750776959046) (lf 2056315) (lf 2056315))) (node (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567457) (lf 1144037464077221984) (lf 70922862567457) (lf 70922862567457)) (node (lf 1062977070778040484) (lf 8707556831907562078216) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023808577) (lf 8191093047033168429088) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1206988890263601156) (lf 3391797) (lf 8191201142220318539824) (lf 1206988890263601156)) (node (lf 8707709976289488437388) (lf 13423181868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 16577331248) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091627) (lf 9445426597056309575692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 102815008776339) (lf 3359079) (lf 1153049056546455632) (lf 102815008776339)) (node (lf 417831) (lf 9150539907251877609496) (lf 417831) (lf 417831)) (node (lf 14967070875) (lf 90167940087844) (lf 14967070875) (lf 14967070875)) (node (lf 2023603) (lf 120956614574106) (lf 2023603) (lf 2023603))) (node (node (lf 10625756967207516209176) (lf 878307490923020316) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 9372062976718496792620) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838175) (lf 1071977669606621276) (lf 8657838175) (lf 8657838175)) (node (lf 68727732019293) (lf 130857453863016) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 89464347826474012186542088) (lf 139651400097918) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115288670369) (lf 1080989269122383956) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608413863) (lf 8191093033839028895752) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751857) (lf 8117459193125526880288) (lf 141304224751857) (lf 141304224751857)))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eec33d83db02224a5e485893110ae4a562cb817aa4eb110c93a5293853e0252948c47108d6025414f8f5ca51f0a7c04b86c1007a1b3402e81fb21b94a3692f801101214a2e46a92898b2e123a93ac59124e94a1e04b801d250b199c230528384c20732940c2b30502025293ec4f30f8249f293fc46f08e211ac223844520124004803923f0f823ffc279927d8b3a15b2857c24124fa42bc858824724f640fa93ec2410486092c82990e324f70a7c3339190a4f3166c24752778e5e1eb293ac11f0a3149ce46a9268a4e300a491a526f86ee49b61a3926b8cce08fa934c595091d499e0248090a4cb046c04052639086498645288dd091d49762968aaaa157111486b925d2155497e2328135010d4976125867a8d571aac36f525b805201fa92cc1f324af123c15a9255a436236a91ac4452469494e3a387430ae149462298299035208e2927c169079a025a926c1a500491c2618787090c09492e36786bea49300b42e381f7120f241c20e524780fa20e441d892f1262211441780ed00120172922c2970125488e0af92228ea31d44386524380520172920c34f020d48fe80292311d0d3e2e0af81651f1521460d2827e815b03bc07880ad10a2054a91ec7c10ad948ee229844d0d9a17ec35d523984be48de0d281d0a46b489c03f523384d60b22918c78b04aa0484917c67b226a0202916c3f508060c72915c44f24530b941718024a44f44d433d41b583e606d2912c5890b2e405a8bcc02903f645e2911c29f012d48860f782b4a43f1dec33d521d853e024a90dc8f510f548663e08810a42f055c082521582be15a2909d213242a15f42c4910ca42b484c878857521f1484e2bf85950b1643a2908c467011945862319160a41f01bc036833f01b948360ad815d0639482e0ee9122a413164424746b391ea24422b7c33f01c115ae2b784570ad51aae35986ab08c1481e05e84c4a3531d0c1e491a88f9f1d0c3e7520587161dbc3d65203868208aa900c2df066a0bda8ffc59f0a712346468844aa3fb00c48fdc48723f3106c8fbc8b311a947d601891f380fe47c624391ef9086229446e4b038e822c0a8f6c07f107a01748f5c92310611d763a0833d0c7a1d728f4c7410eb9479e498890aa29f1d048a751e38c7e478a1a5c2d901ce0d2a8f2c2d90695478e3a083410ead478618a840ea3bf474c03f48b3926222ca8eed1890839476e89b8838a3b300c48ea807c9607190c58151d7892a131a8eac41b23a7210c45288baa3a323b449788d2915b22b4457893aa39f24a44404893927a224a315c62b239b079430351cb821e3c1a8e4c5cf0e19471e8da82eaa34f1d041a091a68c731d0431c8756a38b1d048d351c38e820d04392863f0ead47061e686bea3030ce41e182c7081144fe0fe8303227e2192428c30323022142443c1211e99209e413888685d70b5c17551bf8e861da43e551bd85be0e4c198873105ed20964128895069121a648c8868a3770cc40e951b98a1e039c77f49279252249a17dc2df05f546de434891912553be60878ef8a36b21fc49251b3907646c64988856a35f3be408b8f48a35b209c45649039232240a184c7410e4e46ac184875692371d0439583370ead20a6414891b0dd946ae2d8860690ff24dc43f51a98eea1f3a444c82911120c0a47fc93d11fd469e3928756a34b047477951a38e0a0c728d0c73505f1467e08b810f1e29467617087430eea1c3217ac2df05e90be616f82f8a3371d941a4c2d9069146660d781fca32f23fc49e8864a32b1da43e651938cc246460d28238960f068c0f647b3892a12c23d7c4f902090bce16f82f28bcb1ecc37887ae8bbf1d0458344118e8a07a42dc860481c7177c37985e481b7038c18580da881b1044183840c967f2d0459e87dd167d1ff63fe83c30f9d463e19f822a87e710041f9831c920f22e430c88239046241a8c6c27b08ce00e4044518ba2da45c48c4c90d230f248c45a5185867a1d7246fc8b31262237a8c1c86f230324a44464431882610c2584c74116070d043ae44b596060c543e844ad895a1bd425a4b0584da0222438c91910e12c0e3a184c50e061f2a116c1e50c11089e113830904592bfe5818aff160a13345844b0d86861d72583c3430eb52c0e57c8b03099e2bea57cc4d309b22be2580cb0d160e133c580517f83d616c430247558e4e1d528bec0c10aca0f3c26287030f9d45ee017824522f301fc1589177907624c443a51758122024c037806d01820f2c19f9130a2e70a4435f51718b8600b420e516f80fe208641e8821116a10728b6c5c30cf145ae41f9169922a23a28b3c5cb083945962e59163806610728b0c66108c1457e32d8460a2bb06ac386515b84d21a4a8acc8b910c723d4431515789f61c328aac4ff08c101fe03b807ea2a700cc0f99151808601728a7c7250eb1453601981f50b8e06da8a5c28f0125452600d8015043e01ba8a3c33f0449451619d840ea28724dc48e48bd925e22f28a0c30310fa44fe49e8888a27b0844037513b843201ba89cc0d5063944de4978844a26b244447a884090c3248c430513388fe1b0a898c74503ca0c72897c3c90eea0d5a896c483012d44ae19d818d01b91ae63a186b9225307ac3054bf783ca181257ec4d909be134c57e8bf7224f02e42625125843a082c18e405780ae10ca891c5af0be144860de81c70049) (ReplayFast.packedGroup 6 0x117c360523f85020aca86ec49f0a75159e93e81670acd2d8e018926300fd09fe5b1827f053e199c0d2823f012a1b040b2912ea15f07ec030c3db01a20ad443b89231062017e030800100bd401625291d89f6f45b42e191dc9f1700c422385390a66043424f91d50105350e0d281d29a8322cc42b4d3b882e19a4230486f9eaa21bc235847108de3e2c8028fb7254e1dec0af80950122014c0288d3b0f16350c6a090e3215e439269dc15f1a7634f486890d3215f48b415185a10f8220540cd834306394016865878b21ad3ede4378f8b254e11c4857846b21ba051c0b28fb7200a433c87190e507b6164408f87c1053e49d4952885d1c4e23d443d929e9f6f1e2c7ff8fb70222165c91f50dd90de3e2c9538471215e11ac933927f200a433c87190e51c4e0f6c3e0928721ba1b34235928f853e2202943c1fb056a4954904527f8f163d5a8ffd2b924bd430e27991fe9f173e2c8615261809200d4037523fa4ea498442f4fbb914a217a7c5c4711f1621bc3bd8fbb02ce49fc232846b1eba3d7c2b3c4f30b3a1f04299856723af1d1c8eb4fbb9f1613cc7dd846508d60a7c9434fbb88e23d727c5c86f08d6111c22292951f164ac491f847108de3eec95d92a725aa4b5c0af87c125c2499c22f92d3005201fc41d8931105e4b74918928ea5bb11ac14f80970d8200f436692dd21994b5e223844525ad4b860af923ca54f1e1c3c490cea47f43143c590be9f7721bc7c592b1252a0a942358447088611c495d923f07b6046c9328841107220ec47a892f126221ec422885705660a047dd8095028e059493a85911f6e4a9c07752b19d8e1e2c760523f888e111491f8ffea4eb0f6c0bd4f8b90de3e2c93a90c31ea94aae11f801b012d49d67aa847124ea49fe3c38f5aa4eb11ac0af8f5d24fa3d7a8ddd22d063a1d4c40d50c388de3d62801c45303a60b9c1b98ffd868e08fa7c5d29508d63e2c7dd8ebf1ffa4304932811b07b6210441d88f5126221ec42b82b30502024c02492c91c413eee94a846b08de400476183db24ca046c420883b11ea24c443d885705660a0404980950092051c7dd8e249f174a542358f8b1d7e3ff4932811b07b6210441d88f5126221ec42b82b305023ff404980950092051c7dd8e209f173e2c94a846b08e24ac486190051d8e438c1ed9265107624c442b90032526166c0a3817aa1873e2c437878720074ac4238929510de1dec2358f1120060f6c9328841107623d4498887b10ae0acc14092750129400e2798ecb1d92167493e92e10a713e2e229929510de0a9423584451f164b9c8dd90c51d7e3ff43c3926507b6432442088f5122221ec33c916d05660ad42de85cb21860a040f7904b0d9a400a8ddd29510de0a94235844508de400476190d707b64b8c93287870062389442090db11ea45bc8c5887b0b7a172c86a82b3056a413c366828103de400e3608aa901261f0c2038011003646ea7c5cf552562114c94a846b088e110c2388f8b1d8e438c04092931072051c0b2892f1f72211414f80ef01260d1c00d823e9f1721bc3c38453252a0a948018a611f160a941ed8a57081a203c2cb8a5ca00721bc3c3847108a64a54152846b1f160f6c80192e12525400e23584471d92020442088f510f60acc14092e101293e2e238927f200e3e2c0a392ab053e400a971d29508de4004761811b009211ac223846f20024b8c76152e7a5ca431c23b90c0a5cb11c423790d8a5c70f6c0408841107623d4498887b10ae0acc1409275012d4b860b2813aa00711ac222900922da1f0480186cd0d814b7e27e866508c14b760fd805ca5b713fc083523d8b4248f296cc7c90ad94b5e86b923121954b5622384451d96439491890d2a5a7111c2228da71c4e48c471152d18f821b0294bc039252d4b3e20b870ca59b13cc94252cb84c24642964c581258f03440bf52bf824e4afc04352c58676101a961c5790a314b0622384431212244449788f5108a2104076800501054afe2288104a57b24bc42290ab01dd4aee223844521c63b2491890d0a573004490e52b78026042295ac45f047d21be4378f54a507069494152b384c208da958ce5f02363c42957c915113d4a5612582491d8d4a464528842a4eb051c94a5265888e4992437d29108de21bc0af8f58a1570d1c14f8667047e006c049486f9e8a11c4857846f08d621bc80090ab07b6242c498887505660a0493a8e25254b0124049527590de11bc80090ab121e2454474927521960f6c23890af121624c443a82b510ae435c948814724e207cc761904f08ca00e47dd810d252f09840464fbb81a205da42dc91510b521be4378471215e4a440a381651f764a941ed92af02224a5a957c46b088a3ee46eb867b0092242c049893105024ab643a82b2a52f11ac22292970cf64a8c713529787b64a5a955c44708862424954c92f108a03bc14f92a7868e2146333823f10a208ea952c471215e4a440a381651f7611ac6f292a380924872950c93111c921be9488471215e1114437867b1eb54a7e15982b5050207ec86e8efb8d9a220633386c090df05940a3890b121e24c448a885710ea227c78883db05660ad40ed81f903e621bc0888efa90df05dc1bb837b01920b641d886e58dca24a443782888dcb223444083030dca0bb294ec3472537199c11f802308c14a6600d926e9f7711c422290e3200e)) (q (ReplayFast.packedGroup 6 0x3bec87d409b851209fc437856710a211b40b2809b0222047c7de409b90a205940a3824b08da111494d88730cf62424485890f125e24c448a884510ae21d444f83db06f60ddc23a846d08d60acc15a817705024a941d88c35013637621d8c3210762076c16b80c903e61b92439c3db04960a94235844708861dec3c3878b21e23ef43e08b1b01de2114497887310aa2c5c87586cd24c615cc0bd4b1788d62c5a58dcd5314870d1c14f866714852c5e15982b5050207ec9528e2a90a311b4429885094871b14360823f0d9a06ac0d4860690a7047c7b0485187b6092c23a846d088a214427f8a4310a619ec485890f1262245443a889f06ee0d1c0858019247e44b2429c46d08ea11ac933885109fe290c1ed824b088a1e1c3c5885321e238ac2b987c1008615c40688061096e05fc0f781fb10ae217c8758931114a1b3448588c7155219e4215880d0b7a179c3234a4387b6092c235844521de1e2c33d890b121e24c448a8875113e0acc1bb8281068e025c4a0c0190215214623583db049611d42368445128221442368475128204fc235926704961e1c3c590f11c5601840fd90eb0d9a2982429c46b24ce11b43c58e2b0f0e43c43bd8852928311ac93383db049611148778e330f1619ec485890f1262245443a889f05660ad41bb828103e60d1c04b906100364aca428c67b121e245444f88509223006c0e84853849611b4152846b24c61b3485790ea90a30ddc3cac3470d5b0a7c33392aa8acf4b04437428984fe21bc239846d088e11141448423a1d23b3c91890f4851321bc236827f08460f6c23a846b051221bc236827f084611d4222824b0ace051c0b286ad0f1619ec48888f510824b72356cd511a9a3b348c18fbc8acf21bc236847504fe159c23592928d5723dc4294567888e111487792311da9108e22384452022402c9188e8884ff09fc3ca85ab10de2144437827f0f2a4b042b9846d0846159c0b292d68acf043412583db09e621bc236846b088a494c7b587870cf6242c49889410fd61ed42b892d70f5e028c04f84c6884721bc13f85670f2a0a9420692c107b613cc232847508da11ac94e86ab0ab21ab44bf8b1d162e118421186a916351ab6232846d08d614b47b58787177e27ac5d6846108461aa45dc46ab87b613cc152840d08ca499c9298a4312fe2c7423086ab0d5a19942b8809700a2131c37a84950f5a14ea521c3db01b6290c3c3925c948738d40688a428f2b21bc13f859d25a9159e2b9846d08d63c4c1ed87951da6092408d856724c91e5623684750ae64a042ce8f1307b60a94235844504964ab40a381650f2a1e1c33d890b122224c447a88571082499493a8e75822239d2956c40d012a4ab408d8e60a55b0a7c94ed1050dbe1e1c58e852d177d4a06239846d08d63b3c87a900d049a046c1ed92bb0acf210441d88f5126221ec42b82b302f60a040a3809484ff21bc2b392d504fe2142630c241048649ec82f489d86ee03bc89b889c90a311b47b3427f89e609fc152840d08d6111412592c107b6214433d890b121e24c448a8875113e4a040b2846d18c14a6e23a846d1ed131861ed8465054a2aa494e86de90a311b43c38f6a84ff09fc239846d088a3b3c87c90f5049a1e1c91392ba84ff11d4236846b09e63c4c1ed827f051335846b28ed30492499442088f510f60acc1408095028e05948c18fc284ff0f6c23a846d088a092c13f814702ca1e543c3867b1212242c4878911125e24c448a88f5108a21d444f884124ca0ad41598c611cea044404dc1db08ea111c221837706f60b6419083b101da026c14447959dae35cc6b791831f8d09fe12583db054a11d4236846b088a02542b6828104fe1e1c33d890b12624ab213fc40d220a35c435a827e8acf21bc23a847308da11ac4288d611ac643d46b29101202213cc93e814702d205947e191831da611942b3879506ae4a6a8c1c11107b6111c221824924ca210441c883b11ea24bc498887b108a215c15982b501da03bc0bb81db0762026c19582898606460c144485190de4b4c428847308da3d8c2328445049619ec4878915113e242c498887508ea11b423584f325823da493e816525394a6e14f929aa53b4b5c1ed82b305024a7296bc1111df94a76235929d06ed4b062368f1290a3111412592d30cf6244447a884110de214495dc47308da3b3c932900c90a321bc125844525a619ec48888f510824b5c485893110ea11b4152846b257649f43ca814702d2059496083db24ca0acc62f828106ae214296ed2651cc14b067448f8d022a4b0296bc47508da404c9328ed4a5774aec43752d3a5a61dec43792d508ca11d4236846b0ace3da2969d2d310dd4b56239846d1ec54b4e3bd824b08e611b4235844725763b3c806803107b6046c03f8841107623d4498887b10ae0acc1408095028e05dc0bd84db23b14aee125847508da0a942358447088a110c95d8e891daa49f4931814702ca1b3473a8ed10222170c8b68909121a24bc4918845116a03b4002841ca57711d423682a508d63da493186cd08da092c222803100fe210447a891122da3d92931c7c124c54ae601885c322dd4ac62c68516a41f02d490752a781a2017a94fc1490b0203440bc52958886129424785171e8b4a8446a486f90de3d12943c13f010d49fe485893111a9498e40b8811067a101c0b482a30ada) (ReplayFast.packedGroup 6 0x14d2857c2930639245e47a8916a157095c14781a5046e464422c866b06ae0252801c7b70d493f2624084f30b3e48527e1c48322e53ef624192449f5f119475c4f8f8062094c2e5916e9f1b1dbc11e4e8580963a127c5c5e70c913e262328efb826a3ae612d808a914b01dc4524e85809a0c7273ac6510d4939ce8cb81fc9c63119409a8d73806a021a6b2c4d100b5358e0188d62914b00a46b14837914a20da6b1c07d1087210c45288dd0911358609587ae9ab3160c2454075843e01ce039801100e9355e33382910471354e3c585189aa3010c9214d4f81a216340bf4c61808609fa61ac3030dda450c44541d7842e0c720e7c1d7002a073a5dcc0530542024a5d6c16106392d4627a870c969f00c48b74b4ba5ce11cc23a90f69637088418e4b17962e046c73a4b179d1204547c64891860622bc44848479262211a521c26124f523960bf91b111c9247648e8e851ce6044c75c491d923a043c08e8fae923b3fe408b8f88913f093444f490f83f6017a485c82f107724c441d48e9882a118245ac3e31ea5228e0148288913f0904123927b1d312276170912e90f723a448a88b690f30064048487790ee3b6408c8e7890ef04540908fc890eb1dcc3e748738f1619ea437c029248d217e5a78b4b0fba2d42119c23308c121768bb82b290a316f40e94845853a0c72418c74700a213223e1c11b1cc90d5e17083c706ad1b96372811b0222047c73b4795853e44b2372c6e50242046473746e59d1604547c745678e02199430386c489ff0b841ab44c78e8e131a223c3db0565108e41d8931105e09fe068805a80c321bc030827e876309841bdc1a504790186030886f08ea11cc236846b06f60ec4211815f02ae43dc7df91ff023243a21d8c06106f621bc23a847308da11ac22384450886108c0a3815f02ae43dc87a8fbf23fe0ec4874878b0cf64af4484442390de11d4236846b012a0a7c7b4437b80c221bc239846d25360dec0a3815f02ae3efc1d88ecf022a0a94223844301024aa441c43d98cce08ea1bdc86f253611cc236846b24ce0dec1fa83d91b850fd673081211ec10f667b18f6708d649f47b583b10f0e49c4730437b88d6499c437846d25360ec42398447088a0dec6d48e2d1c620f649188e2a87b311ac9338447088a49f471a8787245d0dee1bd886f08da018494d83b108e60f641fa90e91d9e43d43c5927087eb21bc030837b07b211b494d83b108d6111c1fa8d631ace43b47698081108223d443d88a105660a0404b801b00a601449378789220648b42b343f590de01841bd83d908da4a6c1d8846b088a108c23683b108d61e1c3c585671a9e43c41fa92e109fe13f41ab86ac87b311b494d83b108e611ac22383d91d9e355c6ac90f524e202043bd8787108243e447a85a310f60acc15a828103f6025c879805300a21b3491688170f8646ea1ecc46d25360ec423584470b3e13cc93e83d91da600a40408841108623d4452887b114222ec15982b5050207bc0f9809720be004400d926f0ef610747c585bd20050f6623683b108d611141ec84238cf6242c4878931122a21d444f82b305024a6404b43d9808611b41d8846b088e1dec3c38ed700520204420883b11ea24c443d88a1105e3e2c8b7805d0566454c2de81ef0502418c04b80110036400a1bdc46b00c2499c437846d25360ec4223844506f60f646d48e2b246238c21ecc86f00c24a6c23683b108d6499c1bd8473088e1114211886f00c24a6c23683b108d6499c1bd83d307b20f741e8816d08e6111c22185670dca35846b28ed3220600a4970808109fe20e441d8fc3125e24c43ca8845105e02b40f891508dcb0184437846d08d6111433d890d124622d49388ed70b421f0497084fd10621ec439286e5103120c640b86e58d9a45c4768456788da111c3bd86e50f163b4c88180290b421f04040881710761b34498856721f51b9623684471d9a43c401485a10f82020440b883b0d9a24c48758567905e0a221bdc3dd08e611b4235837b1c5a49f471a43b1849631821bdc47308da3d8c02183d307b20f740b6847308da11ac22384430b3e13cc93e91031dae35cc6b79271005202043bd835d108620e441d88a5125e24c445d8845105e106c02e849f03e214dc056812b1f8d0dde366831d0ea6204a144c1fb22a109fe2368f4680c321bc23680611e8d026e48e86ec80c321bc239846d1ec609fc437847508da11ac04d90ed2202404408f83db18c201840a381651f860a24855844708862272144c86f08da026c13f806102ca3f0c0a384752202318480883db21da047c235877b0f12440c3e082891ace290a144c46d08ea440480882a508d6111c221829f01de4a944228e31125e0dec42a81fb02f643ec2b986cd24c5018623684752202318480883db21da047c152846b24ce38c414484ff00c210342f291030f122aaa030c04307b611b423a910108d61f042b685710ae612dc068817f00c2217442f81fb11ea229487d887b118e1b34159842b0502179c899428988d611b423a91010f2a40449338e3107b6047c221829f05120ddc451889f114a245447588790a320ad42c981fb220643ec3e08efa851311ac236847522021e5480883db023e1e24881846d08ea44043e08fc308d6499c718829f06f607ec144437b888e110c15a887510ee24c44918847106203c400291508513))) (q (q (ReplayFast.packedGroup 6 0x222a857c091215e024a9cfc82101054e7608e893ca677069499d52538092494a422c29910894e6e2688178a733059c0b4831ca15f0f2c857513d806e012489e52f98af64be2926c41300aa4932960cc61008611cc9605397838600929cac89b0dd94e4e0a4939189de03b29c7c05100a60c72931c47524c52eb60b18baca71b11f42099160a71707747398928a713127c49b53878d82187c362533f88264cfa9c2c66104ba1b5434953838ca219e28bbc1a522ed4e060fb9150a6ff0cd4070537d8062170c9bdc82100f945563339154a37711ec8dd537588ce4dd29bcc239002a02329bbc46704f600e4046537584d202329b9c46704ea022a9b8c29d011d4dbe122807ea6db06ac2dd53438e564d0a956c03725594dae39582f6a6d312e49ac53678ede0d5a9b2c15f0902499a9b1c4830e124834933536180924d7e241921ca6bb168c29c535b8bce10ca9acc4750bd610929abc031048a4d5a32ec65f0cba1c329a4c46326914d5e8ef92eea6ab1cd417d535391664baa9a8c6d7269f1e7c34a48d1a52223429a6cb510e1a197c230534b853e08fa9a4c6930d2e1e7c37052e988ea4ba29a3d1850d7d4d1612e8692a463196c23d86c724614d0e19b8758a683007c0e8533f8cb644ca990d3211aa14cf619b82f6a307460c02d533b84c6074299cc4f709f213fa99bc24503e6242e92d890b24854cd6330825d04714cce120807ea6631404386532fa4160a5c384815d02b6483489283ff05a14cb614f9192a65716bc0ee85f10e3e4ca648088e10b994c9e231868f11d31e943cb8b5111d21c32992d32111454c8e12291532643242c92d52eda5da496a98fc26901114c762419266a637097410f86d505994af60a392bca633118c98bc79f0d1d4c563bd868ea6270f243ba87d2a39317548e453118b621812987c5cd11ea2322986c44d08b21a4a985c28105614c26048805106392186430883d01054c1e24a84c4a60b196c3658692a607196c3638692a307460c20d53018ede1a5a97fc28f23254bf619982f6a5f713a407852f989ce145a89cc0d722714b5e27392d6a5ef22ec97ad29100f94bce41c807ca5d3171c97452f1917a22c2977c5c708394bb60188d51035e1072975c5bd08394ba620e85eb116222f421452e78502464a8aec3c509fd03f607e85010a06457411e52e5917a20b2971c02d230e4a3a8eed1dd0cf14ab610c806a92631b3449887c125594b863bb8356a5bb12c429d52d984b6355a216c5fb08594a4e2419292a2ab11fc8aa52d78aea145a96ac0a500494b4e8c1841ca58312e441688bd084d4ace01c92b2a57b0a0404752bb9d0a01aa959c26101094ab622f86baa42b069c90a52ab81362402954c21f05a14a762f38428a5370a3c04a529988fa01541408096a52b00c4947c4a508354a0627480eea4fb101436882d0a4e319ec2248518a4df005411c52658f82205a931c5eb0851494e01b9252a4bb07bc02e5253842201aa923c1a903d90d2644d8348a48b00a403e523f866a0c7291ec031083548c62fd86bea45f11ec21752158ba217dc2dd520b852e120c04a520788b208e28ffc47d00aa025a8ecc4b9084d46ee2fd8430a2eb082410d831ca24711f402a8090a1eb013c20990f4a00b240447687908d5b120c35640ad80f202b25a5c04922e9159e37c856695f3162494a48a588da22924a1c46d0911227e125889e927b01dc802493780ee476249ac257237524c623f923c925f11fc96c49298e7a482a491c737096112d63a184b49243137c57c491f8e7a448a2f9c73d0be517d639e85f48be31cf42f8474f8e721d3a3dfc73b0f7d03ce03c80f281d701e407540f180f203c2077c07901dd24663078bec81db01e407642e985ae0ba2176c2d705d901f603b807c810301dc040408380ee020a47ec8f7169523ee241928e91ef11b497248af88fe49f244dc8af113521ae457886a905724a441540479252011a447c931111d212e47b884a91eb246447e409b926e026a476c9371269238649b88fa912b24dc44a486d927a21b2426c93d1099233e47a8942914323d4450400f9246003a466c92311c1230649188c0911724bc445481d925e2072465c92f11d91bb649086ec9193247c376444b919a112a447c8cb08952236467844a911723242254303911e0c0a415c88d0605207e4458302808f20ac023400f903e003a40ec81d001d1d76405875ca39b1d148e6462b8e8a18aa8d5c49b240d46563a191948c730d0431c43098c420c228c2c745235546063fd91808ffb1d0c3fe517d8e8645f2586c74116191d563a08754a2ff1d048c251298e8a45fa116c745045910ce2098432885b104c21640578826015a3e5c7430f951f4e3a187d28f9b1d0c3e6449d882a12723adc7410eb51d5e3a087568fa31d0c3e840a585ca02923acc7410eb10bde16f82f68c0f1d1430351278e8a44a2305c7450c15180e3a2860297ef1d145fb46058e8a1812304c7450c1110be209842e8b77105c2dd4bb98e8e449a261c7470985132e3a384ca898b1d1c26244c98e8e1322384c48317711bfe37f8708a3871ffc8e1519384c6464a8ddc28f02ae025422c9190a363127c29a491580aa11f48a548f3922a23ca8cbc2572321460e459882ea2ef095c0e8514384260742899c47b08c12d4627b8b50a25f1d3457250f5806e4932879c44d08ae) (ReplayFast.packedGroup 6 0x4342328af91ee503f6a6a8e6b29be3d042368f5d00aa11bca68846b2246024c0af82811e3a03f42cb848f11aa236c459921b05660f6c7a8827704fa3cc48b28f8281fb32946538a8729c610cc217862901fa1b72a71c5590b2e2a12a70d1db00f9537e2368f5d00aa11ac8a554dd87ee0b2aa6dc7a10d2153661fb820f05a54f96279859d27c953562368f5d08de5344a6a8f1d29af057c891528b90764a2aa6ac59716c5534e6e184711b9953467b184711ef512362ca848ca7b7121c12093daa66720ec99954cf88de47f2899c413226553362d78c34a997043ca2254c980aa11f4217442d88f610b2a63c33b0815531605c84c6a9874ff402d54c18b2e05e2a5fca6309b22972a5ec42927c61222a5dc147225952e623694b78b2e121aa5ac261011152ce1278082a963119409a808aa95f02cc05254ad8aba52ae1e787d0a92b119409c808c90571ce419780a9105522ae0d1845b006e0134012487185c20b7ca4a43ed826e0e8a143c3ed050e21c445552d3805a4b4ca4e54a988722ad2a53c265074952967428024a94711bc2be94a1883a527e8fb8486a93b00b402d549b806201faa4cc3050622037aa4bc1370f4614daa4ac13707fa1e8c1d05493908601faa48c5c30839523e364941ea3a7474c041548d8b7a4dea5a8c5cf16a14dee018937aa91718dc4905489817a0092a43c2e303562d42840c1a5006e074a817c1d30de60bda774c73705f12f7612a8253205d2f4e5e99081049e40ea5e9c249048a411a5e5c0bb00492e66117802495ef3a8c2e58ee88f3b1e74399853695e70f2c1e3926a927f23b449f4af195e22e6457984d315ed2e6626b84d517b92bc65e58af109be2f4a0e3c1c704490dbe1b7835f173152162be948388de1232a40d1f7091151fe0fd81f51c0551f67c78f20a76f1c5c9db547b912624ca8efc03123be106aa3cc45f08ae51de3a287430d75300e22f8451011a2fee00a823c97f304540404bf589ea12c257fc5c317c5248657f892117ea13542688bfa97eb2fe426d8c029243137449084d717e951d63288471111551ce0a384b70aa14fb69f6848aa8e3093433d429b847a08e41e2829b063951be273846f111d51b62748113256151ae8f794449a7720f441d918711aa106c243849f0ae614da29ec57d090d14de29b84510a7903f623381eb08221814894866104d21bcc69d86930d2e022c11e80fd0dc21e8497054698b12121aa33c0bf016a01b2a32c58b1561518e0189400a28f01b403781e3228d518642d8178a76300d49d8545f919622c2a2ec33f0451489e9138082a8b70a3ca2cc3f9059d515e13494558cc208f2a29c87b0a35514620d887b0a2d513e2298451069e5136084944b803e08f2a24c043084d47ee2c484a523f5511e08b9445806201f2a21c06d00de02d48ba53b188ce4ec2a20c483254950fe0ee861103fd50f60e681d10c62246aa1dc7d10f960c1c34cc6f10eb11a4634884530d311ff63b485570ff9079e012922903ce0c723b5c76b0eda1182a1cc60f123d50de008801b03a944d6151815d0129013e21a804f2375171601785c5226950d63339196a8670ef427f54318e36144c3c8542f80aa50b623e8092a8571fc41e686b5232950a6398876f09fe0c1c1e2919305e90fa63ed83af07d1509e35787d0a84b1bbc37e84b0a84703dc1ab51d188de12148e8854aa843111446b8488a83f196c34a538b8ed21f3a961c4e72585459e41e883b230e459c9c5841ca83b13cc23f8460a8371b2c24186bea83311c4244541780865056a099262a15724d48555413a7c6250aa08c11d27c24faaa07c58f0909503644589090cf52c1601c8b04a717010c41788bf00b60174214832b2715502e434888290cf07f443385cca813057c0cd532f8d9e4cba470c45f0d25219e4708866a80f01441f95405a80647bc9f554038052500608e807ca7ff47ac63053fda7ce121a9fdc4f902114fe63a08646801f003c41e53f78902057c04853f582be06629f9c79f0b4614e422f868ea7df20ec9f793f191aa121a9f7c043107220f445e91eb084e135402d53ed9116234a9f5c591090d4fa64698484a70300ac9c0894327cf20dc46e53d5a7aa10a29f2c79f0a654f8e46088d6a68f196c365829709061c249a38692a7c347bc03e51358cf244d403f53df80524f764a193dba3de01fa9ecc4e9111d4f5e0af920aa7ab18448a853d38b3a14e2947c02d251d4f4632d86c0a697199c9a541b7883a002e45c88bb10c620dc0db800b00b94ef601693bca79f1dbc27f488d848e22329e6c467263d4ed601993b4911b194444693aaa2b345640db53c584b64f129e5c83700b94f2685793c782ce02429e2c28f0112024c229801b04714ef69de9152911b1acc44653c38066172c20f53c19182112a9dfd2b111cf238c4739137230e03b4002841aa4331b4490c53bd905e172c459841ca777499c1e592a4a77312040b49266a5f34be420d4b4b88fa013c2188b4b085d4eb601a93aca5f321ec97c53b7864a1d3a9dad2ef22b2453229ac5390a6a1cbc3b5870c87931dd41e487cca76712040b29266a76309d4044520fa41e01b29d7c4cd084d4eb612d8088a563129495853ab8b964e0a9d4c5f7264d4e9e2318692a74b030426448df8092452a270c41b11be138258dc20d16354c6e147931aa74713cc8b053a188ee)) (q (ReplayFast.packedGroup 6 0x57b6330828f0d2a08ec1c182ceabd71dec34855e9a83232e2af3c44d11bd4566019915887d31f6c1f45435a37e50d23c7c7190f1d579623693eaa7e7118c9f945c584a61712974c03325d124c623f8930abc700b413f41b5805606d28dac32523692fe612a8bf897bb09345ee541b852e506aadac03325dd56ce01592eeab63098cad8553584ce56d2a85c4672b651b0e1e086c28f7f00dca8543af875e1efaa7ec61129f9539612f94e4a92f168ca4b5429870e50a289ac483226924a63088928a49f120492754f788ca54d217ac39305e94db633094f6a42b19a49b64ee9866a3ba28ebc0b923ad198e3319214a3571d1c8d546398e4e18e2af0c4590d29306616a8cb1183254129b7c03126dd34de69b95dfabb61222ab0c4632ac15776ae48cb8abb747dc20e41b98b8e00c412781b900fd576623c84132745575e27c812b0a7157561f182b2aba71eacadc55d18cc21eac34b55cdab9a0dd2ae7c6d3056657361ee8ca8a6df4dbc12281b99082218c0dc55cb990e572620e95c7a3ee5062ae2c4630f56198434a55c389ce1532adfc6510d45512e1a7944b020556f612495bca3b7045ca2391db2b7d570614894f8ab7f0b7416c92fa801f0b7416d8031001e51128e0d1c10d7555d601b957483730b6c16b802f037146c691e91b1288906d616d82d7036956f616c82d702360f6c1b9549d80865272addc46d29bd4eae12393aaab7313e4098853aab6f11c4a4f92ee851b09641a6828d046d56d6330834d047556ce13e8088ab6300dc10c81a50bae0742ad7c3430eb156b62f58906ab5719849a455a9806247eaad3c471296d569612084650111568e08284570121568613494b0ab3f359421352d7894a4b5a28fc51f08c14b8e971883ca74f19849d3558388de560aaced3430c99566e27385188f2320a44998790a59f10549675599917620dc6305597805a47eaacac27b0d2d564e2218486ab2300ac0f9951aab1f292c26bc4d71595492e333924aab1b139c239888aab171afc35e83cf0cca56262ae87ceab0f235ca5b558580864762970c6610471040608092e0a2b3456420e55838b0a121aabbc49f24794f2e9e588ba892b125426153a189ce4e82a63c0491f79159e2b384fe8d87061ca6346bd8d86116435e51b5aaee46d49db4d538aee51d44718d52a3b311cc8ec54358fa246a41e183a2915b0a44a1a43e98ec222b41f4491d8eca1e42372c6e51239480639b92008f1f0da433a878eab031c4c30a957f865a1d3aabec89310f924fe49f878eaaf71c7417548ad915a1e3aabcc63f161155de38b82e885eb0cc439882f4a29f200419e914eaaeb08440e851cfa39e0baaab9c76523c955c61e687d08f7f1f6c3b087beaadf14ecab6c5bd093e107aab5c7a30a710726199873503920be2ab4c72b066e1d6aab3c3370e560bd2ab2c08306f24abe957883eaac71c0c3e655618f561a52225d1870895557e2098415298955764af8024a57f055c09392bf010e00642268090a8cf01bca338b1aaab70cec06e55598e52177aaabd2550565555601b82ef042a0732aa9c0352a1d55461588327056554d609c9534aa9f04bc046554d80da1904035554b805e4dbaaa4c07f2a8f090493d55458bfe2c1aaa1c07f10762354a0c47a98f521c32920c4f902624902aa0c31d108a0d3411b553f80aa0092a9ec2ef042e0732a9ac0392a6954ee132808caa731174362553787b6353aa9ac27701192c662cd8b18aa67235c94453e7a7ce123aa8dc0432a3554c60a384b70a99546ea8d8942aa5f0cd4179552d8cce1b12a81c29f0db9503e02a88db2a06245c22486a09e8b11c42c78789281e3d1428c526f852e50ba12dc25b24dd54ae3959200aa531edc55d491180222442a93c01b082210c2a92c47529bd548e01b9176aa4316c4301551f8e9a2adaa8ec237003e0422a8dd3e700b9546624493e724854b964a193e71aa14546021915125ca498a104c04904360824906808eaa2f11940978d72aa2b027c0aa8104aa270ccc179551184ca543e0998084aa1b047c93a51bb80aa46eaa85c20503460732a84c21105a5541e13c866129c954162ed85d30e19540e23e88db11a6245c465854f0a96051c25b809708660a042f386a6a90715dca41550187fa0fe437048e188a22382a7fc33501bd53f60ee85f38b5e17ca925c29724954f5601688d511a6235c45988bd23d64f5420e54fb88e2122aa7cc34f047553de131837aa9eb194432c930ea9e7196c231941d10ea1182a78d48129214f162eb846704f64c0a937c28f24de02240088015240e024a937c28f089a114c93793c4a9df119c13e808aa9db0f6c15a54eb89d2044c07654e9823e15ec6a9c4e71aa5539e016841aa41f483c93352ab8b5e170c32a92ab123d53960d2834f047919fe231845f0cfe14eaa6fc04308515356126807ea36304348d854d3849a48d207ec0fd1ed1534606084c4a5eb187c8944ca58a324bd447540fd88d611bc23694d11eba104ca6f8f4101fa09046528e6b049a09241228f831ea23cc40d28661047a0d3c78393a31ee6045c57c4ca5994a534ca6f8f4108de53442368f5d29ae3c7407e859701a25354247803911ae3cc48f594e383e6017aa6ac02d0482165c068848f11aa235c46e88b323d63eec20d805f094a0ab47b9817f08ca04340464ca581fa090401a80850112) (q (ReplayFast.packedGroup 6 0x3ae07880eb09de054a638c12b18ed306657c8031001e090403f81b908c604348618c71022a31dc60c8cc498ef430c27c853b0a72324c24f8573299d31c657c81b908c6430c0078241006201fc6968c1988de34ea57cc00f048200c403f8841114231c464048798cc21a3a0dccc7b001e0904018807f107a461c0dc8b5b10f230649478d4c90f3003c1318c8f048200c403f883b11aa21044318879184206d463b4879a6ca520c64941b998f62d6c0dc8cdf10f23d1a0dcc2a51a5606e40078241006201fc41d88d515f131ee63d825d001d31be240816501212d6e133800e90f300c45ad47af8256055c43c87ae986708540354c19806235347a38c33024209249b280831aaa20fc8b492d696b3232c2a54861aaaa211228ec5eb2a490dc6018824510c245320dcc12120063362007c1b90062003c2de83710a3a34747a3824922dd14761b8800f0b7a06e428e8c7a86e30dc464343758a064cc21b8c371001e16f4018837526de2d6423187ab026e430caef847108de342493d8d8496b331bc1b8437586e2003c2de81b900620dd423187ab026e430ca518d2286eb06e41b895f919690dc600781b900620dc465b85bd03720dd428ed36f0062107445d91872522235c03f9419049234cc93d8cf086eb16f468d8d4519ad0dc61b8800f0b7a06e41ba8d1d19be2d646bc8cb886eb16f40dc803118f60dd4410803100fa04342de936f0f56118c20e918711ae123c2b9853909ea13cc27b8c19021e325a1bac5bd0f56118c018813109f256e429c849f0ae657ec20f4371801e06e41ba8d2b255e34ac2de80310a3a0dc441e9187083e144ca464375801e0dd46578cbf29190dd61ba800e96b34dbca838cfa86eb16f40dc803106ea4dbc41095071a06518c66943759a42577466b400f837257440078c7b08c600c45ac8c81049201fc42088a12bea092416c82d70ef61e7c1bc8375022a0f746684ca9847a457411c4b598372003c6548c7b16b200c409584f902ae041400f80211992092403f884124360924231866122c208e434b848305021e7cae786e0999357446404ca9aba232a265bcd1d1e8e2d6c66f4ca9837231ec0188c81049201fc42088a118e356f46384c97a90a339a007ccc92ba22d640dc803118f6323c8ed800f196e0924ab2807f0f1220ec66888d50d9257a4665400f80ee055c640824902425594007877b0f1200f469b8ca9012e499c3698281184245e464b55f788de47ea671c83b19c54abe68e8f4719be518c95795bc95f3162457c848a86e300c403f807d28c60dc466c55d1aba257daafec41b2bf747dc24755f7abee31beafc8c8f23b631baafcc12902ae512e330944a996b32d48ed8d20abef3324ae8c4632ba157d6330869699932d646648c86abdb11446c1c45f0d2d33266648c711afb518c08e883b11aa2be49f54ce391aa520a664cce30062332403e883b11aa49e46c186c9283235f25acc1b90d221dec5ac93a7191e31ec640956585b20b5c01895648a3b0b6416b80311a56147466b8cd92acb092409095649a5700c46958d2119c62d6e12495bd255e01fa5acc69103722d6c8ed8b592a0e31ba5accc7718f609145ac4b5b8d221eac6474b5985b20b5c5ac838716b51476a31811d0b2220fc8b484a50a39579e23895a8ab97118c3d5853aa83747c403e53f98902057c04a53098902025a980c2ef039d34de22684590d2d34be37887010bc133ae9069308817f0a5c241865b28363ef436082cd059e025405f83cf067244c2674c5ab0a71332608e8c8e96271d1c060831c85ab1e849c542298e8a4fe20dcccc90cc20a3c97f823b0472006c16a8b130d9624540478093087611ac2268457090208a40dc8d370b7a4c0469742298cc208ec11c81a90356332401894f919d60b5c67483f9059208a41998a9099d70f1c16b816d02d60c2c11482c907060e041be86970bc21ccc29d8cbf14a533a666f8ce919a633ac60dc5c72b912c4e16a8661051e08e40d492ff19920bd616682cf067208a216ac661051e08e400d823b25fe0b5416b86d5011e024c16682cf0782113410e95ed0d2a1dbc17a94332846055c0b08b13081644943cf8c1b2007046c08e8d2a9af3043c9bd4caf995e476c6714cbf823a043c65f4d6f88c61eac09b90c29ab711dc8014bcb809245d40338bca9a8b046c9bd4cc9809235e466484631a8a1b5446f846b08b211f40dc8d370b7a1a5c3cb8d2f80ee0a3c97f823b011e0d5c0ab8d2f0b8e33c46ad8cd29a5f01dc6978ce91ab7046c6b141b99e8e356c0dc92ff19f53516a638cc908c600c446f846b08b211f424086930d2a16f43cb879f0f96351469b8d6f1aaa35a63db8ae89a6f00c4ae28d369a8b35a46a24d799af21b5c36586d519921eac231803111be11ac22c847d09021a5c2de8d371ad257146b78d550f6e4dec0869435086e2aeaae2c0312b8935a66b495c5abb6250a6bcd5c5199333246478d790d96237c23595cb190e00c4a0c88d5107601f40908c80ab9701dc6b48d330242358a6bccc8f1992579c01894c711be116434985bd2b9634cc090937a9993579c6bc95ed0d961b548ed803111be116466455dd823a4deaac6d58d11a5332614792ff29f233246658cb10b8e5772af9c41d2be347dca414d798062531c6be95f10daa35e46a695c90b8e4bfc68155f1abce57b2af7c0b501b9) (ReplayFast.packedGroup 6 0x16745864509834a120c93d8667225a49ac12f86bf0d8a1b8c3f88775113a1fe43e0942302c21efc29b886113e50abe0388e5e837702ec86141a182924eaa079c25f24f500168f38847116645b4a4884490c9e00147fe80f280e30124209842108fa01c49e38035254a48a45a58435034206ec81d90a31fe600cc2e38597083a461c46b94fb053e429a0ddc42108fa4a940248413006a48a45a5843503423c6c0718f7d1e5e00cc0fa85c714ee107403481e3044a0ce48c38a49154e235c0ba848e8343038c01a81a103763fc47eb85c322ca22e445891870d66235c14f86dd1fea2894328947529f645b433b85091a8506ee01a81bb0b2e3c848b288b9116e461c359916911ae53ec2428443088a45b412080850112043423292b1053e42720ddd0390b2e45948c388d7090a11c414f90a483430a04a0694a30b863c2c8b28033048e16c40fa88b9230e47749da86b32436218c41188d7088a194c32a8651034219f415781bb0c3a12142fa87e506ce1c5c2c49004a9473f8401985cb048e4774328829f204d5036071928911aa22cc8b28f2d0b86540c56f53c7a78e39a207fc0330b8e03fc20e53c780e24f1c7418e9701fe45929e3c071278e5032a1bc5c30066091ca78844523b950868fb9164a81b3a049e4d1650066172c1239187284247729e3c07127054efe32891dca7074a249adc8d5116645768b28e588b6300cc0fa890680e316c4038514d894a13a408993bea1eb4ecc691813e9a8756947f64b97a3ee52122d8c5b108fa348c9d992a50826361409fc03704c20694959884501125554232813e8b6311f493393bb0b612e3e56b88618b0a48922d8d0f5256602ec07a816a80e301c472d40ffa30e54ca038ce6900e2236c07f941925123a4a07fd3c7279101c635980ff0b6211f40248435085e12fc01b821900e202e4218860d035a03741a1833b066a43d40d28d4322ba07342de861f23fe09041188bed17522e3c33e8b970fca0d748da45b181fe10d48a640ff8d6603fc43089170b614a660a392988b63399c2e184131b0a11f40248e6b01d619449c190f5034a09041258e5d2aaa16c48ff8281108a1a8c05e935a8b6301240b48167063a21141028b070b623512920c165248121863598e670b8621849e4d48525123a32430c4131b0a234c7328e6b01d619449c1830121ea0694120824b1caa397404f886123b503fe07f93c79cae165c24788dd1f7649ec14f825f23fe39740a381651caa4eae0889274854705a415191fe81ff11f487a829f034a47fc05d80fe99e311f467853978d664eac9b08d6c90e7092c4395379a3560092936c00d033e49b4079451789d2145a9b7c7c10d9a23ea9a6c65128194d16232813904ca4de29a0c12f252d145e0898516a66311940978086a603097c7a352d587c6161c0bd51db834a476a95bc07909d24fac103d47511a5075e10381d6a55f04bc27c853aa41f0c0446951db869e097c11b51a58072069496a519f829213bc2a6412d84ca0d3c096944f18064adc0464895912a207a8bcc4f9020d0c0603c8300a2d7172c1238678a2bb0594052514d80aa11f421791ab21e91efe01280ff853e49ac04a80ff15e605aa2d8c5b12622177439a87bea1870f1c07f816aa15f012401a920ea007046c0bd4ef982363c4a6c2c049006e48a26bcc295012a0f041674d55a33e469477f4d4d83964e5a6a2c013268134ce01e925d122134b608d8ef89a5745ac0414d2380a24f1a690c4e9022e14624a0c941225934763a1874702be15c268dc45108be1a52684c0552246056c8574cf18e8a1d1c02a843299cf055c0834c9784de1b542eb82130452073c16f8c9699bf118c348867f0d2d336608d8f4899af3fec090901a99a704546db4cd188e21232665d1d50105332614a815d011d33160338072997f11c4237910a997350bc14a829329ae11f402a8067086a10c421780730e8a2ee43859138996f11c42368e28996b15dc2c78e4699630fe42028f52992f4c3464b8293052a33ac657c3ff043a0b4a64bc093012a0b34028815d224932462528c90992711b42378e24817f0a5c9fc91350cb6120c36586c1017e0b3c38284050f9d323e13987ab0d213206018949298f719849a24c7788e211b48034bcb8aee163c8114067a85e0a54891847d298e012410f821b1796019c218842f0dfe03048984bcb8436087ca1782950526448c23e8413298e01249148b4b162610cc3a28411179531c621b806e985b09ccab04c1988c64d325adc4630d1e117c2994af9889a5782426c47528912076236878d80864f52375d5db2b051b9e237830189de222a15ec1cf286e0af404942ff841e4c0217ec51905bb13a42738fbe85b7120402493c881df13bc0a480ee83731984147823a836b564c28c41538cc20a3ca7c40eb88e203f2023c5850b364432007cb5b18f6321c0078241006201fc42088a10372011c075879f0ef60b6416b95cc81d706e4023879f001e0904018807f1076235442088631ea6098c67881b5185a03ac9b28d2d01e311bc6ac40eb801e0904018807f0372011c3cf8f531076235493c8cd8808f003c120803100fe20ec46a807705b60b7441c881d226e210445088630372118c28383010dd60bfc17e86e705b20b5c3368af902da3064640837906e60f743c689391266213463880eb04c632c40da8943008d))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9422c92ca89af04fc10684d710c12a4e1b391b494eb172c9df48618b2e3cd423684850e2b235445991651e411c4e14c863b863a098438944d78902348c06e8305090243d4952432f806a012421b822f01c6451c56f94410dba2f8a117d261067e00d402490af089a1154044912101660372106c13f006a01240368437009200d4036806b0c8618ecaa692ad041a0cbc57384d716361c54933931d011e113422a8089048208bc59b809f813e009238ac0c12b1e2b9226bc03500924eec22684830112090459b816326e10cbe24093b91a462c6a106d22919de172c513413f806a0124197813f041a135c9448715016a02cc933808f089a11545cc80888e2b40e446a88b322ca23747dd88db2436031c01a80490e2a11346b980891a86023c140844704ca3c8a38ac0c724ce4a94857828100d2051c306803500b2235446d88dd1166486c7dd91651a863fcc7f880850e2a21842d38b8f04822b4c53a86290c7a55442e48ad515b250fc8db874e89af083401a84d714ef02d453b926689af0cbc10c9261041a00d4549806109ad40e618380dc89af00d453b84d69a8704340a3816b02f204bc43044d7891223747dd88d51166086493081ad018e016493381471fe61c5406e8219066a4202106c13f065e00d4024806b00da55340f7864315ca292c6a18b8f041a0a0404780c109ad2e3e2d38b8e9a87012401a806d00d6190caa68ae51496132426b413f865e00d402484812772348c8578d4300d204fc222846d00c22a4c79290058066172c12391dc95270d6430681ad04ee021406e912b066a0d0c0e7863315ca2a4c55483e3236904fe0248035277212046918d43018e4a9493381472766122446a88dd11663eec8b2813f053e3fc47948ef5256e3cc209fc481009200d49dc8d231a864a949d9813e8e2b18342de86230c6e18cc20c8a7915c62b940ee832d0e2a1d3c8db81fe9fe70f8c2cd817c827f0374182813e9a8701acaa68ff316350cbe21b832e966f2cdc8b280330b96461c8ee88d70ca2560c8504b37a06e40f47c995830ca2483a573c46d08de421a56fc5cb0b8640e253bc44d2969292624295830b2242623c9c03514ed1c4e9158088865f42bc55a84830db9083601a84651ae6022409c824100c22a9a0bacf1b1e7e01c40028b371492350c0f7803500924a2446d88dd24363eec0ba80c700d242bc2268d73011204341209005257a0ac20bac20d044207bc3068035009201b4aa68a4b0c76190c56f8ae50e260cbc851844d1ae6022412094ed056a0f8c0ba874f15ae24942d3852d11da141c3c98ae6a147012401a896724524eec9338b1309ad350e0388005166e4d8447b8049006a01ac0638a492512236c46e921b1f76350c2268d73011204341209005028e023c14082b307b609947a750059fe221840bc4d43809200d403580c724c2183493381471fe221842d38b8f02fa29d431986290c7a0f8c5698ad515b216bc3899581125623d46a185cc9d471a7c55d4b37949212048578d23277200d40248b371d462c6c3208ff392ce48a2751c049006a01ac7fe848124ce051c7518ff29ffb11c423690e29fe7031c24488dd1f7639bc7f8c4651ae60434a604ea3809200d40358481254a348c9dc829904c2069404481cd245648fa737cf2f1a873dc4622c03323f52cde24092a2954f122492a82b094ef1194a5a4a49a6c21b74512c4371569227e42394ea90c712e421247f19286194e8fb95b4800b001473442af842a081418e40cba2ca461c46b94b8800b396c157846d000a032c74083b9a9024592065d383000b395c0028219006e0abc236848911b6486c0658281053e0694223846d0912236c48b88d51166234c72e8281117a11b412f953d03a207342de82df083a21140008003084e39ac25b84b90ca21a94a3a8e650f6a139424081670ae1032e157803700920ee40658095089a115422b8459090206948c8823f004a090412f86528f7f1944180465388da122446988bd11aa22cc8f392a11cd63974732865129d24764180867b1cc6000472a877b083603ec86e40cb855e11b424488dd1f76234c46588db2436001410c8037035a18340248059034a194c0654655855a0aa459b40cb9cba092c065465388da122446988bd11aa22cc12f953d232208dc0e881cd08ba0b841e385bd1a9a107405d8001063a10a42f38b068b6339941808e5487730abc236848911ba3eec46988cb11b6486c00281ad0c1a012402c912d01e6227c065c597028e11b46228c411cba0f6ca7693ab056605f40ed8e5501a6032c0b281ff1cca219425c888907721542223c24b088d001603885b11d563acc23680051d2e00cca7845f58dce234a2d8c071000a16c42fa94371d3611b44a1829f29e2234c7538001117a498a2fac5b1286e3a6c236894329e2234c00088bd084e10a493185e71d4e120c33386bf0d8a1b8c3e084b91d4116c67518ec50a1345942369480800b001473380711cbe11b44a194f111a6000445e9263053e39aa002c071086e012473385c30a123a1c00286dd1d262f8c2f5952117d500160d2846d24f644b41208147128653c446a88d30002001445e91d91cde059474645099cce170c0388437006e0124157846d128653c446a88d3000222cc45e9263084e10a420c85e7093e142436e859723b2134426784a517b63b9457a8bed1dbe) (ReplayFast.packedGroup 6 0x428c6828a431a8611bc79d4d43805a350c37585cb1e41350e81c9036925324a40ee80cf1ce53416851802d0906359c0fc8a431fd234146a182831fd9429e2f392489a0b34142cb95fb22ca539c25290349a0b104c2418d049fd3429c7f485091fad429e8539165230e235ca5b846d1e69429e31d9030a14707e46de5039a2ca461cac34ff3866a211275dc14909de153a6b3c1f91e7d350e2098d0588ca4b32681c42f086617ec220481da7fa31823b1c04308da00b446a88d311ae207445988bd23d6539c20e94df26560172141c4a50b1257f20fcc76305064f240fc8f0a99df250c2f7c46d11aa234c46b88b3117a47ac2f794e68ec71d8c2448a4301d51d8e3b181f911aa33bc459928f1e2933be2328039296922462208430850707e478d426589ba186a0fcc76319de09946a18d6725122354459928f005a2354459841d0b7e539c38f917111ba3eec46b91eb11b6245c90d88d308424f246828d0320ce3fcc83584710ca203442cb827f0942017c75d8007007e01040fc904128ea04b47cc84f111921bb4481889129fa0a0c3514ff388fa01542fd84330cce0a7c8ff86bf0d8a1b348be4d678ec633bc1328d432792359c4a192092099354e947904c9a874a2446b91eb1a862354459928f20d1099694487631aa64f2467788db11ba486c7dd8d6701a2165c75d82649fe311bc3df426588ca3c8c09c826501153aee1ed8447253205f26b3c76311ae47ac6a993c919de00b46308f249aa733bc3b1928911ae47ac7978d4383e64a9a686cf2f22a63d6a679c007274133be94487630f7700b446a88b3083a16f446b91eb01a21eec02f4ced807a52ea3b1c7631b713126624856c90c301e44304cb38aee37aa62bc4f327a51d8e3b18dcb279236ea626c3e30f6e1faa3dec5fb08651d8e6e58a43251203ac3b188d50f7a000c62691e71b7e37346e2824b0f1619ee328867a989b23543b18c4d0ca23732626c88f1b8a13a40968db68f7b235446d8763243622cc20e85bd189a47ec3de8e18989b37146e6812d256e36da624c7b505021a923b1c8db243623548f38c49049653b422381ef05021d8c33c8c4b8b7a1e02624d4f71b7d1ef612594ed0f7707bc3c0c03904c248da3b1c64f259519be125878b023e49c220cc44911664a8420c866f0a2917c62d793290be112f600284bd19e2307c626863b18b912f672d84bd1cd24f2472c44bd897a395a2f7d44909a2527225ec7631cd231240168781050239ac23886512832235446d88b32436245c20e84470d461a942df85ef08fa12f22f7cc490f0239a43b182811cd6506446b91eb11b6486c22388d5116600b420e85bd189600b4699825f1cb912f639e802d28322354459841d29ce1c7c46988bd08e211642408cb31d6e315c75d951b289217bc3dd87bd097a07e42498c34996753942d84c4b9cd21d8c3c082811cd6506446d921b088e39740488e690ec631243c0829d053239ac2388651283200b446a88b311a653c40d2825f1cce310c569831d175a348c72a89651cc91e0662487631cd250bc62588d511b6234c46b91e71166486c8f58cb30ca200b420e85bd117a50bc6768d33048219ec72f802d083a097c2df94e70e3e22f43c04ced8ca200b420e85bf29ce1c7ca17809308b24644120825f0cf6397c3c0c471005a546ca6f9449293a07e40f8873d0926032472e8c41088e1e041418c34996700b462588d723d631847644c4b928650647644c49800a366a569c21705de54f40e7802725d5259603c86e69027110455a47639cd200144098d9f053e1d8a480c09b120224a23b1c02d18963124241869b285e024c7438011003600f44a1846d2a364f5446a88d303de07c474791e7116622f4a73841d29be512438f85bd0b7e24a424981d112024aac120809b0cf61d8c3be888f1d2a1b344b24813853e0014a178d9b0c76397a07ac0f5283118ee016813f928603d69ff88d6800b001407a8c631ace347c09f8d0122ca4e5c45c413f806a1bf418d863a81eb001409f8c7f006a1bf418d8049194601c44098ced0ca2401407a8cd49027328c03886fd0636204c569844508e2401468a4ad3806a122446a88db11ba22cc90d8fbb22ca34545698281088e33cc09682651966525495b8d0695a700d418b831b00924a94047844d0902051c044816b1a1a0994a8b858519e654346834813806a18ee02480f584c206949598089089a113c933802501ea029210ac7b1102504fe623800480e3120c3a18745053e54b2002c0051e6e0014038813f26c202ec793900502eb19447b440bb806a012413081a501124944226844f2776499c9528025017600d431d821515a601aa09fc0051cc102ce8b288b1226e091c0198fb7276a112493640719ece0016038800502ea04fc0598f0c90c313a4a3a40b3827e02cc9b08860973301e42c484e9171f081c24248619e1640143288f1c8e271944802422f8602234ca4240b3806a012456f8861045e01a45698261034a1c4c04481d1039a02cc2278d4c966f22e4359867c95bf01b4956843694ef172c8ac4713853a1c4a524c5cb0b863f8226bd49f22c90cbe2738d52842b078c01a82150c7508363e0859d103104fe106813f065e135c5738a7726c2292401a84652a2e02241208b3694931c545244a77806a29dc10c8861053a00d456980490e252b4e19a928290c3)) (q (ReplayFast.packedGroup 6 0x4fe49358e091c22132427f878b09721dbc5ea4d43a6c2384a059cd4310e202ca6a7d421290917d62fa948481674d8492f935f007a015421c80b30006388c5f3d48527c64762059d35f00364afc89a84831a9e02cc521829f0cce54449fc926b1c3637fc44e84ff0f16172c9c3876f17cd02ce2418a43053e4fe404a8ddd1c8237fc0a380b29a9f497c42a8e36963744e458d806a9a874d846e54c9188e211bc65b94d71c89312e2388e4484ef09dca874c499bfe1c4c7224bf19c3639146ee8e370496312256fc24104c22fc462591650b96401445c86510d662b7c70f4c4b9c0a37446fb8c4980f213a46a14bf19c7a1c4c6fe4bd181121144229856d047a1dd46544b2b8e8e1d0c2b54adf8f1619f2439c8730ca240147cd48e5806a02ec13081a50df202242298ca890e713a403c889f0ca22184446890910e6410a44fd073216e45942e582470f162cda438c01126bd215614f93f890a711f421891230bfe05740ad8b1b227201ca067c0cf1cb520960af88ae8b63112c8b240cf819e00b42d88471104a214c1418ede90a7033c01685b108da0014237882510a60a0c42a485385063b02412c5b108e239ac00280cf0b6211bc238846d10a601647648871104916c62d880cf005a47ec731485590923b622d8ce69019e001442a88e5113e015424488d311b6245c29f847d285a0a0473586510d46179c21991ab0ad216c20ebc157025613e46b0951519ce47fc009801f053a08c40eb81d0913f397c44f80ce91cb122447285ef10e12396241848911a6016444f8e5f1a0615f414f853f235615a425b88cb225a051c2a684490b61227e2f7848890ab39a4067848911b6245c00285ef10e2215444f8e6508fa057c2cf84f323fe15b414087b51cea39aa44fcec31d9212040af859f09e61944624809690e3015472f4855800a033c24485ef00b22094429ce65000a21260af8833853e47fa3a8c31d03ae1d443234825890610e4761815f0b3e13cc89688af0ada3b2c35a859517b5106647a85cc819f033c6cd4003894a1624a4288d51166106420d800328dd1eee24092228ad3055c6b040cf800a4d9473480cf22ba2e5c73243d791ae5212067c0cf1cd200149b28049006e0bf41a480d5188e12b41eb821900de10d4264856926c636146328c9118b612e450045699cca521446a88d3117a39ac3288e631cbe51bc00391d8819f39a40029365009215a49af80cf26b652123adc437030e448a2b4c005069215a41eb8c430092311c06a82fd0f761d6a40fc73505ed1eee01b8049043201bc06a82fd241a06240c081a30efe074c311884503d91dfe90082f70e6214da1ebcc4718860f5a2b4cc43000a01241a48c4701aa0bf42b4875b908a023a2b4c00526ca0d24623804905fa4d8c01b8569043201bc0ae8187241a06240d18e650eb615f456b475b8c7a18cc36f81d3292e1e8c17884b1102a1c0c3e94569800a4d941a48c4701aa012417e83d70e161bdc4388d85098a12c43ad86e3141e28242678a3487af00141a480d500920bf401b936526c61b740f384c9086e016c0378bd1040a0abc906808f16560f342a48bf083cf104c23e942f2246057490681e703d646ac219434980920bf401b8adf00d6104c23e8cf1224608146c2815d19d50bf601b80d7186507e61df8408819f3a843898ee480b74d947324005800a07e402d87ba8193002413f405b9e6e016c789409d87ba405202dc5691b863d9c0058f2701a202747a383db1ec6016c0648f6080b702747a38f6307b60344232805b1066216c06781492145016e2328f471ec60f6c068802d00b6033e9a08efc80b7044402d40c98af653a408f88e480b7052402d81770012215c4239392813b02740968efc813b53dc7b18359005a03940a480c9105e20cc95088471166216c7b094eb083610742bd811305fa321c645809d095216fc077817b0efe1bb41eb8348819353dc7b1814901ca0d640168f610af6044c6438c8b25f212a42518853019e032440f805d0012010442494ea903f00b47b1811325f2128c2548c8b190e15ec0a480e503de07c442480ef1896107445b885b22d205ec17e83d70efe209440f4849909244dc8c3885511c610740bd82fd0b7e0f5c3bf8c3490a7044c02d81790012227c42b45699e263d9c6e1856900163c9c8578835116e216c77e812d1e8e0f6c4298d4f1ec142be01c93311df915a66e185691ecd428e08881768ad3002c85185691e4d428e41a88b722d251b47b04835a51e3d822b4c0d1090200b423284f329ee3d1c12583db022220d420984610c9e15a4417883323ce22cc42d841b02fe127c2b9921f0a6515a6279848108260154a7b8f4702220f6c06880e5005a017c0f790a3116e216c0bb817f028e15cc2b484bf09824692851cc4b083920d60168835117620dc6308f54906b3d1c1ed824b005a10742de8f5518c220d490d92210f0140e6328847511153fa63288475111d002e01691650b96091c0f9800a9acf203c2064d438f164d3255bc3c30fa11eee0fc8e608e2b09fc1dcc483077114f60708343156d12f6016848300b60ee601e921c83f3001425e853d01d607e46b387bb0e2a0ee47eb47158e2a52da3ddc1f90f75341679d83011ded1eee7868dbd0f7652da29ecd6703f234146a18fef08de290c7eb9165230e235c29e4e73805a53c26a1c1f91ace) (q (ReplayFast.packedGroup 6 0x146c12691df0062535441d88d5091e136c2ca85972926534c3bd850d0ae6127c237846b27ba20f48f58841243635dc7048055009e340ca17828105660f4478b9123285e0f2c060870919e215942b084bd19ca0ddc80e44bd809e14cc91d84bd1be53826800936f20113776237857d23e935de001851b0062535441e9187292220ec46a92891e31146e001851b1aee35fe1228f2e8a37000c6bb82411afe235441d88b30a3535fea0c927b1afd146e018807d0492090491e851b094a48f424f803100fa04347a78f051ee213e4a279241236256e46e9c7a30b5535fe944902a9aef000c018807f107623549448f1a9ac3165c23691f49a87170c01895ac9a1b21a40fe4cc39ec61f1477e4cc1825645e2648cbf1169d0c062398300989307ec8a84c2b975a47fa430d06110c23e5a614c10f29c22f425f8c5cb0b86417232cc10f1ec6059477e44ed8cb213b44454bd583d618225e8c10f27252e6623895be971f11c46404adf806253c23b1c46d2b8a250c9728c81035e1d8a4abc46d22cd24be030904d11cf04dc29b48e59c064d5c72440bb91ca02ec82981f32a9609148bd883d19020a048f5846f2486435c01e821691cb389c70188b7928647bcaa5489f8cae53d2446c157019d21ee713894311aa20ecaa4487186620c723a8d419091211bc88b45f58b7a2d3a2d8c0312b8a250c2de88d5266607422d0d54b00fe551c8294571806e44ea28dc10f1e3509de2c291f4845f179c2124005807209da001c003000a08bc3a88efd0a2b15c495f422f8006001403c8751045e004401c93f710f6146c2d08515089213bc802905a8a3721c4117c0050ea201e4001925f10f608bc891851b252616c427485f52a223d1c03081190f16092c9a69061094a514c8b2451b800a1d44117912310f6497c03c800304ee3d1c446889f211e425c84184a509d204643c5903911c6146a44fc003000a1d4413b8f47045e448c43d925f01ca092c7b0826111ca10e425284ad16cd22365218750845f21ec002875124be000c0a3822f111a16c427495111e8e04643c584a511ce146a446c483045e00140af887b0ea2497c001888d09d21294a88829f1e8e4a9408c878b28a645949478dfa911b43a482c9165116222f414f935f285e00f48ec90be845f1d445218003000a1d4413b8f4702be21ec92f80791ec213a4117487b80063d9a439c87b25ad218632887c588ee0c023a8c0031cc11c4e2cf84f3125d198e2fd86630b3e13cc26084bf0ada1f1435a870d0bb21d422fad033212e420c8b29039116116c682c90ef0e26423a2d0d0912066425c23b85b08a2b3d8c7938f6908ee2232117c78b1e6e3d8c7b4824b08ee4d3210bc48102be025a067d4e5069e04a422f81068167120c333926b0472097c44e88fb0c521b12001c005019e02cc0168861042e14542d08011007215c49fb85f5045e52c40018872845f09041178fad14ea3e4a117c22f0ca23d02117c46f045d16c603c84ef0ca216c22d0c861042e145495f925f113e497c430821700b2535c21c8f39251e12942c488b7230e45a446b85a08a2b21c442a85150006497c79c4515a4be4afc84c8fab251e12942c484e9116e45a428a878b2a2241fa2d0c4ad17821684242844308da14543c2908c842f21849e48217002200e42b893f726be3cac237848911a63bd47f88f30842f00b41418adf10c24f24016895708de53c424488d511a6235c45991eb083a16f410b495795be497c43080591ee6506446d88d3122e3db4238848102be535c9fc84390502255c55a8e7528ea1b7c3da84e50b4215b256fc02d0506497c43093c914863ca2430cf3f10c2004401c93f71ef211bc9af8f832832236c46b921b23d639bca5882411e5e34340f9930b285d2186430846f005a47ec92f8f7090c3497c016886115be2e3ca6b911708e247ea5c7c02d1ffa47ea56fd1092222535ca0c85ef219d218642a8f788beb40dc8508fab22ca172c32888b123ba218412094b12131085e92f92bf0bea19441808f9919823f2c66182168beb497c8358d811afe443c10bc2610f0202249288d33042e113490680908ae300440098157024e568a05dc02d2a36250c0f987628167001406780b317aa02ec64885711c2a17d4008803927ee37d46a78e108beb4afc92f8dd31732383a2b8c0b317aa02ec2b8801100724fdc624948511aa22cc8b28dba8ae32f5405980bb19224afc92f85f50ae2000ca888bf08ae3497c95f8c910902057ca6b93f71a46006ca888adf01121144229823d1952227438184c70ae117d692f92bf17aa02cc05d8e3d1bb6194403c8b8f0bea38da5c7d25f257e2f5405980bb192212040af94d727ee10e400d951115be38645e8824b0b421b7c5b640bba6ca00d471892bf0176227e43980031f5642843dfc58910c21efa439d099197e3ea484e857d00f213bc5c740bb806a4afc9b280bb2a222394001889f08e221ca3dfc47127d102ee01a92bf1c624d9465f80bb2a222394a4288d511a622cc8b2906b0f7e3e6205dce3126ca442c6bb8651200a02ec8324bd58166372c01a92bf26ca54444728bd5185211bc2bb93f1006a4afc95088b3094a4b5c20d80331f3e04648234c29a22e41c42388c4497ab38c47b840b38166350c43891350e12120c9b08c2b185233ac18592bf24be383c9af801b00aa382c21c829f2a22) (ReplayFast.packedGroup 6 0x4b521b9c0310a6614e424f810d1995075e39d873d0d4102ee27c81310a710186021959e809f33c469e400bab6a47dca7d400380163cfc005800328fa01840058003009e02ec120927b03ae461c46b94191e81075e12a82410062524420e923d03ae31fc63e8f411e7a03ac7998671094a50640d2888d1e72234c2f78ad31a0a3cd40af8fc923fe130442240bb809e018400580030062477c03f8ddd2a86129441d8f3b1e823ce446a882524d23d0a027c003001601840278255048200c41b9841d247a02ec0eb8f0d1e6619d425280db01a249ec5268f3914961e8c36f4373a4f60a820ebd49103ad0a868c388d701d6122205dd4910175075e6de80bb806e107479e8f330b7a086491c404f806202ec02a847d1bba550c0278f0d1e763d0402c859701a2340c06d8a470ab2448a027c0312572550c7a08f3d009e36f205dcf0d1ac23cd2059c10f1f2502b608793e080c33cdc005c0bb1ece111c05d80611b86002c79340618176111c0568483000609341b9806103ae015468191ab23be4ae42528f651ec246ec9268015053e46ac2b480b283af370c92d88391eaa22f4ac28f6280c30dcc0af80bb088e02b42418003049a00c4a6a92b9107a461c6e188351eca3224646859f0e263f2425b806123fe0a8433140618062535441e9187106a20e445e824d23be127c7aa944900c2534c3bd88e6815b000c1bb8003088e0dcc05d85bd0b863da41268651015a370c92d91df0a3620e42528cf11eca322466181d71ec102b6328824d02da00c429f848102be146c8ff828129aa477c4208839093e12946e186b32436245c89b8c8719163d84a3882b12aa20acc2cf84f30ef607c42b6853711ce1ed4086812b1e8e1a9477e835d07a6110c056451b849a00c4a6a91df107220f46e18f55117a47ac3a84447888e146a0f3c04905fa00dc9b2841319e236140f3444786e6000c05d824d169e172c01894d51072093403b91df1e4e12949b28049006e0bf41a480d51ec632246468f6103ce12f47aa84c91ed240e425c86511986139454181570256339c118808e86e702ec7b38003049a2d3c001803101760dcca6a883d23d620cc22387151b85111e2e58003106602ec1b980db1e4e00c4a6a883d23d620e445e824d23be3da46e1875101a2111c9808a40888f535441f885b107a47ac420921b0236111c2d08281028e50bc0478e21007a09fa419c0bb1e251d4642680431ac90dce05d800300620dcc3a8837720be2084aa5475181761d447b347b3889a115c24090f31ba614ea3b1c4cd27351d4605d83730b963c9a2d0c3db02ee136c93a43738006146c1268b4f01763c4c00180310a36535441f885b1082228490d85bd049a00dc05d85710432069484081d105ce097c7a3811b07b6111c1b98281068e08fc22c8095028e05dc93a84db23bd15c62e18f648a3702ec7b34377849a2d3a151c10f02f1065e2bd959a8177000c01880bb032e09342d041978176000c0cb8d7f0ec502ee0018377032e00c405d824d27920a0c8ef949327ba2d8c24f94d30ae61dec30d892e8177000c1bb80bb032e35fc018828300fe477c6ee93dd16c620f42ca84db23d60a8c83890d7009e538c72142a382be20cc28d4217809215c20cbc0bb06ee000c15182410492093430682170062065c3a888d511a622cc20e923d0e3e12840d68f831ef232746508f4f111a3c1444f87c4832f00c4141936502be372c3d9805519e247fc43d88d52832123c93490bd1b2a44442b9911f026e3f241fe87a30982065c7f983a490f700c441d88b300fa48f40868f71093e057c24084f30b3e14dc2b6924f232a525c7a747b39ffa12242f78f5a8547000c1bb80bb0ec6085e0188217049a5354a4991df27ba20ec23794d3093e23543bd848f0ae614342ca87b30546186c03088e721950a8e241815f10f601542fd82a323fe340c49882a11eea17ec4988b2b1956198a43dc06111ce434c36687c107fa205a3d9d365009e3d6228dd0cf104a439210bd361042e551c018949308de3de210bc15f0a3502ee00180310176085c3d9824d25724f24424d49308e241da3d9c21701761b7400187b3044e11044728b4728fe07cc83a47b38176085c1bb800326ca1d4446a883b2a963cba10bc0bb000600c410b824d2572524c2388f7e842f02ec36e8377042e204c02482fd069200dc4b38ab501aa48a421b8ca303cd085e7be800301760ddc9b28dcb0882057c24086dd03f62d1c10b805523fe10bc21881e317ee463c90186f315ea2fb43d984dd1785085e5a380312a364d947fe90e3045a5464ae48beb007a246410b81e324051d8e01885a181d6524a05dc377000600c42d080bb049a4ae49e4828329262d8c833846f0b2a41bc4129078817702ec30dc05526bd02ee2d0869b06ee000c9b080ba8b43000c01885a1049a4ae4a49846f1eee0ddc00185a1049a4ae4018828329264f748ef849f16c616544248061219a525c87045a180060ddc67284830b4201543b184410862179caa3803100fe524c8ef8b63108211bc26c88232226390c0fd861a8ec733c402a841305fa36149b145a18d3600c49b0887b0ec6168486b883b1aef2354a424ce580060ddc0af93650a3720cc01882830d3621ec3b190cf0b4222bc41d927321c912f602482fd26c50dde00180310a36535441d88d52832123c2cb8f1d0006)))) (q (q (ReplayFast.packedGroup 6 0x34fc06788a489d70a3ca1793f911fa08a4120825304aa19f421d86510cda00c403b80e30dfe170c20e890917c622e445886db0d66245c41193a109da222c2028bb703ae13ac16481ef120e350c30e85e919ea1c443c846ffa08a4174700905120f20ff457f951a8cfb32c416782c90db207bc1098e0720c64b9482b457180923324a63847d19e250bc662843105261bfc89c422990261d6c1148571298e0d243ea866d0062038c5f893bf20c224c43c38cc31e8d15c6114875b102615c44568c908ae3204c3ad82290cfa15c487e8e331982462a2b8c2290eb6204c0188571277d19f63ea866d0db600c40718bf1083a4efc45c90fd1c664184359882303ee19f45bd82c11699204e1208d950eb609547a383f9048208a43ea866d0db60a3c167475b84521f5433688130eb6531c36d8915086e44f40718ccf17c51d6e114875b144a204c0188a7f052e50bc9fc8c93292529fe22087d50cda1b6c72585c30e9a2f8c3aa8bec944b00c402c8c8117fa110491a807f14fe0b1441d8aa311aa1f9c247475b8452204c3ea866d048209545b68059298e1b6c3ad8a2496db1f545b68d950db6516c70f4b6d8faa2ff46ca86da95ff07bc16448138faa08a4336869b0db619440188bfd15fe204c7db8b6d069344f41a4843701aa079a5b6c7d50cda1a6c36d844116da334413588d51c3a479c6b0c7870cf5204e57f87d5045219b434d86db0482204c3add13d2a121d6c1a448138faa08a4336869b0db6204a57fc2290faa19b434d86db17fa00c4aa18a2584a6188457f806714492bfe33680e31c02110457f4bfd80b2204a5efc26b05fd243646d94189213413c82d8dff1ac2198e0f792e48c43090414782cc845308a43109365298e32e447e8bdf0cc624247b487511eb924263c2803100ee194433d92271212243444591870a16106a331c21f0cc52f7e31094c726ca08a43c28bdf17fa24c47984bfd8f0a00c403b8651277e19ec2e5890927423caa5efc7d50c42531c9b2804919921f441148507043e12b42d2824104a609547988d610b16129433cc7b717f9198e1208d3c8c43245421c82290a0e1f5414793f90b4a5192114c7d50cf2084c33182970906482ca6386cf226a1c14a1793f905a2056c0c3866507fe062c26487cf0d7a10e4114862115e1198e33c8bdf0062198c8ee8cc18c9e0a3c8cb46638b7a198c0aa86788cc719e41098cc10cc642aa660c7d50cf216f4660821317be245421c8e131c3742ac70ac3f92465384e3ea82b9052a0afc0e787d116ba4d0c5b987df16dd330610993f729ae4fe4008801b122210e415c959d03a51c1614b93f9226a51dc38286c096cb245486846798cf23ef400d829700e24cbc489c2e124d51c1699787050f9d19e65ef891326ca32e447e8b651e62172c8b288b9230e1acc46b867922ca461c46b8d591ed119e687b85950cf12d969b288fd00624efc2e58f2b16ca35647934b658f6e00c49df85cb0ca2012403b88d511b6234c41d91e71166223c48b87c5010619ec20d84e50d4a04343bd849f05024a94047844d02ae14ec7cc491397be244c5b28031277e172c48a8439198223f46408f2699834fe415c8ab492272f7c4898b65922a33042e59165117222c48c386b3117a235c5be8b6516fe160c33c4b7f9c6656148634b7d851e4fe25b2c87b21ed244e5ef8913087229fa489c031277e172c32887d529ae448ca17815d05021f4470487b71ab62dcc5be8913057e18f48f38b6516fe1f9433d4e09971e416a5efc24117be084c69ecd3d21552f7e5ef8dd3848236567de801b1aad2f7e12a825304821f545ef804926ca087c66487d11ac2365469e90489b2b09043db8d95051e0b240c5808e9b2b15fc56e4d61a08634f61fc828f05912f7e129891519822f7c6fe90591aca4132660d0611c0a41542f7926897bf245421c825504a609043ea8bdf0b3e33046fb8dd31bfd33061298d3d0f6e35840ab8cc126262aea6b0cd3d00ee35846b295851f2e22fc2778fe89a7b416c6b2904e97bf245421c825504a609043ea8d3d1b2a37fc6fd8df70b061edc09b943517bd374e09b94352a5136561298f2b1e4e3c946bfc5ef290935962f794189ac3413c8258f9509de32aa69ed3f71f92057c279848127f20144263856d052a558a672c5cb0b8641e2667c5cb0b8641da666cccd199e0c72326c29104b20b2a324c2591aad08a6324864d045217f43ac86f7063917462e88c998bf248520aac2112a45033e7b781171932326c781831d02aa033a145c20305160b225dbc6510ced19f633e8ce5176d221e4438f6e9a0b172c2e18f2c99cf1d0c35e4ce58fca1872661c6db04b22dea33cc679088a1212655c077040f081ca0c4ca1834a464411b8453070e14ea64ec25504a63c8a63fc1211ee92fde28d906c97d712946fe4b379f1e41f2541c2590591293612b82cc948312947ab49578b7a05d2498c5cb166e4592497c5cb0f0e19f248cc46d0909239e20e85bd22ed23967c78f2690f716545b1466387f2198a426c5bd22dd20663a08743103120d6914913882eb05d48ee48338b864efa412c15902520d3c96d475188da56a21bad49f2529042e1ba810a8e2b127c389d1f9091119c601884a50242332a331c26b05a516862ec8731039d146e25291de898300c44ab444788f617ec92543d380aa10ba1bbc10f0292) (ReplayFast.packedGroup 6 0x11c406742a380fa043c6df91db1b6d0a160b3820d80ea36e20b3c2851f1e00c4aa182a50c1a01fc26082a309d620ec46a92792b06059c456803100fe0a94306954309823d720b3c03100fe20f48c39055209e0a3c82b86cf0f821af42fe8167115e354a0b3c6cf19ee33e40b48167063a0fcc3a9820d1aa513ae1518031050a01fc152860d2a8613047c780751fb222b480342a3850a2d3c2de847d19e2015427582a304260a3caa291ff0a6a1b3c2fd8d030d7a191c06083cf0aca45f43a984c50e160c7229ac59701d647d2151c031050a01fc41d88d509d6560c02a8cf108fa20fc42d883d119a550c5a785bd1f1e0a3c8ff82a30d9e17ec68186bd096e03041e785651a1603442cb912509c61d2432342a3828e41cc0b280d10b2e0a8c7d044eb850a00c4aa18f8f00ea13ac4568f1c89d7015423e8fe5052e1b3c2fd912d1a061af46ee85651fbd0a163068241050a084c2758535051e168431d927b1eb9168615280312832359446a8217232e22cc0a38459083a025c2de89108a6b084c12a8241051e14d403a927b1e3914d603a80311956506427288d5107622cc922841d083604342de849f0a16073c6b28ff719423ffa275c28509d622b4152860d08420a3c8ff8147042e09547a882a50c1a108414791ff028e085c02a82132a8a33c41208031232e06948ed85d108a6117c11b828d05c2168441e883b230e235420e841b15a616f424f831d1626073c6a2848f091248240b3849d070a15cc29a8cbe8b43472c92244eb80aa33c4142821304aa090403a828f2a8a47fc27585a124f63fea2d0d1ff00aa11f41098f1d0d9e17ec1658d030d7a0fec8be44eb842601d433680311956506427288d5107622cc922841d083604342de849f0a16073c2758ff9232e114c335853b0b4246f43d686d9059513ae0e782df021a0bfc5d68ca11aa90a161478285042a0d1631d8f8f1e490a16223828485870fec1654285854a183421091ff028e085410b82299f1e3cc210bcf8f0062506446a88db11ae2374459891723d63eec20e827f00820344953859702fa0c9c0fe886511fe21b42f98b9907560a1210acf8f00ea3c2a0cfc3fb059d033e2cb8df080eb033c0248075051e50bc0cf8211006e31c20cfc0cf00920a3c047815b254a1164664866d045210140cf82d1059e101433e825922ea1d0440c85a30429067e1148345019e0124147808f02b64a9422c942f00ea3324a63867d03da07bc16182170472067c53b41ed880a01240478157254a1164a178cc9298e0b2412c8c71002a08fc1ab86f90e0213ac30181ec89d719f489c843700e508a61a280cf00ea531c114803109d63e1a1a2c0cf00920a3c047815b254a1164a1780751992531c336824104a619f410b86210592101436d421783de45d468a8cf91a86343a03ac0cf00923324114821f051e4a940478455050e01d410b92ad1b0a061c9548629160e32b489c4287880a1b6495440758452033c10f828f050e4d9465c8049011e056c2648157254a1164a6380310bd20d1495483f907fe061c0c5807500d619f400a920d03da08fc31683570e061bc42588920868b00c411480cf298e087c14782870bd20124047815b02ae4a9422c8457089a33241a281a903da08e411f86290c3e09641ab80751ea61dbc0c081890a722fdc63f85cb16410d1633e831d07fe0d122f4cd1914ea36621a2c21f0592096433e9139063a2c6c03a80150c7a08fc1a283570de20bea143c24104aa32c416442158dde1be43a18214832704a40c940cf819e3ef400d920b02ae0a5c14384050da20b3c1f5c29724d623ec12c877506ad0a1e06788ad0452033c6e983eb052e50bc21d869b02da19b40718ce516d22e045f182a505860b145a28287174d0fae06786cf1f7a006c14b942f0e12482c33683eb24fa084c10e89130c390fae06784830d9e374c14b93f9226a08a438286650f9e1af43a2932f1ae237746c440cf87d617a4147942f27f2033c87e8e3321ee45c445888bd16fd033e14793f9285e23f40678c80850f0eac0ed8327050d17a6147875b051e19b4a17822907d62cdc2f484050db20b44105821d0c3a023c028803d0036025422c81ef059e033c12c823f0c8a0d4c65391248c8b00c48f680311c0a387c6f09165022a474a30ec4390c8917a67c78d1287d71b9c147942f0062033c4198651045205b4152861d087610142f4879106b209ac70a82cf16ba2d4c11683ab07d62dac8ee88a90d3e17244938b730fea2dbc194874e8f2342ac2f4c0310ca217a48ee46e7851e1b9c3adc2131c351bfe3e288d28dcf033c5c78f270ca200c42e591dc8c8b05740ad920d22621bbc37d87410bc6191233ec2e105c608fa30ec651006247742e18b8f21fd17a6018954317e113ae3288ce523b9033e11480310482094c12a80cf051e50bc33e84eb0bd2170c20e88b100ee4fe485591971a7a069449a84590c9e080c107828d046e024c170805119d633346b686e71b0d17a66c68d8f2176465c69e81a508b2080c107828d19d513ae9fc942f00624154839907708e653c483042bd84261b6416940cf89d60a3ca1782290482094c12a867d08764fe43368031034a42ac8cb8d3d051a08dc1fc84590cd207bc101820f05c24c4c1678ceb0db61bbc3a085dd057a0e1c40a85a3019e170c4838b810d3e2fa2067cd5f186e)) (q (ReplayFast.packedGroup 6 0x118c63d43858f56118c34b434d8ef60e8a17fc347074508a636a82178cc230b20d3c6d5261905d63d58cde821705d4085805700ea00c410b94c704523d1c0d3811b010620f48c3841d0b7a05545f8421782ea042c02b82551e8e531c10b8f4c82eb015c0ba8037043e042c03a803104520b6c7a3825505fd08a60ba822904aa05d40858057115a05542de8031083a461c46b94191ea10bfe041883d230e239a178c3c30d8108a62fa805682eb042c03a803102ea08a417f82f122c90bfe793822980ae531c0ba803104510bc68e982db9df23d1a15ec401059505d664e810b8cda015c211834d021605d464841a7a01e20cc80941758216015ca63834d00624ae47c788488217015ca63834d0062187c4ab805702ea09ac15e821f006e0fec929861f0c3a01241a6807500f60bfc0e881cf1a8a03740d382f1063602d416d80910b56113422b85e9073a0e141b9810b027917a608285e914a105d630f8057069a00c431094c702e918862e5861f1e4d0e2e0988109071656e21fbc3f72bdd187e30e8057298e0d340188f8f00fe550c41d88d524f2187c89e826b086a0af49ee90e68c3f531c798461d80ae19b430e842384d6108a30ec057298e0d3403a80311f1e3f94aa18fda8beb17d40aa45d18dee1d622d0c59723e908a6aa18228869b015c336824108460d321fdc2df05c6073215ec3fb0579108e108913d02aa108c31985a0869b015c0248253048201d446f828f08d61164240808f29f208e411d8015069a05ac05a806b043e174401894f111c9174603b905d1fc214d47ce45b38cce45ca2d0c211006e05540d2828d2aaa073416f82f10bba1bec38384170b664aec742802529ca52ba275c527095913068f79462893b046c6df4423851e29321f9c11b023a38621f5cdb9023a37121ead12505990de61f982d0868b0474794428585be21c20b3c29124d5033e211807c80af015c0678f8f26fa4ae412a8f4702ce043c7938efd051e476a02bc0cf00ae3d92067c057019e0a141a292b9050a00c4aa188ad1c950d1602b80cf050a4ae47c78e00850b0a146e488ad042d0a161298dba819f015c067828525722e3c4568f7e850b00c403f883b11aa0a945c792b909822d3c7c7807520ee292482892792b0611ec83c906f0da208563e0817785222202067c057042a0a3c4568217115a0a147bf803128320d1415280312832033c46b814702ed0d169a988d4850b01d401888ad232e193c229845f1e32170c8b8937d2b9222e48c3810d0d66235c33b848f0ef614442b985392035085e01885c329e2572407e421584aa3e3c02b828f1e46085410b91ff0689085e10a8241054a051c14294f9069e117c3338237042e007c9bd810d02110b9e6ab801b22590a1610a82411f1e0a940188147050a199c6ab80710cfa06a4682841d26f61bac8c3810f023a235c7cd8f9924f24e647d183f70da21e8c2ce9264850b3e3c0188217083a4dec8c3810f11ae50647d042178b86333c067cd65042d015e06780571b8505de8f5837880af00c41428057169e16f403f883d23d605dc06782e7051e0de68cb845904ae0a3c699809685cf0f54109803100fe210445091df093e2d3c2de807504ae0a3c8cb81a5046e073c229845f0cd60d1c17383eb1e8e508c08d83790ef61e2c29d8f6087d7095c10985a109390f56109803100fe20e489b91df093e2d3c2de81650a7e051c12b828f232e069411b81cf08be19ac1a383570cb20e1477e8ca125023d820bbc2850062015c03f883d23d63e3c067828f02ee07bc105821d1aa217448ff904a82ef033c1428057051e3e3c018807f107a47ac0bb91ff18c2412a0bbc147050a3e3c0678cff19f600c402b807f107e216c41e91eb0c1a0a941f58f4702360344af192a702ee00fc020832707aa44fa1f5c0cf050a015c1478f8f1a0233f412c85a120c60fac24186cf2496199c47d864d0bfa08ec1fb939923510fae018807f10821acc8ef849f1f1e418433d83eb0ef61e14704905909d653e422995b880af3e3c067805704263c9a2e8cd0119fa01dc0a38bad27323e5c82d810f09de21ba02bc0cf04aa3d1c12088e50ba222b402b45d1851e465c0d28459046e025c170801100a60144a9e8c8d2a81015e067828511ca09547a3824100ea0a3c2d080570ba212768cb81a523b6114c22f86690cd60a3411b816b03760c6c060849d039e16f49bd85e9821e3bf224ec2e105e20e141c3870d19d212746aa93888ba305a429f82551e8e09040189197034a19ac11b86590f9a4dec03e85bd0cea20e40e788bd070a0e1c5878b251eaa3da434f952480af090406782551e8e0a3c14288e500ea33c402a95450ba211f40d291db051a08dc0b580c107a6015c314862305960df40e745d18a7e069411b865905c24dec9cc85bd17bd0fae7c7803107d5168636c82c289d73e5c430810f25e50fae0a381651f2e03442cc810f02f246cc03e4285819e059a106c28f23fd059e03a8f12819f059c2758285019e3e3c106803100fe20ec46a88ad297237e2067c20d0062550c03a8cb7019e47d2151c3eb1aad0836120820d054649ec12a8253048201dc6fb8df90cce11b4ae08dd10a6b043c6b142a3841a09541298031196e36ec1478843054513ae0b38285088e00c427595431b9913ae7c78075006209546dd828f054620ec46a8489091e) (q (ReplayFast.packedGroup 6 0x7dc8a84a5989ce4f04ac24a51a2e24bc428e4a4d8216293240cc4f902622062526c25b1cc1289639882fa92af095c69e465d8cba0e1247fc83f0b2e5182478c4750f6e15fc25c8550837309740dc48e7822a00bca5948df80024762056c0ad2b05230646c9482915f39941ebc3d726d122a622c844d26a10f5e46083d6914311c4a4988658002505205cc0b90991204e2d58c0c82e712e40a4919f09de044447788f1108e230443280ec80cf096c147806702e601240498459232e3962033c25b00cd1ece6518c9f06391ea62408d228c3f00cc60d400b8b2e002a1a4c5c7120d087eae39164842300cc53a406780ce120446f406782e6398403381731cca353c7344067a636019c10893b102e60d2472c40678c3e087c033843702e64ec410893650f66461c46b828f0cc219f43d48c63290a319a30fc8df08fa012498d8c71002a16d614793348423084446f43f78b8e56b2108d3b102e60fdc1088e5902e64ec473085b502e64ec498d848108d61b5c30f88d511661eca2dac3f704224c6c4098241261a2be439685e10b6a22ba1fbc28f2636204c120847d086e0fda439d187083d21c62c885771d1920d62528e629027531c147891526364cd4208843712ad1eceada8e668df711c42378ee48c3f121430f95830b363b9a30fce951ab23a320f6d52f00e5061608e861e82e705cc37d818503da0fe410f8287851e2a0a0f3c15b03cd06160f690ab02161ecc0c28813050e07b49b28873049e3d3a143c031010622a48ea418582e61bec0f6821f0f6601240c2806b0092237c147808f050e06240c088ff21e61c0c37884b0830b00540c28241115d06160f680130ad200540248cc911be0a3c226845708b2023c11f84ff0e061bc43b784b106e6061429d419382ae064a3d9c17326361bee48a84368d87019441a45c1a35e04540908efe8ae3043c7824535806220ec459807d083a106c086887089831304af242cd823a336213bc11d1ed9086e48b86a0833f09cc36b819e8413170461a41ed8092042c14788df08b2120404781ed048222bc00a81a90412086c0f7867d232e11ac48a803100ee531c13b82cd0ae21b0c63c8bad0a6a3bd2361c5c718361bac7bd4571851e465c78580310b8e3c74ad68f10859b3c9c120823b068e093cada8f47116253e489b8f131ec63bf408780ee84ef0124085828f11be1164240808f03da090445780150352082410f821b04760d1c33e8f651e32120464d8f77175a560c78188d5021e211c0774209848208ec1e3867d232e0b34164806b067602d40b5831d29f21b0c36b8d11049e34c20f6c91502e610dc98d827711bd05ce147804902e622840f688e7011e056c0498459048215c49b2913d115e19f426480150356082403686ef0e8250940c481810bc243cc37d8a250b8e1eca512cd0119f21d4468346fb83da09040b980491142239c047809308b222bc00a806d0312060433e8209284a43cc2b886fb1a7e1d446bd48e7848201240378015115f237c14792068f672f345ec84d317c91bee6af8d5d041107b645081730ae2042ca6388df051e116433e81ed045a08244ab8ca283db05cc024828f011e055c46f845908ae11346649365114201cc03781ed0312060400a9335115d05ce14788a1227a042c02494c70126239c0b987b287ef01240478073059a0b241fb86d70d8505ce12080490126120422c808f227a06e433e87a9266a0f1c18d86ef0df600540b585e100de054c07b930d144a1b5c16385ab154629640b98ab087ef0124047807307ee0b223d9c48108b211aca178031149a29442cb8ab1090e47f42d388d5093e20ec03e810d02361ecc85c90472b6e42f2528c0e30482440482f90c521f608e42e385eb08222f82473ca51285e2284a6388e7045a255a473c8e714a301240498277890211ac0858276949b40948088fe32056407c2be95b6944b33541278cda92af0124049848108b244f4a63825d037219f43d48b5316d64c4c37786fb0e822dcc2f08b6f0d3e2da43078d8e91cf01240378015266902ee3d580ba91430a3c4509365043e01cc0248cc92292024c0478287089a115c22c8157030e06240c082c92552090436a88af8216242411f84ff0ede0dcc90988af163d2286147821f00e6452408580490126023c4738481016a1b5436c85ab01ba0c1c0b58459121208fc450835501ee2c7c47f921284ef3d9c78d82771ef11ea6024808f04ba06e497083c7002a510a3cdc79b0f51011e2c880469227164c8744911823a3d82484c25904711be637c91a291ff115c22690f324ee14e2473c049011e0b4405a955a893b12746dc48e5893e05d2457c8af022a04847e648af9f62045c85948a9894a3dc2450cf1b02363d3a101c20f04060c72439d06920e221cc94a4881883a106c438c5bd093e337a437c861126d21b6785824f1e1d219600491d890c312947b048498f3e168c5ad462188c61a4468d86210a7120ce018828290330d3ca8e48139e9e04847b847f59f1a32a23c8c27302e91d6e36a85f48ea732d471b85831c7d1c2e12e86948e0b00c40908d2b0dcd1bde2c7878903691b9e3c492c28cf7166c8fa466988da4fba332c27329b5196622f853a8c9b16f47c54645835208fa310c10d2919187e0878fcc8c3b06bc95345f58b7a31ea2f4d019022e3e42211d5fb08390e8eaf581b4873b) (ReplayFast.packedGroup 6 0x2a4e30a81b115250a9e0ed82a72331327e16f833306391c5e38b91c7276d306e2338c1a993b07cc0fd8f2c97331f7c5cc4b7b88c62dea3f7c3610fdd326e0b680f485cf0a7c173428b84ae0a2a5e5c26728952d2e2c88bca84d709aca6c4a9999e22a62548ca9116950bb639182ec96a7119c5a946658dae199264ac0112661096633382589923120468e4c8381f2338263fc477281d31f63b8846096ff11cc5bf4c7982ae448a639c5431e9531be01893dc98c70914a494c55a31a1a32621c6530911310601985c7084516de2e785b6986f09a434b43d59f7a014414b86cf1af20f5261acfbd00aa4d1a5f2c48317c930a67de8709280d309620282c8983709a4330808908c20054080823c97fb1fd434b4bf788da530a5f8c6bb238221d25f4c24123bd2f969af8667053e006c00e8461012a04049354be3834a1fd25f0c6b125e92f7e0168bdd88da47ea12cc2592b810dee12f837a8ce309243384bd98bd6194423a86a2879b1ad41e687cc97a70c845a74bcd802600640374bb797ba2f4a5d3c245049a41a25ccc7d70fba2eca5c0c2bb067207e2114c03104512bde5c08af6845308a4041441f80624bdc20f4b818b86171c75246b7907a461c94a40e98d6e07ac0744b7f897215d494a945f2b852dee3cf935c918345a44604b7384b6000a5b7c2691a352db668d85388f8311fc36286bf0f821b8a5b5c5bd0d212da613e9494842b11fc10a4b5384fa1e84a474b5188c64f922dcc049261107a60f485b90c0d203619e8727101a1d62549c7e515252d3e174940b03fd0bb619182ec92031cf42d78900816f2be436040b5816a02dc0484b4da4262b2456c84cf157d2d1614f9230960f010c23693d509110f2e04983cb0121156e78c8f6f023a399a2a9c55b0aa61182569c03703a20ccc1578e85013d2a8e231879f291d2a6623e8d08921b045c03e47b388da501205ec49b017a029233ed4132b7510c602a847d08610b8664f88cd0f66327c170936d0cfa30940168a5518a22d14a49847106be344a33ec03314aa2c8433e824105022a6460e8c5503e60d7c1588c6b2436243254cd49308e22a648bd835f15a52a661af8d26952f04cca774a9185c60b94209953e8f671ecc64f485d8cb6118ca0e47b394aa310c07c9365168a377464a4225844a01aa346c06700050c4654c8a9106b62a8a187c30f061a0c1418887b28cfb198433e460585c60b84120828f046d03e60b382a501f2000a1afc2e305c24d2a07ccb2501f10506018937b00fe043469d40f9990603e4236816718e60f6c171866105c208fc1408b452aae122207cc0f902ce31cc1ed82e30cc20b8411f8281168a2c6c62d811b10ba020207cc16718e60f6c5908661054a0c341828407163611f420982e105be2c1c5478a9722461a341af84610c0a148c07c8140968b09045904b3788865142592c26716430b8c17094549637295458d49ab87b626aa58dc16716270a9400143b18112114c1d84b0f83f6546a583c2e105be2bfe5478a9706c22aaa569cc3b03e6344a52ac2e305c2515a1fdc269047909b6136803904260fea529c83b116620dc976415388da054a0b3c16718fa233464f810b1885222e2cb888a919b0b8c2da416784b631f2067c2e305c2059a004c0291852043c00480ce91930a5c241865b0d961afa445d1f124891fbe38e891c8c0b0b8416f8a5514a60d6c52b45f384fa48422e4c0030b7f119c01a931e8b6f175460c43d380aa11f420983d32a4e4de2278c00728e9138e3a687ee80af500c08e8056875b059410641d782ca39520bed3070a7503a62db860480af163441f885b02f201060a3820c807f0104569803f08e2019c016805729e2399a01fc03f0083019c0858d9a807f2b4c07a803f00ce015c72f403f88e21944033802d00ae087c24488d5116610742e485bf188200b4238848911aa22cc20e88db122e075ca7388dd1f76235c46691eb11a6015430682a50b2e0344af184a100be001c020803f11160eb42718e6518de395407484f102fa23241938d0c89c7222c0eb84ed1192240c43485f303fa1a84196854709c50eb60bf8179064e0eb489f4819851e096440c4ad382163982462c02f27b921ce93f8d6090df0f7c3f5486d8baa2d4240ec22d2a4210440e8421b8436231210bc4570a7503d612d821701ea39823bfc3350efd19a60b28096845321cc41e40f581ea085c033805725fe3d9a10bc22900ce19a410b8d9e8cd318ec72b822981ea08a4033805725fe372a114c03108ea2074033805725fe3c6a07ac0f51e4e019c1148da10c763a02114c47500ce3c2c6dd81538062207207ac22902a603d403382178c76366a0a9ce5701eb00cc23a806700ae054c60d80f50b42093c6e58dc909821b546e282171b7d03d601980f482a7019c6dc806700ae00cc02192e90cd23c6c0a98f188cd300cc33440bb88c602ea0a9c2410daa21b414781b90b6a19840a98347003630b47798d551e2a21bc92246698cd201fa541c79f0d2129fe0338d9a949b12049d1481d8b2e2072461c475097256143db88c311e6152a114c25b045121be41c883d226e461c940841d028e16f40d380968eb715ec0a4854e845308a47898e61122221ba114ca4d14fe010c7b3875b25d208a47b2475b88c6398416d8a7526f61d6c7b24a7f80ce370a53ac02b14e929de139815294eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf041df8a5a80cb0214052838f089a02941c883930346019206cc451206901960428065014a0e4c5588ab901b219d42a18ae081b308dc06c8f7081bf19d47b840858e56029419a808480cb029419a80650e560216286875880cb01942a08237014a0e3c22681910b590196a7f80df1a760a1411b80d9014a0e3c1c8806900ca02142b5909b1d5e094c91c90348ad70cd405283f901b9150e26c8ac0850b02941c883930345037e19a80df014a34441f78187032215041c7839106fa0e4c03480650a86351468681031a26041c1424543814a0e3c6889553032208dc06c8391072611340d18451974e11422a0c0a5066a14361fe80dc88a33b741238e9e889b2a1454484d91501095e1228ddc846f34ec0528391072614dc774839107260df411b853908a60dea11bc45f06f507861028d0c820f2cac0f040d985be0cd4052839306fa0e441c780d91a26095c06e95ed0322061c1f7913907fa041c11b81e084af036468980a507260e3caf6839106fa4dfc0c8818707de0ff40838237050a07863a087470a82331c6c587fb0ad503660528393071e0364348837d057e33320dfc9111e25068e12b850c81b353fc0df80a5071e036477481a3006e074206cc0a507260e3c34881e11a560e44a778335062603641be8175089a1b2432d840f0d2e061c22881070a8615ac3fd86ef04ae3dd23fdc7fb103e039c52e87e314c9207e55087e315391fee53687e314e115ae5318a9f01ce29ba2a1c5431dfe095c6838a5d0fc6298a2a1cfd11f8e20cc73f444d814a0e4c1c7833503c20374a8086908633113c22e869683c302941c8833507260e3c348831301b206fc18c82df0da61b1c207818703c23434774817529fe3a1403784350eba0be437a86f1298a1f345a682379a6e150c6c1856c83c302941be936d014a0e4c1c7833506261a44369840f030e1b1c1c880d9037e3ba417c81750dea1bc439587cd01be019432585ff298a15ac5a641bf814a0e3c0f181e106fa08da06cc191101e103a052c0d9089a02940f181bf2a5d02968de80a482ab13644b440a5866a4dac05287fb01b22a7c19a8155089a0c4c203819101b2136454e47fb814a0cd40aa844d0626101c0c88d3108121f540c387fb0a261c6c1b18765123a24e4499892711260bdc39a834b103e13645949581165d207e0aa8335089a0c4c203818714dd0d2e1d9834a8ff70cd40aa844d0626101c0c88adb10ee02969008ac7066a05542268313080e06340c892010a6e2afc698833502aa113418984090faa101c0c380d9240214440528b2d173a0ecc07383630eca479444d893b05ee1c3c48e40a59a62144419a8155089a0c4c20487d5080e061c0c8831901b2480416f8711164e2cec30a881f06c63ccc0fa81fb20823864742803705ee1bd439a8afd17fe1fec052481fa4020cd440f8b9a96771f5428887112afe24944768a9b123b0d8c48e4b27964e2cec1d980e706c61d94650891c9a6354ac0aa844d066a0c4c203818d032248040e2c1c514b9347622a953894b7012404746ef94ba136452d41c5838a296a153c32d054d1136226815524021bbc2068191031a296c9a194be838b136453141bf837e071411b46ef85be1bbc18b922d1a21007e00f823e95d713e42994a738322359a3bfc4670d1d113619a8d3114e5085e2268216838315f491240a5821a1dfca9792db0a8602942e0808d0382009422a845b0ad929ce08686ef078234fc06c8a730206041c00f92b494e704343bf952f0b820ec601c83b084af043412b8d0694d7376c6d581151c311d367e5874d1fa121de26c8aea8a871134228856c8a8334742a18a730a8229aa2a2c8771e95150e2a1854515a11bbe19a86ee9a7f0cd41df86ef8dde0a1269ec3c102d5029619a80a49a770cd46984155866a037c19a82f70e6a0554a974d3183220372686c1a303a11bbe37782f68b8317046868e5c9a57202c48d4d2781ea3792691ce9301ea3a1a32cc4530cb12c5e58b8f469a3b2b74564854914d920463a087431021344e3a183c30509344619a80dc9a1f042c7a74d0d8b82395408c8e62814b0bdc37a80a49407008c11f40d981b254ba455c5130a22280a12bc5130a222afa06cc335077a22ac20381a504ae0362149c0530526023a685c76f28653426266895c9157061c19a83bd05ee1bbc14288ab0462340a286cd0714ba143452d4d0794ca2b1c2878ada9a07014c04748ab877a0cd417b86f10dde50cc39a81a505be22ac0108ad301bd22ae0c3818d066a0bdc1de86ef050a1bc4a1981051156037a06cc33505ee036439a9574979f10842f584b90c1202e45e74cff8ca6521267ec591023a2cda67dc785258509ee13d81d099f347049c54cf58cc2098c9b681a50d261a542ed85d30fea1dbc967870d0a021182674c02d1042496a672c46504ea553c00a92d899c300d40444cdba3521af266cc29107b10ec613083b099ab1dc43e54b37894a2cdc8fd4cad88c613cc3cf8b510a72127c6564ccf8906457a418d12310620242666c661047533163bb8ca882e711cc0b94cc397260d6c5d94cc18ab24e9265ac7070e021412524ca49196a409252cc47314b132e637887010bc532de2ae816a996b170c2e38fe2996306c4796422386260c1c1114cad821a24da655c15724cd02b601880ac994700a49604bf780862fda650d47b23c9) (ReplayFast.packedGroup 6 0x259a560c959157f104c21b4abd9aea0a9420a878f14ba21da55cc4131ebd1e6e6cb879a954330fc72888771c0d2a7e256895b153b12947ba415582aa55724f5c97f139e0d8c4f54a9b89024b7a4dec30b23c1159e1488566937704a40ab8bca869f0d3c133944c9273175c73342e5805a57ca051c2e5014654123f7c8010e2d1ec62c48bda8f1f3d4c1248f42803f007c0844019851e0062374cda10216380a33ac7d70ec250c2153c615054d06be0d786750e321854ac0892b124a23d447685cd0dd21e3a3b7c1a504be555236cc76f0f61027e4de87e51375012e025809e83ff0cac0ff940b05d90f1e3f791cf127103de07b83c70db12a560c692c495130ce4160840682a3039c0a84a83a71e025a175c3232af5053eabe82ea815f02bc0a74a818a263bfa390c72103622d3a538c0330e2529be319843683d71aec0f586c094db00bc127807e8c0f07a43038417004929a632d86c70d75299e3698a8294cb22b4996800294c70a4448445678cce49ac484889d0acd29862db8cce8cbb09e432e4a5f89ee1dac29d4a5d83c6541252ccc0918161f945d74a578b4655aa28ecb7b0da61472527d1f12a9524ee3e9881492670934a49451d90da4fca1fbc1f507ed086e2f5821b0a39249e33082672ac1247603a8f4e9223099c33091610b6e0e12479c8d5048214d246ccc1118261f945da48c38d96507a3bbc7030de21ddc96e468b8f421b4c34846818d021a2c23044518f5611422dbc4f508ae16da454c7a104ce523a448c261034a22443c0489b8f321a52449c02d2bbd219643295c890ef1e6413c83188f331e643d392ce836f00b40db484d83520a64970423b84d21984241829f25c208ec00d8023012e04041bd42f784d2119c330869700724ddc9b681a50f020e3417b47f7827205d2046c46501191f3601887ab2ac21a3c120884c8d571584a68469f83be1a7c48f4151876647940a886ab11311d1e0ed82ab03f900662b481570032023a398c3dd04860aca2afc3892be904fe015813e897f09744549160889b12642af850487d31fd434a437b8cc2119c23043338fee1f32177c13127f5026612680991e35078e335835106f502661248245048202647858f130cc246440188b210b7a01ecae495c5083a4dec8c388d7091211ac237822b03c60bbc2eb932d00aa44a481084bf08650bbe9968c7683c74db4a8281e306a2104c7fb422b99e233720f1c5d30bb64db4a828c1906a20d5437240998e8e090412488771e1e198403d82a5232206949b695071aaa04f404c81cf03aa00dc0f187a107062984a1591c314ce295c53187df1e3d078e0f18691074a0ce422686d30455026603d82410492093443b8f0f2a0e04f4779936d06a219848c883c51aaa2c8415282ef28520df418c86910132297c5328a570e320ab452781e304561b4c363863f0f9a298c533832907d102669b68347034a00dca228839226e3c5497d8c750132529217bc1d506661cc417b4891a5fa075243bc661070a3c3a2cec59d19590f2e1e5816a90e711b425c857d0a99217e2de9318903f1b4c9a747fb8f1624c21eac48307a91de648b8d5a8ce713a408b858900ee121c46a883b2542223c04086731a411d36018811709d251423a3c2451e151cd623f86c925a114a6a4f91708a3f14a428f4717867a1d5a37ec28f00051bbe38e836705d10cde395933c85f31cac19b82f88187030ca4446d9871a4f3a34eccd5237e1a5232cc27d02721eac5b64605827253ba2b5c4b9089211142be856b11e6152c34e94850bd34f8c212456b91b252122a1c57f11850e4e3288a58861f149425542e3887e2bc20e1c1c304822c840018605038509b602a847d1121070e0e1826d05c616d4187426d84da070c1c985430ad603d403a821104b631422b5c21119ed150e48a81c289b311f402a94c90c5210ca136c1c30726150c16f826d042613642b585e9285e0ae40e78be10c6610c22f4c07518b515ae0e1854304da0e4c26c82130db2194403382df08ea01d462f8c1d005a47742de81cf18da0ae470a93f918ca31644398d588a87070c033839304b619440858c1d231631a226cc03f1905125e3088cb087270d7c24b83931875125e1af8d6b03862c6c635925b107623544a189151a8d0e4e1af8d6b05c219b43464391967e217c3ed87e50fce30420e5c029189107263db8baa838b0f7415941c399120b840d1c66d0005041e192871682074ef479640a5952a0d6c55040858aca0f3c06087cf0e06132a032c55f10e90136a7f8d3b00ca02941c8837d07260cd4688818707de0ff48d081c90396021408180630099040e29b87350962105424b8d4c810b12b40528065010a34ec68883fd066a46840e181cb03920fbc0c3839106fa0e4c0d1804d09b20712026c2df00de2f340268e850206344c08344d980c613645348ac312b62b1455f8a9b01ce18cc01284d30e9a150c55e44d989b22b64aae8a9d15ae29b4267863301ce2b242a1874c89b3133426c8969159a009405e854389364b6c5dc4541882a113c29c84b28a1b1de496744518cb25582226c3bf057e103a1c7c14714b50a161e187ce846f0f0c3fb840e816f196c05b41e19aaa0a147314065a9fe02941c780651dd21cdc11b833505be078406e83ef22721bf425741e1806e0782142ce57022639520c2c1850bd1019669d806484a7)) (q (ReplayFast.packedGroup 6 0x4d0c1d28b0d083218dc31e8643144e074c50489c7134a06c42898f28883318349a1810d164212b41b5804d07a227e4313863f0c622ca43c287830a26270c503899f140a0c7cabd85af036210644414b299e92529c7314b0d821a2c842568abf16190e960868b21095a104c1d28437161b01343f389f313de27fc586869312e613444f843a5a686043459084ad06d60e942898a090c7a27ba1d2c10d16420f442098f571e920e941208c6f1ec12b860858f7089671cdc2594997821a116c227841515c1037605380b101ba06244cb4b2787561cfc18f82d70362076c15583c710fa21fc44488a7014e02c41f2899702da0f3c65b4b2188b6113c20a8a5d0a752c6e51b87e714352bf622d802102122874082498193021f943ef8a3e95c3248c29d4ad98e861da40e192ce957b10542554ab9882e1c9c31885dc839b008c00b81cd03a9038e040827101c628ac3f28a2881c718d40714aa193ea2a7e209863d086d1a4e20a84130d252a7600e84550122024c35a94ac93131ca425545e3882e1c9c2f14987809a116c2278415131214ec3f2898714bb1ca42584a3d89a2283a2a0c45b0e52150251ac45d0046226a178c45d08aa0efc1784a318046355a36fc6b50dbd287e2278017011128762ae91a893f70b1422e8023057e08e2377c41708261bba4dac37d047926ae31e8958934f105c20986b1224d266e4cd8a3f0fc2287a4cdc7e70fb62882410c82114761fa450f430f8e5e0c3a4c0ca3d0fb628ea4bcc40911370e0c1cb823c906f133c4ee48218fca1f9c50e479b92f21f944b84799899e277a3abc45d004607e420483bd047d1bbe35786028d27155c26145b18c22269221ec7430ed24b3a1e3c31f0ddd0e7e5c091811a390e2e14f8238813f027c4da427184e226a21c4c4170046005ca1e87270bc1073631c81cc8573117422791c50eae1c9c34741d183a228ca138c99b0fca269a0e8ca310fca2792081c9db13f61f944fe4081946e28d43f289e680ff28e43ed8a36809b07447c28a9f0062040c55c8081009a1174011801700fe1b547a182b9129a256404c82450716190431984c10b620e14836407f953e00c4040845d089e1a4c2de8821153e09c47a1810308ba020422786930bae1a54018954b00fe345c68c87990f1d09c601185b482070e2413881031b6a3bb455c8b071dad040e018839f1e86040c7c082b9078e1b8a15cc04d15721e3c15c93dd20290f1e1c49357038600c40e88ab9010210541e3831915421e645878d74878f4d5c01885bd083a22ec41b8289187e29747034103873e0744040804d08ba113c08190291b22364c88d889b0571040e1c4839f1e8600c455c808108ba113c08186930d2a16f420e88bb252220dca4d82890f1e30fc61e879882070e241cf8f4303a22ae40408e510206072c93d911e873f0f1c1cf89f8878f0e7c0e88ab9009a0f1c88d86cb01ea44721e3c4130712074455c8417078e1b2c30189f70bd644145838e52878f440c5838e50873f104c1c4843c83a30e7c08581d0873f074404082710046005c1cf85bd0b86172c77691431d510e7e13883891b6a00b420e88bb106e09c455c83891b6a00b40268c611d29074655c838904e201341cf8e951b6a00b40e885bd2b3210720e8c271073e2ae47a183891b6a4ef47548043005a0204011801703a207bc02e91eb11ae250c76b439f9e860934040894c8713104c1c48f5e85731e3c7a18081009a0ae47a9438987123daa1c5cd71048a09348318abd22050e2654f80310102013407c846d23f6019c7a1894d013209343c794b90b2e23548fe883b1166127ca22841d021a16f47ba808108b6113c20b84150a7605d43cd42b9881a26aa13dc415082625a426f84d3128a53144ae41b58046005c00e80212ab902061388e6d0102116c2278021036a2fa424f838b153a2fa20dacf090482526c41e91872aee09ec0878081036a0d644a3895b073e0e6c1ca838912d625444aa89530e360c7c1e341b584e20134283813d153a2602040c04d1ed609042098a9f010231bc80440819ed62a7c7a98241023606d47a18f5307b6046c040883f10b6210490d801d08aa0acc1408097028e165c93a41b58482019c15c8081107a461c018841d021606d215cc01d08aa0ae404941b58b7a020441d88d5107e45a422e844f08262b642c884c1036a4c548724ad9809a03e4570863b187e2b62570c45d082e11542098d4b21ca4c9c8694ad988ba105c22a8e51264e38fa54fce6d04e309c47b549a38e6e0bea081c0e308263d0c113810315b22a7c4d14ad983f607d470341039c9a4384081911a953f341454f427b809a3c7a138c27b1e86113c00b801d08aa024c0448b05056e08c4138895512a63d4c1ae835b12d628944a8427b854a000c0268ad904f616fc6f9427b809a104c56c900908da122446b91eb005a2c1c021915300ba40a47f381ef04f52b6e0a3879495b30a94001804d054a2b642068f5307b6255256cc0172a152b1622780172a7509ee01180170bae09ea561c5bd2bbd21de2eb8876953f171c83d404d809a3d0c00e84552295013600b804d24be2a7a026ce6d009a01a6209843912b101365608959009a25a431e8966809b25645608ac300d2252c20a8413298a257406a860d15b22b1412482ad236a2554026895095b30914562c4cf23bd2b0e00b801d2a9a) (q (ReplayFast.packedGroup 6 0xfbc1ac818f0042038c0c8818b067a1d0400e8693018a0c740ec80d912a64d0c05440d988ba008c1bf829b079102a6010845b020a02a44c6897d1386039c54040a985b2008422d810501b2037c2898975132602a450040df9dfe039c4a440d985b225ec4b7898301530ecc19180a905d61cfc8a04087831e008400b844f010e116c0c581050ae617040b840cd829e029c22d841508aa104c06c8315061a0f0c1e083bd019a0fbc51089d9133215b439584cb139a28541b08c7281b3053c19e85d102b2053c19e840901be03640a7837f02b2029c22e8023047e099c3ae86df13fd03660a78159143e078418c80a708ba116c2278023047a04941c08103039a14e44c58a211366273451685110366036206fc159029e0cf4204845d08b6113c0118109047a0e0429c845d004626d422e844f0d2a053c0e685e30a8226bc4c28a271156037a084c159029e0cf4204845b089e0dfc1ca85390a8207e40da81870042116c0848a1b13aa074c4c241878e82005c00e818728ce190c03541f9867a1c5c15c8727130a289c4558f6f0b863dc20e9ca09237226520dac413087227e20acc0a713f628e41f8814f067a056434c833282b3117451882b71406029c4fd8a3907f2053c22d8023002e007422a8021082622748d483c902b216cc6ab81050582063403589f90c5a10ea0a8c07f12a9053e03f814f12a9048e03f898f139e1d944bf89eb0696039c44c884b0246141c28984ad13b9053e02689690fc6029c0118017003a0084aae804d0fc605c4086816d08b600840c58191020a259c4a4896d128a05440a7895282a302a41e1896705b21d941b183b30696054444b853f10562adca1386b512c6077c4a74171836a063c4a3414f82062272092c3bd06620df4204410388ba008c3ba837f079a08e2053c0a712d601343eb896881bb053c1a540cd88ba116c18b83bd0a1902ae20a8922814f01340118017012e029c05580e314124d0c06e89cb0e4645fc406860d019a27f206ec04d014e02ac0718a090e36025c011801722fe203430689f9019b2c0c31681d3009a28dc3da845508ba1aec39d8761138e289c4d28a2f05ae0c840d885af03ba0334aaf8a0f092620a443e88f905d21e1c2e640cd938e0c8416b873b12ee0bb40ff8f3110fa1ee40668888815728dc3ec8a1a814f025c3ae89fd03c22a8404b875d014e038c4f740a7809a1f6404b833d0e76105420989f322fe1834313863f13ee26740ee934313820b5c19081b1015627c4263955f1982029c4b9899105da0eec8a040ab83620c840ee804d0fb227cc38c8761092602ac413886b09a20ba40fe897306b20a9453940ab8b5e1cec48286ed0d3e0b5c16c89b71382274415f837d03f1025e03f89e7153e276a03fc04d012e1ed43ed898100fe2a7c4fe409787a2013404b8a3f01ba020451d8125145602ac306860f0dde0742055c097147e013406e882107a228ec19481251456040c3498a130102105420980ab0d6a05c404f890510d6133c21b8a0d0c82248c13889cb03621d1a055c097147e013406e882107a228ec19481251456040c3498a130102105420983c913ae133c21c8437141a016431486411246074413880ab139505c6040869b0d6a1abc04f81d103be247a092c04d07a2037408180dd009a0f44040841314dd037604b80dd13fa18dc55f40dd812e037451b40e3882a297206ec09701ba18f44fe40dd812e28fc06e8a33123627f458189cb1456008c00b89a903a6125a06ec6270ddd02ae30881dd06b61c8204bc04d0fce049404b80ab13362c6c1e686f123c6097a055c09701ba04940b880e305522a7c4d389ff0d260f34378875f0eea56bc8f1899d13de27d44b989f113a227dc19381dd0e3602ac39f849305b20ea4a6642a981c6013420b841300fe282451386930d721c6c4fc8a0f145e2c0c39f84930b6216bc4d29343138e0b5c0d883c710fa220c41488f50efa1732071c04d0e4e56bc0f0807f141225dc3498a3c812f0374092804d012e0aa40b882ab01c601fc54f89fe81c7117422a84130d262874a5680e30ebe0cfc18f830903c21afa19fc455157e2a7c316958a863f1a6c4fc899d13de27d44f889d10d5e1c6c24982d9120227da155cb0313fe038c37891e313f10aa602687e70551097e155825e8553266c58d9579063e097e1548a1703c3078412f431f809a2c6c155c63d13e50aa62de89a10046005c48d86ef03a6271424b8a1882e310543948171130e12aa12fc6390c620e2204bc01d08aa025a0f0c687157105c620a85271311049602687e512d1038e1e7958881bb01341e88413074a037407184370205037602687e5095a03744cb89c881bb0434026882113022bf41e8808106d61f9420b841508260b5c18f957b10fa04943cd91d7142212c439f86f10e660f34514809f07562c9c138862b067e074406e81df111104961b5831f2af621fc4538885109601342568507093e26041e88081082a05c409284b10de20f3404f83ab07ca0aa48ef40e3821a0134410898115fa1d0c1e8808103860dac3f2845b089e14ec50585131e922b1473181e101c63ca443b8f7100ea3ce4126825f1361038e73184131eae01341e880810fca038c7b886d51e7222dc7b040e3835a01344c083d1010219b403a85cb1e7228a407182ab19720f3404f43a5821a008c00b8b21095a) (ReplayFast.packedGroup 6 0x333c0c885b70de617dca4385ba856f378c1278c6e8557005c42e42a98b8e0a9e1278124854700cc5ee429b9fda20cc74142158da20852112c0332bbd05ae662823c816b005ca8b84832776012401a931d0e12463442e816b06160c6c05a81eb044909ee273857711821462119c01708ca338424084f304664a92138c281071d097e01983f6847f12942c494508473080411bc5bf0d1908060e98db8812b1b4c98c4051852e120c04a8fbd00362bcc333823f00a21b3c892817705460b443ba816518520a120fecfbd003619245f241f98cc20fa20f5c0170cb6119c66786c7090621740c885b70bee1dfc98c8cf914d107963a28ce683c33ef400884830d9e0f54044845328ed076e0f485b483b322fc52988c683a733bc7884187830e3c720e8d3991505073623695df0e26250c583867d2a3616bc38f88d703ba47ac433832b293906d6aef87130e3e17c20d7c09927b9064600b865b0906118c5309326831f17d4aef418b8132524a0c4c5d705ed061e07a8f1082e3019c6938df082df0d64654415983ca18948c24155802e12fa0a0c79f08c6188412083730282054622f885e829f0264a4d4123894a3ce2084d3e124f1041e00b83c910ba46a2082c01710ea31f43e7410388da52f2073c1f51b75038e27c801e816321140c48a5a810f021c32885c5114240ca043d03b118a4252040cc9d213e07ec0fb903680ff0ff440d406980663962026c1111e01008e6918ed519363afa010d3c3231245aa00ecd2f0da632e200bc967010e007400b8958803b040c010401792ce104c21b8017003a10e4aa6955f004500864b38021009a01a43ff8104804725a44ad84cf12b90086010807f12aa008c4af407f80d21c944af802112aa01a43f0896715b225b2011c7e912d10086058806900fe256c3978081002e008c00e8021157a1494aae80e701c60c1c3ab40e78046008400b801d01ce01a2071c0b100d201fc4ad872f010201342048305067a10f44b487dd12d902c651a8068810301a4040880512cd0206152806902ce0204397843d12da02c4071895e820701a420a830e81c701a420a830f0103256c03fc023002e0074010807f010255744b380690ed21d0c20b841503861c34392827a810301a403f87fd12ba259c04384cf12d101fe4b6896700d2105c03f872d0d0a1774319895880ff0204058895f010e25a403f841312c2256430a8103129e041c34f80e312c5041e081894f010e25a403f896100d2241443582a709ba25344a282c5072e29ca081c081010e25a415f83bf029e13744a240b1809a01a43ee896912ce26ac058408180d2008c00b801d0042201c400815480ff252c03f808112cd039e403880101cd020603482c7100a256432086e080ff252c034845d082e008c209807f0c56201444d839e80ff252c22e84550102042403f86ba81030bc4040833900d2117401187f312f1020622e841708aa104c16382bb0d7e473403fc62f12b101a64b5807f0206005c00e806900d601bc02c89672abe041c04088091016048c31e95690bbe1c3c0ac8d091342285c4e289e103ba18440d8815082b3040c00b801d00d201ac0378967010218f4aac895a82a30d9c5e94081810225a2083c9670206005c00e806900de258c20980e38c5210da040c081020601a40118021002e0074aae806b2abe134c4ae40818206005c00e806900fe01bc4b38413101e29bc21b860d0c5202040a8895500fe1f544b587112afe24ac434832d0206005c00e806900d601644b382ad12c2258c4a68107152650fc4a38951035a0e6ca9740818206252c4b5871100fe1f540348059065a55fc495892d10d246b410081dd0102279451180e3035e274c11889ac820f0dac3ea87110e9e249447684150ff225b433a895b020e248c4a841518206252a0a7c19122890496018939e82471c9c00b801d00de01ac31b85de8213117400b801d08aa008420981eb0c0e1aea081c96702062b02082c023002e007401080e6820719044ac40e784f65572071c3a906ba0f9a04fc077013d037e330834e81bb04dc52b40af876e02ba06cc27d0fed03362339594818b00c420e40b18e4a1fba055c4990d5502a600a93cc814f0b7c569406380c61b0a04fc46d1ac500fe0b6803e812f11dc276407f92d6013403f80970046005c00e802112d21f8caae4097814e25b454e896680ff01fc043ca9f12b101fe03f833d010e029c04b840b078628e204bc07f067a021c053845d00461d643788a39078608dc53183328103076c0ee89b880ff025c026807f010e27a43f189e10b5601fc02689e90fc6278405489bf064a0b5c05389ed0aae15744ef898f0102273c3b2836101550206058807f13d21ce40268081014e27b420b84150eea46741e483cd0d361abc04f81d1076e077c18189032872133c4f1873313b902ae03f80a713da01344f487e313c2155c4ef855d015613ac41b40ab80fe263c4f480a9137e0c9438e80dd12fd02a603f934313d202a44ef80ab106d02a620a8417014e01fc4f680c5233a4d0c4f4804d0fc62784054897f0826155c0428bb9131e048c0b78970818b01fc043934313d201343f189e10152116c22787370a7616b2054c07f014e27b405489dd13d21a4c3cc40a9882a149c259408782a2053c22d844f067a0334071818f0a76021c06285d101510316053896c8153)))) (q (q (ReplayFast.packedGroup 6 0x109402e444f871a157a212cb0718aa3712066c25b0816315421083d5063e11b49f588d5116601ec02e8425282a000420e85bd0f1a16442058db7019a000a212c40b18aa01ec21083d500ba102c18f846d27d61e345218dcc8817102c03d842107aa0174306846d0849102e03d842107aa017418f846d27d623543c688b32b6a36ec01a868d08ce542c94343d587aa102a21ec0671b75102e21e840b231a3dc221ec40b08da565c8c68c551b9510a60d281f8882f4634001440b84b610a4205804308da3ca420b8f3888532f7c205c421081610a425680670872129455644299ee24ec46e2440b8b92102a212cf290833310c7b7440b8816000a20bd153105e20b48f588b3117a235ca7393af123110563cf88110a39104e3698a8688172a5c28a846708da36ec01995df0b7a0fde134866101522ff21f4c2690cc202a41f443ef8522336444e86bc878f520c46988bd08da0f1a1f3d58d29050f9627e82c0836b00b433e951b03e606d21ecc4810cd106260c48465160906260c4800280bb0a8c532805c81e703cc72e43c791be47ea1dfc3c700050d2e01686ea836b00b4236951b03ba06d202ec31f07b20d2c15183bf0cda0eac2c881ad2bca000c34688d511a6235c1528db3116622f48f5805c87b30a8c1df8e62872f047ca9b434b863e18ec15183bf072e399cad8834a877f0efc1eac25b03450c960338e3c819b4a849bb810d064a13a432785190ef603321dfc31f18aa0efc31d8dc8877f0c7c31d8189072d0a8e18f82a3016a0efc00343cd828e1ed42a843c989060b7a0c8c48303210efea5c88d511664574733863b01f20ef61df83bc878f0a9402e43bf89061a340c8c65b0d8e51dc0c843bd9b62307c0c84007863e02d4003935b29710eee43682c48753118c9c28da281bf13e406f413f89f20b12003c31f054602d4003813f019639ac05a831f0b2e03d41d485bd054619840f58e67012a16ac20683a515490e3e2de81ea867f166c2c28ee683d71984133838481bf04c406f413f8c7613cc24082c5072d032e1d58eee800f11b47528ea718a6313c1818ea1251212e45f388d30002001c45e84250bda577c3898097094e128498740b5854604fc18f80b5019619b4346833f063d02d618f81eb0c7602d41c78f7c816b07ac31d80b5000507ae07c81eb01f207845b941eb83d6000a1dbc65b262d0e6e64a8fbc871f4ec46e440b581f202d46e441eb8cb61b1c0f5848328ed04fe09f831f071e19b41d5438f81963cc209fc2a3071e0e6c09f8396876733846e543ab81ea000a1cdc38f1e5d0e5e346834f00050e3e232831f0cc209a41cd838f0f3e207c34a86d70b2e0eac9f38396844b11b411243ab8b7e372209fc13f063d0e3e18f863b06060e3a1cdc63b07350ea601995db29710e9619c8f4307be3cca1cfc001084e12e4795439b88ca33846dd4397a2a63cf21c7c38f0b3616142df8e46871f00cc134866108ca246446a88db1166233c199841d0b7a1a5c3bd838f1b9a0e5c12d8f431c223ccc3db886e872f371c6268dce871f09a42328ce08713094c544437f8ef64aba199c7ab04fa2da409c802711010a8e151833286fb13743f642d785ae3d2a199c68d06650dee14b81e486a300f456d4333863e0cccaf288d5116618ec6dd91651b950d3e07a8e4e80bb010c0168bf72b760174494841c86670c7c19994b911aa22cc31d91651c750a8e1518067063e0dec151834f06a20a8c36a837b069e11b418f95e508720df46228da0869f0c7c1a786d508ce11b418f95e508720df46dd85f506fd0df646b91eb008600b492e837c86ff579401995da86f70a8c1bd93b11cc50df646a88d3116622f420e864d08510dee18f863b1b890cb623f82d106590786233827503c230d21b5c5bd06450d6e0a3931c86a33cb409f8dae869f3cb409f8dc88647119c330915a85470c8c18f834f0546579446988bd11aa4a842c8846d23f61294000851723b23bd49d98f2a869f11b42df8e9f106a29c2191c323063d0d2e21c831f0696164455885ad0da62ad21a5c63b1b550c8e2368323188a0cfe31d8dba86470ccca5c88d723d60c8c6e2433987b622d2199c63b1bf90cb623f947722ae0b02195d39523350ca63d086d30d290c9e08f81131ba90c9603c93d88647454c79c43219d5e3a7c8a98daa863f05c4788423d84ba2a8a025c3510479005e00b804a8637005c54d4319802e244218bc0170d010c3e00b8a5e861b005c28f40c3802e030a184c01706f50c1e00b8cce860b005c60d4303802e2932178c0170aa5029e00b80a680c7005c03142ed802e3612175c01727450ba600b94f285bf005c94242d7802e4552168c0170ed50b1e00b941c858b005c8b042c1802e118215cc0172241009600b8024849b005c13388a90cb6120c667829f2a6a0f649708351035607a438686c509f60412100c0170cb601242418ccf053e1e54080926b03d21afc36286c9079e158c082417182e20ae40858171057231bc1268f0c82e305c40338200835f2d2c80e41719e360ae411c8171035e0aee3d582b7856e090463742b78a6a23544a141d396d64dea0d7c031035e0a6a0b8c2b705720aec45681d302e10aee01881af1e190ae611c8e56856f0ae411c81d31cae3c2c03382b6857308e472b8f0b00624f740d7824f1e6507b6a8981ec8323005c363865b08c6) (ReplayFast.packedGroup 6 0x199c14f83d4810f131c05c842109aa37d481a903d2832505404383d711aa00045db9037107601f49b2924101660c7a26ac4c71e6202e4263846d282a000449984d38d1a380a266c241017d12ae2be84b90955131e3f880b8884f16f406243a9852233641968cda854707a435f41cd882216d20dad20b1f7a44d4384848302ae006c2b340b9839a108405c82a316fa06d20e6c0b9000e39946bf81cc844b169456b41cd800e073405c8e58839b02e424b80b9036a0734003846d006614246d882a5044a47ec6d54225800e08942de83a8859f1b54117c25d059d073603381b4831f118c0c740b9836a0a9408580b9045e00c40e6422f81723cb40da80670216380c36a8421295102e6018846d0172010c0ec85ef084e246426a84cd230502e6018846d23f606d40858067054a059c21080b9063e03d4a5c85a111aa093c41d94452996131a05cc1b500ce108421c803108da47ec08580b9293629b4120822f09ba38e2117c1b500ce042c00c8db7045e392415d8e1c845f108421c80b92936090408584d3054a059c61c932f0dfa393c9fc822f1c8502e62368421107220f441d88bd230e235491e8919099a136c9d78aaf148a00f49fb80b8898f36dc26384ed1c7a09641f944ed9b96064415d8e1e89d73df415d8f4c89bb134c71d432188da3ca47918673104a3bd212ac2550641134e36a82ce86432df41908f4a898f38747248a771b6d0ef60ac8690877709cca2c432187f2198c143420b8902082c10e81d085af01c499742cf837216d4147801b059e024c04783f915f2055c9b342ad87764e9a117c46d0afa15ac37f8486836b06d41cf81b51e4208bc0da82ad0ea23ce2156c46d056e1eac3cf8f331e86093c2ca91f4845f06d47c78f3e836b0ab40b9822f00664f24156800708da06d44a188d723d60ef419080071b6236bc16b8db2897f47ec76f43bd877a08bc21082ad05464d94024800726be3b941e38ede877b08bc9e481b5055a001c1de93611dd50ef600393c905c20ef4735422f80660ab411285bd000608bc120824308420a8c2368713098e127c0038e5d026e05d2117c007055a000c236848911ae47ac0198421054612fc1178321a3f60c82117d591000e36bc236848911a622f446d88cf243600cc389849f044a16f421084b3060607ac6da8dad1b4a1edc2c183dd056a1fb40f787490872192c267822e897f0ab425f8033098f11b43898007106912fe00382ad000610841518e6708da00cc389849f044a16f400384b3097e131c0f58e5c898f4d94236848911a6232c46d921b000e1cc41408a5b028e23c473244bf800e39b2259c6d310910ab6236803123f60ab425984bf116e11b40188933036a37f225fc8b709660ab46378249048211b40188933013e57140da8713021a16f46fb88e51c0512ce2368031055a12cc45b91fb26c241aa25ad06d0d164102259c2ad116e3cb43468463056e1eac63795c5048209242de930320910ab6236803100ee1224a49809f2b8a1c4c120824504920ab4001800f096a12cc2f78dfc89671c7c2368bdf0946143c2858c27096512d623680310e26127cae285bd013e04340ba85ef1bed0ab623680312926091479682ad08da47ec79444b3913e4fb2156c46d0062524c346848911b6233c389849f2b8a16f404f810d0492090434d82b714ce05d43bd878f06064e9c7a591bf0b061edc3f582ad14f6190455d44b1897215f42558eed0dc21edc56584b515d112ae2d1879f1592125426184f50a65125e0038e6688c3001c735445d8ad611b42c4848711a633cc5f34455853a105e0ae8a5a876700bc631439f800e396a16bc66d05c206420b9c0071cb1039e32d8734816b366c003c00702e604bc05a4007800e3ebc0b9400785ae039c0b980b5025e01ec210800326ee145418f8461000d039e0b980b52a2e05cc05a812f08ca4a5c16b8173016a04bc27c846500f610845898515000e183411380e70dc21e7c29c853b18ae15cc24f848f11a622f423687f1073e1c4a073c4210c1a10ec0738b4685af05cc05a84f908ca0f220c4c0fb004905ce12d841703121fc40b941899e5205cc0c480b508da108428a831f0ca64faa0c4c237016a11b42108515063e4fac3c68dba82e701ec210805d0a2a02d2066c12d05ad02d60668465016a2c140b940b5816a0ecc0c493811de90ece0b980b5019a11949d68db6831305cc066846500f6108477d82a282e70ecc77b80b584b605cc22a83b3019a02d45218f41282e062205ac16d00f6108405a93811e4105ce12d81728313062479e417388aa0ecc06684651b7a35cc09c8f330b2e05cc1198f3a88ab108418f80cd026a115433684651d72000a22ac25b07663cfc8c6845507660334230845c8927171c37544619e4200cc30f85c71e821bac1558f3a88bb033422a845d08ca05b4210807b160a0a8a22ec45502da108403d841705451156210831f019a04d41d9846508aa3ae479f445b827235ca073c1fb01cd0ece1d982a503450ece1d9918d16250ece1d9845b084201ec58380b48767116c066846508ba09848c683b288bb0a9403d846d084202d42e48c431b751156066894323ee11520fcc6612ac207e222ad375002a009c134866108a9116e15280032b42033222ac88106661fd2212c7a10dc1102e2c8831e87ab1f0479540cd819a102c03d842107aa)) (q (ReplayFast.packedGroup 6 0x32e97f808680b733bc02d8001000e11b4ad48e0f0196386202dc1a300b60a7467780071b890a760438001000e045c5ef829c859b1d44000429d9b96075ea838db680b70004a22883d23d620e445e8007126e00c42368061127a3712003c0670346019c0018067010e56c4003805b0d36000401882b70f3e1b8463780b52b910626ae280b58482027e2de93a6800f027c04380b52b62000404380070ab6221c7b78117111a3c0a05ac09f00b600040438421282a00f405a831f03124fdc1eb8f6c831311b41e340b582da0b34a838d54813f027c000405b80ce016a053c11d1ee5017608e811b2169016e00180872b62016c00182e10002021c210846305760adc3cf805d014e34948528f331e8612f424183070cb60c7c206830d0a460e9408d8b18814f000415d82e1010e10840c480b5063e31bc12480a68313000485d80cb849231ba05ac001056e1e7c000846d09d63e04124867a80bb01749b08f4080bb000415b879f0ef60aec043846d0842250c64095c511b60904124878f0b7a233c02e831f2b56029e64284bc80bb0e942cd84e280b70b84210805b063e4d843468087006e00042368421009231c417e820500ba42746c08c81241a57141208249012216f498690b5084a34da02ec001010e11b4640809f2b8a090408b85bd034a464c14e803703aa329c0538f0680b7000c05c800109823dca000c45d000219b41d7805b02da021c0d6800708da0eac0018ee508221614ac18e73077d00061d7800700b6117421e83af000e016c0b680cb00020f9431d80b48003001c4a188d3117a0624000805d1dc656146d7405d9286234c45e8007160e4d6425c8dac80030124043803700ba001c02d83af084210dc0eb879f031212ac0f5800083af05b419f85ab0dc22f6a0c4c3af08c100064a188d51166017402d8087000e399c73294150b0a075c00081a526da098c72a8189110112ae04380070b7a219449c449788c6574a22ec45d0cda0ebc02d8007087a000a22ec3af00ba016c0b680070606032a21ec16d0c7610421dfc8d511a6235c45988bd23d60efa1d7c087115a02e4001439f855639920ebc14911ba3eec72d93ab1cb903ce27a950480bf09e41c2405d800e398c079805b084205b402e846d27d6234c45e94df0c1a016421f88d723d616441cf85a70f52034402f8a450c2614f2079c05b02da001c0798411075e108402d816d00ba001c6cd81d7115e39aa0ebc05b08da4fac46d8917000e39a47358bd90f7e0a040eb85b8875f0ebc02d816d0b4e001c210805d0b22183421b84ad106a2f02208c0f502a50ebe0038e5b000e108402d816d00ba14fc33685910c1a10dc256883517862f043708809101e1fe440187d5178a2e8c5e48bc70e960f6c1d78761127d0e7e21f8ab081e7001c53f80b9073e11b402d93eb11aa479c9508591010e001c734866f01e50fc6456808680b70fc404388ad00b50ede23186c9076d0fc6001805b01734cb4043405b800e39ac210831f0172016c04382138426255a02dc05b000502e602d8421063e000c24b8067000e5054a0b803d1b624fdc05c8dac87cb56c404343c7a82a00048fd405b99de016a190c65f07c9016e210831f010e0c841e395b100b50f562d186d3012a105422c818124cd016e1e3806726ca016c231800708423bac2588ee2878f016c0038db3078e0c0c6d643c7800e021c6d792e7084224e429f84b90afa15ac24783c711b61de46da43c78b461b4c25984951801016e00383c700b602d21e3c087016a0f1cad8800708ba3baa1e3c0071cc50c86210831f010e001c30683c706420fc49b283d51dca17ac21b8ab287e3001c2368db31b5a17ac7e49419096e17a2190c3c70c1a108418f8087000e0c84033804907aa0bf41f885eb08221b8477891e9225d104629f8463084212aa1f8c31f15c61b842d1857d15a90f1e210831f000e0f1c02d80071b6636b4a0a803d27ed0f1e00383c707ae3b7a1eac04905fa00dca90881d0c0610441168279205d0c8600383d71b6505ce27c8e70810f131c043817284ab006c1c5415380ce36ca05cc94311a622f446d891708da17ac328941526b21a842a384f0810f02e404393df048200a45879417098e10840a987b3063e3cc412a8d7f06424f5c7904321817e40da12ac4c7010e22940a984210f660c7c090850704aa0c847974255810e00a426380b927be2c3c21081530f660c7c6bf903704aa41c20a9c087005202e458788a502ce04342109417098e0f540a9831f07e210f49eb82ab206910f600183f10842021c05c84c700522c3c4528167282e04341ea815327ae0c7a1f8c421010e11b405c84c727be00a458788a502ce505c08683d502a60c7c6bf8241206e02fc56f907087ab1084835903d1a2a054c6bf831f20e6167c0af848127ea0a4c1f883ff19d5021e263843d010d0d46231865b0d960a4412e8c7b25c2230c551872d03d206ac1d441039c0a4d9483940878ea2021a059c1151e95021e26380870166040c9b08dfc8207118c26380b90c1a10844a188d311960c1c15584e5020637fc15d820082072f9c1a888728167021c26380b9084202cc8358dfd283250541eb88d50002419441d807d26ca0d1418f40b3898e0c0c79580b9098e0f5c7984087898e021c3468df4810f021c26384d30172131c306846d126600040818be70bce) (q (ReplayFast.packedGroup 6 0x7cc12283b91215076e02182f11c15039e017866d05c2010c32d86cb07e2076c07381a7063e1644a00811d107e20ec9bd916911aa09741a740e7852e1b2c86a80e727ae163c18f9401023a20fc41d937b22d2235437b83ef069d104613994dc87e300bc2378577282247cc266831e83b7232430681da81cf435407390e087df09cc85643e9a516532a1f2cd7d063d0f2e1e58090869300bc1a4438d88f608f611e817685a3119c13e85f30cb644cc23d828d11c21a5c168838d0a0a126421986b119990f1e04c8ddc878700cc1d543bf88de50421dec03309250ebe6719444875757c497743a9a10e00cc37543a38b36161486d436b87b6400a1a7c5bd07450cb60218f3485cf062479342dda6ae3cda16ac5c72bb603c2161c38f2bbd0af679082491e450a9e2e38115054d0a26090941a849b00ccafb41778d96097466c91a902ed07a60ec9031049240fa0ecc24f048a3cca0dfc0431cbd06262e381248267125426184f50a75012e133804a819f119c13480bf024e022a05fc46707d1010e0c488ad03120a940b3842100860d4405f40438086119c0c4827511861b2c982872d054a059c32d85cf065a4ec400084210872033c6168b530266169c256921310c22f02067c1bf0086119c0c4827511861b2c982872d054a059c32d85cf065a033c2d380011e8e4ec4210843905f612b406d886116ce2f045c68aef06ca2e8c8a784df178906fe021818908424dcc09380b6819f010c233818904ea230c36593050e5a0a940b3865b0b9e10845518ce506d5010e0c488ad03d2062406782590312196c36580cf185a02fc13982a502ce093414b84831192019c0f293d10bfa07640c4865b0d9630b40df8042849b062432d86cb019e30b405f82a502ce069a0ecc7c9041653740e841bf8f6a09cc0008031034620e441e88cb23d6461c0df8d5103de031416585bd07860b5434841bf85ba37646f3824d1c5906a63658483052e4f4413981b9069e0b0c8d440438002416471581d90085033e0df80bf019e06241528167035207c60b2825d05cd06a6365829104ba4cd40f28cd9003606a447d879523522eb410e82bc8087062400090e91c5611cc021929d119106fe2318289019f062421080cf016e02fa0d3c48328ee4cba05bc6cb052209741f78cd9113a05dc05b81bf034d033e0c482a502ce10841a881890842118c365865b18f6033c14881f104ba17542e7815511860dae66c83a9052206fe6858159059506260c4918d037d0d6e2ed870c8403069413187f50d2106fe0df81e8831308040c442558cb64d7c1338254869f120c32d829f11f6099c35f953505aa0ef219fc31b23924c0a144c4f9060d08060df800104020b1c7564201837e080414482c78cb60a7c9a2823a8513118c000865b1d3a36a462f802b03220b1c7688ecf051211cc41688bd29be179c186c4830cb60a7c36286bf0d92041c17483cf0d5908060df85bf0002108462f81910906118c32d8201053e099c45481eb2a6a213417491850d8907e609a846304d24dd400a81f885bf045477e42bb8f5614d445f41f18d8e115ca3c86c708c6196c16f86bf10da4ea20dfd361057600046e18043266e00040df8189000207c47b2800111464c944178241049214d43d58f4683e3010c23180010cb619b434d860d0d8e1f347a3824929364c8467491df107220f40f8871f117a47ac2f8949d09a210aa0dfd32d1bf506260008f61031200040df8dc300023cdc991932d1e4d06fe0008f37031206fc79382f18d6e552a0dfd5b1017d06260df936103d202fc36380011e6e370c0008f2703e6010c1b581888547472419141bf817e00049e28e60817f000405f8f6083472434a008ef2826704cc9b940bf80023d9433681a3000202fc7a38121037e00c403e883d230e56d479341bf854622b415d40bf854619b40d182bb000209cc05f81bf12790aee0008f36856f11cc43142a3856e19b40d1800108420aec87582a30a350aee21082b70cda068c000932d0546146c9ab90588547120c32d8241053e0a8c97042b7856e00047b242b7a65a1b2433681a30cb60004210843705e24c9415d82b726ca484c2d28ab085e30904122824920c641647a3858b094a1d3414f94f91f2d0aee9ab8dfa856f4d5c83190591fb6518c08e859307c620fc42d835b02f50a36697828c853b1264160428d996a141437a85e0820b0bc4082428bab6a39620fbc5c703ee06da126c4730eb5068e12681a2813b02747a341c5838a0a2c717409d874a02747f5424d849a07a2145c1c51c1a07d46fd424d84761084107c27d019507a60008e60838b327484981f72065068e0008f66831300b49e5841c8197119c183865b09060a7c1af823b00e20e2c12694f9003607a437a86f10a0a1e542b186c4817336fc0908dc4810f560c721400199de000202dc3f9034a0a3c146895705162424107845919d5001e12481c480030004003808700b6000c08583f1069e393c05c82131c9102e60008007084218342f5843b18de2ad455982410db62f541168c2480b7032c02d8007017236f40008c6f0312000415b879f001e0aec0188007010e06b423682490f1e30bc70f8cd123260c0c38995c511b60a047a5871f122e160c6ad87b7113e112425d91d08313000415b879f08da183464086e10311016e02d82cd03462b8400041a380b6) (ReplayFast.packedGroup 6 0x427479982dd049b033c75a4239805608bc84e8f33207a08e48c68eb484731e2411c420f924e00ac107822f049a4272107c1670056083c54b8eb5006257dc84e420f952e1f54015827307f20eec169957104d6183407888d51166083c0a9928f1dbd083e3ea80c50b7a083c348426b84e609ac8358f2d059a32bc54c905484d709ac64b8a99221e0b3486f430d8fa255c4a9a4307981a2adc5d742e980563da2156c25d055907c63c481f08513163c14442e5806257da16ec24f0e090b467b981171e0d0b1e33082630d290af66788c2a8557076415e42018cc2080210dc263085101c623a821a80a301c4028405d80ba335a061c0130185073e3aa81ce819f2a5c06741b5922a06d2151c463103d05ae22f816a853f0124956404b8cd6012a0b8c42102e10a3634d8bce84af118c474425580564d2211ecb25063100e601c88908477162459b423989ce00c42bb81f1824232920f0d0830b06421a061c49b0186132a017c02f03c207c4489900c838b30240e28c0a839f246c58481ce844f00b40188d9a841f469c0d541f18b0e15e480541e18b362d2c2c1901683b715dc773413da9ca04f2017c02f1ed5075601b8407258a30ca0e2c7d7181903ee01280fb26d906ae0d58aa8835f0fd47a341ab95ca1f7c5744177806232920accb5d16aa0d9c5b840bd817a0092082c10506de2e141b18b90820b2c8c58a8361162100ae996802a81ef00c466540cd9f8e43c43a68ed6819723645cc8c0f0fb62ec2052c0a519862e82052c0a506ce0d845ca40a5970e0d745c4406595fe02941ae83671519011e0d2826303a9010e021804717260d945d9404786da0da45c4404396ae2de41b38b5e805f011c0d7402b808600bc0158f54805f00bc163802f08ce4cfc23d93610cb603dc36385fb14d24704065827d16a64c0c0668065020a17540bb84fb085a12bca4c948a819700bc07b8a55019503de0f08055005e076c5a9827d00564d840ac81c5044e119c99f865b07160a7c3ca8015035633342f982d101ee113c1c085630aaa178439383911ed50786017812d03b5056601782a502ce0782015c02f058e010c0158f25005e076c5a9827d0cda0b84233933f02b205dc066415980564d846dd802b1e5219b4017802b05c207840ed8a971e5a2d4c6788467267e09f49b0865b02b2123c0f888db063613ec411826d1e42179c3008c9d0c321c342de87a70d2d07c601781db16a62a5c2d4802b02b219b417081e126c2089c13e865b1e42327459a838b053e005466686550be60e0459e41598b1e16447f340cb847607c2015c159005e19b417081db04fa00ac0bb80ca83531e9c38641598cda0b840ed802b005e09f40ac817788ce196c23f82c109f61b1ca3b833e82b34d8401781db0056119c32d847f058213ec18d827d0cda0b8402a8cf104da180438687a70d2a1ac48ff8561088248ba015d361008600ac6e09361005637149b0802f03b600ac5a98467267e03343a98159078637220accc411c8100ae021802b1eae00ac01781db0352010c13e817708ce4c0c2de86c716a6196c2418307152e08e45f885a91696056431183a903e62d0a0d4c02b005e083c0ed41778cda0b840f0402b805e076c5a98467267e03340158a9702ee11bc20c4177a21a441c80b859b188100ae01781db152e00bc0ed8b5308ce4cfc06693610b5200aa066c47b0cb61b1c2fd8bf0805705dc1138b53169605dc233933f00560d6432d823d03e606a42de828d05ca03320d4c27d16962cd4233869716921dec0d981a9167204341c38c02847b108c2e38f3c82ef11ec5a9817683e3119c99f847b0cb617ec0f88a69003622741fd423b88ce4cfc280850308f6196c3639477054507de08f8db883e311ec2fd8a6908661dcc22641db847600ba0d4cb4b04f6108c2e38f76834f16446594191879e4e2a017c191005e3c9a0c8c02f00863d545a2802f26c206440d3847b1da206a475681db048609547a341db83ee36a20d3c02f24de0b740178f64832300bc730819126c200bc6e14191a4de00bc0c895b311764a44aa58f36832343ac8498081848a4b8c92d402f808600bc30d8f24805f00bc33682e103224d840218081034e369c01781db1c16552c41d88d50556521471241db83b6069e9b081a70102366a0e8c3dd0b06495a0d4c2ab0479069e017808126c249bc1558dc708de0ecc6de4081834e010c0408e5e834f00bc33682e10cb611ec0d481a708de02046218e66834f02041cf802e810300bc33682e103220204017804303e211bc01581a703a2318c84441f1810200bc02182ab1eb1076e01781d18cda0b841a841a98d8e17ec53491c10cb61b1ca3b846305820ba443683b6810300bc0d4808108de00ac32d8ddd048207645618384810300bc155866d05c206440d4808105563ddc18685e7069106a6155838c805f4d840178dbb005e3ca401781a91cb106fe1e8834c835300a414141a7972e56ca073c565086500be30d802e816f12dc2a5402f837e039c02193611c4600bc84282572196552c41e91eb048a07cc953890b063e00f43dd402f809e120c33682e10cb61b2c14b88c90d82179c01790cb0f92492486685fd0416074420881f1016d00be365802f0cda0b8432d853f08de06a492d91f5107a16148c3831f25de069c86641a9849e06a485440e7a6c206fc07381db065a))))) (q (q (q (ReplayFast.packedGroup 6 0x79e0f3912284ef00047ad427580023d5a135c0011cbd094e2be8bda8473168c09b83fd00fe525caac819c844b4c4c1d0407f8b461e8c03f421b8092451c049414584a62a5209ec13d0289077e1fe8192831f012403641098b4a2bc207cc02d050502ee01a8435152102ce12285a0805f0b44735402380463d8c059802f0faa057402680bb0b36089205dc0b3009a00bc011815d0faa16a42cd84670faa08e413e8f3b07c62ebc330869507320e0c5fd85f2809b008c7b18023009a000407c818f09f202ec7a58109271a3b0a0c7c023005e013407c80010b3605743ea80bb1e9610341d28239021239e4761811108fa2c7429082c48213046c08440bb924e03e2026c15d005e008c0158e8d20423fbc04c8b8e80831a0c993402f80463d8c020802f04ea118c01180b3009a04bc045404d924e3d2c1ef804d0b36000493c88dd1f7605ec0a391231eb102ce011815d1e2d01060118f63005e008c0ae87d5008202cc05d8f4b0f86008c05981091cc902ce017802302ba00ac7469021006211c40c74041805e008c0ae802b0166166c0ef8f4b07be010410d811b022239e210dc4711e960f7c2cd810900ce36b424388dd1f764b1a084c031021101067728fd32996000441f90d910b6010480141df924e00ba059ce8d20423bcc23885950062077c059941a805f05743ea802f0b522b5a0e2c4712b2d03e60118e65004603e40188277021103e60ae802300563a34810900d2bce405a04fc26900bb04bc231808a804701740ae809f004603e417489270faa0e943db8587005616ac183417786ee46cca6540f984ba008c0ae805d013e00ac7b484630faa1edc2c385ab00561a7456e40bb8b5602ea011c09f0b0e05743ea85a901f208e412d809f00ba03e47a383df02ba008c766811b00ce38aca22883f10b64b22011c17708ee1edc2c3802b09ce047c37388e31196153c0a381c5041a008a0e2c067023e1b9c475929105ba500c97f8dfa82ef161c01590ef1daa139c08f878902ed03e602e809f02ba1f542d4802b05d21edc2c3830d1819027e0ae8f1300bb05743ea802b013e01740e280f9054a160c0ae87d5043608962d58224849b33c46a44225849a08e210dc05d038a0f8c07c82a50b0605743ea802b0b5208e45d789bd025a34f459881491e0d07162c1815d063e08940e2420f99aa1f2c3b982c0838b05740158f1c81f301742c1815d0056083c231821b0002560c46a88db107622cc46780f9016e31343bd81c50cc20b1c3478e9b0b7a458a0e2c4630062526ca228241021a1a4468d956e81f3560c46a883b054a0f8c237858301f21f54015826b0b561f541838239175e1ed43d580bb038a39f419e8149081e0f04598426b8002118c527949b124e09248588d3504d6412210dc46f0b060c7c10d82251d25086e8f8814e841f01740ae87d5005616a410d9583041e23543db883b1cd6518c7b9421b8b060c7c112846f0b06406c7498099149e1c145bb8fe504f23fea02ec15d0faa00ac02e809f00563d0202ec25b00b9027e3db85ab041d017604f805d02ba086a107c5830faa083a10dc25d0faa160c0158e6b0f6e118c10d424d88c6196204fc15d0faa16a404f4239881a0e945d7409f8b062b5a02ec05d0b06027a05bc47d00aa1edc2378583016d027e2378031013e47d205bc8d3016e31fc46582810bce47fca39843284371a7440941df84e600c4245941b11aa04344598c8f2ada114204fc241013e577a02ec58302ba1f5401585a900ba1edc60683070fa24c4c3e591bf2ae20c5418983a7079e2e7c381870118162e0c59882d906ba47fc18f84cb0c160f840a581491802301cab9873f03be225202ec15d005600c402e909d077e3fd202ec46f0b0600ac10d805d23e2511210dc02b1e3a086c192800914ee3f3a10dc031077d07e66be8f7282bb05747b1824d03f2057427c8001058a11f47ac41f9849a057410d81f91cc9086e126815d00560a247a5821b07ba092400080312936210490d82b30502550ca1790d884373d2c231823908e20b4c18c80671f56086c81b88e7107623542464319845e3842169ccd111aa0c6441d811524890a26493824d82ba3d8c144851502ba3994015815d049a26ec144c15d1ec6057401582d3049a0a240678ed8851309347bd80cf1e96151473c84e91e8909367a58289049200c4aa1824c85133d2c11c8289045e426218cc22f1f550a26238803105110b4e0ae82d3152e3992169c15d0faa484c24788d510763db4a238f00849b146c8854239845e42820d5c9271e8d05763ea802b03561f4455b91bf2ae2088c0ae91ff287610e45f68bef0fca2ea20d5cd690355089602a847d01260a0424780b788fa01542c184770f6e236c4698c7f122e232c2f38d5b0866112405b42238fa255c420b420f860e30341e891bf287629620d5c2e9041e00ac2c18225049a08e416994b11c6209046e681ad054a1f540f99259156a29e41e88b0304461f440d542d388de160c5278e6a847300ac0678238859b094c204424d8b0611bc12682cd019e3a9a166d18d1cd5093624588d51076526c1248f50847311bc2c18a4f006612fa112c9270b061f54112420f8056083c1179096841f00ac2c1846f041e08e4117824d03b247d211cc20f047200ac117903d0056118c0b38d290002422c135c47d19e908e60158239045e) (ReplayFast.packedGroup 6 0x4d9400288fd0586000401881e92925018e3468005005e070c03180c508fa0334655806d1e8e092416f822c80c71a3422a8005005e070c082806303d6099c3198635109a0564039406380924d7c9b2802f0d1a041436982230c1a11540e18f69191a02c4314863d0c82032c06b80d500c6211492340cba6ca3d1c1248f63006200140178039002615a416f808301ee0494420849f119e3dac1ee87b701960c2c2648b010afe0df2065c05905e60b345c58b4117762bb40d881dd03fd02c601781c3000a1b4c64693651ec601249af8f690446032c09480d701aa02c2094d3651e8e3d8c0398221059a3dac1ee81c8819700bc369812901ae0b3406a80d700924d7c9b286d3044611540e180cb0d1221340accc8d2271032e23195d702b21d046ba857f019505663308463063a2114681864503021ddc27f4129a6ca00bc03982210c7e0b340cd93a515e104163468005005e033403680050d1a00bc066879f0b46118c22a804926be4d947a38249086e0dcc0f6845709ee4ce4049926704361f4c08282990306060440a815900e60d040e3406d88c6168c034c13703d60374a4b879d17e900e6024954d086e063a002c5c926ca0014001802b007232fc03481e71cc600c4a4982451e5101a600282750073000c0159365000a00e437d806926ca000c0158005007200bc09486d3044601b47358e650b4a12b425286791cd904a69b280030056001401c806f1cca399c1eb8e5e824f399c72f825f1cb101b62c781da807320cc00240218492550a002c06d006a4f34036803500720014010951121da01b47a38787049624c482c8219024d008603680352a2200143ea8f470bca1e2443084ad158d00160108f611ece00e403680051e8e0864125878b024f21842568781076209842ec86d916e900860368035004243c48819063048e54443fd8f46804300e401786cd10c204a487690ef0042416201cc02f0dba01b401a86672a2205741d892cb25660f14093803909fd05767b0812980da00d4a888f4702ba04a201cc6f10e02177401c415d8486092c82f41299e4e1fec7b3406d805e01b43ea80cd0006398401595b102523d1c13393650faa088c3ea92130b4a06f45428add048a1edc82d41298ce23d82066c6e300561b82036c02f038601b40019365018a1b4c2d290f9242643248788ed709722dfc3388031094a13840a380cd1e8e031c094819480db000c0249365005605747668ed11d9e3b542ba847709ce01b474e803303ea171cada825f120e22c475f85e7119611f48919531086501b69b28ecf1da2012401b81e7086e31c475f806d040a0a320aec02f000600ac0e1815d04923d1ca80819310c2077a0c9c2491e8e0914120936520b2340482d8455109a12942ba91390e9a064c7cb41df926e3d8408b95071df9057643091de805f1a34017936502b906f68308ed505e243ba0d5c8f104e2356a0a8c46d09ad02f62179527017900be9b28003019e00ba05acf3b1e823cf41eb8f3480ff3acc75a8eb107ae3aaa037c0011d9100be03f802f000600ac03780b51cca19b41708e6b290a311c73688d30a3a168c09582531caa10d44b2856b1cbd040e2b583e6816b00bc037807f095a20d45e1843504d501fe037802f000600ac03f8e65016a3bc4776948507ae235476588b303ce56d475440b58b4652141298e6711aa10dc45981e7051501fe37d8835095a2f0c731843700d347ec0f3806880df3984017c003005619b403782e1005e031447e807f1e8619b417080b50b46105408681510482198415140b59e7619b417080c51e6a3d042b58f3900ee139c225929480ff01bc001802b0cda0b8401780c511fa01fc0c480011ebd01fe018866d05c2031401580b5000200ac33682e1018a23f403f857d06ea434a062c049086a33c442940b5800223f48fd90ca80ff00c4237857d23f6377424382410492091446a88b3018a16f4986868b096a32ac100402f80de000c017807f1e8608e42d184630f3e575c0158f411e7600c4799857d29f6094c46a84371dee20ec0f381150556020a03fc06f000600ac02c807f11fa11c423781e7222a4d5c081407f800600bc018806f2bbe02d4a49402f80de000c0158091005600c40d5807f088611ac2388cbf047e32ac01741ab88de00c40008ddd23f609147ab81e71e5106262d1814081230b4485095e7213101fe8fd8f6c80df3cdc037809100063dac03f82ed0bae0f5414f407f8b46118c3cf95d7102200ac03f88791e8e16f412482df0452127c0f7853281233d8c7b581bd02ae448c7aa8f61097200c425285750ce213847a380c703bd01be7b1806f000600c415c82d321fe02447e381e720c609140d5818885a7168c11c8f4705be09240a842b98f5e13e4095847d16f60242037c00305d201bc0dec1bd1ec101be0248157224610dc15c8037031e01bc1028f65051a3d5215cccab08ae01240ab808f228e004c90b810d02523d1c124822d85ce3d920d5c115035507be644886c837b12942ba874d1df9030ea359418812335c46ba90f9219200ac88290ff0bd6097c83180370092088c17e8c7103de08b41028907182a48342de8b3301224c342a482b9037a030c60241518f3e118c1b9815102490b461728f38858f000479a407f826e168c3d183fd00fe205c17c82248043194401042899c623982141c47b0f79)) (q (ReplayFast.packedGroup 6 0xf4106814702ca057c0b4857102b905a6734815f805a042c01f8e6b00d6085457b841d230e235c93c8e6c80db000408581b1042a01b42cd8eca807b013c0b38169007a031e78d810b1cad00f6279815f0b3e32449fc93f70f520a4c14a8011003600f4101831d07fe5024063833510a24b4a0b4c001030a4f5ca6b81691eb5061678d831f021605a4740806b04da429c7474169821606c4a6b8e81043e3a4a08ec6d70311032623180c8818b00ac73540a5915a39aa027c25b009d016e2728308809f059c027805b02160a5c06280a3023a00ac01680a52bee407a08ec167009e016c06280a3052e04740b3804f00b6031401580a302d20a5c08591ff02ca06149bd8d7d115a29220b4c29700d6047618f80a5823a0292062c10b0056000493790ce80b7013c02d80c524de0004015802d1d8657cc763807f8b9601fa062c00124de3b0202dc001052e00ac9eb805b018a3b1c74891ff028e05948a68e7a818b016c06293d7000205a418f81c31d8905a602d80c5052e47fc136802b08d21104a6485590ac244cc35487b0818b0004015806b1d8e01ac9eb840b00db000401688ad1d36172c211406b89060a5c02a806b23fd016e9eb800109060a5c015802d1dba3a2c760805523fe01ac76d826d1ce645c42e185e7088a22e421186b3104615cc2cd86770c2e3b843bd87492431013e02d8167037a013c0e080c502d201b41f24169838a0314000802d02d2245486f90d907564bfc82a4169a9ae3d72062c169059e03120b4c6d5000211c4a0282cf063e08ac0b4804d03461b54147825d109a0af410e82cb08023c7a0d1c471280a0c7c01681a31de620ec08b88d526f6520c2de9023041a06e412e8665038d070602781c500022454871404f839a076c0e9901b009e443c0e085c725fe41aa0e0c0a726f5013e97f804f197e0702027c001009e43420e9c0011eae01b423881db03a64bfc0e0c6d5009a097401681c123ea121c46a88d7107622cc8f59445083a16f40ee811b0c3a12d20eecfdd203a093c3328ff883a70004027c04f02d31b54147820d03720974426816502d24e6410584110dca4d9c0e941db80022d94000802d122a0b3c866843b2832187cae48ab511ae41342de86d723d609bc69990d319924fdc3e89529219507360008915219d06f60de81c51cd50726762861f25fe3a6a0e3d3670d2106f600089151d8106ae0e28e6280b7059c0d581bd021600047648c5d007e016c18f41bd821606f473541c3a2e247dc90441bd821600b42388651007e506446991fb1d16535c63c8ed90f8a39da0d5c10b035606c60008ec9043e3a6a0d5c10b1cd6087c01f8e9f1d021efc63c8e708273043409c83a502fd06760d2826326da0b1411e816b06a64ce20cdd419016e3cea0cac0f51b81016e02d90aa8327000471340dd81ba36ca052c59700520294922415d81a205720bcc17918b9063e27c83c8820311f410681b902020b120c1c8191e9d060636a82ac81931e7c36b80c8816b16140a48111016905e66bf8c6682bb23fc9224159868a3f720a2c11f02323bca094c0d11e19042621f8108820701dc72781031c85049e0ab808e820b000471440ed80023702073cef3007e377a06ecdb1007e367a06bc50707d503560158dcc819707dc6df40c98cc21c2a062cf1d280620ec46a80eb28d102d606881790163215c42c884723d6032407640a5907a47ac41f885b01a209fc6768178811f0a3c2da801b011d028e16b81b48123008c7a9407f915a3a6a039c8ad1cb101b60e6826c80d71b3c2fd80e70d79018e1338661065100e623382670cc20c8c34b87a1019900be0248389028a01aa00bc1a526da00dc1aa801701460abc99d40058d1a16fc346802b26ca001401781c30072018c03981e7018a01b40488e5a80e700e4346802b26ca00140178ae700e61b4c0588f4280e7018c01c868d00564d940028073012201fa039c02f019a1a34015807300d9018e0028e5b005e02940e180c508fa32ac0f3800500c63cca052c039014a0014017868d0da63d0c9b28ae7005602c62ca848511b6234c48b88cb1e763cd47a0856b03550296346802b00724d9400280b480c73cf479082a71ded00e679b800580c6000cad880050006118c03181e7009200dc01780cd18e2168c052879f040a575c01c80d500920bf40d284550cc2098c37c8ca8814b00ac039c4630f3e168c0e182791ade540406e83ed262613dc27a95ed102a1d04a82406d805e03343d183fd292e04dc2d181c326ca0674a1280d72ab23ba49b182251029018e0028e31005e070c024936526be1154031807319e250bc062847d0532033436e82c519d6168c3cf806d2672100c0588e611cba39942be80a480e7018c00280cb020a00bc22a8e310386000c0f582670c6618d44268073188e44e2082c0cb00c60014017936500924d7c47e8e3100061b4c1448e5d1c624d94736804926be0f747358e591cbe39942b5857f090a12e401987b711aa236c46991d11166233c18084e508361fac72a82c5093e1dec095821681970014718804926be018c0938e6a81630becab382f306621bc449d40638d1a1154024935f26ca001401781c300c602c4678942f018a11f414c80cd058a33ac89c85a30f3e01b427b933908061f4c0ce8815021a55a4a228065107635dc7a540b180c600c4346804926be) (q (ReplayFast.packedGroup 6 0x511441d88d5007e021a061c11b018502b66cf810b020237ba051c06b075a0132035c04d04b6000400d804d007a028c03580ad063e375c6d38e251c2e324c08a80310b0a506a056c02b020e299422380ad1b3e04466d68daf077a3682056c447005602b4374406b8056000403580e79b4e042c713406b805601ac083802b14ca039c37441079a1e3692073c0ad025236c2056ccd302160aa472440a3800201d400d804d007a039c6e080ad01ba34b4a22883b11aa028a056d5d90159039e01e804d003601d405681071bc502b600080e7063e375c6d380ad1c49039e08080dd0222039c08fc10b1c9d044603b8df11bc63bcc6f78deb08e2194427788d117f1041e03a801b009a00f418180dd19a6511441d88d5009a00f400d80dd0147042c72795a71bdd01d6026825b0036013401e80751b56028c015810b1c75028e6d58de91c7a0fcc061407580ea006c026803d0002028c48a8e168147028c08f8001122a24f46d340a39b3e378c18f8121041a05940884075807a006c026807504b6028a05acded088e0c7a051c0a3020e02d2073c0e7007e02b472140b5827236ac6d680dd10e211bc05a41398216511471d8ce31c85041e01581b9068e041a088cd9f075e37aa083c10711aa04446f495831c6d04460d394831896121a083c83b108e51146ce8dad01de367a051c0a31c3237a40888dda814705141938de280eb013412d801b009a00f403a80a31b4a36c46cf81291b4200fc4568db2814700c40858e3b1e9e377c6f784e90b2250440f884711ca2085472740758dca366c0158106803701340518019014601347c48139009a00f400d80751b3a36b42778079028222b41038db2828301d46d68d4f1b41006e01e804d0036372a09ccb7d009904a6128821122ca36cc45c82150d6624bc6da410384b60132051c04d04b604a4026803d0272040c0a080a2816b36c424388d51166459405a4141807a01345be8c79028236c46d68da70aee054449a86e88283013463c803d00ea064a081c91d1b4902d645686e8814700f4026812902722df423480a31b6236746d68079016a0cbc0fe8152814700f4026812902ce04e45be80750206028c7274103807a013403a869b122a040c71341399b5601d471d413584a224c2094c04d0233049c00dd2ff04ba06e42da822f011e006c36a936706ae452c6978d36820f030c6e640b594d6045c08c8da4809f00c43cf848911e6524a026cdbd007b00f4001804d007a00ac08380eb009e118c000802d02823d0c01186e109121c4c44988db093e16f446780d91e6604d4094908721160c7c0f087b7074a02d43f5837f1f4904a60a0802d007a00ac08380eb1e86008c389849f009e013444985bd01b23ccc231847d025219fc18782c109f204e4344808d002a05ba09cc26919bd04a60a0804f08c6041c015804d08fa083c01e80eb1e86008c370802d0e26127c09a848911ba3eec09480db0b563cec2be8b0b0f6e04e47fa413588c604d4a5886890a76085c94682c7015613620a0c03d009e041c026814102be1b4c09480db088229120afc02b01d6057c24f94e7230e235c243857d1e75057e3cf8463005a0c8c2de841d230e235c243857316de14ca0a0c04f2b42013203fc07f021a0502026c03d009a0b1a08ec11b0f563cca03fc02d0b461e7c38a8536809b00f4083804f023a013401e802b020e03ac027812901b6291422086d300fe396a026d12300aa11f40158f43009a1b8426c80c1027e0f2a08ec03d00563d0401e8107009e04740cd8f428283210ca22411d805603ac01687150f3e168c29b810d005603ac0168e5b1e7615f4a0d41078606013a05ac4ef016903e654b80f0809f03e402740f188fa0c1489140eb88e211bc850406f81d647ea027cf39007b096c027802d02ce00f4015830300de000448a88fd01920e8c24388d5107622cc20d841d093e16f408380f1288a0134086811b0daa1e4485690b10c3e4bfc81f4107800200ac7648ecb009a1b540e440f1907622cca22841b083a043408d849f0b7a1e447a9406f860600ac0168915063e23f40378001023a0b3c21d80f121ce437c86c858305aa47d482a8241039e547a078c02b11fa0474147825d109a06e45458609020e3a8c559406f805624540378303122a0c7c167843b059e0504147825d109a06e40478107005a39b40bc93a51cca483407887b707fe23545eb82c911660d0420d84cf17e5050601586d70f3e168c20282391036205c989833700020c4475b40a588e211bc88c407f8f3e05042b9848711e647d2036c0b71d2900f60278167007a01b400080a500fe435c76380092b063ee446a883b288a046c0c1407f8002042c01f8ec31d9201fc1a540a582ce013c01e806d014a39a47bc958311aa20eca22811b1e9e20642b840a5821602940af846f1ce6399a0afc10b1cc9029608580551cca11bcac1858511a6232c05282970d9e0a0c2fd91ff096e0f3435e40a5807e042c735406d922a09dc48a831f014a057c085806c82bf042c7718ec314a206d477240a584260b5c08581b080db11bc2be8d7f0a523b1201ec03d000201b40528f5b0002042c01f88ad1d910296036803d014a05a40c2815f02ca448a0afc8ad02bd06161d684710ae2222a0b4c0a51cd1057e1f48fd4814b01b401e810b007e0292036c03d0002057c0368f5a82bf) (ReplayFast.packedGroup 6 0x4e0f58012803703a4160400980122c4c02640098002006c0048dc0803700ac00d80091b99006e01084710072006c5b480270585006e23e801b054a00e42388021001219b417080c3014a16f4aef80331b7500e60048dc50072002401e8021152e069c24788d31196235442392a106b211c40968db91842371c6118db70a2e01e4089896501de3aec25484a3012e09ec32b83b5065500f6010847d007a03e401040398cda0b84010805d054a016c678827d08ce11e4190802b00720c2442684fb23924c44136405ba9ae11e401080091b8a00f60048589019600f424788d52542016c958405d8206008201ec0091b710086004802b004200f46d98df100d6017470f87ab00de39142378585006200249ed808680bb00ac004803d1b66013412480210056002401e8db3293620ec46a92891be100f60108009005611c4035846300ba307c6cf941911a601d44658da50f5601bc6d6858508fa0154891803d0866051c25b80c10a9a0f2c272813102f901d602688dd1f7657646d685850342367423e813e80df5764035c00900ea0086010800901a900f623e804e804350640048021007a35bc02e8dad183e04dc33682e1005611f405b8db50a3a013c136405d804200f43d58046809f099c0f5823d109a4c42023c031283223ccaa1403d8012366c0268021001e00c403b8471054a002433682e12832550c02780152bbe1c4c46a88db04820914aec8091186216f438f89170a6a37dc0668c990f4a1e5c8c9860d0e1a0a0424880a2804300840048d9a80430134a0c88d5107611c401887132a860914010800917d601ac0eb40218012506446a883b1b3602e4a22401580620082004c0c501ae01bc01e800900fe011c23888930b7a00b4389849f01b216f418f846300020a94330830304d20bdc049805d0f4a1e7c3fa82fb081a0ce41d18015011a14b45af8b8903663c9206bc06f001209aa023d5a1000200ac7648471112616f40f5802b00023b2423888930b7a317475b80d71d36004e33080c304c6115c69b8be3025615a4a8a8013008d035e01580011d92506446d921b08e200b4389849f112616f40f9861f04863b1415a84b307ba3b2a03fc06f00fd03160378001017b00ac7ae40b588ce0fda049c661186d01be037802b016a024c15083328127024c06240b5816a11f4678806f007a0a9433682e104d20294162805d02d621b400a805508fa00ac22080bc816b01bc23e80b501874db48c982c5078a4ce205ac009012600ac75e806f007a3a9c0f98243036e16f42e38eeb0056198418180951dca0744778409388e2224c2de806f03d600f403780930cda0b841528471112616f4052c47d19e2118c33082690149024e23e8cf1007a11c444985bd00de0a9404980ad8cc2098c0ce8254812711f4678803d08e2224c2de806f08c60a9433682e10126090433080a584aa1a5c64c82568127015423e803d2832236c90d802d08e21c4c24f88930b7a01bc00480a51d320c0c05a8ea1016e3aa42598c9d015a024a052c03d03e62a9c140942e80df00ac03780a5007a0a9433682e108e2224c2de803901ad029605280c3007a03148c6802b1e62090c7a840c58012031206bc471005a1c4c00488348187035c06140dd80563dca06bc0a5007a506446d921b08e2224c2de8009054a19b4170826701ae00e4a178281056207ec0e28e8b1db657543458ee080731984133847d19e2119c01c830906461a5c64c84d90eda12640d440d7952e06aa05ad42f05020ac415981f303f60f741ed8e811d1e3a541318412815b0a0455340a5805a0024238871301e220d2004c009007a0004016802b014a02d412480ad216207ac18185bd11fa577a056c2450482003c03b8001054a00b433684712832224c38988d511b616f438f8535122e1eac0f4866123260954140860d015902d6004802b016a23f464040b586060296004807f800200ac03f8f5c808f098c9b691932676011c42683c5193d01fe01684710e2600045204009807a02941228249016a11f467880d70cda0b84015807f0132576406e834b001216f40f582c509f23eca03fc03d014a09141248241016a11f467880d7054a19b4170802b06060374237848900fe235429a87ab209202440ce86e081bb3d2c83981eb058a078c07940a5816a035c052925b1076235467485bd290a07ac8918147005657647a5902102360572052c03d24b620ec46a883d23d6477c24f8ce90b7a02d406b802b06063204247846f0b2a136c052890f0966445206bc0b5018700ac037cf73005a00ac03740b5807a50bc140802d08e25064aa188930e26235446d88d7048a245c41191eb016a18340fd890f04da179c13240b58e3e003c03b866d015b1284051c0a3113e223c35286a30ece16bc98740a38e761cf43534087805614d446a95832832391203ac0751b8a035c6cd4075844e08ec6e2404d807a03b448a804c80d724346e2401b809a01d4035801b08ca04bc75c401b8002013401e80a30056039c051802b00d6006c026803d020e111c14888ad00aa0f6405681110056046ca22883b11aa042c04340ad8056367c6f58def016a11bc56f40a38002006c01e80a31c2e00046d3831f01860412051c0750036013401e80a3015a03747a585851c3e11c46d28031093a506a06ec03d009a006c03a80a3015a040406e811f0236)))) (q (q (ReplayFast.packedGroup 6 0xb02039c787026a01ca06ac5810b3203520a2ca7500f105063308269015232a2017c395005d04e64668180825f161c626412d8a7e008a028c35f00a1024e233809282530014005412381a20082000c00110c1047e00081ae823b000416f409d8002027208ac001162d044e00082da822300048804107800232f2082c0011e8d040e0008ed48203000476940ff8002322207cc0011d1103ce0008ed681db00047b240eb800235b2074c0012189039e000910281bb00047b340d98002347a06bc0011d9d035600090f88197000480640c5800238b2060c001191502f60008f62817700047b440b980023daa05bc001191902ce0008c86815b000487b40a7800238ca052c00121dd028e0009104813300047e0409580024052048c0011df902360008fc4810f00047cb407f800232ea03ec0011f7d01e60008fb480eb00047d3406f8002357a036c001218d01ae00090c080bb00047aa405b80023afa026c0011a71012e00090c8808f000471a403d80023c9a01cc0011d59009e0008ed0804300046e1401780023d8200ac0011e6d002e0008f1280133984000c02700620024000801500d600ac053823b0002005406e806a801300240338005004e000400a806b005620cc80d4001807200542cb800b002e002421a84310bf211f4035802b004e000412684630cda0b8433082c504ae21b434b824116c5005e01c8021004e000400a800b00d600ac004801711ee56c404840398042009c00482a5000a0054035802b013201d443d902c804f0054035802b0012002c01380bb1cd5009e00a808c804301ac00a8021007202dc181807e80430054035802b0012019c0134015804200c401e8471008e5044004800b002a019c002806b2b62012c52781592835012e2cb803c808f00540048067007a165c0108471017900f6010803100120054033800500f611c40594015802a005c004800b086a008401e803100ce11c403586610586021a00ac04b004200f40008471001601ac0048597002a011c52795b100f1012e01e800900ce0084238807c807b012c01e80210012019c00283c6809700f4004800b00ce001418f8435299212dc23e817104560084238806b0cda0b8433095b1058a08f47eb84e509f221b47998ef3012a239c7a188390f6e160c5ac403d8012019c0028021006201ac01e80992a8500f61818fee804302e40108471001601ac00495b1106a29c472c4021801201ac2df8021001211c40058017009a09ac21a847d0012019c2cb848b11ba3eec00080ad001601ac33095b1047a021c019806f1d4100860048067000a002c035866d05c205c418f822b08fa02ec3308303058a3a344369485012a01b2005c06b00560024005802100ce001481380b91dd600c401e8cfd221d00f601e8021001601ac01580b91dd6002403390a50002437c23e8d8f048a012c796403d80d600ac00580210012019c00290270b2e02e45b18eea8043002c010805b00d600ac004806703f200f202dc05b08fa002c035802b004200240338001049a012c02e407f80d600ac075807c80bb0024033803d006201ac01580170b2e01742e3935701d6528202ec03d00d600ac839846f00fd016e005808c807b0024002806b00563fd404c814f1902477c41d846f093e2354810848f0b1249a480d8b5120590086005806b0056002401e802100b6315473540218012019c002806b005631042df802080b70024035802b0b7e3a9a01ec00b00d600ac000824d0012019c01e847d0096016c035802b017203fc753403d8012019c005806b00563b2401a8c550079016e0048067000a01ac01585bf1d25009e2df8eb4802f0c0c035400b88e2002400582a5000a005c018802700b6504400a94192a862354122883b288a01ac7948d552a0e3d2202dc4710016005c01882a50149009e0188009054a00140c540178012002c152800500b6028c02e8c55004e506446a92a10002002462a80ad009200dc035866d05c24db48c981a5078a009441a80171caa145c73140a380160004152805d0012315405140ad99e23172051cc470146397a02ec00900d616fc02e406f9d363a6423e81a102e60b1202dc00900160a94002847100b601bc62a8e5680df0024002806b0b7e01ba02dc00900160a94002831f19e2016c051c47d009701ac02580c280b7002400582a5000a01ac00483030b7e3a347478cff1d01012e035866d05c2069405682c5009603ca005c47100b600e40518597001602f609191fc801700240058c550099002e03580090b7e002a051c03900b611c4051804d00fb00c403585970b42121c12088d5107614d408e807c8147028c62a8008814700e402d84710172002c018806b0b2e168405194a0801700e402d8eb300163a5a05cc06b0b7e002202dc03900b502de035802b001200147fa40b3a926026414d40a580d65724a4980a38b7a09043308254812301ac01580b320a9023600080bd00d5021e0b6806b0b2e577c2de8095081a0e942d58ba480ff00c4035802b0b2e1684afe95df2836090424f85bd021a046c0ba904880f31eac81f407580d600ac6ee859d204101be7408c451d1501ae346800880bb399c30f8e5880b700240028f0c809b00e472d403d96d20024002831f000242c484590df20aa0f6c12181f50b2e495a01cc0670011009e2c485971d15008674985911dbd) (ReplayFast.packedGroup 6 0x58c892805104b613e40208065062e016a032c053008e16ac12d8aeb08c6016a020c6f500a2014c02385ab04b6007c02f82a502ce191c3ac833d059601045ad805a80831c1c02080358e061bd43d6920505dd007e02982970d9e007c02a85fb23fe0a0c8be86bc803f1b3c14b805300a213e4023801f11f646a40c88940803f0a5c36780510736019c032801f006a01b42298fc30c5a02240918af480db063c028406580a20e6c015806c803f014427c83c9008e01c414b86cf03ca120c02884f900a6114c36091a9050a250403280850676007c071852f1241007e229829709f214ac00f40718d9e014c2d58a5900e21f9c3f18bbc80e32efc3f48c1680db014c036405180a20002036c06d01cd012e07a804a80cb1dc4152816709063f0c3e385fd00c901ae0c38053009604b401f403580ce0d0c01a82a502ce120c03780e080a70a940b3807b00021b4414b81e5090601bc03880470b4e019c7de926f24161c2402993a502c601d4032403f807e01aa044c02b018d01ee03d802b00ff013403ec25b001101ee038825b09f2055402d4075a24a15bc1a082e280e3055c202920b000204ac2d1819880a7014c1bc406f86160c540b08a8280cb2eb45414035806a03d41bd80ea80bf00d407a80ea80b7015c026c10b01b9012608580f0808f0594240929a808b09149da40278206016c0808071004d00e6240885500022df41758002800b011c0088005012900de310824129360dcc41e845f230e109c347400580ce0012012c15100ce031200ec037004a0d64330826904b64634049803902da00541ed80bf015202d40a087f5003a103404e8a8f06da2aaa01cc2690056002ca588000806f027c074402f809a03640378c4901d500960748605020900460109361004a041400880010042037c346401182da00bc03d80ad00420004008849f004a0414346838f083d00be0108025020a00bc00080f7001100be9b08020804b0084012802f0d1a00f401b80fd0f2609240044037805603f41ed87930022127c024806706b205b4067810301864db4ad8919304c611f41e2802717aa016c0ea85eb16c100d6678804c804b0094010802fa6c20002012c16d00420044033803700ea00d42328531011200bc1198359035a00444d1816d00ca0124012823114b500960dd8235004900de03380370022127c0678008806f0d640ec8243007100ce09b87ab042e08f2008d3610002019c002800b046e0024008823700661a340338005009204ec022803d006e069407d404580ce001407e8011021a511441f885b00be02f403b80bb1072025c45e823700661a343308463027604d423e805d018202cc08283db0b020dac0bf937b126e47640a6814b01a6011202fc3030d1900ce00880fd046e017c00080a500ce00140869445107244dc346813101fe02dc048866104ce0c0c01980bd007a2f440bb800d01720dc415180ec80bf08dc004403384ce21343308049006e069409e876f03c60094aa080a700be02841ad4011846e0024000868d0cc203f40088105049200c403380050226020c41f885b1082233c2318303001602ec05e80330ef61e7c09780b88067085c29b81350ae60684048401180021a340198067000a118c3d58109092e14ec03e807f1de6041c27b84f503d65414008403381fa08dc033800501ca02b43468111022a00cc3d582170a6e0294a658839226e02dc05e8267124e08f407780cd101e0bfa08ac00b029e20e441f913710b645a405e826701de05242bd8197068e06fc0bd41118d1a0004084c4f32b950046008808681fb019c00a40f788ca116a056c00b0012043c04840a580ce04a203ac4651ae500ce05680a4802305b403d803300220454087806700ea552c41e918701ed00460088090808b011425084a7041103de015800125d607aa008c02b002211dc07e4079811a03d403c40f181ba017401580f5017501b608580f2807f00fc03640e980560002067c11b01ed02b634d800081274d545128092814f1c1c37985d30cb901c632880708103001405340118b020524a228839107e232c42d919f0ec624da000c0170002096c008406b822203d4074405781f2040401f810280230004008806b0012019c01080670102048c02b40818022002a035c18700d60204045c10301ea016a035c06700d502060149403107a4ffc02e406b832a029a031c0cb015a326c035401180222df40048067004201dc48a80bb01ba02f41c9805c802300445be827307f2019c147822f25fe2454047884d050e067c36a93a528ba55e40844011824e047c0a18b7d122a019c11786d70daa484c2d2843f163d000600b80110006022c0058081019e0004256858d01b6048c57d85ad01e2018c233800881e31104577408ba73a002a040c003002a020404580cf8b7e0022045c00b020a00841cb8d41251d020600a86710209010e091800a8023005c001801100862a5c00440438022010c44680810121010e00a8011000a00840218081822e24f2021c9bb0102021a008c003002246340048017020a048449e401182a603c400284390012119c28a81050cc209a406780a9016a05049e6808b0fea4d543818d2f003a004431893f7098616949098af1031a010a078c0f10011054e01e807b020a047c127800101ed053ea31814e813b103404e8a7c82a300146e3413589f2)) (q (ReplayFast.packedGroup 5 0x49404888390b7a44dc9c88013058a003401e8049008a13640764007809a448c0ad847d0072002c0158137004e0104017400580ba0134012800b0056005401c801d0012118c25c80070482092408287ab026e04cc5678aaf086e18f43698acd000a50d43eb8ad0800f009425c801d0012003c005802b003e11dc00a816d00ee526c8ef88411072127c25084a7243622f44658097016e03049ac91d9056e03b42f686d30136001442787b70afe23c4019854b020a13bc05780068023011c00d400b801605b400880d10086292a005c00b004600e405e4023809e002e011853f0016168c0254023803a00240118036809f0c0c06540238f3e02e41818022809b0044005404b804602e2024c0ab1061011e02c84408077016401d404380b2036a01bc463006d005e678801680831d14027403f83960052012c039004900d60fd8014805f015423e8432805b0164021402788c64c1c262867f05390086016925b23be20e441e88bd23d6018200bc017005d007e00b80808007005c0014019802e033200ac015002f01fc0158001060601fc00b86d5045e01fc00b802b0002017c00c84570271006603f80bd00560004231801f058211f400c401f8cc201fa00bc91500fe00ac05d80bd002e13bc03f802b0002019c010805d0a86032405c4017803e01fc015801700ce00840468099010e24540a2401b88fa5324218942f224602ac00d401fa5fe01fa00cc01900fe00ac0c3807d021e019c010802909de4a7c0a480b0803301e400bc25b002e009c00c802b0116448c00b802704b60064015808b08fa040c01a810500a603cc07c83df02ca035c2c38023295601043db8bb5027e16a200cc25b002e009c02980f3006a041402b80730201005e00b802b0099005e03380210052096c01a801f00a600fc01c815700320a4c08f80470db60a3c49a82f50482020c41f9169002d011e01a8119007f2454024402782ae482c63c803904b6007c0298067004203cc08180d70f6e023c013403584b200d200bc0dd017202f467d8016806b2064000401f854a059c00f82d70002006400fc01f006a012c36a818700ce0084023806304b6014401f404b803e00d4025818700ce0084023806304b604b403580519946015a025c0530096028a020c2bf285d00d602a847d003e014401a84d9299210cc311825b073a016a01ac05100a6011c00f80350daa448c0b084c5260e1bd4381806510321eb201ac28f008e46ac23e801f00be0144152816700de47fc262930702c6449402085ff057a01b401a806480db014423e801f00be04e201ac7030dea014c3d6803529b9010600f805f054a059c23e806f23fe) (q (ReplayFast.packedGroup 3 0x140158463000e02ec076803f00220172003c005000e010c005802d0da60c0c2d58a4701aa032c2bf8094800f0074004800b0056001c3698005002a00e405d80b7017a02e423b87b70afe003423e84d9096e46ac2b4809109de152c477819d1076552c01e400d805602ec23b801d0012017400680212b0a041412082ba800f001400e8009002a00e4005802b08c600642d1800711fa00340348104801b0924010805c800f00140158047003a00240148017007210c41e985e7007603b400e8009005200d448385bd00250016026800508fa1ebc00e8009000e041408e80150492448c0a38cf1004a002c01c80310106) (ReplayFast.packedGroup 0 0x14000802b00050016001801d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h71 h72 h74 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3303,Z7456,(R u1 Z3 1)⟩,⟨Z1014,Z4592,Z1014,Z1014⟩,⟨Z1650,(R Z5819 u56 56),Z1650,Z1650⟩,⟨Z2632,Z6802,Z2632,Z2632⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3566,Z7640,(R (R Z271 u8 8) u38 38)⟩,⟨Z1148,(R (R Z4804 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z6189 u10 10) u74 74),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2784,Z6932,Z2784,Z2784⟩⟩,⟨⟨Z660,Z3786,(R Z7815 u104 104),Z660⟩,⟨(R u27 Z1369 27),Z5028,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2320 101),(R Z6372 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2939 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,⟨Z1529,(R Z5545 u36 36),Z1529,Z1529⟩,⟨(R u44 Z2442 44),Z6668,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3167,(R (R Z7289 u10 10) u74 74),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,Z7481,(R u65 Z32 65)⟩,⟨Z1035,Z4672,Z1035,Z1035⟩,⟨Z1765,(R (R Z5961 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2675,(R Z6848 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z447 65),Z3603,Z7680,(R u65 Z447 65)⟩,⟨(R u71 Z1193 71),(R (R Z4847 u8 8) u72 72),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z6223 u10 10) u74 74),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R Z2827 u56 56),Z6954,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z691,Z3841,Z691,Z691⟩,⟨(R u27 Z1396 27),(R Z5151 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2359,Z6469,Z2359,Z2359⟩,⟨(R u57 Z2955 57),(R (R Z7203 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4288,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z5691,Z1549,Z1549⟩,⟨Z2471,Z6717,Z2471,Z2471⟩,⟨Z3199,Z7318,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,Z7516,(R u1 Z91 1)⟩,⟨Z1095,(R (R Z4736 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6033 u10 10) u74 74),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2692,Z6874,Z2692,Z2692⟩⟩,⟨⟨(R u91 Z557 91),Z3645,(R Z7771 u104 104),(R u91 Z557 91)⟩,⟨Z1238,(R (R Z4870 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2214,Z6270,Z2214,Z2214⟩,⟨Z2856,Z7003,Z2856,Z2856⟩⟩,⟨⟨Z721,Z3888,Z721,Z721⟩,⟨(R u91 Z1429 91),Z5372,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6590,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7236 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z914,(R Z4432 u36 36),Z914,Z914⟩,⟨(R u91 Z1585 91),(R Z5754 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 Z2551 34),(R (R Z6755 u10 10) u74 74),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3245,(R Z7373 u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3491,(R Z7544 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1127 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6071 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3727,Z7793,(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4891 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6318 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z2910 u104 104),Z7026,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4028 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1507,Z5459,Z1507,Z1507⟩,⟨Z2421,(R Z6617 u104 104),Z2421,Z2421⟩,⟨(R u57 Z3106 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4528,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1625,(R Z5774 u36 36),Z1625,Z1625⟩,⟨(R Z2591 u98 98),Z6777,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3274,Z7407,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3307,Z7460,(R u1 Z9 1)⟩,⟨Z1021,(R Z4608 u56 56),Z1021,Z1021⟩,⟨Z1654,(R Z5847 u56 56),Z1654,Z1654⟩,⟨Z2645,Z6818,Z2645,Z2645⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3572,Z7656,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1174 u7 7) u21 21),(R (R Z4810 u8 8) u72 72),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R Z6202 u10 10) u74 74) u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2794,(R Z6938 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z669 u69 69),Z3810,Z7834,(R Z669 u69 69)⟩,⟨(R u91 Z1380 91),Z5039,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,Z6381,Z2332,Z2332⟩,⟨(R u121 Z2943 121),(R (R Z7187 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z810,Z4184,Z810,Z810⟩,⟨Z1534,Z5601,Z1534,Z1534⟩,⟨(R u44 Z2446 44),Z6686,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3174,Z7296,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z7485,(R u1 Z36 1)⟩,⟨Z1039,Z4684,Z1039,Z1039⟩,⟨(R (R Z1788 u33 33) u36 36),Z5982,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2679,Z6854,Z2679,Z2679⟩⟩,⟨⟨(R u27 Z518 27),Z3616,Z7699,(R u27 Z518 27)⟩,⟨Z1203,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1203,Z1203⟩,⟨(R u34 Z2134 34),(R (R Z6229 u10 10) u74 74),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2833,Z6958,Z2833,Z2833⟩⟩,⟨⟨Z700,Z3861,Z700,Z700⟩,⟨(R u27 Z1401 27),Z5201,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2369,Z6488,Z2369,Z2369⟩,⟨(R u121 Z2975 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4308,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R Z6723 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3203,Z7337,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,Z7520,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R (R Z4745 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1885 37),Z6041,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2696,Z6878,Z2696,Z2696⟩⟩,⟨⟨Z570,Z3661,(R Z7775 u104 104),Z570⟩,⟨(R Z1248 u72 72),(R (R Z4876 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2221 u108 108),Z6277,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2887,Z7007,Z2887,Z2887⟩⟩,⟨⟨Z728,(R (R Z3984 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1469 u21 21),Z5397,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨Z3052,(R (R Z7242 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z924,Z4460,Z924,Z924⟩,⟨(R u91 Z1592 91),(R Z5760 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2558 34),(R (R Z6760 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3257,Z7383,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z187,Z3512,Z7554,Z187⟩,⟨(R u85 Z1131 85),(R (R Z4775 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6086,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6914 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z622,Z3746,(R Z7803 u104 104),Z622⟩,⟨Z1329,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z6333,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2923 57),Z7031,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4040 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1515,(R Z5467 u36 36),Z1515,Z1515⟩,⟨Z2430,(R Z6621 u104 104),Z2430,Z2430⟩,⟨(R u121 Z3132 121),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4544,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1629,(R Z5778 u36 36),Z1629,Z1629⟩,⟨Z2595,Z6787,Z2595,Z2595⟩,⟨Z3283,Z7425,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3311,(R Z7465 u104 104),(R u65 Z19 65)⟩,⟨Z1027,Z4640,Z1027,Z1027⟩,⟨Z1658,Z5851,Z1658,Z1658⟩,⟨Z2651,Z6824,Z2651,Z2651⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3579,(R Z7662 u104 104),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u85 Z1178 85),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2064,(R (R Z6210 u10 10) u74 74),Z2064,Z2064⟩,⟨Z2801,Z6943,Z2801,Z2801⟩⟩,⟨⟨Z674,Z3816,Z7840,Z674⟩,⟨(R u91 Z1385 91),(R Z5117 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,Z6392,Z2345,Z2345⟩,⟨(R u57 Z2947 57),(R (R Z7193 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z822,(R Z4216 u36 36),Z822,Z822⟩,⟨Z1538,(R Z5615 u36 36),Z1538,Z1538⟩,⟨Z2450,Z6698,Z2450,Z2450⟩,⟨Z3181,Z7304,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3353,Z7503,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u85 Z1070 85),Z4700,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1814,Z5988,Z1814,Z1814⟩,⟨Z2684,(R Z6860 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u27 Z531 27),Z3632,Z7703,(R u27 Z531 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6237,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2839,Z6977,Z2839,Z2839⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨(R u91 Z1421 91),(R Z5294 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6524,Z2374,Z2374⟩,⟨(R u121 Z2979 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z898,Z4360,Z898,Z898⟩,⟨(R u27 Z1564 27),Z5735,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),Z6728,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,Z7350,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3463,Z7535,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R (R Z4753 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1891 101),Z6046,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z6882,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z583 44),Z3670,Z7785,(R u44 Z583 44)⟩,⟨(R Z1252 u72 72),(R (R Z4882 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2227 44),Z6289,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2894,(R Z7012 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z747,(R (R Z4000 u8 8) u72 72),Z747,Z747⟩,⟨(R u85 Z1482 85),Z5417,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2407,(R Z6607 u104 104),Z2407,Z2407⟩,⟨Z3093,(R (R Z7246 u10 10) u74 74),Z3093,Z3093⟩⟩,⟨⟨Z932,(R Z4476 u36 36),Z932,Z932⟩,⟨Z1606,(R (R Z5764 u36 36) u56 56),Z1606,Z1606⟩,⟨Z2571,Z6765,Z2571,Z2571⟩,⟨Z3262,Z7387,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z191,Z3540,Z7558,Z191⟩,⟨Z1135,(R (R Z4782 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1961 37),(R (R Z6173 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2760,Z6918,Z2760,Z2760⟩⟩,⟨⟨Z643,Z3753,(R Z7807 u104 104),Z643⟩,⟨Z1351,(R Z5013 u36 36),Z1351,Z1351⟩,⟨(R u37 Z2296 37),Z6357,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2931 121),Z7036,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,⟨Z1520,(R Z5471 u36 36),Z1520,Z1520⟩,⟨Z2434,(R Z6626 u104 104),Z2434,Z2434⟩,⟨(R u121 Z3142 121),(R (R Z7280 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z995,(R Z4560 u36 36),Z995,Z995⟩,⟨Z1640,(R (R Z5785 u36 36) u56 56),Z1640,Z1640⟩,⟨Z2616,Z6791,Z2616,Z2616⟩,⟨Z3292,Z7430,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,Z7476,(R u65 Z25 65)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5890,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6833,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z406,Z3595,Z7673,Z406⟩,⟨(R u85 (R u71 Z1186 71) 85),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u121 Z2102 121),(R (R Z6218 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2805,Z6948,Z2805,Z2805⟩⟩,⟨⟨Z681,Z3830,Z7848,Z681⟩,⟨(R u91 Z1391 91),Z5141,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6400,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2951 57),(R (R Z7198 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z827 u72 72),Z4252,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1542,(R Z5670 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2454 44),Z6712,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3193,Z7314,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7508,(R u65 Z67 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4720 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6020,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2688,Z6870,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z548 91),Z3639,Z7727,(R u91 Z548 91)⟩,⟨Z1231,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1231,Z1231⟩,⟨(R u44 Z2175 44),(R Z6261 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2850,Z6986,Z2850,Z2850⟩⟩,⟨⟨Z717,Z3876,Z717,Z717⟩,⟨(R u91 Z1425 91),Z5345,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,(R Z6572 u104 104),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7232 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z908,Z4404,Z908,Z908⟩,⟨(R u27 Z1571 27),Z5745,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),(R (R Z6749 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3220,Z7367,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z141,Z3471,(R Z7540 u104 104),Z141⟩,⟨(R u85 Z1123 85),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1896 101),Z6058,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2714 37),(R (R Z6903 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z612 u74 74),Z3692,Z7789,(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4886 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),Z6305,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2903,Z7022,Z2903,Z2903⟩⟩,⟨⟨Z754,(R (R (R Z4012 u8 8) u36 36) u72 72),Z754,Z754⟩,⟨Z1500,(R Z5439 u56 56),Z1500,Z1500⟩,⟨Z2415,(R Z6612 u104 104),Z2415,Z2415⟩,⟨(R Z3101 u108 108),(R (R Z7260 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨Z1617,(R Z5768 u36 36),Z1617,Z1617⟩,⟨Z2582,(R Z6771 u104 104),Z2582,Z2582⟩,⟨Z3267,Z7402,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3548,Z7563,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1139,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1139,Z1139⟩,⟨(R u101 Z1995 101),(R (R Z6180 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6927,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z648,Z3775,(R Z7811 u104 104),Z648⟩,⟨(R Z1357 u74 74),Z5021,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2311 101),Z6368,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2935 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4112,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1525,Z5492,Z1525,Z1525⟩,⟨Z2438,Z6657,Z2438,Z2438⟩,⟨Z3155,(R (R Z7284 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z1006,(R (R Z4576 u36 36) u56 56),Z1006,Z1006⟩,⟨Z1646,Z5793,Z1646,Z1646⟩,⟨Z2623,Z6797,Z2623,Z2623⟩,⟨Z3298,Z7438,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3304,Z7457,(R u1 Z4 1)⟩,⟨Z1016,Z4596,Z1016,Z1016⟩,⟨Z1651,Z5820,Z1651,Z1651⟩,⟨Z2641,Z6803,Z2641,Z2641⟩⟩,⟨⟨(R Z272 u38 38),Z3568,(R Z7652 u104 104),(R Z272 u38 38)⟩,⟨Z1157,(R (R Z4805 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 (R u71 Z2000 71) 101),(R (R Z6190 u10 10) u74 74),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2788,Z6934,Z2788,Z2788⟩⟩,⟨⟨(R Z665 u69 69),Z3789,(R Z7816 u104 104),(R Z665 u69 69)⟩,⟨(R u27 Z1377 27),Z5029,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z6377,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2940 121),(R (R Z7184 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,⟨Z1530,(R Z5568 u56 56),Z1530,Z1530⟩,⟨Z2443,Z6669,Z2443,Z2443⟩,⟨Z3170,(R (R Z7290 u10 10) u74 74),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3326,Z7482,(R u65 Z33 65)⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨Z1782,(R (R Z5963 u10 10) u74 74),Z1782,Z1782⟩,⟨Z2676,Z6850,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z450 65),Z3604,Z7682,(R u65 Z450 65)⟩,⟨(R u71 Z1194 71),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u34 Z2122 34),(R (R Z6224 u10 10) u74 74),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R Z2829 u56 56),Z6955,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z694 u10 10),Z3854,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1397 27),(R Z5155 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,Z6473,Z2365,Z2365⟩,⟨(R u57 Z2956 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,(R Z5708 u36 36),Z1550,Z1550⟩,⟨Z2477,Z6719,Z2477,Z2477⟩,⟨Z3200,Z7319,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3380,Z7517,(R u1 Z92 1)⟩,⟨Z1106,(R (R Z4740 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 Z1879 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2693,Z6875,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3647,(R Z7772 u104 104),(R u91 Z558 91)⟩,⟨Z1240,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1240,Z1240⟩,⟨(R Z2217 u108 108),Z6272,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2857,Z7004,Z2857,Z2857⟩⟩,⟨⟨(R Z722 u74 74),Z3891,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1430 91),(R Z5375 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6592,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7237 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z918,Z4436,Z918,Z918⟩,⟨(R u91 Z1586 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2553 34),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3246,(R Z7374 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z176,Z3495,(R Z7545 u104 104),Z176⟩,⟨(R u85 Z1128 85),(R (R Z4765 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1939 101),(R Z6072 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2738 101),(R (R Z6911 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3742,Z7794,(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6325,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R Z2911 u104 104),Z7027,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4032 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1510,(R Z5460 u56 56),Z1510,Z1510⟩,⟨Z2424,(R Z6618 u104 104),Z2424,Z2424⟩,⟨(R u57 Z3111 57),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4532,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,(R (R Z5775 u36 36) u56 56),Z1626,Z1626⟩,⟨(R Z2592 u98 98),Z6782,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3276,Z7408,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3308,(R Z7462 u104 104),(R u1 Z10 1)⟩,⟨Z1022,Z4612,Z1022,Z1022⟩,⟨Z1655,(R Z5848 u56 56),Z1655,Z1655⟩,⟨Z2646,Z6820,Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3574,Z7658,(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z6203 u10 10) u74 74) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2796,Z6940,Z2796,Z2796⟩⟩,⟨⟨(R Z670 u69 69),Z3811,Z7835,(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z5041,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2336,Z6382,Z2336,Z2336⟩,⟨(R u121 Z2944 121),(R (R Z7188 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z813,Z4188,Z813,Z813⟩,⟨Z1535,Z5607,Z1535,Z1535⟩,⟨(R u44 Z2447 44),Z6688,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3178,Z7298,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3343,Z7486,(R u1 Z38 1)⟩,⟨Z1040,Z4688,Z1040,Z1040⟩,⟨(R (R Z1789 u33 33) u36 36),Z5984,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2680,(R Z6857 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z522 27),Z3617,Z7700,(R u27 Z522 27)⟩,⟨Z1206,(R (R Z4857 u8 8) u72 72),Z1206,Z1206⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6230 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2834,Z6973,Z2834,Z2834⟩⟩,⟨⟨Z701,Z3862,Z701,Z701⟩,⟨(R u27 Z1402 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2370,Z6509,Z2370,Z2370⟩,⟨(R u121 Z2976 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4328,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1558 27),(R Z5716 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6725,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3204,Z7338,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R Z7531 u104 104),(R u65 Z116 65)⟩,⟨Z1110,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6043,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2697,Z6879,Z2697,Z2697⟩⟩,⟨⟨(R u44 Z572 44),Z3663,Z7782,(R u44 Z572 44)⟩,⟨Z1249,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1249,Z1249⟩,⟨Z2222,Z6285,Z2222,Z2222⟩,⟨Z2889,Z7008,Z2889,Z2889⟩⟩,⟨⟨Z731,(R (R Z3988 u8 8) u72 72),Z731,Z731⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨Z2403,Z6600,Z2403,Z2403⟩,⟨(R u44 Z3066 44),(R (R Z7243 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z929,Z4464,Z929,Z929⟩,⟨(R u91 Z1596 91),(R Z5761 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2560 34),(R (R Z6761 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3258,Z7384,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3515,Z7555,(R Z188 u72 72)⟩,⟨Z1132,(R (R Z4776 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1958,Z6094,Z1958,Z1958⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6915 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z639,Z3749,(R Z7804 u104 104),Z639⟩,⟨(R Z1330 u10 10),(R (R Z4901 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2287 37),Z6341,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2925 57),Z7032,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z773,(R (R Z4044 u8 8) u72 72),Z773,Z773⟩,⟨Z1516,(R Z5468 u36 36),Z1516,Z1516⟩,⟨Z2431,(R Z6622 u104 104),Z2431,Z2431⟩,⟨(R u121 Z3136 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1630,(R (R Z5779 u36 36) u56 56),Z1630,Z1630⟩,⟨Z2600,Z6788,Z2600,Z2600⟩,⟨(R Z3288 u56 56),(R Z7426 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R Z7466 u104 104),(R u65 Z21 65)⟩,⟨Z1028,Z4644,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5852,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,Z6826,Z2656,Z2656⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3589,(R Z7663 u104 104),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨(R u71 Z1180 71),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u57 Z2067 57),(R (R Z6213 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2802,Z6944,Z2802,Z2802⟩⟩,⟨⟨Z675,Z3820,Z7843,Z675⟩,⟨(R u91 Z1387 91),(R Z5123 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z6394,Z2348,Z2348⟩,⟨(R u57 Z2948 57),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4220,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1539,Z5636,Z1539,Z1539⟩,⟨Z2451,Z6700,Z2451,Z2451⟩,⟨Z3184,Z7308,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3355,(R Z7504 u104 104),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u85 Z1072 85),Z4704,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1817,(R Z5997 u104 104),Z1817,Z1817⟩,⟨Z2685,(R Z6861 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u91 Z541 91),Z3633,Z7720,(R u91 Z541 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6240,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2840,Z6978,Z2840,Z2840⟩⟩,⟨⟨Z711,Z3873,Z711,Z711⟩,⟨(R u91 Z1422 91),(R Z5303 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z6525,Z2376,Z2376⟩,⟨(R u121 Z2980 121),(R (R Z7227 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z901,Z4368,Z901,Z901⟩,⟨(R u27 Z1565 27),Z5736,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),Z6729,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,Z7351,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3465,Z7536,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z4755 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1892 101),Z6047,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2706 37),Z6883,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u44 Z584 44),Z3689,Z7786,(R u44 Z584 44)⟩,⟨(R Z1253 u72 72),(R (R Z4883 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2229 44),Z6293,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2896,(R Z7013 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4004 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u85 Z1487 85),(R Z5421 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2411,(R Z6608 u104 104),Z2411,Z2411⟩,⟨Z3096,(R (R Z7247 u10 10) u74 74),Z3096,Z3096⟩⟩,⟨⟨Z933,Z4496,Z933,Z933⟩,⟨Z1608,(R Z5765 u36 36),Z1608,Z1608⟩,⟨Z2574,Z6767,Z2574,Z2574⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3545,Z7559,(R Z192 u72 72)⟩,⟨Z1136,(R (R Z4783 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),(R (R Z6174 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2762,Z6921,Z2762,Z2762⟩⟩,⟨⟨Z644,Z3754,(R Z7808 u104 104),Z644⟩,⟨(R Z1354 u74 74),(R Z5014 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2304 101),Z6360,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z793,(R Z4084 u36 36),Z793,Z793⟩,⟨Z1521,(R Z5472 u36 36),Z1521,Z1521⟩,⟨Z2435,(R Z6627 u104 104),Z2435,Z2435⟩,⟨(R u121 Z3143 121),(R (R Z7281 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1001,(R Z4564 u36 36),Z1001,Z1001⟩,⟨Z1641,(R Z5787 u36 36),Z1641,Z1641⟩,⟨Z2618,Z6792,Z2618,Z2618⟩,⟨Z3294,Z7431,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,Z7477,(R u65 Z26 65)⟩,⟨Z1032,(R Z4660 u56 56),Z1032,Z1032⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5894,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6834,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3596,Z7675,(R u1 Z417 1)⟩,⟨(R u85 Z1187 85),(R (R Z4840 u8 8) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),(R (R Z6220 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,Z6950,Z2806,Z2806⟩⟩,⟨⟨Z685,Z3833,Z7850,Z685⟩,⟨(R u91 Z1392 91),Z5143,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6449,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2952 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z828 u72 72),Z4272,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1543,Z5674,Z1543,Z1543⟩,⟨Z2455,(R (R Z6714 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3194,Z7315,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3373,Z7509,(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4724,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6022,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2689,Z6871,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z550 91),Z3641,Z7728,(R u91 Z550 91)⟩,⟨Z1232,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1232,Z1232⟩,⟨Z2181,(R Z6262 u104 104),Z2181,Z2181⟩,⟨Z2853,Z6987,Z2853,Z2853⟩⟩,⟨⟨(R Z718 u74 74),Z3879,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),Z5354,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z6578,Z2380,Z2380⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7233 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z909,Z4412,Z909,Z909⟩,⟨(R u27 Z1572 27),Z5746,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R (R Z6750 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3225,Z7368,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3472,(R Z7541 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R (R Z4759 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1898 101),Z6066,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),(R (R Z6905 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3694,Z7790,(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4887 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2236 44),Z6308,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2906 u104 104),Z7023,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4016 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1501,(R Z5450 u56 56),Z1501,Z1501⟩,⟨Z2416,(R Z6613 u104 104),Z2416,Z2416⟩,⟨(R Z3102 u108 108),(R (R Z7262 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4516 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,(R (R Z5770 u36 36) u56 56),Z1620,Z1620⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,⟨Z3268,(R Z7403 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z247,Z3550,Z7565,Z247⟩,⟨Z1140,(R (R Z4798 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u101 Z1996 101),(R (R Z6185 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6929,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z650,Z3776,(R Z7812 u104 104),Z650⟩,⟨(R Z1358 u74 74),Z5022,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2313 101),(R Z6369 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2936 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4124,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1526,(R Z5495 u56 56),Z1526,Z1526⟩,⟨Z2439,Z6660,Z2439,Z2439⟩,⟨Z3158,(R (R Z7285 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z1008,(R Z4580 u36 36),Z1008,Z1008⟩,⟨Z1647,Z5799,Z1647,Z1647⟩,⟨Z2626,(R Z6798 u104 104),Z2626,Z2626⟩,⟨Z3299,Z7442,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,Z7458,(R u1 Z5 1)⟩,⟨Z1018,Z4600,Z1018,Z1018⟩,⟨Z1652,(R Z5828 u56 56),Z1652,Z1652⟩,⟨Z2642,Z6804,Z2642,Z2642⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3569,Z7654,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1169 u7 7) u21 21),(R (R Z4806 u8 8) u72 72),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6192 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2790,Z6935,Z2790,Z2790⟩⟩,⟨⟨(R Z666 u69 69),Z3792,(R Z7817 u104 104),(R Z666 u69 69)⟩,⟨(R u91 Z1378 91),Z5033,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z6379,Z2325,Z2325⟩,⟨(R u121 Z2941 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z807,(R Z4176 u56 56),Z807,Z807⟩,⟨Z1532,(R Z5588 u36 36),Z1532,Z1532⟩,⟨Z2444,Z6681,Z2444,Z2444⟩,⟨Z3172,(R (R Z7291 u10 10) u74 74),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3331,Z7483,(R (R u65 Z34 65) u69 69)⟩,⟨Z1037,(R Z4677 u56 56),Z1037,Z1037⟩,⟨(R (R Z1786 u33 33) u36 36),Z5974,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2677,Z6851,Z2677,Z2677⟩⟩,⟨⟨(R Z455 u74 74),Z3613,Z7683,(R Z455 u74 74)⟩,⟨Z1201,(R (R Z4852 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6226 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R Z2830 u56 56),Z6956,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z697 u10 10),Z3859,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u27 Z1398 27),Z5192,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6480,Z2367,Z2367⟩,⟨(R u121 Z2973 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4300 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1552,(R Z5710 u36 36),Z1552,Z1552⟩,⟨(R (R Z2482 u104 104) u108 108),Z6720,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3201,Z7334,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3441,Z7518,(R u1 Z104 1)⟩,⟨Z1107,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1880 37),(R (R Z6035 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2694,Z6876,Z2694,Z2694⟩⟩,⟨⟨Z560,Z3649,(R Z7773 u104 104),Z560⟩,⟨Z1242,(R (R Z4873 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2219 u108 108),Z6273,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2858,Z7005,Z2858,Z2858⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z3976 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1446,(R Z5376 u36 36),Z1446,Z1446⟩,⟨Z2392,Z6593,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7239 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z920,Z4444,Z920,Z920⟩,⟨(R u91 Z1590 91),(R Z5758 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2554,(R (R Z6758 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3251,(R Z7375 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z182,Z3508,Z7552,Z182⟩,⟨(R u85 Z1129 85),(R (R Z4766 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1940 101),Z6082,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2740 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z618,Z3743,Z7795,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6326,Z2276,Z2276⟩,⟨(R u57 Z2914 57),Z7029,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u71 Z765 71),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1511,Z5463,Z1511,Z1511⟩,⟨Z2427,(R Z6619 u104 104),Z2427,Z2427⟩,⟨(R u57 Z3112 57),(R (R (R Z7268 u10 10) u74 74) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1627,(R Z5776 u36 36),Z1627,Z1627⟩,⟨(R Z2593 u98 98),Z6784,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3277,Z7409,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R Z7463 u104 104),(R u1 Z15 1)⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨Z1656,(R Z5849 u56 56),Z1656,Z1656⟩,⟨Z2647,(R Z6821 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z298 u69 69),Z3575,Z7659,(R Z298 u69 69)⟩,⟨(R u85 Z1176 85),(R (R Z4826 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z6204 u10 10) u74 74) u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2799,Z6941,Z2799,Z2799⟩⟩,⟨⟨Z671,Z3813,Z7836,Z671⟩,⟨(R u91 Z1383 91),Z5055,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z6384,Z2341,Z2341⟩,⟨(R u121 Z2945 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z815,Z4204,Z815,Z815⟩,⟨Z1536,(R Z5608 u36 36),Z1536,Z1536⟩,⟨(R u44 Z2448 44),Z6694,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3179,(R Z7299 u104 104),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3351,Z7488,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨Z1812,Z5985,Z1812,Z1812⟩,⟨Z2681,(R Z6858 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u27 Z524 27),Z3619,Z7701,(R u27 Z524 27)⟩,⟨Z1212,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1212,Z1212⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6232 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2836,(R Z6974 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z705,Z3864,Z705,Z705⟩,⟨(R u27 Z1403 27),Z5282,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z6513,Z2371,Z2371⟩,⟨(R u121 Z2977 121),(R (R Z7211 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z883,Z4352,Z883,Z883⟩,⟨(R u27 Z1559 27),Z5730,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6726,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3206,Z7341,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7533,(R u65 Z117 65)⟩,⟨Z1111,(R (R Z4749 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1889 101),Z6044,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2699,Z6880,Z2699,Z2699⟩⟩,⟨⟨(R u44 Z574 44),Z3665,Z7783,(R u44 Z574 44)⟩,⟨(R Z1250 u72 72),(R (R Z4880 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2224 44),Z6286,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2890,(R Z7010 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z734,(R (R Z3992 u8 8) u72 72),Z734,Z734⟩,⟨(R u85 Z1475 85),(R Z5404 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2404,(R Z6605 u104 104),Z2404,Z2404⟩,⟨(R u44 Z3069 44),(R (R Z7244 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z930,Z4468,Z930,Z930⟩,⟨(R u91 Z1597 91),(R Z5762 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,(R (R Z6762 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3259,Z7385,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3536,Z7556,(R Z189 u72 72)⟩,⟨Z1133,(R (R Z4777 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1959 37),Z6098,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2753,(R (R Z6916 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z640,Z3750,(R Z7805 u104 104),Z640⟩,⟨(R Z1331 u10 10),Z5011,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2290 37),Z6344,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2929 57),Z7033,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,(R (R Z4048 u8 8) u72 72),Z777,Z777⟩,⟨Z1518,(R (R Z5469 u36 36) u56 56),Z1518,Z1518⟩,⟨Z2432,(R Z6624 u104 104),Z2432,Z2432⟩,⟨(R u121 Z3137 121),(R (R Z7278 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z985,Z4552,Z985,Z985⟩,⟨Z1631,(R (R Z5783 u36 36) u56 56),Z1631,Z1631⟩,⟨Z2606,Z6789,Z2606,Z2606⟩,⟨(R Z3289 u56 56),Z7428,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R Z7467 u104 104),(R u65 Z22 65)⟩,⟨Z1029,Z4648,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5865 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,Z6827,Z2662,Z2662⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3591,(R Z7664 u104 104),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u71 Z1182 71),(R (R Z4836 u8 8) u72 72),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2093 121),(R (R Z6214 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2803,Z6945,Z2803,Z2803⟩⟩,⟨⟨Z679,Z3823,Z7844,Z679⟩,⟨(R u91 Z1388 91),(R Z5128 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z6396,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z7196 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4240 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1540,Z5656,Z1540,Z1540⟩,⟨(R u44 Z2452 44),Z6702,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3187,Z7311,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z7506,(R u65 Z62 65)⟩,⟨(R u85 Z1073 85),(R Z4712 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1854,(R Z5999 u104 104),Z1854,Z1854⟩,⟨Z2686,(R Z6862 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u91 Z544 91),Z3635,Z7721,(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6245,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2841,Z6980,Z2841,Z2841⟩⟩,⟨⟨Z712,Z3874,Z712,Z712⟩,⟨(R u91 Z1423 91),Z5320,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6528,Z2377,Z2377⟩,⟨(R u121 Z2981 121),(R (R Z7229 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),Z6730,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,(R Z7362 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,Z7537,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R Z4756 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1894 101),Z6054,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),(R (R Z6901 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z596,Z3690,Z7787,Z596⟩,⟨Z1254,(R (R Z4884 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u44 Z2230 44),Z6296,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2898,(R Z7014 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z751,(R (R Z4008 u8 8) u72 72),Z751,Z751⟩,⟨(R u85 Z1493 85),(R Z5433 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2412,(R Z6609 u104 104),Z2412,Z2412⟩,⟨(R Z3099 u108 108),(R (R (R Z7257 u10 10) u74 74) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z934,(R Z4500 u56 56),Z934,Z934⟩,⟨Z1609,(R Z5766 u36 36),Z1609,Z1609⟩,⟨Z2578,Z6768,Z2578,Z2578⟩,⟨Z3264,Z7395,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3546,Z7561,(R Z193 u72 72)⟩,⟨Z1137,(R (R Z4792 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1970 37),(R (R Z6176 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2771,(R Z6924 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z645,Z3756,(R Z7809 u104 104),Z645⟩,⟨Z1355,(R (R Z5017 u36 36) u56 56),Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z6365,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z796,Z4088,Z796,Z796⟩,⟨Z1522,Z5479,Z1522,Z1522⟩,⟨(R u44 Z2436 44),(R Z6628 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3144 121),(R (R Z7282 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1002,(R Z4568 u36 36),Z1002,Z1002⟩,⟨Z1642,Z5789,Z1642,Z1642⟩,⟨Z2620,Z6794,Z2620,Z2620⟩,⟨Z3295,Z7432,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z7478,(R u65 Z27 65)⟩,⟨Z1033,Z4664,Z1033,Z1033⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5954,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6835,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3598,Z7676,(R u1 Z424 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R Z4842 u8 8) u72 72),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2112,(R (R Z6221 u10 10) u74 74),Z2112,Z2112⟩,⟨Z2817,(R Z6951 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z686,Z3835,Z7851,Z686⟩,⟨(R u91 Z1393 91),(R Z5144 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R Z6461 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z829 u72 72),(R Z4276 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1545,Z5677,Z1545,Z1545⟩,⟨Z2464,Z6715,Z2464,Z2464⟩,⟨Z3196,Z7316,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7510,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4728,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6026,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2690,Z6872,Z2690,Z2690⟩⟩,⟨⟨(R u91 Z554 91),Z3642,Z7730,(R u91 Z554 91)⟩,⟨Z1234,(R (R Z4868 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2188,(R Z6264 u104 104),Z2188,Z2188⟩,⟨Z2854,Z6990,Z2854,Z2854⟩⟩,⟨⟨(R Z719 u74 74),Z3881,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1427 91),Z5366,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z6580,Z2381,Z2381⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7234 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z910,Z4416,Z910,Z910⟩,⟨(R u91 Z1580 91),(R Z5747 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z6752 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3231,(R Z7371 u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3473,(R Z7542 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),(R (R Z4761 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1899 101),Z6068,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),(R (R Z6906 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3696,Z7791,(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4888 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2239 44),Z6316,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2908 u104 104),Z7024,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4020 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1504,(R Z5454 u36 36),Z1504,Z1504⟩,⟨Z2418,(R Z6614 u104 104),Z2418,Z2418⟩,⟨(R Z3103 u108 108),(R (R Z7263 u10 10) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1621,(R Z5771 u36 36),Z1621,Z1621⟩,⟨(R Z2588 u98 98),Z6774,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3270,Z7405,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3563,Z7566,(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,(R (R Z4802 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 (R u71 Z1997 71) 101),(R (R Z6186 u10 10) u74 74),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6930,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z654,Z3780,(R Z7813 u104 104),Z654⟩,⟨(R u27 Z1367 27),Z5023,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2316 101),(R Z6370 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2937 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4140,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1527,(R Z5505 u56 56),Z1527,Z1527⟩,⟨(R u44 Z2440 44),Z6665,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3160,(R (R Z7287 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨Z1011,(R Z4584 u36 36),Z1011,Z1011⟩,⟨Z1648,Z5801,Z1648,Z1648⟩,⟨Z2627,Z6800,Z2627,Z2627⟩,⟨Z3300,(R Z7453 u104 104),Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3306,Z7459,(R u1 Z8 1)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨Z1653,(R Z5843 u56 56),Z1653,Z1653⟩,⟨Z2644,Z6805,Z2644,Z2644⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3570,Z7655,(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1170 u21 21),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2792,Z6937,Z2792,Z2792⟩⟩,⟨⟨(R Z668 u69 69),Z3799,Z7833,(R Z668 u69 69)⟩,⟨(R u91 Z1379 91),Z5035,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨(R u121 Z2942 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z809,Z4180,Z809,Z809⟩,⟨Z1533,Z5591,Z1533,Z1533⟩,⟨Z2445,Z6684,Z2445,Z2445⟩,⟨Z3173,(R (R Z7292 u10 10) u74 74),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7484,Z35⟩,⟨Z1038,(R Z4680 u56 56),Z1038,Z1038⟩,⟨(R (R Z1787 u33 33) u36 36),Z5975,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2678,Z6853,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3615,Z7685,Z512⟩,⟨Z1202,(R (R Z4853 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u44 (R u34 Z2131 34) 44),(R (R Z6228 u10 10) u74 74),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R Z2831 u56 56),Z6957,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨(R u27 Z1399 27),Z5199,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6486,Z2368,Z2368⟩,⟨(R u121 Z2974 121),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R Z5711 u36 36),Z1553,Z1553⟩,⟨(R (R Z2483 u104 104) u108 108),Z6722,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3202,(R Z7335 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3443,Z7519,(R Z113 u7 7)⟩,⟨Z1108,(R (R Z4744 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1881 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2695,Z6877,Z2695,Z2695⟩⟩,⟨⟨Z565,Z3651,(R Z7774 u104 104),Z565⟩,⟨Z1245,(R (R Z4874 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2220 u108 108),Z6276,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2886,Z7006,Z2886,Z2886⟩⟩,⟨⟨Z724,(R (R Z3980 u8 8) u72 72),Z724,Z724⟩,⟨Z1447,(R (R Z5378 u36 36) u56 56),Z1447,Z1447⟩,⟨Z2394,Z6594,Z2394,Z2394⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z921,(R Z4456 u56 56),Z921,Z921⟩,⟨(R u91 Z1591 91),(R Z5759 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u34 Z2557 34),(R (R Z6759 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3252,(R Z7376 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z183,Z3509,Z7553,Z183⟩,⟨(R u85 Z1130 85),(R (R Z4767 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1941 101),Z6084,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6913 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z621,Z3745,Z7796,Z621⟩,⟨Z1307,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z6329,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2918 57),Z7030,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u71 Z768 71),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1513,(R Z5464 u36 36),Z1513,Z1513⟩,⟨Z2429,(R Z6620 u104 104),Z2429,Z2429⟩,⟨(R u57 Z3117 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z973 91),(R Z4540 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R Z5777 u36 36),Z1628,Z1628⟩,⟨Z2594,(R Z6785 u104 104),Z2594,Z2594⟩,⟨Z3280,Z7410,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3310,(R Z7464 u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z1026,(R Z4636 u56 56),Z1026,Z1026⟩,⟨Z1657,Z5850,Z1657,Z1657⟩,⟨Z2649,Z6823,Z2649,Z2649⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3577,(R Z7661 u104 104),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R (R Z4827 u8 8) u72 72),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6209 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2800,Z6942,Z2800,Z2800⟩⟩,⟨⟨Z673,Z3814,Z7838,Z673⟩,⟨(R u91 Z1384 91),Z5113,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z6388,Z2342,Z2342⟩,⟨Z2946,(R (R Z7191 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z819,Z4212,Z819,Z819⟩,⟨Z1537,(R (R Z5613 u36 36) u56 56),Z1537,Z1537⟩,⟨Z2449,Z6696,Z2449,Z2449⟩,⟨Z3180,Z7301,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z7501,(R u1 Z41 1)⟩,⟨(R u85 Z1069 85),(R Z4696 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1813,Z5987,Z1813,Z1813⟩,⟨Z2683,(R Z6859 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z529 27),Z3620,Z7702,(R u27 Z529 27)⟩,⟨(R Z1223 u56 56),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6233,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2837,Z6976,Z2837,Z2837⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨(R u27 Z1404 27),Z5292,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2373,Z6517,Z2373,Z2373⟩,⟨(R u121 Z2978 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z896,(R Z4356 u56 56),Z896,Z896⟩,⟨(R u27 Z1560 27),(R Z5734 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6727,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3208,Z7347,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7534,(R u65 Z118 65)⟩,⟨Z1112,(R (R Z4752 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1890 101),Z6045,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z6881,Z2700,Z2700⟩⟩,⟨⟨Z582,Z3668,Z7784,Z582⟩,⟨(R Z1251 u72 72),(R (R Z4881 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2226 44),Z6288,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2892,(R Z7011 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R Z745 u7 7),(R (R Z3996 u8 8) u72 72),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R u85 Z1481 85),Z5415,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,(R Z6606 u104 104),Z2406,Z2406⟩,⟨Z3074,(R (R Z7245 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z931,Z4472,Z931,Z931⟩,⟨(R u91 Z1598 91),(R Z5763 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,(R (R Z6763 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3260,Z7386,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3539,Z7557,(R Z190 u72 72)⟩,⟨Z1134,(R (R Z4781 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1960 37),(R (R Z6169 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2758,Z6917,Z2758,Z2758⟩⟩,⟨⟨Z642,Z3752,(R Z7806 u104 104),Z642⟩,⟨Z1344,(R Z5012 u36 36),Z1344,Z1344⟩,⟨(R u37 Z2291 37),Z6354,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2930 121),Z7034,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,⟨Z1519,(R Z5470 u36 36),Z1519,Z1519⟩,⟨Z2433,(R Z6625 u104 104),Z2433,Z2433⟩,⟨(R u121 Z3138 121),(R (R Z7279 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z989,(R Z4556 u36 36),Z989,Z989⟩,⟨Z1635,(R (R Z5784 u36 36) u56 56),Z1635,Z1635⟩,⟨Z2613,Z6790,Z2613,Z2613⟩,⟨(R Z3290 u56 56),Z7429,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3314,Z7474,(R u65 Z23 65)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6830,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3593,(R Z7665 u104 104),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u71 Z1184 71),(R (R Z4838 u8 8) u72 72),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2100 121),(R (R Z6217 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2804,Z6947,Z2804,Z2804⟩⟩,⟨⟨Z680,Z3824,Z7846,Z680⟩,⟨(R u91 Z1389 91),Z5140,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z6398,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z826,Z4244,Z826,Z826⟩,⟨Z1541,(R (R Z5668 u36 36) u56 56),Z1541,Z1541⟩,⟨(R u44 Z2453 44),Z6708,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3192,(R Z7312 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z7507,(R u65 Z64 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4716 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6016,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2687,Z6869,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z546 91),Z3637,Z7725,(R u91 Z546 91)⟩,⟨Z1229,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1229,Z1229⟩,⟨Z2170,Z6249,Z2170,Z2170⟩,⟨Z2845,Z6983,Z2845,Z2845⟩⟩,⟨⟨Z713,Z3875,Z713,Z713⟩,⟨(R u91 Z1424 91),Z5333,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,(R Z6569 u104 104),Z2378,Z2378⟩,⟨(R u121 Z2982 121),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z906,(R Z4384 u36 36),Z906,Z906⟩,⟨(R u27 Z1570 27),(R Z5739 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),(R (R Z6748 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3219,Z7364,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3470,Z7538,(R u65 Z129 65)⟩,⟨(R u85 Z1122 85),(R (R Z4757 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1895 101),Z6057,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2712 37),(R (R Z6902 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z608,Z3691,Z7788,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),Z6301,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2900,(R Z7015 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u71 Z752 71),(R (R (R Z4009 u8 8) u36 36) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1496,Z5436,Z1496,Z1496⟩,⟨Z2414,(R Z6610 u104 104),Z2414,Z2414⟩,⟨Z3100,(R (R Z7259 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z935,Z4508,Z935,Z935⟩,⟨Z1614,(R Z5767 u36 36),Z1614,Z1614⟩,⟨Z2580,Z6770,Z2580,Z2580⟩,⟨Z3265,Z7399,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3547,Z7562,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1138,(R (R Z4793 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1972 37),(R (R Z6177 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6926,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z647,Z3763,(R Z7810 u104 104),Z647⟩,⟨(R Z1356 u74 74),(R Z5018 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2310 101),Z6366,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4108 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1524,(R Z5490 u56 56),Z1524,Z1524⟩,⟨Z2437,Z6656,Z2437,Z2437⟩,⟨(R u121 Z3150 121),(R (R Z7283 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z1005,(R Z4572 u36 36),Z1005,Z1005⟩,⟨Z1643,Z5790,Z1643,Z1643⟩,⟨Z2621,Z6795,Z2621,Z2621⟩,⟨Z3297,Z7435,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,Z7480,(R u65 Z31 65)⟩,⟨Z1034,Z4668,Z1034,Z1034⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5956,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2674,Z6837,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z443 65),Z3602,Z7678,(R u65 Z443 65)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R (R Z4846 u8 8) u72 72),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨Z2117,(R (R Z6222 u10 10) u74 74),Z2117,Z2117⟩,⟨Z2824,Z6953,Z2824,Z2824⟩⟩,⟨⟨Z687,Z3839,Z7852,Z687⟩,⟨(R u27 Z1395 27),(R Z5150 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2358,(R Z6464 u104 104),Z2358,Z2358⟩,⟨(R u57 Z2954 57),(R (R Z7201 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z830,Z4280,Z830,Z830⟩,⟨Z1546,(R Z5689 u56 56),Z1546,Z1546⟩,⟨Z2465,Z6716,Z2465,Z2465⟩,⟨Z3198,Z7317,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3376,Z7513,(R u1 Z90 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4732,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6028,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2691,Z6873,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z555 91),Z3644,(R Z7770 u104 104),(R u91 Z555 91)⟩,⟨Z1236,(R (R Z4869 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2207,Z6269,Z2207,Z2207⟩,⟨Z2855,(R Z7001 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z720 u74 74),Z3882,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1428 91),Z5370,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z6588,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7235 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z911,Z4428,Z911,Z911⟩,⟨(R u91 Z1584 91),(R Z5748 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 Z2547 34),(R (R Z6753 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3234,(R Z7372 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3475,(R Z7543 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1126 85),(R (R Z4762 u8 8) u72 72),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1901 101),(R Z6070 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),(R (R Z6908 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3726,Z7792,(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2242 44),(R Z6317 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2909 u104 104),Z7025,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4024 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1506,Z5457,Z1506,Z1506⟩,⟨Z2420,(R Z6616 u104 104),Z2420,Z2420⟩,⟨Z3105,(R (R Z7264 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1622,(R Z5773 u36 36),Z1622,Z1622⟩,⟨(R Z2590 u98 98),Z6776,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3271,Z7406,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3564,Z7638,(R (R Z270 u8 8) u38 38)⟩,⟨Z1147,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1998 101),(R (R Z6188 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2781,Z6931,Z2781,Z2781⟩⟩,⟨⟨Z656,Z3784,(R Z7814 u104 104),Z656⟩,⟨(R u27 Z1368 27),Z5026,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2317 101),(R Z6371 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2938 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4148,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1528,Z5507,Z1528,Z1528⟩,⟨(R u44 Z2441 44),Z6666,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3166,(R (R Z7288 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z1013,(R Z4588 u36 36),Z1013,Z1013⟩,⟨Z1649,(R Z5803 u56 56),Z1649,Z1649⟩,⟨Z2630,Z6801,Z2630,Z2630⟩,⟨Z3301,Z7455,Z3301,Z3301⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)
