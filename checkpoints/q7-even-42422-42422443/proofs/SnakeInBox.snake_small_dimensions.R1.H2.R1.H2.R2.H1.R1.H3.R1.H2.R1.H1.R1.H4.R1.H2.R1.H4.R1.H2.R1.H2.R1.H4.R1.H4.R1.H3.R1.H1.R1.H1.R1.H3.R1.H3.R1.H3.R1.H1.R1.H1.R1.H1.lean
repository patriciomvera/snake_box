import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 837761899331797032) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728417) (lf 8264979113515059462196) (lf 141300197728417) (lf 141300197728417)) (node (lf 132506789388489) (lf 1622086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767399558) (lf 3539301) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511117) (lf 1144052853481914492) (lf 103915728511117) (lf 103915728511117)) (node (lf 1053962173398220994) (lf 9298194966416557129828) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 141303419363565) (lf 130857453863016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087250788484) (lf 109964250251288) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8855301943827363070096) (lf 6641611578635998052380) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8120868889) (lf 122055186694156) (lf 8120868889) (lf 8120868889)) (lf 16980598971)) (node (node (lf 103914654638221) (lf 131954483134528) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570810909) (lf 8412490009113151242280) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 130852219371546) (lf 15504007331) (lf 15504007331)) (lf 141304358772929))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 1026915282704957484) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 8265105217603160948794) (lf 1859779) (lf 1859779)) (node (lf 7315742819) (lf 140753058660456) (lf 7315742819) (lf 7315742819))) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 1080950782188306456) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 7305631303900850290696) (lf 14966972615) (lf 14966972615)) (lf 1666398940121808978)) (node (node (lf 14429642887) (lf 1144021518205829148) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1026930676673052700) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 130851279847436) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 1117009268907638868) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 1035937876733116456) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079493) (lf 103364830920736) (lf 134706081079493) (lf 134706081079493)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378440712) (lf 1135012668878323776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 1080987068756918336) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517228) (lf 8191246184813662093372) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 97316511015049) (lf 3375485) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 8486340027006813945880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (lf 7852564565)) (node (node (lf 17044376608787) (lf 131954482970668) (lf 17044376608787) (lf 17044376608787)) (node (lf 16711688377) (lf 9298194926834138529820) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 122055320911886) (lf 122610245099679) (lf 122610245099679)) (lf 141304358985951)) (node (node (lf 8191210140077751713934) (lf 1117019164512288870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 9372080988917983051816) (lf 8523341871) (lf 8523341871)) (node (lf 13208364209366475784230) (lf 8191246169420499304480) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3260685))) (node (node (node (lf 1188972293469052934) (lf 3211601) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128654538801314) (lf 1035951069262037088) (lf 128654538801314) (lf 128654538801314)) (node (lf 127556839309448) (lf 139654084493438) (lf 127556839309448) (lf 127556839309448)) (node (lf 13503584176538449985582) (lf 122059079008326) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1728659) (lf 107214464483380) (lf 1728659) (lf 1728659)) (node (lf 132504104607919) (lf 900806797361922076) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 9445372553860781031436) (lf 122609976631447) (lf 122609976631447)) (lf 141303956283625)) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 9150395795362336374814) (lf 16845856923) (lf 16845856923)) (node (lf 1056865) (lf 129751902421006) (lf 1056865) (lf 1056865)) (lf 70927023808577)) (node (node (lf 106113677910173) (lf 1008892088102420508) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862534705) (lf 1080989266438029356) (lf 70922862534705) (lf 70922862534705)) (node (lf 57731273498665) (lf 130853695766576) (lf 57731273498665) (lf 57731273498665)) (lf 3440925)))) (node (node (node (node (lf 155655) (lf 3359023) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 963862688898400296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 9297996781644673400884) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803273) (lf 130855172161606) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 1062952877965025420) (lf 7822122132363240767512) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 129756131000460) (lf 1135043461646352504) (lf 129756131000460) (lf 129756131000460)) (node (lf 141303419363505) (lf 140753461313646) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080579607) (lf 1035935126880305176) (lf 2080579607) (lf 2080579607)) (node (lf 12685090997) (lf 8412526031313100505116) (lf 12685090997) (lf 12685090997)) (node (lf 6376087635) (lf 140746884644876) (lf 6376087635) (lf 6376087635)) (lf 16846119099)) (node (node (lf 18144022454287) (lf 116561655914580) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187741) (lf 8264925063722461151272) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 7305793443383040573466) (lf 59930162520133) (lf 59930162520133)) (lf 141304224686305))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 864790094165835828) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259480481796) (lf 9150593969139103825978) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 1080956279746527256) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 122054918258696) (lf 14966972559) (lf 14966972559)) (lf 2056419)) (node (node (lf 2214797321) (lf 131954482855966) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 9150539909450900865052) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 9445732841830971326476) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527037)) (node (node (lf 122608365609119) (lf 1117010368419266646) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 1144024267790204968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099005867797004484) (lf 122056528871456) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 126457260146790) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 1135039060378615872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 108864805060676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97317584773261) (lf 3539325) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 1080969473886257176) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 127552476479496) (lf 14430134419) (lf 14430134419)) (lf 16712114405)) (node (node (lf 85232590957989897477251082) (lf 109964250431534) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 140747018862606) (lf 140202699514015) (lf 140202699514015)) (lf 140204578824415)) (node (node (lf 53328528793629) (lf 139654084452478) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 9150422824656682041388) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 122056528871456) (lf 131407277777095) (lf 131407277777095)) (lf 3211535))) (node (node (node (lf 110511187370119) (lf 3342673) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417261) (lf 1144037460319125600) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 9150548947436481200212) (lf 876635) (lf 876635)) (node (lf 140203907735783) (lf 140750776959046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147957907) (lf 13423370384) (lf 12147957907) (lf 12147957907)) (node (lf 106114751766673) (lf 9371657643955939688476) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060220809366) (lf 8559982881516640485388) (lf 122060220809366) (lf 122060220809366)) (lf 140754200461496)) (node (node (lf 33537319477261) (lf 954870335869190202) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311931) (lf 9150422816960100646942) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490593) (lf 9445777878926756741134) (lf 141302345490593) (lf 141302345490593)) (lf 70926889394241)) (node (node (lf 123705863954585) (lf 1134992877669023772) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 8264952088618760306734) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361843598311464) (lf 1540156) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 131952670801960) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595480224) (lf 9298167918430513791028) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9150666052579048063176) (lf 1933420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1206988891270258698) (lf 3195245) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61027123601455) (lf 9150287705672744402968) (lf 61027123601455) (lf 61027123601455)) (node (lf 909391) (lf 76974940848136) (lf 909391) (lf 909391)) (lf 141303419314353)) (node (node (lf 5838725143) (lf 1144021517937393688) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 7896044218846057807900) (lf 1564857) (lf 1564857)) (node (lf 8255135771) (lf 108861046964236) (lf 8255135771) (lf 8255135771)) (lf 68727732019261)) (node (node (lf 52228882915351) (lf 126457260564582) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399599773) (lf 8264979106917989695528) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604255219359170628) (lf 8707755000186771390490) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141303956119745))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 864793392700719162) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 9150620990736868098106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 3375481) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131403519221903) (lf 9297942723055982067736) (lf 131403519221903) (lf 131403519221903)) (node (lf 22549364814) (lf 140746616209416) (lf 22549364814) (lf 22549364814)) (lf 2007157)) (node (node (lf 10268893321) (lf 109964250382376) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 8486511165991677591580) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 84671925010446) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609204256956)) (node (node (lf 122608365592731) (lf 1035951072684589152) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616163) (lf 140748226822176) (lf 61029942616163) (lf 61029942616163)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432255142) (lf 139651399680126) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 110514274869385) (lf 131956429357152) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855504637150434525356) (lf 127556503011396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721505079378060) (lf 3441023) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1369129474381414440) (lf 8265105198911463276568) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916741) (lf 8781695088973470040072) (lf 14295916741) (lf 14295916741)) (lf 16980549845)) (node (node (lf 120409073885339) (lf 1116999921649516590) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751533025091610) (lf 1080956280149180446) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9371954918371161129118) (lf 107761669537806) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061709118423230)) (node (node (lf 53330676293661) (lf 756688309945958424) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 131954818514988) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 140748226822176) (lf 131407143297191) (lf 131407143297191)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3244383) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 131956831551590) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 9298185957018279116896) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 8781713137456840015942) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474329) (lf 125357412974692) (lf 14295474329) (lf 14295474329)) (node (lf 132504104607913) (lf 8412471988117571960860) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272597) (lf 87970325725196) (lf 6510272597) (lf 6510272597)) (lf 8523849851)) (node (node (lf 10805813403) (lf 1135014320964337722) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860077) (lf 8486511167091189219358) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668512) (lf 87971265249306) (lf 140752589668512) (lf 140752589668512)) (lf 14167680482238152835136)) (node (node (lf 106113677893785) (lf 963857191340261406) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744829) (lf 8412553062806469427246) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608659657) (lf 130854501072956) (lf 128108608659657) (lf 128108608659657)) (lf 3244321)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 864785696119324716) (lf 2751782947) (lf 2751782947)) (node (lf 581699) (lf 1080969476167958586) (lf 581699) (lf 581699)) (node (lf 9150666052579047833768) (lf 129757271130206) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 774704907479523460) (lf 3162479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142112670088899641358) (lf 6641539518842936737816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302181903) (lf 84671522357256) (lf 5302181903) (lf 5302181903)) (lf 1153054011731804336)) (node (node (lf 10671546515) (lf 963877533110681628) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 9297996768450533867548) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 9445624755439914237964) (lf 14698569883) (lf 14698569883)) (lf 14020102025499227619388)) (node (node (lf 88521357615255) (lf 139651400097918) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138589) (lf 8265006128515753967656) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307497681093) (lf 127553684439066) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171569856))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 1116994971833925690) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 1008916280579457088) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 107764756545596) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583343) (lf 9297969744653746339864) (lf 16040583343) (lf 16040583343)) (node (lf 2752608) (lf 8707709954294892953608) (lf 2752608) (lf 2752608)) (lf 8121131061)) (node (node (lf 12416393353) (lf 1116999921246863400) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 103363622961166) (lf 123710025162911) (lf 123710025162911)) (lf 14093889002893577273406)) (node (node (lf 8191075032088930599054) (lf 1144037463741677664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 9298194933431208296488) (lf 4228341807) (lf 4228341807)) (node (lf 61029808365639) (lf 8560136014899087638560) (lf 61029808365639) (lf 61029808365639)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 11745468579) (lf 1008923973939626070) (lf 11745468579) (lf 11745468579)) (node (lf 110514207752328) (lf 1117018065336205412) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 8560289157077627813956) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 107212853870620) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 9298167903037351002136) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151175) (lf 78074720927756) (lf 5839151175) (lf 5839151175)) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 1008913530995081268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 8264925058224903012382) (lf 12685107355) (lf 12685107355)) (node (lf 794719) (lf 8191246159524894654478) (lf 794719) (lf 794719)) (lf 70927023841401)) (node (node (lf 10625756967207516225564) (lf 756690508969213980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 1071984270166769830) (lf 108863462883376) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3162395))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 138554572406908) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 1144046261780856928) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 129757271130206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295670941) (lf 138551552508028) (lf 14295670941) (lf 14295670941)) (node (lf 8855301943827497320616) (lf 9297915703657241051164) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272537) (lf 103363488743436) (lf 6510272537) (lf 6510272537)) (lf 8523833403)) (node (node (lf 12684861595) (lf 963877535526600768) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 9150611968144450551838) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 108861986488346) (lf 15504023779) (lf 15504023779)) (lf 141304358969585)) (node (node (lf 123708011454621) (lf 1144001176435408926) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 1026930677881012270) (lf 106115557171377) (lf 106115557171377)) (node (lf 132506789404841) (lf 122058944790596) (lf 132506789404841) (lf 132506789404841)) (lf 3359011))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 864783497096069160) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288670369) (lf 8486340042399976734772) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789388457) (lf 122059079008326) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399556) (lf 3359079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 6420169582758764707864) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480325) (lf 9371981942711529554020) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107185) (lf 140753058660456) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087519223940) (lf 954870333587488792) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1387172460931514421) (lf 900815593455075356) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8120967193) (lf 127552744914956) (lf 8120967193) (lf 8120967193)) (lf 17114816747)) (node (node (lf 12684861581) (lf 1116999922857476160) (lf 12684861581) (lf 12684861581)) (node (lf 68723570745373) (lf 8486276985408123666472) (lf 68723570745373) (lf 68723570745373)) (node (lf 8634112179769926238370) (lf 96767358402586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751857))) (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 1116987275252531244) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 9150548933142830039098) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 130857722298476) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 12819243183) (lf 9150296712871999160344) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 103363220307976) (lf 16040714439) (lf 16040714439)) (lf 2056437)) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 1117002669220626460) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 140746884644876) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 122606352326807) (lf 1135023667417153620) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 131954818482216) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229124) (lf 107762877497376) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 116561655496788) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 9298167925027583557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873069) (lf 127555966140476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97317584773263) (lf 3391869) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 9150422813661565763608) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8191246156226359771144) (lf 14698586323) (lf 14698586323)) (lf 7852564533)) (node (node (lf 32437673631771) (lf 1116999921515298860) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 1117024659453181980) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 127552879132686) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887647)) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 8264952087519248678956) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777123) (lf 8707755003485306273824) (lf 131407277777123) (lf 131407277777123)) (lf 3293453))) (node (node (node (lf 1188972293469052932) (lf 3244369) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128655344124076) (lf 131956428898400) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 1135043458961997944) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 127556637229126) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 107214867136570) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849681) (lf 7895918118056491204636) (lf 132503030849681) (lf 132503030849681)) (node (lf 118211661586583) (lf 84671790792716) (lf 118211661586583) (lf 118211661586583)) (lf 141303956185273)) (node (node (lf 18143888236557) (lf 1144021519816441908) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 794657) (lf 130851414065166) (lf 794657) (lf 794657)) (lf 70927023611969)) (node (node (lf 123705863954589) (lf 1026906486611935260) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862469153) (lf 9150611975841031946284) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500754985) (lf 140749300564016) (lf 66527500754985) (lf 66527500754985)) (lf 3490077)))) (node (node (node (node (lf 548871) (lf 3408175) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 1008898685172187176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7121298999747529801888) (lf 1026930678283665460) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803241) (lf 140750776959046) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7895909108658213191704) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1144050660901109880) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 8707908159957497610334) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910023) (lf 131954482806808) (lf 1677910023) (lf 1677910023)) (node (lf 16443220149) (lf 8486313007608072929308) (lf 16443220149) (lf 16443220149)) (node (lf 8255168603) (lf 103363488743436) (lf 8255168603) (lf 8255168603)) (lf 9372081034554964132026)) (node (node (lf 52229017165851) (lf 117661167542358) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971973) (lf 107762474844186) (lf 59930430971973) (lf 59930430971973)) (lf 141304224686273))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1008905282241953844) (lf 15503515811) (lf 15503515811)) (node (lf 112713432342661) (lf 9298167921729048674362) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726115) (lf 108863462883376) (lf 15906726115) (lf 15906726115))) (node (node (lf 87420906365063) (lf 3473779) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 8412490000317058220056) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 127552476479496) (lf 16040714383) (lf 16040714383)) (lf 2056403)) (node (node (lf 3825410057) (lf 1116999920575774750) (lf 3825410057) (lf 3825410057)) (node (lf 4362543129) (lf 8265105201110486532124) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 9445777877827245113356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153060609606975676)) (node (node (lf 87421577519247) (lf 1135024766928781398) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 8486511172588747358248) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260036) (lf 127554087092256) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 16107765904) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466154191170060422) (lf 1144046259633373248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 8781541999571487998020) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97317584773257) (lf 3359103) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605737) (lf 7896161310237346398232) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 129751499767816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389)) (node (node (lf 85232590957989897410068490) (lf 1008913530592428078) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638710399003) (lf 6862945487022662680606) (lf 34638710399003) (lf 34638710399003)) (node (lf 9371954918371161194702) (lf 96766553096206) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1135043458626453624) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 8265006130714777223212) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 127554087092256) (lf 131407277777063) (lf 131407277777063)) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3227993) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 131956697333860) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 9150593983432754987092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192058031) (lf 8707863110767084290118) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295441555) (lf 116561319952468) (lf 14295441555) (lf 14295441555)) (node (lf 132504104607917) (lf 6641584557038233780252) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211594469526) (lf 8781343810401557757964) (lf 118211594469526) (lf 118211594469526)) (lf 136905574121656)) (node (node (lf 1279039888305635340) (lf 963877535123947578) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 33539064504349) (lf 1008916278297755678) (lf 33539064504349) (lf 33539064504349)) (node (lf 17181712606) (lf 9445804900524521013262) (lf 17181712606) (lf 17181712606)) (lf 70926620958785)) (node (node (lf 106113677910161) (lf 1144000076923781148) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268019740704) (lf 8486313017503677579310) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598295080) (lf 122058407919676) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1116985076229275688) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933327044768) (lf 9150620987438333214772) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9150666052579048063144) (lf 1949806) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 9297861658262689251352) (lf 61026184060943) (lf 61026184060943)) (node (lf 647183) (lf 78074452492296) (lf 647183) (lf 647183)) (lf 1153054011731837160)) (node (node (lf 10268893331) (lf 878307490923020316) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 8191246158425383026700) (lf 14967070931) (lf 14967070931)) (lf 70926889558125)) (node (node (lf 52228882915343) (lf 16107765955) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 8486340035802906968104) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382426180) (lf 8781541976481743814682) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 954865385248292922) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9298194943326812946490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958123) (lf 130853695766576) (lf 1958123) (lf 1958123))) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419407) (lf 6862999526919656341528) (lf 11745419407) (lf 11745419407)) (node (lf 2752590) (lf 96766150443016) (lf 2752590) (lf 2752590)) (lf 8389599349)) (node (node (lf 88520954929289) (lf 1008913530189774888) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 1080987066340999196) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 87970459942926) (lf 123710025195735) (lf 123710025195735)) (lf 2089087)) (node (node (lf 122606218043535) (lf 131956429316192) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 9371954888128416448552) (lf 4362592303) (lf 4362592303)) (node (lf 57731273482311) (lf 96767761055776) (lf 57731273482311) (lf 57731273482311)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957384) (lf 1008922874427998292) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 1117015866312949856) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 129755526299716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 792721505079378056) (lf 3539327) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751783085) (lf 9150548914451132366872) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 8781713103371979554824) (lf 16443416773) (lf 16443416773)) (lf 16980549813)) (node (node (lf 102815008776339) (lf 1135014320159031342) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414197357364863002) (lf 7895981169550786134046) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 9371954918370892693662) (lf 8560172033800502018062) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153061708313116862)) (node (node (lf 53330676293657) (lf 963853892805378072) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 1117002670294368300) (lf 12819226783) (lf 12819226783)) (node (lf 1071984270166999238) (lf 8707908125872637149216) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424531))) (node (node (node (lf 110511187435657) (lf 3277151) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351139265865973805) (lf 1117019161089736806) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1925325) (lf 9150621011627589025888) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 9445795924111591833670) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147957893) (lf 126456924602470) (lf 12147957893) (lf 12147957893)) (node (lf 132503030800529) (lf 8486258964412544385052) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120885333) (lf 8560009903114404757516) (lf 8120885333) (lf 8120885333)) (lf 8389615707)) (node (node (lf 88521223397517) (lf 1144021520219095098) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 1080987066475216926) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181712544) (lf 8560009910810986151962) (lf 17181712544) (lf 17181712544)) (lf 141304359002353)) (node (node (lf 123705863938201) (lf 1008893187614048286) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 8486340039101441851438) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659625) (lf 140750105870396) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 109962706681900) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 1008916280176803898) (lf 1614019) (lf 1614019)) (node (lf 9150666052578913616040) (lf 130856782774366) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918820095555379332) (lf 3211631) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11142328850567662002214) (lf 6862900447727854010392) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 7305604282303086018568) (lf 7449862223) (lf 7449862223)) (lf 1153054011597586608)) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 9371783744745506291740) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 122055186694156) (lf 16846119067) (lf 16846119067)) (lf 14020088513050675347516)) (node (node (lf 88521357615247) (lf 963886881576763476) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472885) (lf 1080969474959999016) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 129752707727386) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 1135009370343440442) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504854511682) (lf 1026930679088971840) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792429613) (lf 8560172059089269456956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520417992845) (lf 3539321) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040452239) (lf 900822190256504856) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 8781496930589865377800) (lf 1728595) (lf 1728595)) (lf 8389566565)) (node (node (lf 101715631349897) (lf 1135014319756378152) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 8486529180390187106332) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 107761669537806) (lf 140202833862863) (lf 140202833862863)) (lf 115457138711704186097745982)) (node (node (lf 8191210140627843104918) (lf 131956697751652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 9371981909726180720680) (lf 4228341791) (lf 4228341791)) (node (lf 13208364209916567371814) (lf 107762877497376) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3162443) (lf 22541666164741) (lf 22541666164741)) (node (lf 12550774947) (lf 131955757809750) (lf 12550774947) (lf 12550774947)) (node (lf 1044945627757707400) (lf 1117019164847833190) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 9445732872617296904260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1234031379621265427) (lf 107212988088350) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 97318524493969) (lf 9298194924635115274264) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376054855) (lf 8190993956846249820172) (lf 6376054855) (lf 6376054855)) (lf 2039929)) (node (node (lf 981886983952629915) (lf 1026927929504596020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 6862999530218191224862) (lf 16845873339) (lf 16845873339)) (node (lf 8657838175) (lf 9445624756539425865742) (lf 8657838175) (lf 8657838175)) (lf 70927023841377)) (node (node (lf 10625756967207516225560) (lf 783712106733486108) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221944865) (lf 1080987067414741036) (lf 35738221944865) (lf 35738221944865)) (node (lf 1071983720075411622) (lf 1441840) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195163))) (node (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 139654084034686) (lf 12684992653) (lf 12684992653)) (node (lf 1794243) (lf 9298276029010826690656) (lf 1794243) (lf 1794243)) (node (lf 9372026984762097385646) (lf 130856782774366) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 810733705035399300) (lf 139651064135806) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8855234388183685070992) (lf 900814493943431196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120885273) (lf 107761535320076) (lf 8120885273) (lf 8120885273)) (lf 17114833147)) (node (node (lf 103914386186381) (lf 1008913531800387648) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 9298275992726942973982) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 1261594) (lf 15772459235) (lf 15772459235)) (lf 141304358969537)) (node (node (lf 106113677861009) (lf 774711504548495400) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557171361) (lf 1117002670428586030) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835915977) (lf 129755526299716) (lf 136904835915977) (lf 136904835915977)) (lf 3391779))))) (node (node (node (node (node (lf 548869) (lf 3522857) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 109962438246440) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197695665) (lf 1080966177230372916) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 127556637229126) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 6641530511643681980440) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 1117024664285020260) (lf 13758931085) (lf 13758931085)) (node (lf 141303419363561) (lf 130857722298476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087519273092) (lf 963877532842246168) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 169332575764533) (lf 9150368772665060474908) (lf 169332575764533) (lf 169332575764533)) (node (lf 1549304248956272664) (lf 129751768203276) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17114816731)) (node (node (lf 846764701413228684) (lf 1135014321366990912) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557187765) (lf 6862972514117985091624) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 103364428267546) (lf 1876069) (lf 1876069)) (lf 141304224751841))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 1008901983707070510) (lf 11342766215) (lf 11342766215)) (node (lf 1459221260487139394) (lf 8486511182484352008250) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960547) (lf 140753327095916) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702671) (lf 9297870665461944008728) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 108860778528776) (lf 13893165199) (lf 13893165199)) (lf 2007267)) (node (node (lf 1253401) (lf 109964250300446) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1135017067730141212) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 8560289126291302236172) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719037)) (node (node (lf 105014166282383) (lf 1008923977362178134) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 1117002670025932840) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611234) (lf 108862389141536) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289447) (lf 123158725263456) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 1080989267780206656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 129754989428796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417976457) (lf 3416479) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189365801) (lf 9297996766251510611992) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 8707754990291166740488) (lf 14295916691) (lf 14295916691)) (lf 7852433461)) (node (node (lf 50029725442067) (lf 1144021519279570988) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622825) (lf 1135039057962696732) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 129751902421006) (lf 140202699579599) (lf 140202699579599)) (lf 141304358887615)) (node (node (lf 18144022470681) (lf 136355549569144) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 9150395803058917769260) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 8781541979780278698016) (lf 128108608643271) (lf 128108608643271)) (lf 3326221))) (node (node (node (lf 84122371432583) (lf 3260753) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344107682) (lf 1117015862554853472) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 1144050658216755320) (lf 876623) (lf 876623)) (node (lf 140203907735787) (lf 129755660517446) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 107215269789760) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 8264852999531353325596) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 7305604284502109274124) (lf 122609976533143) (lf 122609976533143)) (lf 140754200461544)) (node (node (lf 33537319477275) (lf 878307492936286266) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 8264979101420431556638) (lf 1548349) (lf 1548349)) (node (lf 8657838113) (lf 140747018862606) (lf 8657838113) (lf 8657838113)) (lf 70926889590881)) (node (node (lf 88521357598865) (lf 131951865495580) (lf 88521357598865) (lf 88521357598865)) (node (lf 96716463925156082222497824) (lf 9298276000423524368428) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66527500738601) (lf 107764756545596) (lf 66527500738601) (lf 66527500738601)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 1026913083681701928) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933595545776) (lf 8486511179185817124916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789159081) (lf 1818718) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189316623) (lf 8264843990133075312664) (lf 26941189316623) (lf 26941189316623)) (node (lf 647239) (lf 1144052859924365436) (lf 647239) (lf 647239)) (node (lf 132507057856689) (lf 9445777922907221852254) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 134153036562613) (lf 9150395794262824747036) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087579) (lf 8560136003903971360780) (lf 6376087579) (lf 6376087579)) (lf 2072701)) (node (node (lf 18144022421519) (lf 123158725681248) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 8486313014205142695976) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918533) (lf 108861986488346) (lf 64328745918533) (lf 64328745918533)) (lf 141303956250849))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 131953476108340) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 8486529196882861523002) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846266603) (lf 122057602613296) (lf 16846266603) (lf 16846266603))) (node (node (lf 96217938927759) (lf 3539315) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 1080958478769815576) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 129751499767816) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1859795)) (node (node (lf 10330428900450345598984) (lf 1144021518340046878) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 9150548916650155622428) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 84671925010446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609606910140)) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 1080987067146305576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611204) (lf 129753110380576) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 136352864796792) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466157489704943750) (lf 1117009269243183188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167116) (lf 9445624786226239815748) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 720655664502898824) (lf 3383707) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369121227842879528) (lf 8265096191712208519192) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 130851011411976) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 102815008792731) (lf 1026927929101942830) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624059232283) (lf 7822176178857304195102) (lf 67624059232283) (lf 67624059232283)) (node (lf 8265145767599913156766) (lf 7231970431693979353102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153061709118554334)) (node (node (lf 53328528793625) (lf 1144050657881211000) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 9150449846254446313516) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 129753110380576) (lf 128108608413863) (lf 128108608413863)) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 3162463) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 1117018061578109028) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 9150593984532266614870) (lf 1695949) (lf 1695949)) (node (lf 140203907735759) (lf 8781650087062056714310) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10537345157) (lf 117660831580246) (lf 10537345157) (lf 10537345157)) (node (lf 132503030833297) (lf 6862945485923151052828) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060220711062) (lf 87970325725196) (lf 122060220711062) (lf 122060220711062)) (lf 140754200363192)) (node (node (lf 1279055281669775386) (lf 1008913531397734458) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 68723570860085) (lf 9150539910550412492830) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101313184) (lf 87971265249306) (lf 15101313184) (lf 15101313184)) (lf 14167680482238421467232)) (node (node (lf 123705863954577) (lf 756691608480841758) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421873) (lf 7822257252446690033710) (lf 106115691421873) (lf 106115691421873)) (node (lf 132506789404901) (lf 127555966140476) (lf 132506789404901) (lf 132506789404901)) (lf 3178785)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 1134999474738790440) (lf 1859747) (lf 1859747)) (node (lf 9445602263833815416992) (lf 1135039059573309492) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8855486620552901755048) (lf 2097280) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989319) (lf 78074452492296) (lf 6375989319) (lf 6375989319)) (lf 1085498367919587504)) (node (node (lf 10671562903) (lf 109964250284060) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 8412553052910864777244) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 8707754992490189996044) (lf 16846151899) (lf 16846151899)) (lf 70926889492541)) (node (node (lf 86441664369572614550798358) (lf 136352865214584) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021021) (lf 9150422822457658785832) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132963) (lf 9445624763136495632410) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171700960))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 1008908580776837178) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 1135039059975962682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925347) (lf 140749300564016) (lf 1925347) (lf 1925347))) (node (node (lf 927837191354318991) (lf 3424633) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16040452263) (lf 8264952076524132401176) (lf 16040452263) (lf 16040452263)) (node (lf 22549364814) (lf 8707655911099364409352) (lf 22549364814) (lf 22549364814)) (lf 8121131109)) (node (node (lf 10805780617) (lf 1026927928699289640) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 87970459942926) (lf 140202833862875) (lf 140202833862875)) (lf 70927023726687)) (node (node (lf 122608365592719) (lf 1117015865977405536) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 1080989266169593896) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 7305757417884556427296) (lf 61029942616135) (lf 61029942616135)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 1135023663994601556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 1035953272043389028) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 130855037943876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792721505079361672) (lf 3309953) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318524526737) (lf 8486511163792654336024) (lf 97318524526737) (lf 97318524526737)) (node (lf 134154714497220) (lf 78074720927756) (lf 134154714497220) (lf 134154714497220)) (lf 16443547861)) (node (node (lf 120409073901723) (lf 878307492533633076) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 8264916051025648255006) (lf 12819341499) (lf 12819341499)) (node (lf 9371950412022486253726) (lf 9445615749340171108366) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1148555359906676926)) (node (node (lf 10625612834976808796184) (lf 131951597060120) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 8412670155297269645356) (lf 17114325167) (lf 17114325167)) (node (lf 1071984270166999206) (lf 103365904662576) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408153))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685025453) (lf 1135033559599251558) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 1117024664016584800) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 9445804931310846591046) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295441541) (lf 16107724944) (lf 14295441541) (lf 14295441541)) (node (lf 132504104607889) (lf 1080956280014962716) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167513) (lf 8781370831999322030092) (lf 5839167513) (lf 5839167513)) (lf 8389615675)) (node (node (lf 103914654638235) (lf 109964250579008) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 9150593953745941037086) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 103364428267546) (lf 6913040483) (lf 6913040483)) (lf 141304359002337)) (node (node (lf 106113677893777) (lf 131951999713310) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744817) (lf 9150422825756193669166) (lf 141300197744817) (lf 141300197744817)) (node (lf 136905372803303) (lf 108864805060676) (lf 136905372803303) (lf 136905372803303)) (lf 3293473)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 954857688666898476) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 8486457139288823463994) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 129757942218856) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 8264852997332330070040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989263) (lf 84671522357256) (lf 6375989263) (lf 6375989263)) (lf 1007715)) (node (node (lf 10671546503) (lf 131954482839580) (lf 10671546503) (lf 10671546503)) (node (lf 104465954029718) (lf 8265006121918684200988) (lf 104465954029718) (lf 104465954029718)) (node (lf 1126021967331868826) (lf 127552744914956) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304224768237)) (node (node (lf 105014166282395) (lf 1008922877850550356) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557073053) (lf 1008916278968844328) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132933) (lf 130852219371546) (lf 130307766132933) (lf 130307766132933)) (lf 9482770504547611443392))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 109964048859200) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664488512300269574) (lf 131954818678848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 8781532987974186729532) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 97316511015053) (lf 3187075) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 7896044216647034552344) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (lf 8389566549)) (node (node (lf 828750302635278472) (lf 109964250415148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 9150611967044938924060) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 108861181181966) (lf 140202833862815) (lf 140202833862815)) (lf 14093889002892771967038)) (node (node (lf 8191210140627843104910) (lf 1135032463510175844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 1117024660258488360) (lf 8523341883) (lf 8523341883)) (node (lf 13208337187768711561254) (lf 9445615759235775758368) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3195149))) (node (node (node (lf 1188963496369373188) (lf 3195211) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550791331) (lf 1144031962760986710) (lf 12550791331) (lf 12550791331)) (node (lf 1044945627757707400) (lf 136355549610104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584176538450182222) (lf 9445777908613570691140) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237139) (lf 107213659177000) (lf 1237139) (lf 1237139)) (node (lf 132503030849705) (lf 6641539521041959993372) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839052823) (lf 8559928838321111941132) (lf 5839052823) (lf 5839052823)) (lf 8658034793)) (node (node (lf 981886983818403986) (lf 131954483036212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 8264952079822667284510) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 122055320911886) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 10625756967207516209176) (lf 109961632940060) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 9371954890327439704108) (lf 70922862567473) (lf 70922862567473)) (node (lf 1908841) (lf 122057602613296) (lf 1908841) (lf 1908841)) (lf 3277083))) (node (node (node (lf 7379454313395251101828) (lf 3424613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906349229) (lf 1135043455203901560) (lf 15906349229) (lf 15906349229)) (node (lf 1925315) (lf 1080990369707769956) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 140752387571806) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848893111255172) (lf 878304192119652376) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8855301943827497320592) (lf 8486276978811053899804) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967253) (lf 108861046964236) (lf 8120967253) (lf 8120967253)) (lf 16980599019)) (node (node (lf 10805813389) (lf 1026927930309902400) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 900814494748737576) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 127553684439066) (lf 15369789603) (lf 15369789603)) (lf 141304358904033)) (node (node (lf 123705863905425) (lf 783718703803252776) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 8486511175887282241582) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915945) (lf 130855037943876) (lf 136904835915945) (lf 136904835915945)) (lf 3457315))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 90119) (lf 90119)) (node (lf 8265006124671624773784) (lf 954855489643642920) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 9150422829054728552500) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899561) (lf 129755660517446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 122891) (lf 3424615) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 6862891440528599253016) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 1117024664419237990) (lf 15906480269) (lf 15906480269)) (node (lf 132507192074417) (lf 140753327095916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 169332575797301) (lf 8264952078723155656732) (lf 169332575797301) (lf 169332575797301)) (node (lf 1794139) (lf 130851279847436) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 900815594260381736) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430972003) (lf 8560136011600552755226) (lf 59930430972003) (lf 59930430972003)) (lf 141304224751809))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 837768496401563700) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 1080987068354265146) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8255299691) (lf 140753461313646) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040468655) (lf 6862945483724127797272) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1114120) (lf 16040845519) (lf 16040845519)) (lf 2007251)) (node (node (lf 1677910025) (lf 1008913529518686238) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 1144024266984898588) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 8781650055176219508748) (lf 69825364451359) (lf 69825364451359)) (lf 141304224653501)) (node (node (lf 122606352326799) (lf 131955758227542) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 1135017068535447592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1062977070778040516) (lf 1310752) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 125357748519012) (lf 128104447402121) (lf 128104447402121)) (node (lf 7896134315035445444742) (lf 1117024661869101120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823917) (lf 130854501072956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97316510998665) (lf 3441021) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 122054918258696) (lf 14698602707) (lf 14698602707)) (lf 16980582645)) (node (node (lf 85232590831888008332066826) (lf 878307492130979886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 1144046257217454108) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 130851414065166) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 35736342749213) (lf 138554572824700) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 8264979109117012951084) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643239) (lf 9445624766435030515744) (lf 128108608643239) (lf 128108608643239)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 128655344124066) (lf 1135030261064368224) (lf 128655344124066) (lf 128655344124066)) (node (lf 647179) (lf 8265105231896812109908) (lf 647179) (lf 647179)) (node (lf 132507192090799) (lf 130855172161606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537345171) (lf 13422952459) (lf 10537345171) (lf 10537345171)) (node (lf 132503030833321) (lf 9150296715071022415900) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060220809414) (lf 84671790792716) (lf 122060220809414) (lf 122060220809414)) (lf 1153058410180968632)) (node (node (lf 33537051025421) (lf 109964250529850) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 8486340030305348829214) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838113) (lf 8781650056275731136526) (lf 8657838113) (lf 8657838113)) (lf 70926889590849)) (node (node (lf 106113677910169) (lf 1116978479159509020) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241712) (lf 6862999539014284247086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621353597059760168) (lf 108864268189756) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 159435763007523) (lf 1035920282936459304) (lf 159435763007523) (lf 159435763007523)) (node (lf 9445602264933595545760) (lf 9150593965840568942644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835670185) (lf 1900648) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1206988890263601156) (lf 3178861) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34637904994319) (lf 8486204919017992585240) (lf 34637904994319) (lf 34637904994319)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319)) (node (lf 141303419347121) (lf 8781713150650979549278) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080563219) (lf 1135014318682636312) (lf 2080563219) (lf 2080563219)) (node (lf 1396149973103722518) (lf 900822190524940316) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6107586587) (lf 107761535320076) (lf 6107586587) (lf 6107586587)) (lf 70926889607277)) (node (node (lf 52229017165839) (lf 125357748936804) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021045) (lf 7822257249148155150376) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418583777378) (lf 8191246166121964421146) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141303956250817))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1135006071808557108) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 9150611983537613340730) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941739) (lf 127555160834096) (lf 1941739) (lf 1941739))) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458762415) (lf 6862972505321892069400) (lf 131404458762415) (lf 131404458762415)) (node (lf 22549364814) (lf 130851011411976) (lf 22549364814) (lf 22549364814)) (lf 137455329886418)) (node (node (lf 10805780631) (lf 878307491728326696) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 9371909845535072895004) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664121374) (lf 7305604285601620901902) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1139548161054703804)) (node (node (lf 122606218076303) (lf 1026943873429831776) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 130852622024736) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 138551888052348) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1008923977697722454) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167084) (lf 122058944790596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 792713258540826760) (lf 3408255) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1369129474381430828) (lf 9150539907251877609496) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933445) (lf 140746616209416) (lf 5704933445) (lf 5704933445)) (lf 16980549861)) (node (node (lf 120407194837147) (lf 131954482987054) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414197357364871227) (lf 8264898036627138740254) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9371954918371161194654) (lf 103363622961166) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153061709118554302)) (node (node (lf 53328528777241) (lf 1144052856904466556) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 1026930677746794540) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599)) (lf 3293455))) (node (node (node (lf 110512261111941) (lf 3211615) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416781) (lf 1135032460087623780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 1080989269927690336) (lf 1679555) (lf 1679555)) (node (lf 140203907735727) (lf 8707908146763358076998) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990681) (lf 123158389719136) (lf 12147990681) (lf 12147990681)) (node (lf 106114751733905) (lf 900812294920142876) (lf 106114751733905) (lf 106114751733905)) (node (lf 999917328870719638) (lf 7305631306099873546252) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056315)) (node (node (lf 1279055281669775372) (lf 1116999922454822970) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 33539064438813) (lf 8265105202209998159902) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589668512) (lf 7305631313796454940698) (lf 140752589668512) (lf 140752589668512)) (lf 14167680482238421270592)) (node (node (lf 123708011454623) (lf 954849992085504030) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 8264979110216524578862) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835916005) (lf 129754989428796) (lf 136904835916005) (lf 136904835916005)) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1144006673993547816) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9298276004821570879540) (lf 565315) (lf 565315)) (node (lf 9150634525732254580904) (lf 127558247841886) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585039) (lf 6420178589958019465240) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731143) (lf 8707502788712033533960) (lf 7449731143) (lf 7449731143)) (lf 1153054011731837104)) (node (node (lf 14429659287) (lf 954870333855924252) (lf 14429659287) (lf 14429659287)) (node (lf 1564839) (lf 9150422815860589019164) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 8781541968785162420236) (lf 14967070875) (lf 14967070875)) (lf 114852675792889672658419772)) (node (node (lf 86441664369572614550765582) (lf 138551888470140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 9297996775047603634216) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108474425541) (lf 122056126218266) (lf 128108474425541) (lf 128108474425541)) (lf 9482770506747171700928))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 131953878761530) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 9298276008120105762874) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056427) (lf 7305793462074738245692) (lf 2056427) (lf 2056427))) (node (node (lf 927837191354310790) (lf 3449251) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226767) (lf 8486313005409049673752) (lf 12819226767) (lf 12819226767)) (node (lf 22549364814) (lf 103363220307976) (lf 22549364814) (lf 22549364814)) (lf 8121131093)) (node (node (lf 12416458905) (lf 131954482937896) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 9298167905236374257692) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 96766553096206) (lf 140202833862871) (lf 140202833862871)) (lf 14093889002893577404478)) (node (node (lf 7010483411371519295630) (lf 1135030264486920288) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 1080990365681238056) (lf 8523358271) (lf 8523358271)) (node (lf 57731273252903) (lf 103364830920736) (lf 57731273252903) (lf 57731273252903)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432255112) (lf 1144030863249358932) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 127556839325892) (lf 131956697792612) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298240007367613317292) (lf 140750642741316) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 107212585435160) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 9150593950447406153752) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 7305550241306580729868) (lf 1761367) (lf 1761367)) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 109964250480692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559963) (lf 9371720695450234617886) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 108861181181966) (lf 1843297) (lf 1843297)) (lf 2105473)) (node (node (lf 10625756950164884652056) (lf 711654512695427100) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 1044962122311188646) (lf 107763951239216) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 136355549151352) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 1135039062526099552) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 127558247841886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295670937) (lf 136352529252472) (lf 14295670937) (lf 14295670937)) (node (lf 7084346957107568115856) (lf 9150341751067296202780) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967255) (lf 96766418878476) (lf 8120967255) (lf 8120967255)) (lf 8523833435)) (node (node (lf 10537361549) (lf 954870336271843392) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 9298167906335885885470) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778806307) (lf 107762474844186) (lf 6778806307) (lf 6778806307)) (lf 141304359002305)) (node (node (lf 123705863938193) (lf 1116979578671136798) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744801) (lf 8265006131814288850990) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404873) (lf 1605700) (lf 132506789404873) (lf 132506789404873)) (lf 3326241)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1008900884195442732) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 9150539925943575281722) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11142328850567594819598) (lf 8486213926217247342616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731087) (lf 87970057289736) (lf 7449731087) (lf 7449731087)) (lf 811091)) (node (node (lf 14429708439) (lf 1116999920441557020) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 1080969474154692636) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 122606352326811) (lf 131955624009812) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 1026930677478359080) (lf 139101174472877) (lf 139101174472877)) (node (lf 134705812644037) (lf 140747824168986) (lf 134705812644037) (lf 134705812644037)) (lf 9482761497348356702400))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786848227366) (lf 131954281414720) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12027736546106338197510) (lf 1144024269400817728) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639370194860933164) (lf 108864268189756) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 131404458745999) (lf 8264979098121896673304) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 8707745983091911983112) (lf 6107603027) (lf 6107603027)) (lf 8389566517)) (node (node (lf 1269787) (lf 1008913530458210348) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 9150620974244193681436) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 1163278) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843072142) (lf 131956831969382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 9298275998224501112872) (lf 4228243487) (lf 4228243487)) (node (lf 13208364209916567142438) (lf 108862389141536) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3244301))) (node (node (node (lf 1188972292462395396) (lf 3178833) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 102266259734690) (lf 1026943870007279712) (lf 102266259734690) (lf 102266259734690)) (node (lf 127556839325832) (lf 138554572865660) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503516619794991923246) (lf 9445804930211334963268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269907) (lf 107214061830190) (lf 1269907) (lf 1269907)) (node (lf 106114751783057) (lf 6862900449926877265948) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631495) (lf 8781289767206029213708) (lf 122609976631495) (lf 122609976631495)) (lf 13872528070710125199416)) (node (node (lf 981886983952621714) (lf 1116999922052169780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 8486313008707584557086) (lf 12819325083) (lf 12819325083)) (node (lf 6510338081) (lf 127552879132686) (lf 6510338081) (lf 6510338081)) (lf 70927023808609)) (node (node (lf 88521357631641) (lf 954848892573876252) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 8486529189186280128556) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755045) (lf 129754184122416) (lf 66527500755045) (lf 66527500755045)) (lf 3375389))) (node (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218125) (lf 1144050654458658936) (lf 15906218125) (lf 15906218125)) (node (lf 1925339) (lf 9150621013826612281444) (lf 1925339) (lf 1925339)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087519273106) (lf 878307490654584856) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8855301943827497287824) (lf 9150359765465805717532) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510256153) (lf 1146892) (lf 6510256153) (lf 6510256153)) (lf 16980599003)) (node (node (lf 12684894365) (lf 1035935129564659776) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 8264916056523206393896) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 129752707727386) (lf 15772475619) (lf 15772475619)) (lf 141304358904001)) (node (node (lf 123708011454617) (lf 810740301567524904) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728433) (lf 7822257255745224917044) (lf 141300197728433) (lf 141300197728433)) (node (lf 136905372803301) (lf 140750642741316) (lf 136905372803301) (lf 136905372803301)) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p28145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c233846d08e2155c3a18551030e225409f848f0922124c232829f04e2190404887110f861eec43a88bd102e1f640a4834b0e86022c3ab847308da0a7c138864106d2078439d8d351b660aec408c6890cf11cee3a181a71a963e342048689088230f214fcdcd034e35820f0c47308da0b3c168828b043619f414f844110222114469873b187e2c9c0f081849ee3124c69d810b0922155c238846d1f1e3dc42a84f8f9f26042a7bac10b0926155c238846d1f1e12147ba8d510e8615447c9c1a71f23158c6dd4f8f8922124c2ab847108da336469085630e8633c40d385509f131d0c2a847d782163dcc24884930aae11c4236808b1f12358c3a185510a963dec08f84df0ac6122469a8d5f1ac210040d48f8d0886173c2e88441063a1c7c3cc879b068a0d1c3928689192a352c06787d68e4b00bc03f471f8e3e1c943574f8d9ef6357c239846d0cfa19cc14586891a9609bc76e8c951f17013422884489f13155c085847108da3cdc3a18551034e3e1e2b18da69ef711cc23686850b9219ca79bc4911c2522564478895117a21d43ec87c31e6d331e663808e82173dcc0858f7a9d53190475480909f0b0fdc203831c998f3aa4320488d84de3b723ebc23b1409042e247810b0b0f158c6e4410b891e121468d846d1f0a3e047c380531efe39dc2c380b301620ac415e8e2d00a6123c0858cc71ed200bc228813b00f5161e2478f87018638b405f8cc708da3e147c080531efe39dc085c02504761234247849108ca39e4137808f1dba1f0c3de8875117e225440b888d0f6a18fc168805f00c6161c1d9810b007a04ac281830f0bd220bc3eb85c09f0f123c2498d5c9f0b12347c1c48f1cc13e0624784911cf53b76012823b1db93dfe2e4844f08913df615d80b69ef7123c7274f79857602ca7b9c48f0906393c7bc8f730906124c2ab847308e211b47ba86810e86292c2a88679015a35427bcc4830ac2395a7b9c483091e3dcc7274f7790ea205a7b9c483091a11cc2368f731eea1a043a18673088239227bac4911ca93dce24184910aae11c4236854b1ee31d0c72a4f6f8ac2156473e4f6d890e02827b5c24f027201fa7b4c1a1034a0c727b3c21d1d213d9643a88948aa71214050454f8aa611dc2a74f638cda19942404f61823613a2785c3d11e151f1e3e388bd0f653d7e18a831103813d7620b80290962109c7adc84910c13d660148f57811e3d562588f538f8a20f44344f51879610323dbc8af0f6d3d3e1a08f4d8c121bb27a5c8bf11213c3678683029e930d1c7614f478c163d027a2c3cb0efe104a7a1c14306a1232e46688ca9e830d143734f3f8a1a064c0a34f3d8632104a79dc1f508213ce6795808e9e6f02340018146909322fc4244f359d561eea799c4171e5b00a4796808c9e63183c7734f2f898213aa796c4271e571f1441e884e8f97215445787ca9e5321b445e885e903f22dc40f4831919a20c2793c5f91e4d1eae40f834f0f5620d2793c2270bad1f563ea83029e4b165435748258776050c199810910493c8e355872a9e430f5433b4f1f867a0f2c178840c9dd708fc75ac30f1d6a1ffa412c195061e3bac3f447af8f5e209278ec6fb0e99200e45188028c93192439648b5916e22d278dc6cf0e553c66300869a9e2f200c45188b8837b207445941b983720c640de4f158da61caa421c7af10853c4e6cc8d1d02c6372a444c8a311113c463648f0f06261b9a452c6cd06761b9a3d8c7b1114a1a823eac81d0fa93c3e2bc85d69e1b20fc40ec8c510393c2e3838750904f1ec4413830e9107233444147d78f5e222a3d6c7ad0fad3c2638386ae9e0f1bd41a74f05910623343ff47318df61d3a396c7310d461cb2781c1171e0313042744eff8d922b3a77ec6d10e5d16b611585810ba9169e2b08d64882b169c35285ac88231054188841099170d1436586ea99130c4418b8254988f311c644875d19153bee0cf8ef981be056277bc03301353bd60be8ef38062026a778c33f03ce04f2202c40507ea0c72777c84d0bce1e9e3d3888c909722bc4254eed86821bb274fc0331d3d3bae45b882a889310742244ee98066121404e4ee7868a1bb212bc25706321d4a772c6650902131c29f870509d20c643a84ad78d461aac26a480f9146203a569c1170279095e27486ab0e99094e129831304ad2b3e1a286ea959b2b345678ad309e22b5a568c3470dd52b365658ad109e62b32565c4f709fa2b2a771c6c90dc93b8608f854707ae3b7e27486ab0ea13b760478edb859a1ef445f88149db302c4059807d00f6047c1e983431d493b5e15386769dab105c2c5802708511e9604787bf0f4a212c2144ed38c521202768c2150d5d3b3e13f865086af144c357419d86ae06740ab4ecd808a3b2e14980a69d9318bc13f86529d8f145c240408f810a023a762c03f00bd3b0e36386e8814f021c0534ec1854a02ca75fc24d00f93af61a182509d770cfc2094eb9918a229a428c8bd10a13ade187881b1d6b23344134eb3808a029a758c7bb1d5f22f43e34ead82660c72755c8bd0fb13aa644a88750f853a9e35e871881db039c07680229d4b089c18e4ea387a21c1c1b14ea1895602da74fc48508653a7619f81fb027919c63388c87845e176a5decc870bc22ef274dc2270ba93a6604a82889d2f045c2744e958496091418e4e9380aa1132748c5750b75) (q (ReplayFast.packedGroup 6 0xaec31987108fd721dc3f54d138052162c3d24ca18252018206cc0d91c7d2b1e0d78e5e9123224445f886080c700a471a808e80c3018c0008060902f0c6420545bf883616fa3ecc1151de116fe01a843683ab108431a84808293006412f40d98292036424584930922123c6ab8e610b7e075438680bb034e02d40588051009e069c7338e691f0a0afc2b487430f32082c1a3831c8b7f124c6ab85bf030e06bc6df8d8d02ca158c3ec47f7808e02e405945bf81b2124c6ab81d50292122c7c785be8fe70aec6e245bf8922122c7338e691b7e33043a183db0fe6363428b85510b7e058477c47f39b7e0f6c2488e670e860b0c24581650b7e15442a785131b7e13ac2b18129062a0c6408b840b158d1f660ec8dbd0fed16fe2ab8129097207744348467907a1fda0a4c0d909161fcc68884930922123c0a48d571cce07547348e61034e1d0c2338f7d08fe3304012808f0f7a22fc3da848b057602dc33c80370d0a36547314467834e34d20eac7151cc9052668887f30586122c2338463092612447338dbf07b605a42df87c30f7621d445e88170fb20b3c1458d5703aa3e640c381af1b1a32840a441d987b60762388c267003202da0eac7f30916124c2478dc11ab2344c1ed85bf02d21f0c3de8875117e205c3f782cf05161c4405980b5008e061c0ea8cc29cd70cd42054711891e370468981690586034406a80470916119c2478dc10e22344a6dac491091e39b2388c3db01221f0c3de8875117e205c3f782cf05161c4405b4d958476017a6c8c21504cd34d62b48f889a2f1d2c2a84d158e8619e2677c6c70e5d331621086ae9937007407d4a7582e629d404d4a81867e102a53ac47102b1224e09a807a8feb00440ae47f384da09ac68a473b907a1f1206cc0d90e751cfe26680fd024a017239dc4931aad1c460c3873a8b7f119c74440d98b7e123c06c81a71cc1036606c8e3e869b0f8c0ec40d981b23e0a0eac12903a903662df81871f2a11940d787111cd629d406c81651b2236547c6864081b30f6c23280d91b2236543208567112607641a5c89d0fe503661ed846501b2190444888bf0fde07642b38e0a81b30f6c247849108ce118c739856703b21fbc3fa88bf10ea1f6c40b88d50292051c16782d10ede0d2c1a680d9043608e439f8d351b2529d63888e6b1b8e3dcc6da47119f2a16fc0c381af1a2e1c441ed8a75193605945404c9b891611946c88c9b0c82011c05c8891016622fc1458815059d2a06245846515021904662804701723de2540c3db150129d61ed85bf030e3e541618a7502d205946724a7588ce119453a8ce51d52364253ac46708ca33bc3208d15012229d43de4cef88ce118c44788bd0fb2052415d8ca186922256319828904c51c467ca85bf030e06bc68b848b08ce118c6da8ca10e22011c15d80b3017233bc0b388949cd73e542df8187035e345c3a18da51f2a119473586411cc939ae3198fa09b8b18cc33c4d9390560c3a6b7c63304ce00842404d17892211947388dc51b2619041ed81651503224453ac8bf0fde1cee2b181d88b7f124c6ab8e3f09161cec7be8cc10e7612447ca848f091616fc68b8e6b1cda3dc468980bb057602d22dfc491091e3e547ba82c30916119473a8e730e5a35bc32080bb112202d453c88bf05161a6c335866f102a177453a8a81059e0b3410e85bf076e1cf44438d35916e234268bcf950e76122c2b48d17017602c4028804f1f0a05f41044d178922122c69a8d17117e1d0c3da855108fe3e6c68a8025057602dc33c80370d0a017c11d8e6e9f373dc46884d6f9ce63dc468c4d179ce23dc468b473b9f2a122c7cd8f8f1982123c6df873b1ade224445f8fa390c23e7e2b184b88e7736fc7ca8f751cd211947ca8e650c823e7c245873b0e86154423f8fa187b6122c44888bf102a0b3c168828b047619e43428e628e773e5423285571cca190444888bf0e753e7e2488e669f3b18cc2404f9b8586122c6df83db1a6a22fc40a82cf05163e6605a80b71f2f011c06a4d3588ca22443208d349f2b379c1368e069f1b224445f8f8c9f27159c25c4f8f808e02e40584f8d8ace1cea7bec047017e02c27bac4651cca19047b9c891117e21846e14f71804a169a777c63304cd370e2b084b89a6b345424584670f7a34d4048804702d202c405f8dc29d1305a40484e5f81be390628b81589c6b1f146dec83d10d212e26b7c4651cd635bc7204db588ca370c6da8d6f84da190269ac7bd112211943208cc51a2a331e012808e8faf3ddc433473b90c212e22d3c465198d04fe77784288217158c09f84930b4e042c3eb873b027e3dcc248846d00a634d40d380b1016e030c05f828b0ac212142368e891a463a1c71a8ccf1efe09bc76e8e829a6b15846e847d78ac21f5a61fc0c30fbb0ac405947d78e7604fc24784910926355472f8e5b0fae158c6de47d780a611b40d38f7c8e7704fc24685611cd10a7e012805e827f042c09f829e8e23069c0d78d6e8a9703f41cc8100853f123424884930aae11c42368e671aae1d0c2a881a70ac636fa0f0c89d0fb904fe085847108da155c09f854b0e8615342b181e0827f158c7b8810b1eea1f5c7b98491027e384a0f0c4910926358c0d38dce827f124c2ab847108da1d0c2a881e1053e059c09f429f853e34d40d78d70853f069c0cf8d3083c3353c0d38db6827f) (ReplayFast.packedGroup 6 0x41de1508260a0eb12740c980a8a0e703ec36c80fca0e31c046b8506f834e12a47be506d817e41ae0238f7989563de2834c211004530fe2558c3e8877125c2da843a9e573cac21450678c5a18ac3574fe381f63f8c07e5065842a16a2831c43f051616bc33b50618836120c240505f8a360d840ae505d84f2194282dc03508653f6631484a30cfe3f62824c49d2091416619d86e8a0af18a47e54105887e1f2c75940ff820a004407f5055998e3dcc14f50538c5e09e413050518a321aba827c0c31fa60ac415e81a503423da474a840305fd41362ba821d0b761b04825c88510da163a824c1930149411e3178279203d4116243802b018a410e13f809ca08312ac7c75007830e401a7fdc02f1ff5077e05f804703be06940d0903f9a6a01e281ec7230d5d40ee065802f026a3fea81cc03900bd40de3cf879d0df61d5281ac3d10e0e1d52792c59b1e4940ce2bc85d4a063163c817c87f0ff940b623684790ca140ae31486830ca13ff624f8ffc9d5b18a433f8650827704ec7565029879a0d8a813c1510a32146c7688264a04b120c2d086550da210da811c7bd01194086368872aa03f120c346859d0ca140763a18f7a9ff71144026807a91571a1445587431ff5406e3848d70a033046408e8022a02f3abc0525015802e01ea809c0c51de9404613b8fae888b17242224ec7894e3b1a3e7c0a70f9e3ddc166500f8862403636a85a4a0173c0c2234fcd9f9a10a2804c3390619401e14580aea003032480050059f7a01e2801c27701313bde2428ef6a00309dc7744fff82fa02627fec0391d953fee23f86729ff31024065820a9fef21ec4424ff582e23be27f9c0cb049a0bfa7f8c4a500a60a2c05b4fef89a21aba7f6c83b11a53dae0b88f6a9fd7004c1304fe98e861e6a7f3c1331a693f96017804d08a201f27f1c6d906193f862da843e9fbf00940464e89826a3a227eec029084d3f6e31984a31fb3172433b4fd78072029209bc26f198d04be097813706393f5625184468b97172c3094fd381860ac425580b49fa300e402e4fb58072029a7c4c47904c13dfe2528053016d3dae06f80fc9ec3172c1194f3f811e00040534f33808a3cb626d843c9dd70a4c75948a78326229c00480a49dcb326c7774ed98c3e0a4c3304db58b9211226c9c053108934d612182490639345e022843c9a27129402980b08e2312ac3884acb804a3baa09fc417027d23560238ed8919b19b477248c5810a3cb2461c48d1f6922fe24684b2917b09b47c448b7882e344a412c1c5104922be0428f32915b00b47b548ab894e34d2454c4a71a2d229e0448f3e9147140c5654427882e109a212c417084910a620b8428829702240a5443b883210ea21fc419087d22662ef8c5c828f02240a340a9810e02a2052c087014910f620c843c811b02140464091810a0242049c08501251fce25587f290fb12346da484589463dfa41dc8451075201642288048fcb21143f24829916e20a243bc8b71b25036e45b80da907b22dc43e47a9907a1ea23e8c83d0fa111ae45f846a801b22fc00647e390ee1f8a107c8a3041d21fe451887e90f7231445347a3918a1e8a43ac8c5118521b6462887a9067231441947d3919a1f4a404c8cd10111f9e46687e690d721d446a485d915e21aa42ac8af10a91fee45e87fa8f4322f43d0485b917a2262416c8bd10d91a8645686a0905322a435047fd91561a82235c85d08d51fee42d846a861f20b418747f990520c3a107c7fd041d1f4e3fc820e8f471fec10740db8fa6036a006c7a300191ea63d4800c8f431e840064eb38932021c7594f4f805e10ca78fc78f1e9d13262648f609e2317bc7884eff8efe3c7a226c41d0899111620e84449d27107474944cb883e132a218c41b0861112e20e844a888f107422345838842160a217c41b085d10de20d8436886b106c21a4433883610ca15ec4ab0579181e3038efe9d3f106c74f4fcf8186227602984a51d8121ce44e88729f9b21243da4fcb894612027e1c0c3026a3aa412482431ed23f0c1014fc985520c7244fc875113d167e2cb859f0d5d3f1e20d845f08653f1639a86608fbb12ac3ee4fc39ed2030c1f982d9063a013c0574fb9826a3ee27e0c70104c93efe04387b50f9201740528125030e08127dec0491f793ed60428fb49f7b012c18e4fb99f7203f27ddc61f0cc13bae14f805d065e3baa415c30f105622dc406829a9f73005c03c4f059e0a08fa7dbc02b01353ece0148fb29f6b00947d947b9907a1ee27d9c08d0f8b1f1441e886909653ec62ae84b481070934040c081001e020a7d7c633054e09827d6c03f053d3eae01f8e6c9d730c3c3508eb910510af602882bd01653ea619f80fa9f4f0cdc07d4fa583560c723d2c0290f493e86127831c905f0c3c422882e99df1e6c677879c8fb722fc3ed4d918c6a36427cdc61b0c3215e42ed4f959a163e366db81631b093e261378cf89eeb08ec0304f738f6a1ef645f87bc9ee3346c0b38d9697831c143a84bbf977e2ec43af8bc09de30adc18e4ea9808e3a2601680789ae30f3c1b14ce79ae205a40b28ce69ceb0aec7504d7199e2059c6b84e738d5218c42eb867c9ce30f6c1674e6f8f7a22fc3da8e6d8252017272fc6370d5d036624680d8910f22dc4434dbd8c66098a40cc83d1031365626086ae9ab31a1418e86e30f2d229e45386a08e23))) (q (q (ReplayFast.packedGroup 6 0x9bc04751dd84de169a8edc11f09d1039607284caa373158c09491b8a3b302ec0d38d129e6b3cd404651d787f20be28eac7270c9d424601291b6a0fb015c83e405580aa42428e9c0ff23a31b3419d830ca39f121421844b78ac212da8e6c033086d10f624b843ca39700740098100a3930d2c8b151c785be09828e2cf5501193f2e20e8fca8f8f00e42498fd70f8e464a75cc5751d71470e0b1913aa383014c2528446888b128c22251bf867e103a8dec11709d546ee18c8311027946e603087b710c612e28dbc0390926441c02e51b5a18606f418251b393ce13f44f051b1887e43e425951af830e3a828d6c2e9082146ae24691a98ac612c28d3c60d04a5469624c8d16a347124c01491a18f8a02328cfc493096146760c98fd6a33714f48ccc3d70ea5465e69d8d430b163512872c4eb21ca13a207ac333021221da075c0f501d6008a8c8c0770c1a117a8c2d1912309465675186789083203c4205193804e01722e1c029011d0ae624980a6856b0ad415c831c8b2f165c2e18582a32309bc8c34eab90be12ca453ceab1d5e1274453518f8f8a023a8c6c58b0851462e34091209e5700a4795518984e237528c3cddf04d637ba8c2c8bd1a09460e08c8022a303096401147738de21dcc38c8875119d45fe24980a8a2fb00b401880cea2f7156424784b6a2f33d6c2595177847632b2861c6b9218545d63d788c8a2e720c44604f3980523ce4213517188fe11c4050801304c945be0b3809098db124c2594c6b80aa1122634c0392245319e7578eb2959b162c62b48a3959a228c63384f909ea31aa633cc6909fe31b2451c501114613ec633516d9f7a01fa8b5cba318ae179462e51698c3e12443fd48118e8620428b3c175228945960c384d70a61458e43284b4a2c3061c2a6515f9ea644ea8aec4931fad456e022843ea2b3058c1378090a28f1ef475791470119047608e811500f5430601590c086870d0c12a5157854a0ff417e5155805e114446a5153827640fa8a8c4ab1ef9429624a84db2149453e09a802d07e60ff42018fe31f7a037481f514d890e3bca8a5c02500723ed4052829f00ba0efc08482c504362b2a8a4c139061203ea81fc0cb207d451e00080a4a28b11cc2388359228705748a0c01d04c944fe01f843ca27b3d6c213513b8052023289cc07b00fa045469a513781be0d640ae50c1890e430289ac4ab0fed44ce10e85e1048144c63a9874d06222b3e35186e88caf183c567464f8c9e11cc32b4229804608a418e46fd8dfa1bfc240512f87821cda896c5df1d210afe15f81a5016944ae229804d1b69322e3038c8b086944a63ce879b0d8e2b3a3d2c4170f49449e1e2836298b7014c25280b28ee71bc439b47318ee60f54337873098ab1b4c380836306220c321f4c75d076e0fa25d2c6690ea52e8662a8ba51742177c5cf4c5598b617942f18c5498b7316c2f08c58a24b123c2578f290a55448e24984b32206029a890c6290ca5447e37d87509e0b1efc3de884b1e0a10a288ec4910965446e45f91031d65179e2da85e6a23300fc42bd1171fc1179e2f387a710ad445e87c88be8eab0f5c3aa51158996419a782c03f0f6a214c02e805f087e0cbc782480390062082888c23f2222163a827c687209d444e23f8650a22321b4400510f8c5a18ac886c4d31fdd442e28b81771df144263db8faaa20f43ec2585017a02e1eca77dc1711df53ab62ce8eaca20b405c42f50ff892643fc25851038fa221a2880c0c91de943fe42f8eaf1fad43f60c480a4a1f71ee44344ec59d8a10fa87cc85510c543de7a9808ca1eb18fc879c891117d43c601290ef917e3d4c04750ed834e3f4a762c5e11d8943ae83986aea1d310742be85790046112c22484a10991439e2e6831ca1cb128422450e3802e01fa870c517037d437e3148678a1bb1b5c1865043890e410a86bc0bd21ad436e11a82faa1af09dc86b50d99f9206ce0d980b0a1af0a9404e80b308e6006413050d58af21aba31bc5150c6d434e28a85132179434641788baa19f011424c80a48e7f009c39f8426a19b174433e50cb8fa2423a83dc45520f543267c783d30fed431e25481b51f1d431614980a891ab1294026844911aa111a858c02b21613b2e24f8ecaa1870c9c36f43d18e0e0f443a750c1818e0a1404e50bf8a36146485ec5990b421aba31bc637090142ee278843ca17306247eb50b78066121485ac277014142ce01984852163031c13b809ca15f126c32f50a9808e03047e48d35215142b605781ad835606b469a90ab863a42a609c8ea8a14f047c2764ec1808e3b027d0c2471f4142960b1850d031614b443788710fb621540a3800908793f260588fc901653bc61598ef0a14706cc0da831c9f930f4c7e44ec181823b02850c7b50f7a3f7a84fc0e109be132a84ec18b0a1a051a84dc5ad08994266027805106393f8624b8fe09f4b06b47d24f05843a3c147b3509782723ef284ac2110639415e20e90568f9b0d2c3e6509382620c72848c0570639423e24e818f0149423602284990312058c0528eb10119422e30f863e9d8f18a47635089803a0982843c33902794216014858b1e573cac0464db5894636d283fc48720fd420e01880a0a10300ac062809aa0ff09fc050507d8b9a112a2c1c2150b0541663669058a0f7120c2ce8f4e8107032c041443b89b610ea83cc33d04a1) (ReplayFast.packedGroup 6 0x4d47544cc3891a123c66152ff8052463a82ec62f20b9460e03780c118b60ab425292dd215101be0608c5b055a344c25280470492460c0378449088e047c7525183849209340608c5b055a0aa468984a5083a3fb402388d525c211342d69182a5b311b496c52fd891a00fc76252fb8d1e12a415886291a294b369669278a5f3123c97bc50d0ff54bd6248848d1ccd4366254804701824362907c62f054a098a73ec55f0ace39f22dac5b5241d4bce28d9050a5e3011c05f8892a05309948148260a5df109c7adcf5b09710e9e31783a6a5db18bc32a52eb88fe1952974c4a9034e02d2973c4a9016d4b9623684790ca94b8e35186a90b514b8608f831ca0cb18bc8328264a5bf216c42f4fc589363f128c1c0471a6a01bc8c152dd82623aa2956c73514f5138e01492cd117d046e08d84e29fcf032c7f34ff582e23fd2902c0bf2409409e23f90269e7f124c79f50cb8932432a455c4a7115506f619381bc8e8f15a43a34f3389323cca8b7c27122dd46261379188a29300b48a4525784fa4ab2766c4871d991be61e486f8a3fb00b48fe524181764902929c3b724ad456e24c915aa3e30ef49294c558bc247c22cbc6350b2d0e3e1c78c54857f12ac15f4f678bc23d9a931c39b24c5473e01991cea39b12148e645838c6a160a96dc1171e5d4b6623c8652a5af3d6c63652d589264b42969c04d11254b4696684b2a59f032c1fe8300a59b3d6c21452cb88a6176c82c8612a5930f8c16752c7878e0b02962c8612427158c8cf514188523d6c88e4f298c5e194a1d3c3592282055a0cecf290a5d066606f819d07fa05c489b835904ea11fc93b8265074e098c0cc801900260c2411444e3822e138c90952c3854e0bf2960c12f01f54afe01680df112604d40b880cb00fe03ec19b8250a57b0a9c8f64f6b805a04d47b54f219e4219ca95dc5790be63a6a0a5c50d0295468624991a08aa700cc2a952b988a23d3a95bc029256b023c954c7bd25513d263c28f48a56700fc8c952b1891a47820cec17503393f9e958807b1fce01f2958c04b009204ec69a8080a55f09d41aa82a304bd4ab6317835504c53b36143809c912700b444947cb808a12643e58ecca5570d1c3744ebf805e115475f50bb808a42ea954c86118d94a9e00b80fca54b16d453852a380420982950c4a109014a7e0158277018e026294ec15908ee02c27dfc0391f7d4a6e0748022a4f3123c93c52998072423a460c7b111821c6294bc26f116d331620f8cc4a52b1b4c804529382ee2b1a948c25314214a3e4ea8a5b89f6296a946c6cb0dc94a2e92787b2a1b70a2c86d52898c661a1c76b52878cee19d41eb8631250b14f43a84fc7806a3f1a77dc5171df54a0e24185bea50300fc796527f8c5e098293ec02f08a210c280dc155203549ee1348260a4f3157c258526581be057a24ec49d0149422631790889fdb011c06087dc9ce739cc1b140ed84b203b237cc1e7237d19ee1de86f9069e3fb439b46758cf611e433a41bda4ca06f4861527781be055a796c4951e5949d62d484830b4949ce37a8718a4e31b0c181526f99ce3e52936c6b50bca49ae19886de8fab1f5409652698d7e0c0a933c60b1dcd499635c8302a4c70cd4930c6d306191e1e3c383411d85497e36386e4a4bb207c181525b8dea0d4292cc3d50ea5495e3ae87398de21ce281fc1a3035240fa92ac71910ea22ca929c6f90e71494601280392142017a19dc6cd06754936926814680830104021887686770cec375524f8932418a926c4630149492e34787270ca549263bb8550a48f107420f91bca48b23bc011524386821dec7a85241833605cc53a809b002e11b4058411d87a601ec03e811d0272088c18e523f8dba299291ec6cb15a11d1e3a381a90aa11f2e3e58fe0a4770e742085135857644d291cc2cd06520b3a91bceaf246b217c45f523380f6183403c5231892600e411d829ea45f3ff4757885f223948b6012922b811e1ef4430911ca26f05e489b522982ee3bca913ceaf1d55467624e919ca41300fc90488bea44b177c509522389820402910c2bb0d2947ee029886723f6227c234865ca43f013403e521d88fa008a90dc55f09b629627f5c2771fd5405e80b805ca43300e401284b310c2217c43187bd1d5e1edc7ef80a500ba058490bc187024a081a90ac3cb09521d4a7fac0df1fea1464909d07309aa03f2908c0190b5a1122907c49723c107562e985d90d5236440ea83170a2e0d8a906c04d0891482e24980390966482687d805e853f12cc87d829ea40f22fc87d8faca40b011c12482431ed202ba901c2931db60242071c0e303320562900c27b030202628ffc179158d47f606e8131020147ee252886710be227c416852f0a56061c26b80b7089a0a2c2d78662a3f302dc0f680b2821712cc08584b8a3ef10041fe8698a22711c488951f5805e10d28f9c3bb105d47c610e85bd8aea16f2762c02710c2217c431884910a21edc7628428a3df124425a51ed86b2098a68bc4991a2d46de2b18129236d463630f8627206145e64688738a1af45e48c65063808a3abc4289063014d3fae05e82a51fd6027400780131f1202ca7f5c2a508da11cc7f590d6a3d7121c143809ea3d30f6c16850cb9e6601148658858a3cf224431f51e5804e109a8f1c4551e9d345e4288eaf008a345c05284d722c1478601f843ea3bf)) (q (ReplayFast.packedGroup 6 0x4c5c6e35329891e15647ac4fa38f7a3e8a992c03b1c2200a48ef87bd10c209bc3d284b90ac617c298fc563091a3d6297ec017001e0402953c49525ed1f4e2bb87d310f2163a79acfa51efd189e0b18f352139142e313850b0ff542760b1909c9db73b6c8ef48e78922239a94ec49125fd4a3e01490d6a483058c8424f05891a3c12770cee119594636312918ca3d30cd418e51e18bf21a52747d11d0966123c747506b861203fa7ddd06b2481038607084d4998312a40d380b691cf187c32f403b807633fc660803123c2384420b88e7091e12cc8f4885e91cf478470880591c264474433885f113e383424880bb0846105c25481a723b24ba422c828b11ce292c7dd91690d2e1ccc28385690aa1478605d82bd057e478424784b310c221248f284cd02fa3de409792a6a3c347847064ee19dc239928f4d24123d141ae00780110176066c0b9929c9dc33b8445f4cc1807633fc7088cc1194e00ac920906f082e3e04835917b10be47a670993251af541ae8378e0c998341ac8f4803700a64a3c66092f9a2f643e4796528f81760aec9748ca8a443105453551e981763de28f0c0bb05764ba2835c0bb20d546be0d091939f4204ec040518185763dfa884c86322f5441e0048e6ca1931c543b750c78c3e125c235504d8f261042073c4db1315013e1e587528077039c027803b1bb5412e1458674a00f160c3574ff1888e11342e484609f57441c7d54f998ba21132770c03f091a009c430885f10c64bf442488510f6e479421491e1209a017a01dc03b1b4d3b5645f8a5b891a218442f8863109221443db8a5b23c939c62308448852314042f4403b994e38447cc8f9f004e218442484290b1247943608ed510d2119c43187b710ce227c7bb885f0872105c7078ee11c26124430f81290ac639b426780611ce2001c01d803d047237a48b4817b1af614443fe86a1111220bc62a82910cbd3b8625280530b92113431982bb1efe19dc33e86851dc13e667cc88bf1c013e66653802710c61edc7d58e0095a7132408180fd06722b4a738c3db1ce23fc40ed4f8f84da47a278bc16503b9298601b91ae943309a416748bd8b921132320c61f0c81183e2ba904b0b75013e67b8ced01ce323c0138a611a0e447443187b7009e12947d58cfc809f34140738c8f14c2341c88e886110c61edc42491e5099a217c30f80d5082e183c00b800f006e013c0289193024a040445e93291f3122f61848335051222f467c83db1431183e683911d10c2219c44f88630f6e12440138849085221a4233885d0c3e02cc058828b030e197c2d78f1719fa113426b81290ac60184307850518aa49b445cc88911713c5e0138faa94c3039c64780d50576316c0768cfc94bf4474430884923ca218c3db885f10a2124452dd13f09ea4aca515c08925f122162308a4a90f721ec4428f6681db009c45f910910c5039e9108cff01da039c6d349d589f6269a3fbc85f22f517c62c58daa81cf039c6ed424f86ee06f208ec55f24f2136c42f882d0fe9044e9478a7681cf00ac05c80470846093c8638a5b1f3e039c08a81131f1e02bc236847523020272073c86908ce04942ee80b901ce43242368fb7263a15b44ea816101de07745158a4481cf21a42338125005602e4023811d08da11d47db9007015e04e40738228823b049405c8f8f0fee04741458077030e1774015805910c2219c43488491eee119c803860f013217c498e856d13aa09a452f8a0b0bee182491c858d14c229948998f170dbd28ae515860907b60f8c0de8a64a00f05840c3933694b7431c211824f005602e4023923313ab15b498f45f18bba16142f886050c0210945088a7114ee087419886b70dbe3c5c120460f87c6159c0ed424f8172115c08e8a4b09561a52076cdad1bbe488467f90c7266603b411a802b0172011c7cf886710d23ddc233824f024a01dc08e846d1f6e02740b08269266e401c166424f848e093c11a802b0172011c03d923313aa183c53b8a5b08da027413482d103a615b45314a5b817243247c792e114b503b69108cff218e011c05c802b00f204947cf886908ce4cd423684751f6e02740b09337030e03b40575337a63a075a99ac047017200ac03c90c91f1e1fdc08a9334a18f4ccc25480b90366431c7d08047017200ac03c84a90fee06cc8639335856604e418e5333a26a1a5405c84232663115c525532f83060262996c02d0262037407e532b808e39d2994d3291f4a022467153299f4a338c97c90a31a014c9e0bc815ca64b187c97b532385960b1c5c45321822a0c72738c26d1ce1054e09880dd02450466059847508f212a40118267015e04640a9522199fe12943fb802b017223542298e110846105405c8e0f0b164884535531f94c64c762af8586a1cf114c45690e708913fc60c38ff0a63705940ec53198992008a98bc7430d0a1fca7b0c2111ec14c560098eeea2e345a442f47f583161434296417b84f60d640bd914522e21fd405052f781124bda932c51724c93e667788f98a6273dfc12f8153879e054c0dd411d808e02e40158f8f023a1fda8f3d1e724f1204e42d8812a6230ab405a83c905f94c3e2a0844c9f1b022c6738f8c8367013c0d9530d88e211fc329530b80a23f22723ce4702ce3672984c4c109a94c1e24884b6a60b030c15681a5015d4c0e2478e7aa6030ff42048df29d53) (ReplayFast.packedGroup 6 0x4cda173cc93012700a4049849305ce3dcc79c84ff1eb10b9e9698092853b31b409fc49310c2217c43187bd1d5e1edc7ef8fd7038a3f42049c13f0bba0b0c01480932456023c7828d3d012600a404787bd10c248ac0378d331a8e49e434385c91a8219d43a1829c8127024c0378d3301da34f2049c06f082e34cc8b891810126351a09fc2e7011601bc066813f192600a40378691193e0dd491582a7195d0dd6145827119460ffc51f8c6d268621840e39022827f0a2c6348029027e48ac1538d4685cf0a74653813f851601bc153813e853b00a495a9334827f105c6348d331a8e45c4049d14b223a141c43087bd226e3f7c0b18d2c80df1ff4061806f0ab64814754406f8ffa04fc61f80191fa6066c06182b100de102434482fd05623bbc3f982750e0e35c2037c7fd00de04fc6f8850901860ac462d842308b630fc0078017057a3f4c32c80a303860b0c31c8029082a4d2c2148bcf17f2213c39d8093053a0b9c17f8c3b04aa0cdc1a283b3063e302c62c83eb0d720dd478642e782c2100a14ec2c305ce0bac5cf829d187514263fe904f027f1ff4061855b25d2316c43e813f25fd0a761d9821b06520a7442083ea827f01bc3fe80c304d209c409f855b18b6169c3fe80c325d2316c0148e091c36387c24a90d6827f1ff4061855b18b64ba443e806f04d209c42d3842308b6187c31c8029010a105c20a88850b1610a49a88c57109a211c3498f650f4e142c3fd8409202e142417b8235027e17ac2d886b3118122166f68cab1c0a388420093312411169e98082fd05ee1a4411a8cb1240e382a2adc2a50ff901be2ad87570ffa18e42118acd00de3fb4349934f08ae10549a38c5680df1ff4061855b00de169c5668029110a0ac462d92e91986463a442c42308c21d5c31c869319a2162c36e8c571dc631722d3c0290846016497f888508c2169c0478a1b05d61ef451e88610ed212e2037c7fd0ab62b343ab863904d209c452f80591fda1a4c0374a5f8eae4d3452f80c30d26455c65d534d8eae030c211888514be1a4a998c23505ed2b3621187fd0186156c3ab86390cb21a4c4428029245601be21187fd01864d34566806f26612b3631c8423082a32ac2308acc910b0164442535991ce227c433911ca6a3380c654935126af08d4903534d84d2030c15282fa8ab71ff4827855a88070ff420181e71fc5156e3fe80c30ab60934754455b8ab64d3c9a6535581864d4e15292e8a69f3f3c3fe455ba53a1ff42ad8df184d2297e61f80191f5d156e13882690eae1ff452f804720de0934982875326a2156c061934f1be1156e13487fd01861cd42ad82a505ee07bc057455b8ab629a29a8c0c31bd64d3e1fe82a505ed297e3fe8fcf269a329c52f8e00a69b32bc7048a5b1b854d2e2c58e20a693162c70753478b16387a76fc5c9088a31ac3398f211dbd4d16153827505f14cee026844aa67317142c150178c3e18f2565c039202d1ff63fe8aca833344dc23d8198a2e309c469c514b810a36d68b8911c8ffb34fc6da933b01964ce23dac01d0026040a10cc7b50f92452a107c7fd0432083a99dd33f1a7e4cec1388269005209346f483fd05ee0a2c636934310c2061c3de808d02c204d41015343892631b488180a89c4f00a49158e26a68309d417b533f80524ad469f52c384ea4b0a041c13501054b0e34392c2a67b1234257533b9b6a34fc99cd2d3194d4cde89b8c98a5a7124c2ee92d29b6b4adc6da9335a66635227b9ccc71ee63f42999c56100c54c962e686129b6b36d4565cacb1a7d4c5e0268456959700a424990d71c1d017624f80390f761efc75787b7014a029c565805ca5a731b442f88631d5e1edc8a54db5881236d40658691049a0c041348ff3051600a469f8493011e1eec7578eb3014e00dc06582a7005248ac704922388a6224a8fec45325a51b8e34884a30b921b8c63591fd1d2936d66da8ca68dc71a443714ff78dee3fda89ed13d0965487e229921e9b6b1a442048d3f1b6a477601c8029198e3ce43df87bd0f6e21848ee805c9b6b09a40148c6905160be411a920a8dc7128c2e48db50c3231ac02b86e3063a47f615787450ce92b2e08483bf052a2b2a8eec4ff233d3c160148f04a303128c2e49288a2ef08b411450f780a6111a72fc2671b22397a7a9cf531fbd00ee01d8dda9bc344ac6f050ef82c643da79bc02921dd3bc6264922309d13b860a984e70d4e130499691fd02fe0c32747c0371cd9387627f8f389ab3058c0eb47c380ee277201dc03b00521f0c708826f1e6e463a3e1c03b0f8635640148e1104de4ca487780630ac238042e48e151c1a371e0d388aa9ab300ec0148d591b8e09bc45b918f0922387a6e3cd590d2a108c6e3825308c22e8c8bb8e1c9b8f356434a87c3007600a4211906f017e3a3c525886108ae1ef44248d1318b6023c0468fdd0342461c0b084cd1de204d48354d59807635646e0c26f116e383a6acc4ab0f86108c6ac8dc100a63de405f825308c232b470e8e19057608ec2ac91f91739370632c87c320da3b826acc6590f8641bc0d391811dc11f0e01d80291c22477c3de8861223a12e42b18daf00763844137802923be1ef443084b90ac2158c8c791dd0e1a123c24590ef0f863ddc992808b08463704029912b01aa3fc462d828b059e0f642c38d1318b60f4c08f82bd0a8e35646e84dc19b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1ece69f826900521ecc346880710123cac04685850f7a193c4308727233e159c66748098d1a09a40b081630d3e3272403c493005204fc8cf81cf011a1ef406d47b3807a332c14ec0290539073e0e481cf15951a7e89b80df20be444c28c8f248c4b1c74357400d801a37a22f8c03d1bdd05164049036801b383c006814484e740e486d8fb4828b34fc01492d480bb13842a6400d9a7e468c02e8d3f028a1a341348585222644dc0068da6828b00f46d683fd007a0b0c0cc92c3028a388a02ec05d04d216140878141807a3842087c68d205901760878029011a1efc3db8417118a133404580cd07fa05fc2c28269033201742f881410d1a193c2d881251fa209ca2f8c2690b0a022c0668199007a17c202ec2690b0a022c0668199005202343de8861082e23140bf86250f7e1edc266803d00520b0c02e868d0c9e16c40928fd1194d18961348585007a3514346864f260e1c9c6a4405d80ba32b22bbceaf1f69043e0878269011603341fe8585007a06642f881410d1a0032139c17f0aee3332006c03d058609cc403858504d2193c0bf803d092600a40064141807a05022f8cd610d1a193c0bf8d630aef0a9c7d78dbd24ae00740098211071e4b020a0ccad1c46124c34391810c664d147039063046a1ecc7d6410f811603340bf803d058634fc0cc81450d1a09a40a285850c9e051424f802904e6201c006c00d084e212406dc219194d003641e82690052105c04284cd0d8216c42c781250d3e15dc653803904322b2c0068141021e036a2d8c62f01fe0e3c13285a7803a004c07e4145893e00a420b808504e635fc65688070072086441e8849084e1b042c785770c4a00340a2846a85cf063c867403d807a17c417385b10b4e00a445b808f0f7a21849098d42909b00b403e909701012106016841d009a01e40118131027242523dcc5af20950aae18e82ab05fe0f2c33c45a7807a169c2f8cfed0b62460c173802924564c7c70445a78b621ee401e80292456023c3de88612426169a155c2ab0be1202634386331f5e0a9c7b0826323960be41e291e88f7316c401e806f005234cc04784931e7248ac3dd8f591b5e214489590bb1b4916c62d8878584e237a22d8c7b9007a1e142d88029011e48ac3de886124f23fb470d87fda1b212a418a831121511ee601e87851fda16c40378029245636ba3d2c1791df11e862b18f588f0b1e142d88029116e4ad46a147858f0a16c4014808f0f7a218401e824d04ea48ac7c987a10f4a0a9c1d992131a911e9601485b12456023c3dd8eaf007a09346a38e271c123acc14583b28f4346049098d468f0b16c40378029256a34ca2d8c03d0b62011c060826900de3b04152848b08f212a405791ed04c2098c00983550376045403c824d251e02146d5850b1af91cfe3198ed68b6316c4014858b0852212c4318c6d1a7d17c6157831c8b6301bc2f88d431b5616c48d1463d8d0e0a9c17d45f1805201bc01e8da70b6202343de8861223a31b42d345b184d205840b18d3f1af60fac1ac828b24ee061c9a145a79a8e22fc8958d3c8ab705a465b43ad84ea0faa1bace6f011900f601e83ad06ea22dc655437584e209a40378029082e327c6558ca306ea42143198163257a32621d6c03d075a00a404787bd10c20b0c94e88b71e0a1e940378e1f0be238147c992790946388470b868908cb1d0c1fc41cd811e1ef443087bb1d5e124c7b98fd7039a467a1fcc2a71b890eb601e83f908ca0eb413880290ab637b42c59085259a05840b18deb158e35d22adc26907d60eb49a48f2b0a13058c6bd4465875a09a4014846500520fac8db8d43248234b2232c29d22e1100e1c480fa87f300f41458c69054a18e40148423232e0a9c8a08d46875b09c4134806f005217c46d58da108523cac86b9141109a058427184650926123c6d78f651b4a34cc6d482b11f5e18f47bf82110e1a428c1fc830907590ece34883b287d744dc23f91ec81270a947bf403d807a14241f580930052023c3de886123563292049c093080609c4134808519463294319848d257a3264285c1631f65100e20180928a1300f41f591810052100c9158cae880700a420b837584e202146518caf0c3e12441ba84b287d700f4049c06f193d00f601e802924560b0c2ee808f1e0a3804014803d011e1ef443083eb24f2024c02984a50f820d2c3df885d24561e942c28423054a3dfc20186870b923fc433a84d7023e0f5c09485631d2a141436d86128807061c70d81af0252158c6ac8d8087d7024c01e8029245601bc02984a5084636bc15886870b923a847f886752652151c6d4420f8f0a416201ec093054a024c01e820f01da3802107c27104d2177403782c31b4a368401f820f1e0a36bc7ef84ab25123ebc0b085af003a004c958885310b221243dc873e841f00fc0148085082e452c88e88c309c6218442f88630b1a162442487b7041e109a01ed18100790ece1ff82f8807b0b0c2ee8093014610e47bf818705ce384c014911d10c2219c43188691092227c3db8467085239b401e81291942158c0ed8329047e1ffc44188090b7a239c1d9829885cf01bc6d3420f897e141c02f91371ada0514288820f0f41024e014809305ce4ad40378029082e09c41348c9f19460fac657863323024af4652908d19310fae24980850c3e31b41bac8610f7a11ac046850702c6) (ReplayFast.packedGroup 6 0x3142565c0c115962b365508ca7223a142643087bd0a123f7a565c0c1194e014c252844f089216bc87b803501824c748f7886110ce1ef444f8fdf11ce05841458ad31efe13448ed4ac9958e33fa003c007001645a2563c03d1bed1fb63f681d686bb037c1ae9326954306bc04942e39a260b8c7bf4a5f9a263dfc17182df1542071c564489d8abe346a2bfc57f0ba921f68798640892f125c6d34865a08e32b224bc49710ab030465347b382d21ecc04844979fd6125a3fec61f21e9125e24b814d19fd0eb615283ac8feb058c6c5450d80621fd2217c1af016d0536012814c879f215494041df8c5e41820d6c59d085d05362b18faa826306bc932411d81be4c9a060c11d035a03047f6813122aa3822098c14d01823fb444e8e4a823b06b47f687fd10ca0f3c7f681ad0ffa077c432843910fa04c408e8feb19e9047608e8fed0a1921ce0bb8ef690cb1ff40d68fed1c36077c0d68fed026236bc6c0855f214914367f58cea879f3fac69342ad8f7a21848d541ad9fd606b2124cef7005a01ec07891ce835b077c15687fd2306380c0ef82ad230606b468841e184f2483a0d6c1df055a460c0988da5230635e41c78003213a0784432911c826300b402380df0262106c0d641df8ffa00b48c1804701824c147548fc31a6a09240ef8ee0855b1ff42868d010ffa14346d487fd079e030402382ad1d7e143470b911d10c2217c3de88511fc2000404687c982c6365a286c3cf055a03040238ebf054a02bc0c387c90876125c6b9850d0ab2136c296887322c51f268c1851f008e030415280af214e147c2b6921a879f0ab4023841b005a037c0d6c023008e03041528211215904c6060804701be00b409880b3015e11d483481ac855b011c06082a5015e00b408c8211035a3b042548479029a0ab41e7826304ea37e40a684971b4635dc3e48de4835b03040d6438fa1de49e2156c0c1008e04c405984a9015e00b48c191390376115c12692dc826300b48c1804701820aa4156838f049a34d422b813093a74b844e948918ace12d2438c56118e510ee21d885590aa4422437c89121151f262b187c8829b3fac0a647f585024cba0a6c14d19fd1f2626d818b0fea14340b2886f10e21f6c42a87c9028d06ce25481b2947b0a9482948c58922123c69348b79a1a0594679484f97be2e042f18be28c57194c327862b0b5105360a680c11d52460c21188b7109d23061529340916f093422b485982e2080a429c6a71e450e3e96e90aa829b213c01e8423008e030476082a5091611b423c80af10b209a44298263003a004c1088215079e22dc124824d00ee2214460814d071e02142858d7e829b098c0a691ed1fc52306152826904c60f3c01e8fa51b5a0e3e1c78654916f09a413183cf05ee01e419f9320871f1c041c748858b521b5c36a91ca871f0e3c1b1839501f52166760848b25fd214e76082a51f11213e97882a5109d04c6098807a909f00f402380c10166213c2548dad0ac615b4522484f808e03040578279241e49fc1e780132271212e58e8b370eba2ce2423c27504c120f6870815c901339140b48dcc8547459c15186508f9300247964219851608d410c400d801a4cfa151c62f0545109e7e0902886034744080429d8d1a193c328902b06020bec3158787190e184a10cc2f904020bea0a2c2790ca5038e14191d481b712446b340a78422099a006ce0f0282003406d80291a7e029c0b4829c814f1a341348da7049a124c05340db801a34fc071816901b5038e00681411a7e038c06dc029011a1ef406d40e386ca05840b3802901c61614214884901b7124c06d40e38d1a09a401491130c9e329c6d38d7b0072124c06f8efb02ba3be4071905f04320d7c0c38e9510922b2c0528427024a3abc26691d301fe217c07e92630da6467c007872b0aae05121d9c01d002603ea151c3590ca61ca4832427382c6366a0e4c0df02e203ea006c00d1a7e09cc707803d0052072472287c90d1a09a4014829d038600a47c682a31096218c90942a381be00b421484270b0a13343278103252a03f20e4c2a300520a74014816304d2124c126868d1012211c4258eaf10c6467c2b381c901520a2c1d983eb1b3d202613484290b0a444c403d1371af50a8e01482a30f93058414e47bb88a6111a151c49304d200f401482a3011a1ece3de886123510a8e01681631b36037c89b83eb06b2417c8a4847f0a320a8c1508265063a085409890ea853b02343de92c484e734fc0068273053a390a2adc135005a020498b8078853b0a742ad8dca8be30a8c92b455b892600b4134802902fe032c09a83fd040608340c38557233e218442f88491d5e109c05484cd0516422407e429d805a09a401e80291ba605fc065813507fa0a741068557233e21844248427099a4cb407e8d35003a4aba139c269049a09cc24985f10d1a36dc053c02d0052032c09a82fb00f20a2c01b80a70f921ef4424808d084e05842668fb884e709cc134824d0d1a4b3c6d34273805209cc8d0429d81960a72139c161049a09a401e82731b5a0a7609a83fd04060bdc0c3828b268509ce01e80cb1b59073e7ad8428801b09cc006829d2346073c664429d9abe09ce00687b30116070c06682690052353c249829d0d1a156c04687bb0f7e3abc3db8273196d156e2ad81cf892600a409f81cf09610a7601e829d1971)) (q (ReplayFast.packedGroup 6 0xf0432d86bd0ee524665098a0f170e2bbc5d38ba916fa0f0432d86b30ee70e0c3b949179232245c279891e95c72b8c5748b2b0a522ce2574c5250a462cba571cae515c6148457442a980a20aa405750ef8e02449a875c0e901e603dc86d924511d6491c874c4f111d9439e22084eaa1c30ce418e82250442436e079929aa15b089485643d3844602b41e9480b9066202a811c0b922a93eb60c990fe9f4f22fc737d0f9234919760be865c9ba704d46e94081810239bc7d38fac8fdb062445387ec9acf359c811413f804a04fa124c455008e0922831c19320c540b60438eaf0ff6029428391609fc301148168fe09a1b003468650d98026404286ac02b01720272862c18f1dad2d5e4188b56a1773c2c33a50af894e493c91a4dbd854e36f2856c221004542ae1b59270a1531c0c3a645958d161652852c16120fd3b4e2558ed28cbb197401d46258c5e098a2cac59520ce1c8c2cd864e8b2b1944329859b0b2a189284fc709205142766ed900b194d425e20e841b08b9425629c90a698fb1ab4354851c976f045429e81ba89db44a417f444388862ed42ef8bb6888717942f18c7c824313240118443024213b2646c1831919423e8699112a11b060c6e25089a19e440c99e42ad855a470a842c629094e4182841c48324f93df60cd8f7ca0d300d485e8432a0cb00d45e750638ab243fa825c00121ad0e3e014838ea05b43e46364ded8ae62912437c86f23dd35d628d85190b3d32362438d748e2f1bd438b8c4ba2e60d425eec5e5049d2f6610d82c5047d2f5e2f7903296af0eec7834b558a3e3dba5a9cb5317ae2d542948bdc96a72f645a9852116ad2f66291852517b1311e6f68c47191a312a811c04d08a200bc7fd807d1e064aec99d4db7805e36da7adc4871eb5405e847910324f140560298c5b19820352806c02f08a2013403f500b8476383a6f6c7331bd93fd620c92a69fe3070c98e43a784fa0e9a76cc49f1db10c1636283049fdb144c84f40e38d1e038a0a9c04902a53aa605f8ea89d8b18cc7624fe9893647ea7e8c70309013afe0658ebe9f87217c25c4fc19d5e333a7dcc0c902fa00c48014fb58a4637aa082c0450e86129c33c8673051616bc0824fb385163f6a6d7c4931b5d3eb67378fe29f57013487348118c3e42ba1afc4a7102106c60d8835f24c938d671a91589f2f0aec0d78cd09f1b4ae48fa846d20153e260bb80989ed300cc5e740bd817a00ea7b0c4b321f63f42371c44f0dc502d625580b49eb709fc317809d0902004c80d82649e6721140078bce9e4708ec8dc4f0d8d5a1692782c3e31be53b86771928d0b7d02d67bc86330576006400d8481016a406c7774ed7893e4312635cc6b1e013b1613a92bc9d83124c86b8001224539be00890149c970cdc7b44e45a0b203ea713c7bd23bd38861c482649c3f19bc1ea874e9c2f0c8c1204e05a312461a701c019002601f26f8c26f1c2137b66238c8d1bd90f4e1e982c0991b1d846464ded8eb23122646c7671919340e681858b1a09374e0168ff49b8b09ec2a9435d8a360d726dbd2b908a201348748cf29b5f156425890f91e6536ae0b990808f4b145c3d244d389a647326d4c4a70cfa19dc3a1869a9b4b061c8854da18076033a6c0c5850c9d328e3168479009a49f465184c1088d35f628b841d254135e6018907e9aeb0a1c8414d7182fa41fa6b3c4a11ab3013422492bb00f918d631786350b4935260c18ef288cb129c2324d478ad23fa26a1c5130a2a11fc25387430d02462c32886730e464352693c41d0836115c4744cf58e4e462a679d2b9201a49f2675c8c90e2d334602392e68b0308ac2c085d6999f06248674ccd82fa330a665c0c10019330e0628ef6997708ac0114cb986821b243c886e8849f1d9c12742418606200c1204305864a0c12658c5ff1dc521ee2ba887a995f375c1358de4995b4b6433c4b43968e2d0c3af8b3294a73dbc52c8a6509e6294a655c2bb1fb1329601f848d1d8a12ca651d0bd2571328688184b8993f02cc1e980b08a7714ec29a8480993305f4069449d80721272648c6cb0dd131ce88b92b098b3014c25284489877124c7da4c0b830247aa602c0c100752f3e2418bce97f302ec5efc4851de92f3e2ce844f08652e7e430885f0f7a3abc79f4b81a246000495a4b1d80d6019c0114ad389563a847cb80b4959b1f5c25c4a41891a3eca518c23b241128a65148a3106da2902565c29322452b261bb836918092b1e13f826494bf00948c7489d90c2451c42f485d804a46da0e6c025039906b6241844f03590536246814c8c4f158c42e4375804a189c0b1800906e921767aa8fde8cbb121c05c8ef285c703f419c810283b7058c6c6408f811e125c700408f99fe023c0608acc811f076c0478cfe81bb014c252841d0cb9023e0608ca70cb22b1c01a8053094a1074012931d0ada47bc43088670f7a227c7ef808f04d20b8c22685af0b5a239c011828b01ba4c4a171c161006a030456984d11e0613a408f82e314be07145b9465da1ee484498c450584e248b20edc0c11592113c565889d1922014c2b184a5089216bc87b84d70922187c8f7886710c621a444f885d08ce239c32e828b1efe061c29c81290a0a076c62887610d22348a44ecac91596227402984a5089e11242d790f7006a47bc433889f11ce0a2c7bf811f0ada13a426884350bda) (ReplayFast.packedGroup 6 0x2cce72e8ccb1a5522de17780ef23a2498c5a9836f02ae0aac15480a30df20ce418686a701ee43742df80e901e629b40a491bf23d207fc09a85cb248e439c23090ad0c25172e571854f1a52003472d415786720c3435180f721ba16fc8e8836f07962bf43a791bf02ae3a542e542ab968a1d645a342a996a60dbc42786f906720c3435286a701ee43742df926323a203cc0778a6d05de05241548afd23d20fcc8dd80c100ee22dc5aa921f25962d0c2b891bd094e0aac23f855485531be418b82a9237e07fc5aa8b330eca2d125aacd55001a33825a9c36f109e474407782ef13cd2c96309845c910f221c2dd4a6d9de60ba407980a0916f030466e8ccb1aa50bbe45b82ef02c20dbc0ea80f7067203a493b815d03ce06dc23b847b08e2145c28c80c11f4a3a5c53a805121ba11342df845a916f0bbc5928161029222dc57c81fb170d22de1778b2506de052445b83f303f603cc0748135212e29b419c91e921c245dc17d4a6d86724374170814905de2c941b781d501ee22dc0ab85bf08e6098a177cb2502c2075417782f50d221be457c927714d92be6079809894db075417782e1164a49bc1f991e90422097a177c2ef0672437457c42ef964a05840ea82ef01e602645368e9495f32be48e8861295f32c941b78af9109e0bea592c16106720ba417282eb164a43745a983f306de3bdc8e8813502ae116499291e896a70ce486e814906de0bac59283f308120b9409a905916a634748f4861314ea173420d845896a72c940ea82e907e6079c5a9813504d20ce40928b5502ce32748f4802505523dcc6984b55863a32dc15480251ee6353a5a9c16124ed2c960b081d5164a11c45a980e902b92d4e13b926e964b0ba40b08b251de649ba592c16103aa0ce40748ef314da2e0c8f449dd8f1e22921b7c33906de0c32477cd0d1c750dbe4ee82f105c20bac17a81d506de380c12f436f82920dbc721836f13ba1b3436b82f505e20ce43488617027a37cc0ff83f323d229d42b088ee86df277436986cd0dae03cc17582f501de026407486a30d4e0bc40ea8339164a29b48f48b8324de2ee40ff81e708121a1c30b85cd0e9e29d48de854f1ee22d545a9836f12d92e0e93b815d03ce2e0c0db4bb98292383a4eed0090dae1b340a489dd05de186c70749dda0121b5c366814913ba0fcc7078e950c3527765dc80ef01e6402436b86cd0292075419c89dd07ea2ea409e4bbb88da11224eed1bf13ba0b9430d8277237e0f2c5368b431d052ee680486d701e603bc36681d51772186c1728e9513bb026453689dc977303bc0799003029207fc07780e903aa0ce409e80c1036e49dc45b89dc975334d44264a5994d2296429489f2974f4cec22384a30b5922de5d388b719d12e9e5d38d8702d235ca5d3c16702c636e25cbce390e2a394a5c3ce431b9605946cc4b8388ee4c2a592cb25161e0dc457d4b7d8ca64c3488a41b7879206da5a4c06914852bfe265870b0d5d2bf61e591e895f30f1c11791e8836f20f40db4a6d87920fcc93b926e948707fc09e4a0d88a204f248cc2e107960fd433e8692909f01cc74e45d78eb22eca12acaef0bca2c8a0abc13508c1052619c830d0d4a03bc93191d121ba17740ea814923d210141e5815704d209542eb8dbd0ba9175e22182f50bae213c6168b3b18fe3204641836f11331d646f9484f941a29b22ebcaf91be6175c2f092248baf29cc2f28bb90eb22eea12ac339061a1a948e890dd0bba0bc417782550bae01dc62b88991491055e19c85dd02ae0bc4172825500ee2f422ebce9b0bae128c1fc415781de03a41e4815707960ce418686a501e6498c8e890dd0bba213c2eb85d509460fe41758dbc909f0fcc22182f505d6026442789191f2a2bfc2ef8afc82930ce407480f323a243740ea8a43215a29d422182eb05c2052419c90dd23a20754521821121b524665a485df0bca24625a4cbe515fe0dcc5e44b2f967e178457b4af995f20dc41c18aed0bca2c5a57ccb2f06de2be42f28b48965f30cc2f08b96941b178c506483d907a055a53ac22b165d290e010847d14860b6616c82669487008400d8a4304660b842214a43845e245e23e87738042099a0eac339078a437418691d124c603cc07786a323d2449c1088a0f122e177452182a10ee611d400d846f08f611f477c82610df2079c17482e5023208cc0df835f03a91dce15085dd0422283c07780e901e603dc19c90db215a3ef4118844305ea0bac130847308fe3be42df86f90eae1dfc22d87728887110c5de8c849487177419c8a0f01de474486e80f70816079c09a8ef904a611ec23890db0b7e08c422e8ba0922f0f1419c830d23d21a8c1088a0f224e03bc07480f324c6474486e80f7122e102c20681ff03f6079c09a8a751df211ec238847f21b616fc116826105121934345845b148a290c27e8a4c941f0ce420e805521b5245e1e28339061a47a435182110542414c89386a701de474486e80f7237a283c77d813d1f7a4a7c86d841b122e2ba46878e3902d236ea507d1e904220a8482980ef01d203cc5be81fb03ce29d477c847b08e211fc86d90ad0b7e098411882eb0c26283a5bec0ef067204f47de80c121b606fc23d8ef8965f08c486d41198422014408c4ae9828233fa507cd1d0282394248ccaf317060e0c5dc4773923229242f18b2317f631946268bd318c6))) (q (q (ReplayFast.packedGroup 6 0x52419c839b072e193c18b868b082604d40798149072e075407b843707364b9419c83170c9e1a2c20981e705de0e640b2838508ba107402b85cd089a03a418592770a461954833822909be3dbc5058a1f144a0b141b7452388e608a41314437890610da22ec14907360e5c32792e506720c5c345841303ce0754079867f02ca03a482c84590c2e08ac11892451ede08943a787050d5616fa177c0510161089697282d925d61542110c54f14a507560a48397044608841c2825e82cb07fc3c984128293052419c8165062e102c0ff81fb044a075212ac46f21590896110822521d5075619c926104aa0ce40a48165062e102c0f881e703f610340ea82ef0f1e49dc22e8a3706e636140a189f488bb0ce40a48165062e0bbc206878f067205240b28317081607ec53c42ef8a460bbc19c814902ca0c5c20581fb03aa28e419c814902ca0c5c20581fb03fe075427e8a3485df148c19c814902ca0c5c20581ff04aa10343ab81e703f6117435e83730b0e23243f282ee8b970eec7a142ef838605b40a182ef13e5117619c814902ca0c5c20581fb03fe299c29181490672059418b840b03f61172291c3390292059418b840b03f603dc52a8255067205240b28317081607c40f381d501ee148c5b68c1f02860dcc93b8d848a47095419c814902ca0c5c20687570816079c0ea80f70d66148c2e585e30e720dcc6ea823b026a32da39cc0f712d229d460e45cb83f6172a292c52507861ce22e5c7570d6649ac45988751466161e1b992728a472d345c783bb02860dcc37a8c4b24e50956291814902ca0ce418b840b03f607c40ff80f704aa2782291c3390292059418b840d081607c40fd878f13c911e648a802286a70d4c5978b3c86a70d4c57885df15e50d4e2f185e5167502be02380ae84ab09544ef42a18ac6372a0c8c0710279059619c926102ca052407b8191082207fc0fd81f113be41648d9425589fa279a0c8c16523d20f24077847903222b8403989d6832303bc23c82a102ca06444ed80731605064657e816523d203bc12a847903aa0ebc1e487570a46161c3e180ef0eae0ce418691d10d6227a44ec89eb13ce1bd410d833124d622c441888cb104e0d4c0c887388b0f2bf40b291e91f0a03bc12a847903aa0ebc1e487570a4601c403980ef06720c348e886a70d622c9c2c3851f0a5214942b68e971655161e8f888d1116a2bbc9358b228a472b7c58c8b1b0672437458a830d23a21a9c58b85230e72234445a926d15da01dc58745238a3e14a474b8b1088f33e14843425586723e1409e85dd067203bc0b2814906764374128825500e6278c4f385e513b1101600e8266855707fc826425584aa2c820b2d1e9079207540b09277055607fc0b242ab83aa47a41e482ab080910ae2ac8586880b058493b81659b4e35ec0b28de8817b02f406943f79c7236ec0b28d8a86df38b46c18cb31f5a352a155c1d515fa47a41e481fb07ee41640b0927701ee0aac2a7924705b210141b7842b08f23c5435586fd094213aa23cca5508bb13f453e442b88560dcc51984fd147110ae6f98d850eca050c51c44058a9e416451a8a6514d210142a885151e2a299c1b98898880b0ce4250847923790b6623684710aa10aae0b09277055637ac16c914d0e5a3dbc51a837314cd0aae1558e970d4e1aac3958405146a27cc533814306e63612202c36f0a4a29fc27e8a5686df27bc177c4fd13ed0aae52c82ab13f214844f842d99ee237aa155c5230a4a2972150c3c723d1055e1e3822d23d105260ab847303aa052400c82d906de03bc0ab884f08560524150833900d204f4204905907e643748f4805504622c92150c06905d62be4150414986720c341b7884f01de052413b8af882930ce407480f303aa052445b813c8543122434684608293075407780e90672055c236836f109e3f240db845d0d9a1a9c079842b08e611c4177814900ee210474b82a115fa10148f485cb078e0aac5a148418a9a154427583cb108110ae074842b02ae11cc1b781d506720064034813d07e647a411682668b7f46f42a6442b82ae0dbc21581d5067216fc45b8a0c8b7f07540ab836f085616fc45bc3f30df30a848f445bf82ae11c41b7842b08de008c2df845d08da07540778339109e3f240db854d08e641841778149027a115419d858105422bf420291e915c624645a18e8c836f079c0db45bf867213ac23cc6a70619117622e833906de2d2407481d5148601b4150840488bb07fc2b942ab85d6098a0abc157055607fc3c9857285570ce407480f306de075415588b702ae0b841758339061a1a9c07b90dd0b7e03bc53682ef0292075437c845d026a46fc1318625079611e423f85511d2e2b8c7458e59007a349222ec8b7067203dc86e85bf01d203cc1b781d508ba04f41f991e900aa0a8245bc0ef01ee0ce41b781d502920bbc0ab82f505d60b841788691116e43742df813d08b20fcc507821123d122de37c8339061a1a9c07b90dd0b7e498c8e880f314da030409a921f237e46f41e5826308f211fc2aa85730b963dbc59a8b370eb22ce20abc33901d203cc1b781d502ae0aae2048405027a01a4150c2a10422487413342a980ae128c7cc41578df20ce418686a701ee43742df926301e603bc53682ef06de05244278b530552028c0ab82ab116e0fcc8dd80771666487c8de85730b95) (ReplayFast.packedGroup 6 0x4094768452d891a136c2ac852c8b8f121c13f90d4800f0a4c44788971eca001c42d881910ce3b64167876323dd142e253873e80bf00fc945805e886f00d431790250906167421984370ca2195426885f70e42401a1f8c6290ada15cc1f6c4a70d0234521cdc06109f617a21ccc3b51d6e0bba1b7c11507923eac3ec435d86821e44648433987962f020eac1d501a90bbe35f83770605097e36592aa845b13048724221849a487a03dc07b009601248c9407b80f601f4123813a8427124c2488cde82af1d0c677408388aa020a0a4c053094a39c209ec4a500a647042fb844c8153178470740418526127c3e740078922223c42d889710323abc1498ed91d9602a41679239076e001c29380410dee45e2079c289205103a62498a5e80ef28bc1b38a3a80e32114007844f088a11cc3188431086613042cf406ba2460a84904885f04360cbc757823f014a1ffc033c3bf0212209a032cc2902862dd2028c051067204f40a483ef0a15014609a80e901e6052402883f123d20e5c1c2822c80a3014436b8149072e0e1419c80650c36019c31a826280cf0ce4032861b00a203cc07b80670dae05241cb83850c0201ac2be8e0305ea1f0c209406b867205241c28065072e186c12f40698e163312032c33900a203a407980f700ce019436b8149072e0e641c2839b00d60fb403880690c3247a41778fbd197501a60a4838506720e6c1cc839700a21b5c032806701ee03cc074806b00d201cc17d86110042055a038c149070a0e6419c805101d20e6c1cb86d700ca019c07b80f300d601c403480770afa49d42d286350ca501de1cb83850c2101c61f686d723d2012c5d4873906de15e42be823280d7104c1e483cb078e0bbc0358635042501ae18b806b00d21154011857d0b8d01ae30c857906ba01ac2d5843108da11cc0ea8679243e3e6a035d2d9036e3e6c0ea921e80cf014436b8149072e0e141cd833900d601c403b80670fea03dc3f280e9107a10c431585f3049a104c1e382210b8f495c2d542218792171c07b8afd00ca1ab487282208c5718ac20a483d80ce01ac23784730046084c2be8413049a49d23fac3170486104a3f2c2f10c06104c3e4c31704a1171e0ff85c70ae51f0e92b82630b5611cc2184739878e0b7c209461b878e0b84209461387720d3a2e3c14907e2142a1b7c5a924ea10c2177d24705dd01960a480e901e60e5c1c2806520b10d7664685530b550d4e6df81db1a2105960b28d0e84530f2c3a84157878e055c11442ef883610842378b7d0b5509ce1e5877b082506de3148cac80a303dc028406587e2171a028c0f3029203a4028839707320e1419c8cff013202840fd846f08e604f403282ee80db1e4c34d40518c260ce40368050832309cc6e6406d83f60642028c06d0292186c30981fb06de022c1cb8399067201441f682f505be0d4c8b583eb1e262bea028c06d01e610d40a480e90c36184c0fd8051072e0e6419c8afb0616022c1cc838501aa1c5c0b2927706ba0f240db471781aa3014068461b811601440a48397070a03cc074861b0df11ade1e483c7015d184e0368a4700da0dbc526814907360e5c0368a1b0d6e052402887170c260fc4743471780da05241cd8a4f0eb2184c1e58a508df3185c6ed46b78c76293a309c1490a170e5c1c2850a86df01b41b786128c370fb42e346139d3a184a1b7c6cd00da052419c833b0dd2184c1f8878f0ef601c4032836f0c29184e366814906720cec374840107e204f48f48247109901b60a48397070a0ce403686cd0dd20fc4285c0f30a1647a22e3c22d23d1142e074822c8543124c7b0406d8542142c036806902920e146ed83ed01d21be2285c149067204f41fe8dda845b184c108822d04bd0a86427805102920e5c1cc82a103fe03cc04c86170b8d0a86150884f00a205241cb839901e6026428586179be233fa285c5730b8d0a86427805102920e5c1c28339080204f407980e900ee01a4150850b0c262bf2285c39707320fc41ff8401070a0e6c285435d823a0d7482846138422184690e82648a17026467f850b1b4d171e50f8a2309fa2872285d1e90f2a142c34a82bd107a35ec69f8f9f02c6124c291c1891139142e22a84530d0a37dc042803b107a35ec97a850a854305241f887810f26148c150836f82920c2c07480f3070a0e6c8f4822b06de48743858cc514e9148e0a4830b01d203cc1c2839b0c2647a42e3822b06de487457f924714e90dbe23d802286a7186c752861085df098c1e382288543110c7074213878e098a0dbc42123d23ef4109802280a3052402881b723d107560688065016d06de1e3925680a305241cd839700a2193c1c282e10c4905963fa8dba80a3014419c814903f60e6c1cb864f062e104c0b281d500e61a2c3c7845d14ea2e847074165991a0352028c1d502920e6c1cb845d25ca193c1cc838506ca0ce417789dd054203dc07980e902ca06dc028836e82cb193c18b81650c7242744ec8a15140e284c5058a0113da1adc3b283bb02861c5a150c14907360e5c3278339062e0a84340813508250a860a4839b072e193c19c8317073207540b282ef13ba148c7de91eb08ba4b941c280f301d20dbc0db8a750c2e0d4c15089e086df0c5c1b74617a4ee33fc2dfcd7b02c6369a2c3cdc90f92346a291d1f70c9d1176237847d0ca90dbe11480b285df)) (q (ReplayFast.packedGroup 6 0x4b602d839f073a0e1c1b282f507961dfc50e815b02de14ec6038b69162e30dc19281c5021249a440d88230f5a04b402c871b0d521c14381882517ea22e46188669174a293c18982310d2e3d146608287019d209602d877f05ea19bc40ac27d0d2d1c6e70f874f17ea19a445c8c308a7705bc17a83cb0efe016c1c38a1d06823d14100853b102a1ac435186cb0d92387c3a78659104a1c6c60084ff17fd1c6e17a83411e8a080402d838706ca1c6c43888c91036220c748821f17de13fc5f648c9864a0c0a438c77f0bba3bb238dc32517e20c0c10f871a904b1b2c5b284ff16c520563bf83410dd114ee1a0877f07961ba435186cb0e9e19a461284ff183905be3bf805b070e0bd41e5871902b62b0c78f8aba82b70bd41e5877f0e32016c1cf838706ca28740ad8e1f0e9e1964334853b040220945598ac5155e2b0455f83270eca087c55d83b3154e05bc2f18814904b0d941998871076628e229dc3cb0efe0bd438c815b0e9e19a470f875100b60e7c1c38365143a104c18f833d104a21c450d853b09f625aa438c87117162d6c6048be71806300408486b304360efc2f18765118f434436f48718d720c0c40d887117262d2c5c288b9843e019a438c6b90606206c4388b6717e6086c03348718d720c0c40d86db146a0874033850317dd20963348659156623f45628aaf15822a9c10d85e30a762afc0b78765102b1a7486188b90b7514ee332853b012e2b4c068471983f63aea0adc05b070e0bd41e5877f143a056c19383331565056e3bf815b045f08042b9416f8a0605bc560415b80b60e1c1cf82f507961dfc50e815b045e306c1d9c075234d08be1b286ef0a062acc56286b90eca1c64463881f24d1056e38187050d52016c1c3836505ea0f2c3bf8a1d02b60ecc6128c0116ca2afc52786b9042e08bc1818bef0e37019c40d43b38e061c1435486a30d56140c5608a4f045e08ac72f415b8dde1b6c02d839f070e0d9417a83cb0efe287451a815b02df140c5538ab3158a178c35c876524aa1b7a0adc7030e0a016c1cf838706ca0bd41e5877f143a30045c8896d157e30ac10e926909f6206c610806717de19bc02786970a8a192c240405b85ea0f2c3bf8a1d04d20f648d6840d24863bfc79d81c3040207ec0f5831f143e0ecc37786fb10e2056c02d8a3502de30045898b91157e30ac10e838124d2375440d8067159a0b3a0b7c16f0a062a1a0b7c50314662aca02dcc0715862e545b48b17186e087408486bf070249a46ea881b10461ebc03387ad0fc62324167812d02de1c6c40a805b1c4d056e43883b30e0a0bd41e5877f143a3bfc79d91ad03f607ac50f840d063e490c412815b1212013a0adc7050df61bbc3a4815a86d7007c00a80fa82b7056c34b86990c72191c2ee836b15ee2b9c59e8b0d152208742ba86c3145e22042c7436b86d62882511c10911690dae1b9836b182d28866c2814316f22d845bd86c3215645d438d482590e20bd41e5877f1dfe2874206831307661c1438186fb0d563cec8d681fb03d6287c18a82011442013c521851f143e056c511854509520b044128a25147637cc5288a9d0eca2a92528c1431b0928ee1b9836b1571289654584f7151920964128503144928be08491f2944b13ec5954825944a209428184fb16dd289610e821f0a062e22511c54d090210742754a218e0a2426337866d145e35ba438c2f507961dfc206831307661aa43828703149e3cec8d681fb03d6287c100924310e219bc3368a2f12121202438c2f507961dfc50e92431dfe3cec8d6820103f607ac2068a1f06260ecc35487050e06293c51086fb009e147c34b864b1212120425482c1144a28ec51188711be528965af8a251719288e51d8df314462b543b28ada9447140c5b88bab17fa288c5984909938226c42818908949f19a45d285db083a1284526c4811487192c34b4a3b86d60db45a04a3394662b1251cc503183528d65b48b650a062a6a1d9c2f50efe0f2c79d91ad03f6387c3a781eb143e0eca519c765070237ca1d9c66507961dfc50e83b304cd28be04b864b112928965f58c1316162adc511c21b104928865608c310a06309250fc7071e163a8c3a78e410a2e007c7b180970c960a2250ec335072e103250dc5370451284e3008456941f120c8344a0d8c5219fc3394a07890a02e46a449f9a6922882423c2a7108d27de3198eef108e3a8c73949f5a21e4a0a4f8c4931ead27be63a8c770ece31024f4c55913d127b6334879893d709bc8c749e99eaa477a3fdceaf0c3e1fec0058eca93cf485c05249e38d0644824f0c7270d16193a4efc315062206fa4eed0d32109276e01392d08e3b1c743918cc493b30844159927e93af09fc31784ab057649fc1318019004202dc80d87ce92d302ec6054919890e00c40bb922910b6034a45bc54123b5196e10f865b1d2122d61dd8351032a1fae3f588389133086c164823e912f05d41d346638e6a3f1433184690b5e14ac26b933a911f0e44976485b850a3db2427c00122091cee137908b111e225c757873b1d9600048ef484d809a114c03f4841805e359a41ec2bb20292066263853f0a39109e21386528feb05dc6bc47e5817e45523ecd237219d1f3e317848709011f0e3bd874e8f231bd42e546ad8476482a31ac293223518c664f81ba8c57009c7e690388c33015c2e884488c23) (ReplayFast.packedGroup 6 0x20964ca89970eb22662192c325128d200e401893a9047108420d86c90b51207e2ef89948fd31fa44e14803925e1d9c49c47e993821d9c4bf47e392ea26543b389968fc327244e2876113011f564e389c50ece26023e6c9b3138e1d944e247bb93921d744e347ad932a1d3e27b898a8e37240428189948e23008400a801b003e49120afc47b02bd1c0e2b9897a874f11f41d346c389f625e234ed2a9012119b620d841d08b223a2332c41d0836115a324c98b248e2402321c99d134216ee20f841d0a0613dc48191bd13351596489896506e626122aac02d018e3e222a6c3151e79152602687ba8a8b0a4c690453b854e27da1d3c02104c90e460ba83a682bf007c0ac839102bd0e9e0cd83a689c30d6413e9142892b1254022818f014a07663e681d881c303fc07080fa888b2774241843288171b742b28c52808309bc020829300023b6a202c44f08890bc619e82f11e890fee3ac86f11d4d0ece0fd8a80872f1c04397435186220c4c18a9152864b254c3b38950863f130c26a41178a7a15ba08ac117022a1552183c6bf0606200c5ec41bfa4ba20d20cac7890c910206016808082470cf4172840a815b20ec67540ab866a0e5c20540978f8a0242032d25b00bb05b43f1883880b70f2c02d815b07f6015c3bf8705015a387c032847f05ea1c641ce8387143a45f420280fa80af209417a877f00b6056c1e58a1d073a02b40df805d07f6015c06780658efe0f2c1b5866d2429017614380970d2d015e17a83cb0efe287402d839d02b606fc02b91f7060e1a6a02bc15b0796016c032805705ea1dfc50e839d015602b40df82010e320f2c3bf8a1d06ca0e1c1cf81c307f6048c1c383fb07961dfc374805d0c86192c33f907b009e1d3c56b88a30a8a120202ec6970cca19b48958d9106a20174355874909ce054a02ec75100ba1aba091c5dd00b21a9c35886a30ea21d3c28f86590cd219b4895854d262a13ac0838123032a0c942818a99063e2ae2192cc17063e2d820cad2670c1245b2091c123064a1f52091c3b309c20ee4091821f064e0c8c29d81430452065434e88870fd114ee55192671529138654b831f15610ece56d8a9f063f1bd4114c1431169048e1dc821f105e21dc44588350b761a741a7406580ae0bd41e5877f143a016c1ce839f015602b40ad81bf07f6080438c80650cd219bc332866d012e048c35386b10d461d442a6822906d60ecc5498a83151e3d8c1dc821f019e192c6d485dd063e44ac54884eb064e1d9408388c687670ecc332866f0cd20c1c6d443b3864a19bc33486590bba0c7c2818b3f160a2b9c10f8a2f111613fc7488b290daa2cf21b5d099016d0c7e33f80970cde1b2c2ff86091ec6122421a91f5001e330406742298cca19bc334865915ba2a145808b0b043e3d8c3258da90bba08a4517850311162c3474885ff161108a6199832f161a499c575412385ea0f2c3bf8a1d00b60e740df8065012e0c7c183805b0efe0bd434d82290d561994337815b07f602b41e58719070e099c38880a7003a0064067831d024644ac2734097812e3d8a18fc0ad02b60804032866d0a9a1d24332866f0cd20bd41e5877f143a016c1c3839d037e0fec183831f1ec6025c24485970d5e13841a8c0a706390c7e17a8da8860f192c7b1406580ae0bd41e5877f143a016c1ce81bf0e32013c3a786ab0d461c0c03286970d32192c14384810a8a12a454580cf20f613542788a8880cb0f2c3bf874f0e061a8c027805705ea287402d839d02b606fc1fd86970c9612042a2850309f21ba4596405785ea0f2c3bf8a1d00b60d941ce839f015602b40ad82010e32015c5468ae5166e2c1c1208b571035015e02d815b07f6080405680ab05ea0f2c3bf8719073e0e741c38365143a03fc1838a9d16ba2ddc412832504821bd45ac881b103a0ee441883511922019427d8b6f09820c7c083831d09d63dfc5b580ff098213ac02b83b321ce45f464d8232863f1fe45b5821b07662d3a183c2f507961dfc38c8a1d00b6056c10081c301560e7c1b28143060e2b64608831f0fc205b218fc325103e0c0c85586b918e232c463d43078156050c17a83cb0efe1c6450e805b02b608041b28791106a207c18f8ab50d7e0c1a18fc81f01561bd41dd82f507961dfc50e805b06ca056c1fd82010386042445a851f04522e9402786a30cde09046068be9043e03d43748c0e84830c9493441bf85ea0f2c3bf871906d505be0a18a2282b7016c13d82f50efe02b402d80d1102a19bc56940ad815a0f2c3bf82f5143a016c1c3839d0e3219bc98a8ee4825b1b0c12040ad87960bd43bf871900b60e7450e874f06d6056a055c77f07960bd409681eb08260c4c055866f015a0b02055c0ab025a07ac1e582f50efe104c18a871900b60e741c3816f0e0a06fc02781bb02ba007477741bf85ea0f2c3bf812d01561c6402d83870a7a1d240ad896d0a0623f20b7c7510a7a151c0b78abf09ee2af20b7c4fb0a063082055c3cb05ea1dfc09681eb08260d0438c805b070e2b0c05587510a7a151c61484f9184502ae02d836507960bd43bf812d03d6104c18f8341143a0e1c603839f186e1afc38c839d0606206c441896f067a2e5418983150d521c143818a4f1862056c32c87491ec63d9c0df81bb012e192c61780ab02ba035478c801100fd056e381870505ea1dfc02785491499))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec49b89bf064615d414c9247134e12f43d8881b10f20c0c38a858e853313344bf423f938e1d6c4d94197822e3c7c4cb821714ca045c78f8197039707544c441979c2a1d6c08b841f083a263477685dd0bea182c4c88931043a41644ab8323032e262c2759247212a041c4808925060a0f0c75b41978646087470a875b131a1aec37884bd032e1ebc40284f5060608fc480836505860aaa0cbc5750d41045e054898114ba25d2054ce1501521ccc3ae89470f7629744cb40a987b2385408b89cf01521f544e581cb137a065c2ee85df0ba61fa20cbc117139e385405483d913960cb40e589bd0fc61f5420d841d032e19bc14c83251116201422b860d1132200a0cbc117139e3854054876b07b2272c19681cb137a1f8c45189ab0faa106c20e83d112e213ec279845908ae243c4d180590bee183407b87e91006065c4b042998faa19643378669064a1fa410f8e90839738541ec80a903961f8a12fc5ed0ba5072e0548e1507b21f5420d841d142502a608b80a9132e181433240a9822e271c08b80a90c12265a054c117139e072c4e189971e6226f4054893a839717d42e941c78c124a320cbc5e1043a0d9c09641179c2a1da40e38117032e097c4638a751c3e1a8c7a381ca84bf065c0e3811703aa097c14c8a5d134226644518e1f0d461bbc38392ab1e8e24c44c4898f1202262c4b389910652087435e810d097a0ec475c429984be3854210841d0f76267c4dd88a30ce21af44c989a7137e3cc425e88870aea41644ae82ef103620843d8887f0e1e163a12fce150d924aac10b87bb133e242c4518a52832f071c08b8e15032e097c0ea829905ae1eec52e899885af11f423a841d1146466c53f86ef05ba0b5c78882170ced0b7623a866514ba17ec94342d78cb2264c4988989131e262c33486bd097a21ec4c842999e62266453f86a31e8e264a12fce150ed20a620e5c25f0395065e0e381171c2a1da40cb8299918e29d493382990397072c10b89ae8533385453a825f8c1226320e5c9330ba602a44d84197838e045c0e59267038e045c0e58197042e0dec52e825f0bba17d414c894d126a0ca4183905912b50a6635d863b126225244c882c70652086c2ba911084bf071c0e58197022e085c52e88a5131e0dec4cc89311292255c2e98329060e17844c842178bfe208a0e5c1171c2a1eec4a789291146269c08889931e6224dc82c832904360e644ae4197838e045c52e8915038e045c52e801b08ea02dc0cb893d039623a20eac41b083e29520cbc1c7022e29740fb88e8831b108420e89911e4e24c208bce150ece0f6400d8475123e1f543b58947022e06344b787071c3e02dc0cb8943119223dc0e5c2ed012a03420cbc47d004249ea0c6c1171c2a0f643b386f506d2072c45c818d064203bc4af418d9c2a097c3b5834907b2251c49583b50faa063492c8537135204440ea894305ae0d3c41a8877032e0f8c40a8dd483ab11f4010826904c9063612f876b03e624ac1da83d90faa108423a841d064a23dc0ea8943058e184c41a88371066203c41f83e5031a085c10f85db0fd1063643b818d0531097e3b581f312560ed44a383d90faa11d432c86690cde1fa4192821f11ee07544a182c70c26202c14d41d585da02540ea41cb86d21bd41ec8e150ece251c08b892b076a1f5419581cb0212097c43b81970cd219bc3f4821f0649065e10b8e150faa108420e85db0fd2087c10e832510060f5492c82dd0a3e0b0405181970fd60d3a12fce150ece045c4958369076a20d478341179c2a251c3b581e3022d071e00a801f02c2071c8398a6701f9071e0b08e1504be1dac4a38a3507b21f541be8767083a2a0c49581c706160ed407b92db12be2a144d4832124d225bc088881b103a1c1c78588270fce20fc70f851f032e0f9414683248617071c1be8161002a007c081830b12de0ec4032c14300c9097e0b08015003e2a1c12f905902052a1e0b08015003e3912542c37d02c2005400f895f01f60c84934881b10621e444958a8387ae07a45db4a7f87ae4a1253ec4f5131529d64e3876913650c2e210841f1d460c2c7844a3588f6007c0ae8a3502b1251e4a387670ec2273a536c1fd11c929a63688a678836107c26a4a65931e297620d841d0c12115a451c41f083a228a52cc6d70b55295e00d8475016202cc337919a94ab1b2c26a4a5389ea269a528c9c513921d644e34a4f9c2a005400f80fb020607fc12f87cc949b00847d74a438cde1a5a517c2eb145d28ee23e92a293ef11bc00a89f6947303ec19f8f44946b14f47854a3385d611f40108a2f85c209822e9c421083a174a39cc9bb0c76271a1c5ce1508fa008413082650e7219bc1c58341144b289451789b90eb226da517c75f0eca273a512c9cb139a1d6c4da4a23870a09920b7c927123625b40b7890694430b041304a1f8836107422c47d78fae22fa50dc41b1bed27de05081f501392686210841d0cd6321a463c8c7139e1d8c4db48c78ed21d744dc476b918e272c3b589b692ff005400f810092d713cc4d24947939a1d744e5492f9c2a26144c187590eca261c8cd897a921301e422c48fd89e625da464c1f711ed231e3b38769136922e6486876711fd22d605981eb016d174e33485d2914714dc27348878bc224da438c6fb19890bbe19082ee903f207c4c7483b8bc6265241cccaf19f5) (ReplayFast.packedGroup 6 0x65e23e8021022f0ba413040bd93260454032805d1c2a02f41788824817b0454032805d017a045c498825f132a2644198883b11d20bd402d8f45082205bc49e833506ca2524183895682df3d14189847d0042387c3378707258e09940ad8a56822f04544128e14817b01444cc816f002a006c032805d022e0cfc03f8a1b11d2016c06a845d017905be5198064822b019402e80510682045452e8999022f3d1417a88e8822b01941a0805d00a2045420783cb13910456032834100ba014423e80210dd21a8c4e483cb04e6211c3e14065822e3854054805d13061d944bd80650ae1041e0c98d6c80cb02a470a89830eca25ec0328955064e01444c385370a7a25e4491811512ca1bd41b6810709f623fa08ac1110152260c70a87d500a2261c210841f0e0e3c241e88e1f0cb219a419287e9077e087c1878889225a13cc4be86d512ed041e0548051130e38544c1876512f614dc4bc853d020e03c447e41078152248c4c1806512aa0c9c35f81bf12250196054805d20b2260c70a87650e050176054805d00ca041c4bd8981022a0d1c7a68974822b260447f811509fe25da08ac1c712e9041e03280a900ba07540288987114625e4536897709ea23fa032c05d00ca07e40ea801f002a07fc07e406580ba014423d841f08ea1074032831907960f241e2806907de26e44b9892d0aa21b342778963135a0db47da406580ca01741a0840d020e045402e838700ca014423e802104ce09f478f8a431331045602e806513ee085c22e805108fa008413281150df22512083c06500ba0d04206847d0042041c132838908fa00845118a4e820f019402e8341081a0e7450e8a4e80cb014451989c907e601741a08065159e1f0a032c47d149a0b4c3b98051146627241fe805d08f6106c0108015003611d400f841d1d463c2c1e8819f0e7e3ebc0ac82e905ca07c403c89930bf6116a02ece1502de017408380650eca01440f38710820f0bd410087cc80bb05bc70a80650eca014405484210836006c3ea898712f6017447f833303d225940cb892f03c60f5c29e8a7f03da196433786690d0e1a0c3ee8a3503821a8c19287e90b46041c1dc821f12fa0c3c444912c832f02a40328e150eca25ec02e88ff032e07a602880a9130e3c2c29b86c280bb38540328765015225ec028898702de070c23e802103d207cc51a805d1d46211c1e8416f9c2a01943b28051015205bc4c3897b03de3c2c29b897909f629b447f41ef9c2a01943b280a902de25ec0f781ed11c907be054816f1c2a01943b2897b032f070c02e81f711c90176054892312ca1bd448985650b96050c02e416f9c2a01943b281c300a211ec01080150036007c0cb816103ce28943e692450796016c0f58719127e249c0ac8907070605744b686f507761e440b788350a3e03d40278ba50cde26c410f894a83cf38543b2819702c2070c23d801f03de08040ff815911ea236c47d88d703ce057447141e782120f2c47a86f506e60eec2e58229106a147c07a804f174a19bc479821f11bd065e0cb81f9040223620cbc021002a006c00f891b03ea49120aec1151d4504361e28335070a1032032c051015211f40108983139a0f2c0328335021a2874511840c821b02a44c18e1505ae05743e640658152260c032819705ae02a4527898280cb257c054898300ca0e040f340658152260c4af815d021a0194120890c83cf247c0cbc1f511ed019670a87cd0152260c02889cd0796070c19f81e703e21034495891f022a25bc1dd8064822b11f40108114821b3854054898300a227340ae87cd079611f4010881b10620434486833f03ce07c4206892b123e1e444b781158e0e0e1c70f8260821b04940548983002a007c47b81f501f501460548e150e66065c5128a5100a21d644c18115021a057610088f6821b38543ac82d7021a0f1400a801f0822104c1c48fa8821b38543ac895f0de211f423d8021003e25bc1de82d708220e9c1ce891f02ba043449c833d0c36099a086c54d06da1afc19182dd12a2086c0868413079224ac0dfc1bf0b950436188833f121a49a440d8067021a209a16ec32306da0f1c4d0861b13820cfc10e890d24d2206c41888270b960436086892b135214e40dd4115832e02a470a80510eb2260c3998a51144a11f40108335022a186c155826685af0bd447b42ab866a0f141c2840e822b0cd470a875908fa00840e181ef03fe07e4495890d123e042408a896f078a0e14517840c822b1bc420f841d06e608a428f852909ce26a2028ce15032e1ccc51280a9130a272c15582d713460144280890e80a311ec23a81ff00a204542b842d7832e02a44c28e150e66294416b82f511f10b5e3998e15032e02a44c282ab0db201a4512833505ae104a034c47d08f60f1403442d7840223e2155c1971c2a1ccc52882ab05ae183441242d79c2a065c39982d68557065c70a873305560b5e3328824855724ec0cb89cb12c21ae419380a9130a38543998a51083610742ee82ab137a20942fb89c308b215d402c91330ffe2004441886d0cb63d9c2c789530cb218e417086968557065c70a873314a218044124299862e0c4c17a823f8402104a0cbce15022e065c11f81d5133e416415589610d8a3bb465c85dd0532265a155ce15032e08fc0ea899f0d7a045c7768cb90bba264c14ccf310bf638544e386f112ba)) (q (ReplayFast.packedGroup 6 0x46b2073c0e700c909ce17a8f3a849f34448ad8cd8845308fc07d41d38452074a11fc065045f106c20e81e283a7006c032841b083a074c0f1c07308b1074e00f86fb031a005408041d182fe47420e5c06508fa008438e87010e2e0b54133412d864604b20e3c1772051065e032823f01510636210841f0631016e032805b0efe0bd423e8021021a0992073c1f70ae501f604a87168037264c073807d003606343bc82e10151063603e818d1319006e4ba898d1332006c0c6c9950e36263420e84fd13124b6c3a7401b8ec638543c1899700360d941bb91d112ad006e3b18e150f06265c0c688d31086233c43a86f10042005400d801f1d4e26240cb83e903a2074c23c80f11201065e194832b12622404305923c831b494c0f1851f0a422494139898a81cf01f403280e701f206341e587770e320bc4438418d81ce01f44c6899913261e2c70a875f0f0e265207cc0f900c9045e16f811681f30b7c07c40e7932e0174073877f132503e60cb806481cf265c02e807d131a0a643d6878f132501f64c9807d126206340e3899501ce1e4c3c4877d12ea265c4cc832501f1039e03e8931038e265470a805d132e039c4ba8761133221c436881ca838f1e3493340f9876e1bc4196805d0eae1b6c032841f083a263c40f82e51162220c465865b24a61cdc4a4851f0cb2139c0e3898b0a522492073c789045e019203ec06500fa265407c824f01ce265c3c48e15059608bc4ba42cb8ec20b244cc87311291039e03e8995131e107c20e805d0eae1e4c3be926d12ea266445882c91106232c4a492531342147c4c884e701ce3152127c307132e01743c9897505920b2c4a4893d1342191c4c882d70bc6093c4ab40f980fa265407c832583960c2e20d841f0daa1352183c6cf060d03e603e8995131e0c2c07c8a69132d03e61988021002a006c00f805d0eae1e4c3be926d12ea266445d8bdd076e210c4ab83e701f20df423c430b80fa26540e5c98909e61404324407d883e10743c681cb00ba265c7a48ec312020c542758a7c80cb23d403e806511d223d420d841d08ae005400d84592466491c18543198da61aba119c29914d208ca187c39704c90c2e47b88eb09e623b2183c421083619142d5430583f2190c92384fd12d50bc636886c703f10b9635a85df0dbd0b86363887080cb29a403242298da221c203eca5d11d1019647c80650452005400d866d00f201f402c88f5248e0bc4172878d0f1e0b84304833b15a21ac418390e9126626bc4ac897b043a178418243078452005400d866d00f201f447a82e50c1248f4475430586ee385a172c2e511ed0bc647a8229002a006c336807d11e6106c20e85f708ad0b9617282290cda008400f80150036491403c924709ee23b2172c229002a006c3368079248e019403e88f5083610743c98a1308ae177417288e500ca23e41988229002a006c336807911ea23b447882f117ba236407788e085e30df43ab86b30dbe22cc43a877d11f60fec27d88eb11ae06f407b88e085df106c20f86d909a90bae7a8805085cb08a446e41ff83fe3aea170c6c9002a006c03e80790c0a2b4216ec94106fe257216bc42108362962169ce051a0906fe0df89a6845308a447a41f98c8607e428084ff136907e648381f9121908ce16989050466240a169c2d3046613e44ce42d3934a13fc4cd42ab8f1e1dfc14c8241855609044d2850313510aae483890d09ee241214cc47b083e11d420e84e709d6047c2a84273883e107408f84ee84bf1afc359895e848313ec27c89b4846713d427889068453349c30688e8815302a402e898480a3017402889ce843f1ce44a04217810a2902034c3cb00d107e627e85ba83e718bc27041f18506492a0f7c04d174d0466159811883d31e4c14c41e7805210a20f1c75b0a4906561d28194838f0b6c1e941c589063ab20cfc4c7116d05be251861880bb1c3402e415f8026410a082c499020905762518ede82b711cc651414388e2350a047c1c3011d04562be8884817b1064863406591f201760328e15022a02f43e6805d05ea056a02ec1431c2a045405e87cd144a019402e847d004210440ae838b07a209920aece15022a02f40adc021002a006c00f88f70eca49120a1c0651c2a045405e8a2507961f3402e8015003e0bac91d8a1d147102f60cf806500ba050c19f861b017a10748c8801b0042106c22b85f7046611640398571083e46f402888fb079614f40a9831c8287067c032805d00a2005400f815b038a10440a182ab0805050e028805d00ca05740ad8911033e07141d38411030e48ec1c3815f1242050c4b9415b82ba061c05e819f00ca01740e3841102de48ec0ad838702be235c471814311b105be02e8065033e02f40e3816f1475071e178841b002a006c20e81e682bb02f40cf806500ba106c00a801b083a05740e382f103c6079e17a890883c728d4208816f0712245a0e3c15d033e0454032805d00a22734488892d038a0f2420981e3038e277a0f1c1af0ae105760cf811500ca0174028815d139a244449683c9038a15340dd81c78a7213ec4d641c585ea23ea0aec0bd033e019402e841b002a006c20e82f1038a05740b78916838b0bd403c845b11b61a1c8cd4143838a050c6b6419f817a106c20e8459033e242c05e807311e9067e0cf80511392228c4ea41bf89f6242a0cfc1151389) (ReplayFast.packedGroup 6 0x19fc3148ca7226a34fc0229017249e129c70642f1a65a0c7409c906a85df384c6ed86351a7d0ba61748da719fe0bbc2b1933d10be3abc2e38d4b199e1fd46c1426384c639ea177ce130c6a0bb62e38d3e85d729142b9868b14950ba61708da685cb0f6c78242e181da329a16fc2bb04c10b76253835703fd076624a8e4f0462362c667818903b10a0642f8eaf1dd60a0216bc85f1d5e39547148eeb0b8e354216ac70d1d910b2e31485c71abe011480b90af1ced053e2438e2f1d06159c0a78d5f008a405c6678e77046236620a7c02b017241040a78ecd030e366498d8e428557493c2538d008533034c82142818b8e357a131c1870312442c6ce425f894e08a2120c68305061c848904015802a406211fc0150f9d08f600a8b1c824300540904233802a3d6a118c0151d8d03ae00a80ea845f00547ce422b802a1bf2114c0150c6d087e00a8f62841f005446641ff802a1202011c015004507ee52586851bd907e61aa82b704c507a615d91ec83ab360479541d38d1211920e5c28b00d216bc6d441058c521a0408241c78a263c920c1d09f04c9053e00a9041090e3b4c0a78fb681eb0a040c1855280bb0a140e2403f98d21f641df8c730b6e00fc42b88bf10c61edc43387a700ba0a6c11e880d00c203d42f5406b807e1234035911c837f00fc757885105721ee495841bda1460daa0cbc48d25a244f445f8ca518e648242ba86c110c608743db9111065e4aca0cac3dd05a10636968913d0d82183a096c6a70a39045e0b89276822302fc05740f9844e17cc78740f3a01e3d3a073d3090906416a055c6d51b2902a688190c4812b00541158231004501f600a8bc11fa21d42034c48d236101964f6879e80bb1f647d3911b0222017202fc451238101761df882a80b7099c1c6826080af009402f405184da379200dc16904e20242003c61f000e18fa00aca1b0036015c07380510152017437080150836107c03e401b80d20254073855700ca11bc23e805b002a193420e801b143e30147328d611cde4cf204ac06900ae039c02880a900ba1b8400a841f083a1e6c662874109ce269a034c015003608fc27a890a80cb019411f801a80cb019400d8a1f00d200f40638cfe80d3019402d801501ce087c20f841d00ae0144054805d00d213ac23e86e1198a139c3a0879b0036287c20d84d50ad211bc3268717012a4cb2034c01500d2242a03ec4d5133d01a602e8015134e13d40ea899e80bb00540738051015201743cb401580ae0054304801a802b106c20e801b002a115a010c0270541005600a819501ce014405486910d1600ec34285570972217c7578ddb083a34fc7098eeb1c01007e259884f2279005600d823f0836005420f801f083a116426a8ad720e6039c02880a90d161a44032847d004201a40b880c502fe03ca034c0e700a202a4345869100ca11f4010871700fa060c0e3405b80ae016c300801a80b7015c02d818d00bb039c02880a900361e7c4e2823f114606fa02dc05701ce0144054818d0f2d015e20d841d08ae006a028c05700a2017400d80f9047e0aaa02bc01b0156005400f82ef045211bc23e80e70156016c36a864d01f2014402e80570f2a0f2c032802100d2471c010806900ca07d423e8e2100ca10741d981e31e5e0902034c06505d20e7474c405b94ce02aa02bc1d50155014607381171396271c07380ab0d9601a41a0806508f60bd43c78cc500a2104c175870700ae07d402d83aa822f039c07c89b7083e107409689ab237a045a096c0f901ce13dc4db41178a06243a07cc0ab05de039c00d841b083a019422b845900b201d407c895d01ce02ac1ae801b08361074032845708b2016403a80f9022e065c09682e905b9065e4e2805d0eae106c20e84570bba06f2096c0e701560d7400d841b083a019422b845900b201d407c811700ba1d5c12f85dd04020e041bf812d064e46d2096c06501ce11f4237891f12860c2c04a864d0e2d045e20d841d00ca115c22c805900ea271c07cc5dd00ca080417a879303d217dc300854d0822017402889c3137a2bf41b2893b043a04b44b040ab81ce072c1e5811701f202ac3c081ff114601744d589cb09f6243a055c11703f203e40e583cb00ca11f40108015003e07ec1d980ab032e288c081419780ca07ec07c847d03960f2c1d980ab00423882055c015003e02ac1ce8102822f072c073806508fa008408b877b00ba268c1a083cb00ca065c38c890f09fe26da0e5c41b083a006c22b81cb0036019410080f9047e083c1e38015003e04040e98e6a841f039c02881cb00ca083c10080f90e2e08bc3c98a3b012a2472117c01b047e005400f816101f9083e0e5806501ce014400d823f0f26080423e846f002a007c32686530b360ba403480ab0201072e00d8065045e072c0fc41e3862a205a0e5c0e7002a007c080847d08f61b34662870b070a072a0e9c015003e152a0e5c015003e0c020cac41f083a0c1432181f9136a13c48de89a8831b181400d407d85da01f2073c01b00ca106c20e81e301ce074c11940e78036005400f823f14d203f40ca82cb01ce01940fb8095039606320cac2cb0036083c0738a69047e074c0328015003e385407e81f7032a0a643f040e7803e039c00d823f002a29a407e40e781ce0b2c36983a308fa008438e830e8597006c11f8015003e29a40804299873e))) (q (q (ReplayFast.packedGroup 6 0x12445f885f1a0a18a433f814e85af09bc04b41cd998e07347ab87bd05ca369a13dcca7091a098c01289eb1bb5098e0248cfe83b3436485a415f8b020a620abc6550e4e1a6208cc25f02ad01ae88c806a81f72774815403f8bc200fa05ec1811b8902d61ca888e809709fc317815f084d01260248feb0095012621c82e100962fe424280fb009200c405e80b9140e076408c80b50bb21a549528e1283b3012c2e380bd85c2012c5fc8da70092427405e8ddb0fae0b5c7c78e10817b0124170848508723f1c84e804b01f632342c289d7194e384c2f385b4809734fc02581d90fb237dc24291011b4e062418090b6809707646fb82e9199a369c17a830103b237dc1748ccd1b4e0bd4022804b1b061f6406f92f9030e3904716404b8092076407d804b1bee0ba46668da7008a1f2c13d90cf1d660b9c14582630c6602f403442e98092076407d8df7090a10e47e38585213a22fc7d3886710c61e9c3db85eb194e13ec03040bd8b5e36a4706404b8062121c025885b220205dc6d3848d017a35ea14cc2a71b7a3a8c33a404b85c2121c14c90131b4e35e40bb827f0c5e012c2b182e91b05012e0189025191a121c07d87cb04f6433c1738ccf04c6365c4ee804b0ca90b860ec8df68533028c124c03120fe05f414c41d983b20b846028d3f05c2076402482ed018e1434124804510ae108c20a8e110b1629ac6f48e130d121cb470a871514dd09260ec808b0872092402e42ed85c2076402480fb008a301470882ef117e162c3ec8ec100d2218414585af109218cc2128da9099a38340c781931b4e3dac6bd42e183b20bb40ec84872026369c8608045202e028c24682ef1c1a12cc118885f1f8235ea124c17d253d03ee0248e0e817b489c667404b820a097c3954049811610e42ee805d02fa00c483f8e11011610e42ee805d05c2404c239846d018a05f405e8031091a092475581351d5e214492790cf1d66456c9198187051616bc00b80490096080c33e8afd01f50926170863904910b8617081d91bed0b8618c8485017a165c6d78e0d094e0b8218cc08b0872177402e8bf91a7d0c1e28a81fe817b022c21c85dd00ba0c1c19180bd2026121c71140bd86460c1c05e831919a50c8e04584390bba01740be8031064a022c21c85dd00ba0c8c809848706520c1c19683310c6a377a198d013090e3512196c48706090c8e1948307017a0c6465f8cb5007618d464b43079c26022c21c85dd00ba05f40188325017a0c8c04584390bba017430f8639091a106488e885f065a34fc7dd803b060e32f497b906f1c9d0cb688e885f1d5e3bac6ed4323811610e42ee805d02fa330c5fc8bdf0192325431a8cb2817b022c21c85dd00ba05f4018832501790b962ab8fbe817b177418c8323065202f476a8dfc817b022c21c805d02fa00c417280a31f7602ec01d809904d21ff443e86bb18e616e488e8861060e022405e85910a1e144481742e5a23a0b9452d8d5085cb447442f8eaf1ffa0b947144329811610e42ee805d17be2fe406482ee864b032480143239c220c66018808b087217746b8805c843b0874639430f895210ba185c2c517ed0c1e698803b1b150c1601d8e52843b009c2469209043a063217dc1870e6614c2172c635004e01aa155c41103f730e40dfc2e51bc60f7c6ea4079858603440fd405d80ba01e467f41239a8a30146fd4079837e369c03c8e0f02460aac0228ddb018e093480b8e0d216209dc23684710c7a384c88e912310be0a2c68b82fb0d2215ca17ac27b199d0aae02290170586028c70682ef117e129c891886710be0a2c4358eaf10a218cc667915b249e35ec2d7868502f619f470a8de90e660f8c2b390c884f73abc42f8f9e8247011480b8e792356217c7578ccf05ea433a03cc1bf0056369c1248d5f017203040238c051c5e39447748f7904f61a5472183db147e1adc540812300f1092669f80b9180a09246fb41bf9c1e07646d381bf05550bd66d28d9a85c308bc11482e0837f01142468419194e37dc2428033202e383417a83051c261a1c253921310be21440df924f227e1d0c30e84d70ae640b2182d11d10be3abc85a8ccf060305dc6bd42f58146034c45f885f1d5e333c4398d7a855707641558da685c3144c2cf82dda39a134c7f742ab994e37dc69f8feb1bb622fc42f886910a2119c2b18129250238349498d7b05560b5e8468de885570f6c78b41d99daa329a008c01121c5053e4288cd51e5a0aaa02ec14f00ba03b68608cfe80bb053c67f8da701da383c02e82e11bed03b66d380ed1d02125c2b181d9097103b607690471bed03b66d38feb05ae03b42b190890312246464e42d781da32520eec4a704560b720eccd5f10be3abc66789191b31053e0ee814f19fe369c24382d70ac607642e38d5f219639dc1188d9905d3328466741d98ac6121c83d8e29191a38e489a8d5103b2432c1fb82311c9d0b5e6d382d71ca2094c84e845f006611142b1856d17390b5e33f8df70b3a0b2a0eec14f03ba369a108c02d008e037c01182110c5e09f40fc817905e10a0613e843683bb33fc0ee82d720f63a0471782811f3d0b5e16b8f9e83bb37dc0198c8d03b90b2e243862f1d9d07762b18ca71bb637a40948f9f07b621a423390a503b9053e1748cff1b4e0bd48d580ed10be21a46648eaf08ce0b2c340814e85eb369c8d580ed10be) (ReplayFast.packedGroup 6 0x59c04688af0f7a21848cf84b70aae13fc2788e15021e274c7fc41b782e633fc15e8d3f009a06dc170d2b705bf376c15fc26b1bd10af60618df6856b1a0c13c8dbd1e160fe2157c5af0bd106de016813506a20ab2061c0c3036e05ca153cf0305334034128831509d106de241927d08a201347ea84c102de00bc83d8135201a094418a844509d105ce0088e00828711447fd8fe502de3af2061c0cb005e41ec81d8683090618a415382791f5e40944f182fd0b02085406187770ce9043e157874507ea13b204fc629094e050c0ff404b890e09fc0258173013d012e243804a81f31a0c1538279053236f475183f9036e043c87780f905f101a63148f7904fa01a2083c18f020d0ab606f81711fc50a760d488a8853705d40f942819e4a0b2a131d14f04050976971824f98fa147435385a8842f085c647424b98fa07fa122c775223d04b6115812d0e55087685f81fe842f402c67b41dd88ae4bc20e5c26b0f65066e06f8022829b15a434940498c5a0c1a008c049002233fa082cdaf19a901a600c82de808b158491f403f90be12dc70a401180d2004402280251462481c01f8c7280d30114012801114624464709814d1b4e01a46ed90ed1a7d01a602283cf1c1901160e581050022066c2ee8439008a01a434182a704f249fc70685810a1501a60ee8010808b072c008819b1fc2011408282c3042e383470884a70c660a9c45f87d922460d7c7d3806910ce0efc70a84d90b5e16cc2db886b0ac21b7433e829b0e6620343b6870f0e2620a210bc011033607767f08e12839736bc0cdc06b020904c6098825d19a1054e0cd9150820b054c0e58ddb0c7236bc0088fe1008a123445f911b1f4e01a4433828b051a0a3c26e85af0b661e9c4358e131c1a18a408284a71c2a19f42b086dd0e661db43b882c707c20b2497f882f0bd6220435d85928397054c6d780111fc201142ee8e131c1a448c31981ca82a700440a981dd0c52376c6538d3f117e4cac83682bb0956217c43481871b4e0fc441684670ac6085c7068f97039a35ec70a81630699085e0c385dd0872147c26d852d214e313c283906108ad0776008848d1c26376c6538d3f223a215c21d8861000238343de918f011a41bc1358da71bd2058c0e241539bb6054c24688bf10c21ef46538e111a7e27ac83680011b4e4be412741539bb6384c008848d10ae00040a941bd9aee3bec6fc41b38d02475202dc2b500b5030e1538dbd03ba42ea02bc0c300ad065e7628dee81cb16b451e40579fa630fc15f82bd0956066c00c853a8023012467f805700220b0c01e80e50052065a072c01100ae332c653405780ae05340088e0f00ae37dc24685630962217c7578851036601ac6d790cf199e46948ad81bd030e135c2d7886520f635fc07292648367015c2b1848d0962217c75788610f7a00440358daf219e333c0c3801b010503961b080e509a244342cf8582810737a470687a51af501ae42a8d3e80af383c0088da71bee06cc04190f104d2015c708859d13ea407a02bd0f11b5e383c00882711c1a00941618de900d60ff402b8e12810700447078da70106329a0decca920f638620d9cdf7002210e46d38e0f042e08748788269037a34fc0618e111c1a1a342ce8483095206cc9888e95053906f61388d3f26aa06f210ec21d0182030c9a98ca8843b020c64942179b4e4be41e780371d7e329a02bc68700ad06f66f580c30379015e31984a7268a08d402b41bd87fa4d5c460418d8952091412581bc802300446ed41238b0a04462d8864e8023098c00881110246123401489eb043a329a091c111091a004401489eb0846085c134826b031a048c1408da71c2634fc6f48629057647b41568d7a831b123401489eb03190a062468011005227ac21181110246085c13582691c1e138c14085611c2634fc33f82bb008e02fc25591f914c50a062c28e0f04f738544f08de8842f3cdc008418d891a22fc42f8eaf10a23acc8ad828d0319044624680110966044452d8ca6822312340088029231e09ac10b863513d6108c0918011091a44f426681610cb209a41778de913b218bc0fc82f08023376c6fb8e0f04c60044709811104f6329c83d8e1084f743c41358e11050237a2088d11d10be21444308f4b010a123420c826f13d636d4845864100021bcc35d843d087e13642dc902f0b2101e615b81a5022100466ed8263002237dc707848d00f241b483d8da70ac612c443087bd02a6000497c8e11049f006c8ac8de91c1a07168ff8d7a82a727ac708407980f2071413490f1194d01e665380791c2100460088d3e829f1fcc17d8e7480f3123402ec02513d50046707805d029e37dc6ed8daf091a012483d861708aa00bc0518e0d094e18cc2cb8c6d012e2e0442f816105163abc428924f219e46948ad8685030e135c2d78e1502a619f42b0874b0e9201e47d0910d026a004407e41cd8c520fb2072c45523ea35d4072859e80bb10e402e814f008a028c024848d1a1e347401784550c66165c6d78d1b094e12cc891885f0516214492791a5049e135c2d7867d0e961d2403d81cd1a2e07f4886845523ea167c30180110995073623885130b3e478a0a7cca7029e07340b088c2839b053c012827b0092028c067848d05c238c47148e2f038a09a40e642e1804a123490388bf231e217c1628c66829f09ec70780450146)) (q (ReplayFast.packedGroup 6 0x1f603e83d9001209046fb84b910c2219c3de884910d633fc2e181e704d21614327870d0ede3834087c7351c2501f63ab8009046201f40bb816480fb08c43ab8241001206dc03e8753206a1d3478e83170622322435186a925c627bc2ea830d03ee110c08788ee80fb08c43ab807c846300243ab82f10482497c3ab8230836f00240db8f1d07fa01f40db87290dc909062ae8e0c836f06dc14392d9261a08fa0dbc0090502013c77681b704810a06004828105060bd41788f6f04610bd6241800902ca311c067875321521d3418b83110c9a1aac382903304a241842568451201a3a5c99d42318ad608c2141c48305063ca2140c00905ea0a040b2804f04810bd6004828104fa193c971874d188e06de1008f6f036d0a06140827d0012193c36485a90dce15f42bd831306222882140c00905060ff432792e30e9a3b8c62341779e3a05da03ecf6f0ad601f2087c10f05010bc63a9874d06221a8c37342ef82c61fb2025cc0b0095015e7e78056830711fc0c142ed8936198a173c0870ff502d605a836285cb00246d441c1885a21020adc45102b5005600a81c0856b009c90542afa6460c2c5cc428581a2298a140cc49163e0dcc60c424f848a016a03fc04d02de04ec03f41b798ea06dc63b42458ace15746e442439b66157c716424194ee29ec3ac8a78846331e463b875d188107365e68bc906ce2f120dbc75918f105de51f8a770ec229ea0b2ca7914ee1d9c51f405582de01520a5cbc717860d9c5e5411d977e175c5d7410f959230541b38c3480ef28a403b836906ee289a07ccdf31a46059c6cf409f8e8615a43ce407d98f231d43b08c4080ab4b8402a8fd480b739f46e8400980123234004805b00fa09fc08b80f900123234004811d00123234004814b00123234004848709460a144f1822b2056415c04f8177021e093a08ec1650239057e39486ae813f121c31484a703fe097c3418285013d03e60bb80f900120a14341815f1f5d067601c901682ef002414280fa823b121c82b84a30c52172408e8a0d00323a8c5634165890e415c28c851b0cfe0a020a9c1a90e96153a0a5c07d00b6092208bc031090e3db464c809c813f027c08b411d89461724506844d0e0a206208bc6511e364c3207dc03102ee3db203ec9d7001101a63ab856a807f1184502400980b6329c0088e0119fe002469f803f00d2376c9188e0f1fb20a2c63440698022380402d80691bee054c0088e0109460ad2034c6831c1a34fc01c8493094618a400680e9202e177491382691b4e30ec24e919d0516061c6bd90df0cee17440348f0b022d01a6341874508120be411a92510c5605842c281b7048a193a01fc0091a7e124c0088e01094633fc0348ddb2462383c7ec85c90516283461d87431d5e00fa034c0091a7e33fc34180691bee01f42b084651c2901f6012848309263d5c13480fa80d31a0c0048d3f092633fc01280111c02128c00680e9244e09a461d828b039a437c70a873318da482c9688867046a179443582f907b215843b8400999fe00940088e010946016c314805302ca123c08e80091bee120c79990611c1e094c84e85070966463c433885f04d20b7c3d3882d19ea01a415d8e1501aa157403e400999fe04740298cab091e33fc314909d09664bfc14f886104d20b7c00487db057647b473a86251af6061c1a4814a823b147c0298025094618a434182b1187e3dfc86f8da7030e1ccc1ba855f24f206746bd88610a0e21248308df708520b9c08e858501c63c2a0b2c0111c02016c706883d1c1a00447008cff02ca0ac497d90ed1efe38546d381af1f2635ec43087bd238507a6129900b17450676247819d0961059634184a30c52014c1588c3f25f63dfc86f81af0a8641846dd8e5702ca3d4c7c941b7840e0d0c17c41b389ae14aa0a9c483094618a40f8810f890618a434183f904f236f482e821d1d45030e14191d680fb147c25580b31d4247e40c381a503d614bc03e8b990cfa1d84157405b80b6171c0b9805b018618a40878cff20da369c6bd8fa32385043e0a98cff1b4e3e5c70682e7091e4bfc13481e8818741b46fb8243018502c631880b08187043c0614143a256050a0c5cd371a8234b469c848f0abe062a02dc05b1a7d062e0c591c92635016e0db849300b643040d98ddb096621a42338d7b0312158c98d8c8d1bd106ce3fa805b9a7e06dc12082e500b633fc24987a1242609a443087bd2276470c0b08d7b228a08c202dc1732256383c0db824119fe0b9424981732256016c2b68ff1233e3d6443082690f7a212489d91c303ce3f740b08585099a35ec01680df0366452407e8e150dda0ba6205807300890b9612081b719fe0b9496242e785ca218493c8e0c85cb1ef489d81691bd10af6016819a84830af41208df6857b05cc15e82431bed0af60b9805b018637da120c1732256013402d848324fa4ae422885991faa05bc055824101a23fec75e8fe48487120c4ee92b8836f016c6d3410fa2560134241927d257211442cc8fd502de13040558241054d030e251804d0c52120c017927d257211448308fd5098642fc2648e9709d2061418a8fe280b7411469f80c319fe0af401484930c5244f4266802d026a05fc07f932d01fa0c2400e805a818733fc0b980c3036e34fc6fb82e10d06032c01484932256013401681351d120d441218de91af6) (ReplayFast.packedGroup 6 0x11cc10682050e8e101c0d1831d200a3ef47d08223044e115c2268547014e41c489387950d46195a183c4a11f160c1c95c430b894200b409a820703463eac19d80ff0d960382153c13522561d0c026856908a240347ea816f225213947c241e78616322a091c633232a225202ec00700ba012e062804a822704d4089405d800e0174004813502e6044e241907b08a249f495c900d009a13442cc8e9b0896439418d82a680bb017467f40db8926036a02ecddb1c1a37dc003805d091e156499484b104d209ac430884903ce161413d405d800e002470a81350052123c02e8559265212c47ae826910c213343de8849011a079c0b0812280bb04d40168dd302e23dac06f81c920e60cec984811303d607b402e432b85264d0a194d15f22390c5e71c81671b15095602681350392037c4498e89066e095418b431982f60c62040c0c502fa04d40404015855a3f8c00e80148647113c52242859ff60134228802f22560a142368329088d0c5e2298250800f001c6ed416b891e05aa17fc26f19f502a62af80a885db004469e42e780223822151cd69225635aa00fc187003d090620a828917c104866508ffc800f001c70840a9815212e2003c007024237da10bc61f1f76362c7fa87f683fb128c45e416ba096405a090c03b1c1a123c09080111c02329c69f89db007248bc9a491231f66384a090c03b1c1a0484003848f002205ac7008d3f1b4e49e480b885f00023abc86b90c51c1e44ac709416b8022031418091fd1c01053e3968a78824333fc0a781211c19053e0038df68243123c01489e880b7016c17341058022381a069c55f1b9901e695d8f8a80bb1e7481b83d7040d001e708817300ba001c19180c508a20a8a003c00702e5016e76c85271dad001e02d80d300b6017470680bd00f2113c74f91cf0b0a0bd469f8e131bd209b400340798386022c24782530ab2427425a8bad1422219c42f81f703fa07b41008f771d5e154c57a8aa916a22e6c134832b059a34fc653919d051a05ac03387de80b701745fc80790156113c02d856f18a101e65fc8253085615b484e8bac80bb041403d80790482017402f845100f200bc30b809522560482082c0111c0201e402e804d08a2053c0688ffb02860c5c0e08104829f0174228805f09ae383403c826f009a00bc2478da70abe49e442f882d029e0482082cf0305da4ae203dc01119f901e6706805d00f2085c0828e0d00ba085c17f8cfc80f30bfc10b802f008e02fc7bc8079065a115403d432d99fa348421d8d1c85ff185c17f43299ab20bf217fc0952256085c2ac8451091e12d44338f7705fe04cc62881fd050a0c5c2368f010a910bfe3f2900d046a0b342a28cd885db11b422342178022380422887e5012a44ac69f82ed1c25017602e82fe82bb01c40ae405d9c1a01740088cfd042e113c2ac917b10ce292c628889f019e07b46c98c591efe16bc14588111a0d085e12982171422033c5d1845f094a014c24784b310ce3ddc2ac8bad23f20a2c30b82cc80bb329c247805c83df08ec1cd4023809a131426081ef00450c96236927c85330314191409588a201340178db708da111c7c584c9012a0a64260831323e90a6674b82988647121493e92b90286070218cc1b916e50c5e93e846d005e114421a81431ab10c4e3538f0c8623093c531430d823e4caa185c04d08aa181c2fe8bbb23c50c26249928e860f4aec09a900c86034d2491042ff81aa078a17ecf0323e90bee09a884c85eb113c2e484a318d61012178c2cd1026239a176c041046a0a4c137873b0b0a18542d788e7113622843de87d11e7d0ace22980bf18b6344c15b82b3235d0b5614988e6854715b42158c5081a7034c0f1c56d0856298a05cc02b08a602e446a40ab890a129422791cf1d3e014c22485c5238202ac11584c10b9a364c5eb856d09d21e7c84681e2850b478c89581c124f90a0e2298a4a850300a44f5425984de48b2120c56d08560a12090cc590ada10ac0908bdb04b2096c1448f7f184e0d9408f84e90d5613043aa843518f21614437867a8463004473041b7890a034c6a441b3a42204820d2c48325720704841410f821e38320bbc49f21710596433885f113e20b4176410f809e1d5c004856f021e15743ab8164815f10440df8c4080fb12940298735091e157442f81b31fd220b414585af1efe4594226404f9c1a01f43ab800902ee1d4c0278f1d24b202bc0d28f7f2262116462e8c5f0ece30f20bbc1750aba1cd403e8c79046205dc0db42318aba014c25291f9051612e40d9c4a500a6157424d873510ce217c7f4889f105a16bc7e2844d08d206ca0dbc45918c102be05f80ae82ef02fc53d40af8ea649640d280ae82cb05dc63c83d91e3a44c44f7407d846235040db800900fa05941188e1b191a37ac1ee9045223a0a4c4338f771432045a118c17502ca06dc1188c8d0e6a123c2ae8487096a219c4358d3907ba0b543b74231891e157414984b510be3abc7fe9075090e35ec6d58ca6836f01f46ed417798f2013c62041659c1a34fc03e8175091e15746ed8293096a217c7578ecb20ea000467f855d13e20b7c0b28d7a82eb0024709416584fa18bc0ba82a280fb01f4064804a80fb01f400481651c1a032c9568e1282cb032c3ab804f0e9a3c7492c8ff30d4605947a082fe82eb05d434f407d80fa17746fb800d19fd)))) (q (q (q (ReplayFast.packedGroup 6 0x36a00fcacb1a0d005600a906f003e393c0238075018a01042e38f79060a1a5472a821700a302e4724401f80ea197400ac075018a00ac8218d3f00ea05cc02680c50056010400f80152256114c90f92330d2e091c2fc8133241a4cec23684a121ca1324840809d1f0a1a9c355823d030203bc397825b00ee38e200ac1730082012c00f8dfb092601d4062802b2402014425988671eee0134062802b1dea04d40be8e8904aa08d416883d9040608342b48f5f0f92005200fc07502e60134062922300ea05cc020804b0d2a124c31984b310ce3ddc01580c50946124c026813502fa3a2400f8099046a09a416682d105160f64101820d0ad21df47af807880eb025c05f804100ea316c1598d1301f2002407040f9894a011c24486950cd6199c226819f1f95038605f8d130342011c2528f7d0566316c837802d026a3aa41118e4b01c23bc422640e18c5e16b42ea86a50d5231f407081ff02fe192c8144075812e010403a81dd012f025c6fb40d99d623b5a04bccff012e05fc02080f902e604d4016804d01b103e604b817f0082012c20080f9001234fc09a84931c260a4c00f93431af6061c0c982070ad2383207cc6171b82040206cc04f08a617e4906933b0942046c264822d01f9025e67f8097001200a41708d63014e353a00fcf6b1ba6133400f40a784d648aa04bc097026a00b40208011014e0134919810501b209b41358d1e81b30404144841513f1025e09a802d0082004407c80a7009a114c02788ad230a17e4906933b091612842648fe302c2025c67f40a781b234440538e64820b37bc6a78d0b0612390a080c31d1a3d03e68c284150512010434a86330096122409a802d024604ec7e58183003a03e40fb81f5020a04040e881111a064d2418e413ba30a036497f807a824704d401682ad01be3dac0e48171080e417c8e88efd1ba603e40f6821f0f3104465f18bd50a022aaa082cad709863bf428e84d50e861b2c3cc40f9a0e60c7c07e4079a19a094203ac047017e00b409a9232809f00b417d404b8d36002434c4041808205cc03a84832572002409a8113201a128403c404180ea012c0208075009e00247098cff1bee124401485611eba4ccc96891c5099a09a42c28161026a3bec08840759c2201d46668ddb19fe010403a826f02e601343f284511a7e124c2b084b5173e0a2c1498e131faa44ac25186330cf2025429b8c50811b124c2478cda810300bc0f340759c2201d40208081018a00ac9008757172e053a040c0c500560c04141920100221d5c3968a790e2a38fa03ac0751bae01d467b80410df24cca03ace111bee0104602808100f601d466a912b0426114c04684a1241a16bc25b88671a0e227c16a408da256114c0464075810230140209349082a383c66a830118ae1584760807518de2ed410082c9188902364628d011a0e1574149816509690206020826f266501761d080ff0da20382020c041199a017402080c50102013477a8893090e114c72b83011d0d02060088e0a80bb017404080419c2a376c02e8041001202340b98483060d023667f80f900ba01040048135094241bc0468d630922447443087bd1a7600a496885c30b0a09a413591d51a9d023677d8569020a0a4c88e8acb26862e7c4308001030e09a43de808d02c2081c20083172282161488992490c9d041677d8dfd0052124c63692b525a2218413485850f7a193c04687271c8d03e60088d11002201742b48041001241bc09a82ed05ce0a4c88e8acb268621845cf8001030e1ef4135808d02c2081c2008e3e813f17347d0813b201901066ed805d0082027c70a8011026a15a40bf8401040e06a40d18e01009a1284228900d1f56111c2a39128813f017404f8e2520de342400880f904de04146aa8029252e48ac151410589260a046ff40f99a32356c72684930501027e020805d01f21004082817f0ad204d410381a9030e41bc1858d61013e0cac74240f9a0de03e466a840102fe01ec2b48135040e06a40d184a11f560c2c6878d1d013e151476040f9826a15a40bf8401040e06a40d1906f01f212847d581231aa24a5c6af4123880205fc2b48135040e06a40d184a11f5609bc837830b065a027c4308b9f0f7a0a4c2e18e5481f300448378d570022124c053c2811c91010602e8efb20de01046f980f91d0e348c6b2826d0d39010602e80a71df604d48378011008237bc7328d9b1a3e3584806816704d60a9c11a92031d090106008805d014e04d483780411a163364688826d09423e2c80682a70b5e08d4690829305e1010602e80a720de048c69f8135201a08d477d849300820a9c72382d6824701740088efb1c7e089c6c640a780ba15a477d813520de029c67c8def002209bc0de8d4d1c6e12845c0828b0526048c71e41bd9bde09bc14481bc814f017405382411a090c7601492b51ac1090613582891ca615a409a81bd97b6387455640a780ba09b405381bd05122f442298241269233ea0dec1bd04da15a409a906f22de1ef4430828906390cb61968c6d1aa10cb694b8c6d1abd0c765ed8aad09fe31b479c8d50837b3bec671826d0ad204d428f828917b62ab427f8f390379029e0088d1100ba41bc77d801104da029c113c0d902ce0b5a053cd2f1b124adc67240818ad203145ef813502fa08342008569018a00ac77a81351df605f4040846d08e2) (ReplayFast.packedGroup 6 0x447e78e64813f108c04f40c59c26006467f911d10c21ef489d8491004e44f442f8eaf028234fc0b084cd004230ec092828b0b4e414a05fc187024a1f1a01ec019007a33fa047c4a10276044200ccddb0032329a038c1630a4500660b98019011e37dc800800900e212142518277202202fc1178dbd042a1c2407a910d05ba0d8c2d291bb0dae472a047c0191fd600640478d511caa124c01c911d10be3abc7eb8277030e03146dd90172172393c8858d8a818b00c40648ffe811f023c03a9001085612bc42f8eaf1b4e34fc94c8e0c811f40046d38e13223a217c75784911a7e05dc7eb80579b4a35ea01acdcd1b360dd473c4019803200d467f80110012015c0478e650562004406280cd1f06009421580f91ead03366d38011004a158c0668463091e363c0b180ef1fbe061c3df8ea10f6e3a3a066cda7002246a443087bd03b63f7a062cda7004a03140d785171d42005c01b81591cda058485040c59b4e004401283530ac603847ef408f803233fc01a8057056200247bf808f019a03142478e78818b00241588f7f019a034c25888610f7a3f7c0c880c502d2065a066c187001206bc0818463018a00940c880cd1b35040e00480c501b70644313408f803200d467f805701b610ac25c88610f7a3f7c66380f90b0e123c04740f99d8a1e1206dcda705623dfc0d785630a1212e2066c56301dd023e25988610f7a16fc7ef40359bee006467f8035019a34fa01ac03500cf00247084035804a34fc15092b518d204941348785051605fc01a86331b7a09841ad801d042a036a00ccdf702e60064033808f19fe3f3c07c8f81004a373473c80d306ea366c8e28101875a2022047c08f1c2103e624184a500a6024c7e78123208e046c08f408f894a014c0498a3d208e077c2d6930e80cf384c0478fcf1b4d00660b98d3f003233fc03380cd90ba369a033c06719fe03342508035020a3bec2498025256a31b4905826910c2217c11a87bd1d5e051c61d83fd0516486417c85690d26120c31780490c2249fa066d0471c21019e69f8cff1c26019c88e813f1b4d019e2498639004a019c915878507fa48640a680cc80cf177401c80252456482c89180f9054100660b9806700310336012918f04d200e4012920b2246086490c406799fe0094033863900ea34fc0818f6f0ad612d48e2885f02c23abc08380cd06460402083c3fd029d040e67f806700720ffc01280750966448c14f82a1231e218442f828b046a049413487bd1d5e0be417b8fdf014a03340b08187040e1e241d48103233a3832081c3591af5019e03a8cff00ce353c2828d6280cf00e401284b3231e482c150912310c2217c09f827104360cbc3de8eaf1bd63f7c24e919d00ce1f7c0b64019820600640838d611cf2418c6cd410780ea120c823862f03e233fc0128151019a06e4241824f0ade47144f98f130b0e3b8408380451ac90546241862f03e20ff47b7802500ea471425a816110be3abc03a856b1a7e053e01c89e72121006667f8025003206646b08e79033a373200cc35904ea01d424190470c5e07c41328013042a409400c824f238a058497981f28207040c67f80750f8a051e7ef8de902ce35ea081c10319fe10ac0a340d381a639e20a3c075004a47146f481691b4d044e2ac8d1a8207384424180df02e2417c08184d1217a18bc13c81128157113c8e784d118b23a7c2f685ef238215b427480ab000e15344f741458452167a09dc03320fe09fc317823f204a409a099c695000e1d5c03c4131890618bc13e81df211e434c0ab4129806a03740bf8483094a014c317827d03be27640fc8c7d025e175422684c9098e03f428e842d0e421952088c27f022101a60348a6282471294091809280330d64317829b112e099423b819f0032426a093c62f0289040e01a928305c6437408140b19a26129402980b0823f047c2f881ba816302c408fc31b023e11342ea857f0495048e0f0901b03bd046e0f0815503bd044e32a86510d1e4082088c0330c5e409424284a120c208a42898ed1030504162688fec820315cc3498a6281f3049c0958bd9052a0a5c75a40ef8252075c3f787f10fb61edc883814681cb002470c40e18f7e1edc3e0834b025239b453081d680af413c02b407181c21a1c253844f080a172427284df00e219cc79087491d2a167c30a40e18d0e113c371815c81b7443407e40c5801236b205fc2771b7a07640a8822e813f03940a4409784f2189204ac48704fa18bc16586550e4e012a03fc35901be05e493b91491f4901e6025856f062101963ab8685000d015602381af02620af2020c041013e05ca020c04100aa1a5400a807902e5015600a80970082012c004817309463e2c2e7866908a201347ea8401005e0254679856909be11c416c871f053a0154032834500fd027e00a907b2256027a03cc4832572166409a900d00f2044a04bc01502e6114402680bf012e027e00a8451005e010434a869700ee403409980c50bda027c95c843508da11c42a487471e050316228804d1f164cec1168324817f00540b98041001244ac251804b1f1619a43358451009a04d4392808102de44ac95f84a31f16173c14c809519e641e42b482d900ca41c444a409d894208a204bd07b09064ae409a81130b321c9403cc4a11d363e2a03bc5f90c063e2c23692b8802b00546ed4075891e)) (q (ReplayFast.packedGroup 6 0x4c00f8d048027008400f8013002e0064805802524163512013c2c320164a42010c01f002e006416180210576405430b8a5f091e0392010c0170032009c00fc0130042005c00c8031001200e400f4031a462383a010c013006a33fc69f862f094a120c004801700320b0c010827d026200c406a807901621c9c10e8654806300241c88128804300240188f81004100c631784a520c2120c004801700320b0c80a809d1afa434c289828b056e0d8c7078edd04d2423c13286550d32085481e4021802e006416182df14bd004e00b8019002638448328009245e37f2009c017006200840098d05002e0064013ce23004a185c9154013802e0064161862f04fa00f401a844f179e16740d6848300264ce432a927f04ca1ca401383cd01ce41f4160403d84fa18bc25080350b3a120c8309339013a1954289815e806b005c6fb4021802e0084018c0091bf6364c6b040278da2120c25291c120c208ac26092f30a390086010801700320b0c1698d05004a48ac74240218042419424880171bf9008600b80190586419441c84b3003b21843de8cc719f5005e65380c9007a05cc05a80c9003a384c010812525ae47942668423004e05f401880fd002e132402e4027816a00d406480390926021400e84b310be3abc15c80c51c26128c7eb81870516008409280270d5a0b0c2118da1091218cc1178d1d09461724032867d0ad60ce4105405d9faa07f4230401d82e602d401a80c900ba124c01389eb0072448c70984b310be3abc7eb81870042049414592d723ca133435680850586026c066817d00623bd410280fd01fe080c2398569003a043413340cd899a108c2448d1d094218cc11785c91fb622ac33e8535041e1d2c10582a903fa3a4c8f492fc8137032401a805d0042124c259885f1d5e3f5c08488690072448c15a8239051e0a3401392d7085216248f28087010a0b0c01d80cf024a1334013841722fa05f407e80d70f521e8c3fc405d810a00447328027006a032435680851cfe021405a8027006a032474292d723ca10a436086ad0b92017415a8021046e183c5248a710c121404539405d810a02d4013803501923a1496b91e508521b0426686ad0072021c161803b082e033c8be817d00ba3a1c2b084b9056a00844348237024a03f406b87d30f5101760be805d0135018e2b1826f00c503260428035058600ec69f409b8b9215a434288ab203a026c0f58118816b329c01a82c3010a00ec05f404385263b0404380110922105c88e8acb1b6a4d6443380010086227c968913d1db216342c485bd097e3fda053d1c303120362049c287090e12840248009012a08fc4ec85131e4a40cc0a44085810a329a044c029014d02160b98089016a032401a8269010a0b0c08b80928193021401a922f04d20b0c08b8cd48113021400480890192022401a82c30922276c2c280950199022600480891c25024e0048d06811300d405a80cd04d203ec049849113b6009c89e86c1223a218425284171af6369c044823f0a0e11ac79184cf231902d60ba80b5010a00d4161922f04923362064cc8d1a4102d60ba80b5006a44744338f770922276c2c28085058609f4064809501aa316c14582cd047633c468e92c913c2348a04ac62f04fa12942438095047e0b2c32a9339027a1bfc263815e819325a467f40b59bd200d488e88671eee12444ed8585010a02d406484a5001218bc069848704fe08fc165865501b6038414582cd059e402c1ee83db0d1636c2070cf7f02aa189206dc6ff00a612940c1851d025a131c345909a81a70b0c06a8c5b05160b3c1ed8cec8193021467f8093894a02ec04940b5806a1244013913d099a3fb404280c913b6161425282c30c5e033424387f504fe08fc6bc80490caa060c10a86af0e461b4c36385730822472c8dd80b5029613f40e640cd810a33fa064d1d919fd031606291dc810b05cc01a8085017e05d2062c49318da0ad442f82c50aed02fe9178d3e810b05d4064808b010a00d41618639017e03540668d130356316c145911d10ce227c24889db004e44f436088610846105c215856d03c6291423085dd027a031425d84e8817f00d488e88630f6e219c3d3849113b6009c915913d019202fc21180d308c231642d78e0f04760a447ba40d390ce227c360858504d221842488053094a021431c84170bba27842b58f6f099e031414582c7116a0abc620860d1871033688e88611b4e1ef48e18d7a819305d404580350586405414580270846124488e89db227a21844338863113e1e9c3db80c90bba08ec7ba81490b5e0a42064c6c1010a18e420b84cf018b463423586610cbe1bdc2ba9030817f00d40048e13004e0afc91540a1817625a425280938466344a02ec17d0062172421185690e86100434288ab1ef6024c6a381e500ba028201ac0351bb5024e10480bf041900d601a8feb0032024c01a40c3890e012416581c7047d024e69f8fb9007b009c8db8da6806b006401a800915d100d6062803d003233fc01a8e130022024c700409f88c24842049c09f0922032404984230d1a043c13c8027085612c443087bd109244ec21485851b4e05a413d40938d1a0a9404981e104f227640d781b521460634061926f20e20752064c0111f9e380201ac0111d0a399424880c9019a00d406984b110c21ef4080913a819b373455080da8193) (ReplayFast.packedGroup 6 0x6613a83551b79004e00290b319fd001e0088e01000a00bc2288019000e41ec06e80131b4e384c00c801d1c1a02a469f401d800e001422884831e9e16842cc8013005e420c83d81a5003a034401186af0032352c1218e2d031e3f0c757917f051641fc13f862502c20d844538d82803b001400c801d000f004c0038e10803b11442418f4f0b4216640d29083009a056c83d802f04f2008c01986af26763c0c39282db05e6025c380812680330014228804d0942111c26f8013000e38442418049141d004e0028451009a01040658892800f007400c80130c72009c121802501a2007c00387571c6638b46a58db30ade1cd40c78b73233231e2012c0250009009e7098da7006a006400e8639000a00c430f800508a201341268725024a009c2c28d3f1c1a157c17791e71af600dc3c24035800a00d467f40379aea44da01ac451018e3a7c0e091ce806716b483b903280630134228802f1b6e11b47c581b3088d009e02684511f190066709801d0032124430f800509423e2c2d7802704d21e1469f8da70ac647bc433889f0cbe0a2c1f580711af5009e6d3800508a2158c00291ef10de21842c287bd1e9e024400d847102c6201c6f44021804e3eaa00ec0050182376c009c01d0042004c7068d3f0152369a010c01d00260b0c31c800500420344012c28502650086009801d058618e400f80070eae09142b78d631cf6373c0c78319015d007e0028451239e3a7c026869500ee17b43928f03267500760098639058600740038e13003e383200ec00508a2316402f804d0d2a47842f682fd0e49004e00282c3002618e401080d1003a12440128dcf006201546ce40318ac638d2013c1b5056e3dfa012c00500260b0c31c802101a200742488d208043001401784510942004c026844709ca3e2c7fd8fe51ab204e404091e123ea29ac7528a7701d603dc07883af03621ad410a8a2d13ca4434193926f19ce1bbc1ad83030f5628da00ecda70ac6369c002804d09423e2c2d784b510c21ef4433889f00324564709861f0cbe0a2c1878d7a803300140098cfe802f158c678401388a20134250844709be3e2c2428e9f239e15e436a82290d5d003e433885f113e3abc02d4005994e005c00c80110042001400e8033246234f2002c021000a005c00c80130586003c11d801d04de297c76e90550916123c1458037016602dc06a81a70461003e00780111cc500860128021002e00640198013004e09bc52f9231091e3572013c033002e006411d80250042001404684b310c61edc030812510be3abc0138cd5002e00648ae81870072004c31c82c3000a033c0898031001e094c6808a0b209201b442c8ce2806301a40034027800a00cc00b8031003100960028017003200840198013004a0a2c634888d19b10096002801700320b0c067800f04a608ec0098639004e1a540258743142e1d5c3198659140a147c4fe82e5078211042e8873d1412233c40e80250ad2054c50584f9025e2742012c00f002e00641618013004e012c3ab86390d2a19640028253047600944fd826f00633c8c676402585120d9433d8a0107260e341c38a1513fe280c1909268804300cc00b8019000a004c161801d04de3b7452f828b091e4054706401d99fe00160b98035004a00cc00b80190476121401884a30cb20044009801d0042021c2498c690d5a12cc146828f000a2184433885f10c63ddc3d38eaf0f6e45740308187021204940958de902fa09b40ca822f10ee20bc1688e150a0e234444583d908d6081c31086230aae15a42e0912f1c1a07bc8924021804234fa012c0bd002e006416181b7004300840198017003208ec00782c3004a02ec129803e804b008400b80251b45007600b8019001e0072012c0250067003c70740318062005c00c80bf1c2500c60098639001e005c00c82c30d2a008423082c303d1009600b8f2300310086007801700322fe400ece0f1e46369a007c00f006a05cc22791cf003a0bd4010801d004a384c2ac80170032048469f402580ea005c00c84b310be3abc70d8ffd1a81008601a801d02e6121400b80190586004c31c8053094a2fe4227844708563a7c8e784c1015608ac2cf401d803a003e0078cfe803b00d40b984a1006612142278433020a0512007c08b02e6004c00b8019003a0094010844f026e1ef4430826f0062211417a800f021610c2012c01700320094009801d0042113c09b87bd10c200f44228405001e137c085825f0b3e10ca01ecc6d1ac500c69818a5e804b004c00b801904b200746c98e128043004c00b82590031007600b80111bea005c00c801300420bfc00e8f9f1b45008600b801900260bfc0108cfb01d234ea010c021002e00640098cfb1bfa04dc2e487bd10c245ec6e18df91b8e37fa010c013002e006417f922d19f5007e248807d1f61004e0b98ca71c22004c00b8019058609fc08b80130142129411f827f13b2014c243862f0012005c00c82c3003e402c1298021027600cc812802518fa15b421585d516fe113426384e90a3a0c54377822b0e121c143758bb117222ecc08e8baf06e20ef478386b30159009625280090262023a010c01f002e00641618021004a129411f817b04ba0252012c27f01f6129411f827f0012027c0c14021890e09fc3178009002e00641618149013a35f404985ad2051007e7b480348027))) (q (q (ReplayFast.packedGroup 5 0x38c06f87b51c2a15cc07e833b05d1004e00280ed0001003e0028453009a00b445690931099002e6d38007000a005400180a3001617740068007000a00541268011009e37d2005c0010012384c00180a3001e006c009800b0ad6001c0028015019638540228ee70045002e0038005002a032c000868f0812002c51f4013800e00140068014801f000c00d800502e601341948161000e001400a80cb005a04d4009400b805200048a092b5065216141bc80e31bd1000e6d38001000a001c076801480033844001800b0002018c00d400b8002006c0078005180a002c699400f800e001403780148017000400184930502006a001cddb0002050400d4001804e33fc0008003000a301469f40038022001c00280511a75000600c8cff004e000c000801d001602a400880051c2644ac700400b803a49e442f901700160044002800f0c3e28ac0bd8d82801f37846ec4001800600640138005000244ac00e8e130152376a000c001004e00640018493000a01046d3855f096a00440078e6700ca10440df856f0e5a310c6f387151cd1003e0088493001e38aa001c0010032009c0018005005e44ac6ee80431c3500be0008230803333fc00c80278002006c67f8e0f1c1a009c0028c05003a05ac69f40279c1e38347dc800500b2369c0b5806a8047001c2ad80048007001c6fc4001804e000c0008023007600140b9912b1a7e010c70940278006376a010c4e50041008e0028041000e343c7148f910022392402684a12256114c05c84491caa35442d791ef25be0b52000c003003633fc01d801d269234fc2b18f9f0926073c42f80011d5e029487e8056803b007c002400399fe000c00cc005018e00ac11081728007006c67f8019000a031c0158277013215540b09349000a01640358da71af6484c249818910c2217c96887db1d5e0004001924c8033001467f801d009a031c0158018803b006c00384152692001467f80c708ae291a00dc0071bed006609a817d002740fc1314007803200140b9800700120074009804d08a23f548958023005d004e00280130082007401380331b4e00c443087bd003645640e28de8806300c425c40338026376a018c013000a01047c3402f861a13a2011c451005e0c4c01191f4804f00140b9801d204633fa00ec01d02e5007e0208da6803b001c00284a31f16173c895845100260104004802f028603cc24280d08027004c00cc067000d004e00280c11a7e001c00f80191d8a0014017817308a23f9c00984931b4e35ec0b18189113a224425a801d1c29007e00f8005004b030469f401f9bd200140b980130f0a124c81d87b31b4d007600381d30855) (ReplayFast.packedGroup 4 0x348a008c00700f6002e0018005094a00842a44007802a00440038023038615b42b1800300020014005845318a21a2c64682aa802300540038023000a158c0e180030002002c22984a1003a152426f8c8d0002121c002802b000609fc83f80c3047e1654139853303f5002e008800b1a79008e00580150ac6070c001800501a2004400e845319ad005601180078016000400290c119a9000e0098491002a006c0018029000e022488e913d10c213343de91c3001a00040028de9042235ea006c00b1a7d001e00282c3003d000e00280030002171c67f4003802a000c161800d00023234005801104fe03ec6ab80070315008e0028041000233b42e3800b1a65005600a8dda803300042e38004802b00140058024801b3354005c013002a124c005801b001a376c14980a70152072c9a18187010500560058019002a02a4706401d85d6000200cc001002a33fc243862f001600447cf885f1d5e380476b8d7d031235ea00ac00d1bb5001e00084a1047e144c243809d0c5e35f4002802b208609fc0268009000e060c10a85ad24221abc22680730a66150429f8115044a0b2c391804a801b0034009c17500010036002800b0022004c249801b0052380402681c3014600042b192ef001a0ca496884cd0bba05840b481630b0a00b46f48d7b0336)) (q (ReplayFast.packedGroup 2 0x114c62c85cd003600a40038009001647141c781691af601fc6f4400b82e600340058e0c8013158c003c005001a030400f4001800e0064003801100f600040048003000a12942a480c1008215b400b845318a21a2c12b8c590bf21734023802d115a003c42682b71d2e3dfc79a925710a60dbc0c2926f1096) (ReplayFast.packedGroup 0 0x98005001a0004248800302e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28145 : (runProg 6 (evenMask 217) (s28145,get4 s28145 0) p28145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h56 h74 h82 h85 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6377 u18 18) u46 46) u82 82) u110 110)
  have u89 := (R (R (R (R Z6378 u18 18) u46 46) u82 82) u110 110)
  have u59 := (R (R (R (R Z6379 u18 18) u46 46) u82 82) u110 110)
  have u123 := (R (R (R (R Z6380 u18 18) u46 46) u82 82) u110 110)
  have u40 := (R (R (R (R (R Z7540 u18 18) u46 46) u82 82) u104 104) u110 110)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z823,(R Z4787 u8 8),Z823,Z823⟩,⟨Z1648,Z5591,Z1648,Z1648⟩,⟨Z2685,(R (R (R (R Z7533 u18 18) u46 46) u82 82) u110 110),Z2685,Z2685⟩⟩,⟨⟨Z192,Z3783,Z192,Z192⟩,⟨Z1135,(R Z4903 u8 8),Z1135,Z1135⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5855,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2887,(R (R Z7838 u46 46) u110 110),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z509 74),(R Z4084 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1253,Z5102,Z1253,Z1253⟩,⟨(R u44 Z2239 44),(R (R Z6954 u18 18) u82 82),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z711,(R Z4540 u56 56),Z711,Z711⟩,⟨Z1519,Z5321,Z1519,Z1519⟩,⟨(R u121 Z2529 121),(R (R Z7318 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),(R Z4807 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5680,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2706 37),(R (R Z7563 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4933 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),Z6784,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z558 91),Z4188,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z5151 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R (R Z7025 u46 46) u110 110),Z2388,Z2388⟩,Z3193⟩,⟨⟨Z755,Z4612,Z755,Z755⟩,⟨Z1544,(R Z5377 u36 36),Z1544,Z1544⟩,⟨Z2584,(R (R Z7400 u18 18) u82 82),Z2584,Z2584⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1013 u18 18),(R Z4857 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1799,(R Z5734 u56 56),Z1799,Z1799⟩,⟨(R (R Z2777 u38 38) u56 56),Z7700,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z385,Z3873,Z385,Z385⟩,⟨Z1199,Z4997,Z1199,Z1199⟩,⟨(R u121 Z2093 121),(R (R Z6850 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z619,(R Z4356 u56 56),Z619,Z619⟩,⟨(R u91 Z1427 91),Z5185,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,(R (R Z7090 u18 18) u82 82),Z2421,Z2421⟩,Z3240⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨(R u27 Z1571 27),Z5417,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2620 u59 59),Z7456,(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3690,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4884 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5785 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2830 u56 56),(R (R Z7782 u46 46) u110 110),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4000 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1236,(R Z5063 u36 36),Z1236,Z1236⟩,⟨Z2209,Z6900,Z2209,Z2209⟩,Z3089⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨(R u85 Z1493 85),Z5244,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 (R u40 Z2452 40) 44),(R (R Z7160 u46 46) u110 110),(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,Z3271⟩,⟨⟨Z806,(R Z4761 u8 8),Z806,Z806⟩,⟨Z1624,(R Z5495 u56 56),Z1624,Z1624⟩,⟨Z2651,(R (R Z7510 u18 18) u82 82),Z2651,Z2651⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z827,(R Z4791 u8 8),Z827,Z827⟩,⟨Z1652,Z5596,Z1652,Z1652⟩,⟨Z2690,(R (R Z7537 u18 18) u82 82),Z2690,Z2690⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3789,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1147 u82 82),Z4912,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z5869 u56 56),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z2894,(R (R Z7842 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z518 27),Z4104,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1345 74),Z5121,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2287 37),(R (R Z6958 u18 18) u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z726,(R Z4556 u36 36),Z726,Z726⟩,⟨Z1529,Z5333,Z1529,Z1529⟩,⟨Z2547,Z7353,Z2547,Z2547⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),(R Z4827 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5690,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7646 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,(R Z4948 u56 56),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R (R Z6801 u18 18) u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u44 Z583 44),(R Z4240 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1399 27),Z5162,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,Z7030,Z2401,Z2401⟩,Z3202⟩,⟨⟨Z760,Z4640,Z760,Z760⟩,⟨Z1550,(R Z5381 u36 36),Z1550,Z1550⟩,⟨(R Z2591 u82 82),(R (R Z7406 u18 18) u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z4863 u8 8) u36 36),Z1032,Z1032⟩,⟨Z1814,(R Z5748 u56 56),Z1814,Z1814⟩,⟨Z2794,(R (R Z7735 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨Z393,Z3879,Z393,Z393⟩,⟨Z1206,(R Z5008 u56 56),Z1206,Z1206⟩,⟨(R u121 Z2106 121),(R (R Z6870 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z642,(R Z4384 u36 36),Z642,Z642⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨Z2428,(R (R Z7094 u18 18) u82 82),Z2428,Z2428⟩,Z3251⟩,⟨⟨Z781,(R Z4720 u56 56),Z781,Z781⟩,⟨(R u91 Z1585 91),Z5451,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,(R (R Z7474 u46 46) u110 110),Z2626,Z2626⟩,Z3384⟩⟩,⟨⟨⟨Z176,Z3696,Z176,Z176⟩,⟨Z1095,(R Z4888 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z5793,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2837,(R (R Z7786 u46 46) u110 110),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4012 u8 8) u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1241,Z5072,Z1241,Z1241⟩,⟨(R (R Z2219 u108 108) u123 123),Z6928,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z685,Z4480,Z685,Z685⟩,⟨Z1504,Z5255,Z1504,Z1504⟩,⟨Z2471,Z7169,Z2471,Z2471⟩,Z3280⟩,⟨⟨Z810,(R Z4766 u8 8),Z810,Z810⟩,⟨Z1629,Z5514,Z1629,Z1629⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R (R (R Z7516 u18 18) u46 46) u82 82) u110 110),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4795 u8 8) u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1656,Z5636,Z1656,Z1656⟩,⟨Z2694,(R (R (R (R Z7554 u18 18) u46 46) u82 82) u110 110),Z2694,Z2694⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3811,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1157,Z4918,Z1157,Z1157⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6725 u46 46) u110 110),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2903⟩,⟨⟨(R u27 Z531 27),Z4120,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z5130,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2296 37),(R (R Z7003 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3167⟩,⟨⟨Z737,(R Z4572 u36 36),Z737,Z737⟩,⟨Z1534,Z5356,Z1534,Z1534⟩,⟨(R Z2565 u18 18),Z7367,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3309⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3589,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z982 91),(R Z4838 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1760,Z5699,Z1760,Z1760⟩,⟨(R u101 Z2740 101),(R (R Z7675 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3858,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1184,Z4977,Z1184,Z1184⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z6805 u18 18) u82 82),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,Z2946⟩,⟨⟨(R u74 Z593 74),(R Z4276 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1403 27),Z5173,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R (R Z7062 u46 46) u110 110),Z2407,Z2407⟩,(R Z3210 u110 110)⟩,⟨⟨Z766,Z4656,Z766,Z766⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2595,(R (R Z7410 u18 18) u82 82),Z2595,Z2595⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u82 82),(R (R Z4867 u8 8) u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1848,(R (R Z5770 u36 36) u56 56),Z1848,Z1848⟩,⟨Z2802,(R (R Z7755 u46 46) u110 110),Z2802,Z2802⟩⟩,⟨⟨(R Z403 u104 104),Z3883,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5029,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u74 Z2152 74),Z6879,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2978 121)⟩,⟨⟨Z654,Z4412,Z654,Z654⟩,⟨(R Z1470 u25 25),(R Z5204 u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2432,(R (R Z7131 u46 46) u110 110),Z2432,Z2432⟩,(R Z3260 u123 123)⟩,⟨⟨Z793,(R Z4735 u8 8),Z793,Z793⟩,⟨(R u91 Z1592 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R (R Z7478 u46 46) u110 110),Z2639,Z2639⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3753,Z184,Z184⟩,⟨Z1115,(R (R Z4894 u8 8) u56 56),Z1115,Z1115⟩,⟨(R u101 Z1891 101),Z5841,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,Z7794,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z498 74),(R Z4028 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1245,Z5082,Z1245,Z1245⟩,⟨(R u44 Z2224 44),(R (R Z6940 u46 46) u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z698 74),Z4508,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7301 u46 46) u110 110),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3289 u56 56)⟩,⟨⟨Z815,(R Z4776 u8 8),Z815,Z815⟩,⟨Z1636,Z5526,Z1636,Z1636⟩,⟨Z2676,(R (R Z7520 u18 18) u82 82),Z2676,Z2676⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),(R Z4802 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5659 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2698,(R (R Z7558 u18 18) u82 82),Z2698,Z2698⟩⟩,⟨⟨(R Z294 u69 69),Z3818,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1169 u21 21),Z4924,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1971 37),(R (R Z6765 u18 18) u82 82),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u91 Z550 91),Z4160,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z5136,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z7008,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3181 u46 46)⟩,⟨⟨Z751,(R Z4588 u36 36),Z751,Z751⟩,⟨Z1538,Z5366,Z1538,Z1538⟩,⟨Z2573,(R (R Z7384 u46 46) u110 110),Z2573,Z2573⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R Z4846 u8 8),Z1006,Z1006⟩,⟨Z1765,(R Z5710 u36 36),Z1765,Z1765⟩,⟨Z2753,(R (R Z7691 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨(R u85 Z1189 85),Z4989,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z6836,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z605 74),Z4304,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1423 91),Z5177,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2415,(R (R Z7084 u18 18) u82 82),Z2415,Z2415⟩,(R Z3234 u59 59)⟩,⟨⟨Z772,Z4672,Z772,Z772⟩,⟨(R u27 Z1564 27),Z5410,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2606,Z7440,Z2606,Z2606⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u85 Z1069 85),(R Z4876 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5776 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2806,Z7759,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),(R Z3980 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1232,Z5040,Z1232,Z1232⟩,⟨(R u44 Z2172 44),(R (R Z6895 u46 46) u110 110),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4444,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1481 85),Z5228,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 (R u40 Z2440 40) 44),Z7140,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3265⟩,⟨⟨(R Z801 u8 8),(R Z4752 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨(R Z2645 u123 123),(R (R Z7503 u18 18) u82 82),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3441⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,⟨(R u85 Z1125 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),(R Z5849 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,(R (R Z7834 u46 46) u110 110),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z504 74),(R Z4044 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1249,Z5086,Z1249,Z1249⟩,⟨(R u44 Z2230 44),(R (R Z6948 u18 18) u82 82),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z703 74),Z4524,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1514,Z5300,Z1514,Z1514⟩,⟨(R u121 Z2516 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3295⟩,⟨⟨Z819,(R Z4783 u8 8),Z819,Z819⟩,⟨Z1643,(R Z5545 u36 36),Z1643,Z1643⟩,⟨Z2680,(R (R Z7526 u18 18) u82 82),Z2680,Z2680⟩,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z824,(R Z4788 u8 8),Z824,Z824⟩,⟨Z1649,Z5593,Z1649,Z1649⟩,⟨Z2686,(R (R Z7534 u18 18) u82 82),Z2686,Z2686⟩⟩,⟨⟨Z193,Z3784,Z193,Z193⟩,⟨Z1136,Z4907,Z1136,Z1136⟩,⟨(R u101 Z1937 101),Z5856,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2889,(R (R Z7839 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z510 74),Z4088,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5105 u36 36),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u44 Z2242 44),(R (R Z6955 u18 18) u82 82),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z714 74),Z4544,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1520,Z5322,Z1520,Z1520⟩,⟨Z2537,(R (R Z7337 u46 46) u110 110),Z2537,Z2537⟩,Z3301⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),(R Z4810 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨(R u37 Z2708 37),(R (R Z7564 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u85 Z1176 85),Z4934,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1996 101),(R (R Z6795 u18 18) u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨(R u27 Z1396 27),(R Z5154 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R (R Z7026 u46 46) u110 110),Z2389,Z2389⟩,Z3195⟩,⟨⟨Z757,Z4616,Z757,Z757⟩,⟨Z1545,(R (R Z5378 u36 36) u56 56),Z1545,Z1545⟩,⟨Z2588,(R (R Z7401 u18 18) u82 82),Z2588,Z2588⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,(R (R Z4859 u8 8) u36 36),Z1021,Z1021⟩,⟨Z1811,Z5736,Z1811,Z1811⟩,⟨Z2783,(R (R Z7719 u46 46) u110 110),Z2783,Z2783⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨Z1201,Z4999,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z6851,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z621,Z4360,Z621,Z621⟩,⟨(R u91 Z1428 91),(R Z5187 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,(R (R Z7091 u18 18) u82 82),Z2424,Z2424⟩,Z3245⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨(R u27 Z1572 27),Z5436,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2621,Z7458,Z2621,Z2621⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3691,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R Z5786 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),(R (R Z7783 u46 46) u110 110),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4004 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1237,Z5065,Z1237,Z1237⟩,⟨Z2211,(R (R Z6918 u18 18) u82 82),Z2211,Z2211⟩,Z3096⟩,⟨⟨Z673,Z4468,Z673,Z673⟩,⟨(R Z1496 u89 89),Z5249,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u44 (R u40 Z2453 40) 44),(R (R Z7161 u46 46) u110 110),(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,Z3274⟩,⟨⟨Z807,(R Z4762 u8 8),Z807,Z807⟩,⟨Z1626,Z5496,Z1626,Z1626⟩,⟨Z2656,(R (R Z7511 u18 18) u82 82),Z2656,Z2656⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z828,(R Z4792 u8 8),Z828,Z828⟩,⟨Z1653,(R Z5611 u36 36),Z1653,Z1653⟩,⟨Z2691,(R (R Z7538 u18 18) u82 82),Z2691,Z2691⟩⟩,⟨⟨Z247,Z3792,Z247,Z247⟩,⟨Z1148,Z4913,Z1148,Z1148⟩,⟨Z1958,(R Z5870 u56 56),Z1958,Z1958⟩,⟨Z2896,Z7843,Z2896,Z2896⟩⟩,⟨⟨(R u27 Z520 27),(R Z4108 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u74 Z1352 74),Z5122,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2290 37),(R (R Z6986 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3155⟩,⟨⟨Z728,(R Z4560 u36 36),Z728,Z728⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨Z2553,(R (R Z7356 u46 46) u110 110),Z2553,Z2553⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),(R Z4831 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1751,Z5691,Z1751,Z1751⟩,⟨(R u101 Z2732 101),(R (R Z7654 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z331,Z3839,Z331,Z331⟩,⟨Z1181,Z4960,Z1181,Z1181⟩,⟨(R u101 Z2000 101),(R (R Z6802 u18 18) u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u44 Z585 44),Z4244,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1400 27),Z5165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,Z7033,Z2403,Z2403⟩,(R Z3207 u110 110)⟩,⟨⟨Z761,Z4644,Z761,Z761⟩,⟨Z1551,Z5398,Z1551,Z1551⟩,⟨(R Z2592 u82 82),(R (R Z7407 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1033,Z1033⟩,⟨Z1815,(R Z5749 u56 56),Z1815,Z1815⟩,⟨Z2795,Z7739,Z2795,Z2795⟩⟩,⟨⟨Z396,Z3880,Z396,Z396⟩,⟨Z1212,Z5021,Z1212,Z1212⟩,⟨Z2112,(R (R Z6871 u46 46) u110 110),Z2112,Z2112⟩,(R u121 Z2975 121)⟩,⟨⟨Z644,Z4396,Z644,Z644⟩,⟨Z1450,Z5196,Z1450,Z1450⟩,⟨Z2429,(R (R Z7112 u46 46) u110 110),Z2429,Z2429⟩,Z3257⟩,⟨⟨Z783,Z4724,Z783,Z783⟩,⟨(R u91 Z1586 91),Z5457,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,(R (R Z7475 u46 46) u110 110),Z2627,Z2627⟩,Z3385⟩⟩,⟨⟨⟨Z181,Z3727,Z181,Z181⟩,⟨Z1109,(R (R Z4890 u8 8) u56 56),Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),Z5799,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2839,Z7788,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z489 74),(R Z4016 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1242,Z5075,Z1242,Z1242⟩,⟨(R (R Z2220 u108 108) u123 123),Z6930,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z693 u10 10) u46 46),Z4484,(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,⟨Z1506,(R Z5270 u36 36),Z1506,Z1506⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z7172,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3283⟩,⟨⟨Z811,(R Z4767 u8 8),Z811,Z811⟩,⟨Z1631,Z5516,Z1631,Z1631⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7517 u18 18) u82 82),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z872 65),(R Z4796 u8 8),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1657,Z5644,Z1657,Z1657⟩,⟨Z2695,(R (R (R (R Z7555 u18 18) u46 46) u82 82) u110 110),Z2695,Z2695⟩⟩,⟨⟨(R Z272 u38 38),Z3814,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1158,Z4919,Z1158,Z1158⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6734 u18 18) u82 82),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u91 Z541 91),Z4148,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z5131,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z7004,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3169⟩,⟨⟨Z739,(R (R Z4576 u36 36) u56 56),Z739,Z739⟩,⟨Z1535,Z5358,Z1535,Z1535⟩,⟨(R Z2566 u18 18),Z7368,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,(R Z4840 u8 8),Z985,Z985⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7676 u46 46) u110 110),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1186 85),Z4979,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z6823 u46 46) u110 110),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨Z596,Z4288,Z596,Z596⟩,⟨(R u27 Z1404 27),(R Z5174 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R (R Z7068 u18 18) u82 82),Z2409,Z2409⟩,Z3211⟩,⟨⟨Z768,(R Z4660 u56 56),Z768,Z768⟩,⟨(R u27 Z1558 27),Z5402,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2597,(R (R Z7428 u46 46) u110 110),Z2597,Z2597⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u82 82),(R Z4869 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1854,(R Z5771 u36 36),Z1854,Z1854⟩,⟨Z2803,(R (R Z7756 u46 46) u110 110),Z2803,Z2803⟩⟩,⟨⟨(R Z404 u104 104),Z3886,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1229,Z5033,Z1229,Z1229⟩,⟨(R u74 Z2163 74),Z6881,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2979 121)⟩,⟨⟨Z656,Z4416,Z656,Z656⟩,⟨(R (R Z1473 u21 21) u25 25),Z5214,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2433,Z7133,Z2433,Z2433⟩,(R Z3262 u123 123)⟩,⟨⟨Z796,(R Z4743 u8 8),Z796,Z796⟩,⟨(R u91 Z1596 91),(R Z5470 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2641 u123 123),Z7483,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3405⟩⟩,⟨⟨⟨Z185,Z3754,Z185,Z185⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4895 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1892 101),Z5844,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z7795,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z499 74),(R Z4032 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1246,Z5083,Z1246,Z1246⟩,⟨(R u44 Z2226 44),Z6942,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z699,Z4512,Z699,Z699⟩,⟨Z1510,(R Z5294 u56 56),Z1510,Z1510⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z7303,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3292⟩,⟨⟨Z816,(R Z4777 u8 8),Z816,Z816⟩,⟨Z1640,Z5527,Z1640,Z1640⟩,⟨Z2677,(R (R Z7521 u18 18) u82 82),Z2677,Z2677⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R (R Z4803 u8 8) u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5665 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2699,(R (R Z7559 u18 18) u82 82),Z2699,Z2699⟩⟩,⟨⟨(R Z295 u69 69),Z3820,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1170 u21 21),Z4925,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),Z6770,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2911 u104 104)⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z5137,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R (R Z7022 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3183 u46 46)⟩,⟨⟨Z752,Z4592,Z752,Z752⟩,⟨Z1539,(R Z5369 u56 56),Z1539,Z1539⟩,⟨Z2578,(R (R Z7385 u46 46) u110 110),Z2578,Z2578⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,(R Z4847 u8 8),Z1008,Z1008⟩,⟨(R Z1786 u36 36),(R Z5711 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2771,Z7693,Z2771,Z2771⟩⟩,⟨⟨Z381,Z3864,Z381,Z381⟩,⟨(R u85 Z1190 85),(R Z4992 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2064,Z6837,Z2064,Z2064⟩,(R u57 Z2951 57)⟩,⟨⟨Z608,Z4308,Z608,Z608⟩,⟨(R u91 Z1424 91),Z5178,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2416,(R (R Z7085 u18 18) u82 82),Z2416,Z2416⟩,Z3235⟩,⟨⟨Z773,(R Z4680 u56 56),Z773,Z773⟩,⟨(R u27 Z1565 27),Z5411,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u59 59),(R (R Z7447 u46 46) u110 110),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3372⟩⟩,⟨⟨⟨Z155,Z3661,Z155,Z155⟩,⟨(R u85 Z1073 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1867 u104 104),(R Z5780 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2824,Z7762,Z2824,Z2824⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z3984 u8 8),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1233,Z5049,Z1233,Z1233⟩,⟨(R u44 Z2175 44),Z6896,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3052⟩,⟨⟨(R Z668 u69 69),Z4448,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1482 85),Z5235,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2441 44),Z7144,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3267⟩,⟨⟨(R Z802 u8 8),(R Z4754 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1620,(R Z5490 u56 56),Z1620,Z1620⟩,⟨(R Z2646 u123 123),(R (R (R (R Z7506 u18 18) u46 46) u82 82) u110 110),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3443⟩⟩,⟨⟨⟨Z189,Z3776,Z189,Z189⟩,⟨(R u85 Z1129 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1898 101),Z5850,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2857,(R (R Z7835 u46 46) u110 110),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z506 74),(R Z4048 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1250,(R Z5092 u36 36),Z1250,Z1250⟩,⟨(R u44 Z2233 44),(R (R Z6949 u18 18) u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨Z1515,Z5310,Z1515,Z1515⟩,⟨(R u121 Z2519 121),(R (R (R (R Z7314 u18 18) u46 46) u82 82) u110 110),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3297⟩,⟨⟨Z820,(R Z4784 u8 8),Z820,Z820⟩,⟨Z1644,(R Z5548 u36 36),Z1644,Z1644⟩,⟨Z2681,(R (R Z7528 u18 18) u82 82),Z2681,Z2681⟩,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3515,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z825,(R (R Z4789 u8 8) u36 36),Z825,Z825⟩,⟨Z1650,(R Z5594 u56 56),Z1650,Z1650⟩,⟨Z2687,(R (R Z7535 u18 18) u82 82),Z2687,Z2687⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3786,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,Z4908,Z1137,Z1137⟩,⟨(R u101 Z1938 101),(R Z5857 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2890,(R (R Z7840 u46 46) u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z511 74),Z4092,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),Z5112,(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6956 u18 18) u82 82),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z721 u110 110),Z4548,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1527,Z5328,Z1527,Z1527⟩,⟨Z2541,(R (R Z7347 u46 46) u110 110),Z2541,Z2541⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),(R Z4819 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5688,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z7565 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1177 85),Z4935,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1997 101),(R (R Z6797 u18 18) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z565,(R Z4216 u36 36),Z565,Z565⟩,⟨(R u27 Z1397 27),(R Z5155 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z7027,Z2392,Z2392⟩,Z3197⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨Z1546,(R Z5379 u36 36),Z1546,Z1546⟩,⟨(R Z2589 u82 82),(R (R Z7402 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1022,(R (R Z4861 u8 8) u36 36),Z1022,Z1022⟩,⟨Z1812,(R Z5739 u56 56),Z1812,Z1812⟩,⟨Z2790,(R (R Z7720 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z390,Z3875,Z390,Z390⟩,⟨Z1202,Z5000,Z1202,Z1202⟩,⟨(R u121 Z2100 121),Z6853,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z625,Z4368,Z625,Z625⟩,⟨(R u91 Z1429 91),(R Z5188 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2425,(R (R Z7092 u18 18) u82 82),Z2425,Z2425⟩,Z3246⟩,⟨⟨Z778,(R Z4712 u56 56),Z778,Z778⟩,⟨(R u91 Z1580 91),Z5440,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,Z7459,Z2623,Z2623⟩,Z3380⟩⟩,⟨⟨⟨Z172,Z3692,Z172,Z172⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4886 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),(R Z5787 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2834,(R (R Z7784 u46 46) u110 110),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨Z2214,Z6923,Z2214,Z2214⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z674,Z4472,Z674,Z674⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u44 Z2454 44),(R (R Z7162 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3276⟩,⟨⟨Z808,(R (R Z4764 u8 8) u56 56),Z808,Z808⟩,⟨Z1627,Z5506,Z1627,Z1627⟩,⟨Z2662,(R (R Z7512 u18 18) u82 82),Z2662,Z2662⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z829,(R Z4793 u8 8),Z829,Z829⟩,⟨Z1654,Z5633,Z1654,Z1654⟩,⟨Z2692,(R (R (R (R Z7552 u18 18) u46 46) u82 82) u110 110),Z2692,Z2692⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3799,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1154,Z4914,Z1154,Z1154⟩,⟨(R u40 (R u37 Z1959 37) 40),(R Z5871 u56 56),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2898,Z7845,Z2898,Z2898⟩⟩,⟨⟨(R u27 Z522 27),Z4112,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5124,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u37 Z2291 37),Z6988,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3158⟩,⟨⟨Z729,(R Z4564 u36 36),Z729,Z729⟩,⟨Z1531,Z5347,Z1531,Z1531⟩,⟨Z2558,(R (R Z7364 u46 46) u110 110),Z2558,Z2558⟩,Z3307⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3577,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z979 91),(R (R Z4834 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨(R u101 Z2734 101),(R (R Z7673 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,⟨Z1182,(R Z4962 u56 56),Z1182,Z1182⟩,⟨(R Z2009 u104 104),(R (R Z6803 u18 18) u82 82),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z586 u10 10),Z4252,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1401 27),Z5169,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,(R (R Z7054 u18 18) u82 82),Z2404,Z2404⟩,(R Z3208 u110 110)⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨Z1552,(R Z5399 u56 56),Z1552,Z1552⟩,⟨(R Z2593 u82 82),(R (R Z7408 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,(R (R Z4865 u8 8) u36 36),Z1034,Z1034⟩,⟨Z1817,(R Z5758 u36 36),Z1817,Z1817⟩,⟨Z2800,Z7740,Z2800,Z2800⟩⟩,⟨⟨(R Z401 u104 104),Z3881,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5022,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,(R (R Z6872 u46 46) u110 110),Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨Z647,Z4400,Z647,Z647⟩,⟨Z1457,Z5199,Z1457,Z1457⟩,⟨Z2430,Z7118,Z2430,Z2430⟩,(R Z3258 u123 123)⟩,⟨⟨Z784,Z4728,Z784,Z784⟩,⟨(R u91 Z1590 91),Z5461,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,(R (R Z7476 u46 46) u110 110),Z2630,Z2630⟩,Z3386⟩⟩,⟨⟨⟨Z182,Z3750,Z182,Z182⟩,⟨Z1110,(R Z4891 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1889 101),Z5820,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2840,Z7789,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z496 74),(R Z4020 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1243,Z5076,Z1243,Z1243⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6932 u18 18) u82 82),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4488,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1507,Z5282,Z1507,Z1507⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7293 u18 18) u82 82),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,(R Z3285 u56 56)⟩,⟨⟨Z812,(R Z4768 u8 8),Z812,Z812⟩,⟨Z1634,Z5523,Z1634,Z1634⟩,⟨Z2674,(R (R Z7518 u18 18) u82 82),Z2674,Z2674⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4797 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1658,(R Z5648 u56 56),Z1658,Z1658⟩,⟨Z2696,(R (R (R (R Z7556 u18 18) u46 46) u82 82) u110 110),Z2696,Z2696⟩⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,⟨Z1167,Z4921,Z1167,Z1167⟩,⟨(R u37 Z1969 37),(R (R Z6742 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2908 u104 104)⟩,⟨⟨(R u91 Z544 91),(R Z4152 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z5132,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z7006,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3173⟩,⟨⟨Z747,(R Z4580 u36 36),Z747,Z747⟩,⟨Z1536,Z5360,Z1536,Z1536⟩,⟨Z2568,Z7369,Z2568,Z2568⟩,Z3311⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3593,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,(R Z4842 u8 8),Z989,Z989⟩,⟨Z1762,(R Z5703 u56 56),Z1762,Z1762⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7677 u46 46) u110 110),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z350 u69 69),Z3860,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1187 85),Z4984,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z6826,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z602 74),Z4292,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1421 91),Z5175,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R (R Z7076 u46 46) u110 110),Z2411,Z2411⟩,Z3219⟩,⟨⟨Z770,Z4664,Z770,Z770⟩,⟨(R u27 Z1559 27),(R Z5404 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2600,Z7435,Z2600,Z2600⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1039 u82 82),(R Z4874 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1860,(R Z5774 u36 36),Z1860,Z1860⟩,⟨Z2804,(R (R Z7757 u46 46) u110 110),Z2804,Z2804⟩⟩,⟨⟨(R Z405 u104 104),Z3891,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1230,Z5037,Z1230,Z1230⟩,⟨(R (R Z2164 u108 108) u110 110),(R (R Z6887 u18 18) u82 82),(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,(R u121 Z2980 121)⟩,⟨⟨Z660,Z4428,Z660,Z660⟩,⟨(R u85 Z1475 85),Z5215,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2434,Z7136,Z2434,Z2434⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z798 u8 8),(R (R Z4747 u8 8) u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),Z5475,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2642 u123 123),(R (R Z7501 u18 18) u82 82),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3433⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨(R u85 Z1123 85),(R Z4896 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1894 101),(R Z5847 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,Z7796,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4036 u8 8) u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1247,(R Z5084 u56 56),Z1247,Z1247⟩,⟨(R u44 Z2227 44),Z6944,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z700,(R Z4516 u36 36),Z700,Z700⟩,⟨Z1512,Z5295,Z1512,Z1512⟩,⟨(R u57 Z2490 57),(R (R Z7309 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩,⟨⟨Z817,(R (R Z4780 u8 8) u56 56),Z817,Z817⟩,⟨Z1641,Z5529,Z1641,Z1641⟩,⟨Z2678,(R (R Z7522 u18 18) u82 82),Z2678,Z2678⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z4804 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5675,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,(R (R Z7561 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1173,Z4930,Z1173,Z1173⟩,⟨(R u37 Z1973 37),(R (R Z6773 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z555 91),(R Z4176 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5141,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2325 u110 110),(R (R Z7023 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3186⟩,⟨⟨Z753,Z4596,Z753,Z753⟩,⟨Z1540,(R Z5375 u36 36),Z1540,Z1540⟩,⟨Z2579,(R (R Z7386 u46 46) u110 110),Z2579,Z2579⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R (R Z4849 u8 8) u36 36),Z1009,Z1009⟩,⟨(R Z1787 u36 36),(R (R Z5713 u36 36) u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7695,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z382,Z3866,Z382,Z382⟩,⟨Z1193,Z4994,Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R (R Z6842 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z616 u108 108),(R Z4332 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1425 91),Z5180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R Z7086 u18 18) u82 82),Z2418,Z2418⟩,(R Z3236 u59 59)⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨(R u27 Z1566 27),(R Z5412 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2618 u59 59),Z7452,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3663,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),(R Z4882 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1868 u108 108),(R (R Z5783 u36 36) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2827 u56 56),Z7765,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3988 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1234,Z5060,Z1234,Z1234⟩,⟨(R u44 Z2179 44),Z6897,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z669 u69 69),(R Z4456 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,Z5240,Z1483,Z1483⟩,⟨(R u40 Z2443 40),(R (R Z7158 u46 46) u110 110),(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3268⟩,⟨⟨(R Z803 u8 8),(R (R Z4758 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z5493,Z1621,Z1621⟩,⟨Z2647,(R (R Z7507 u18 18) u82 82),Z2647,Z2647⟩,Z3446⟩⟩,⟨⟨⟨Z190,Z3778,Z190,Z190⟩,⟨(R u85 Z1130 85),(R Z4901 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1899 101),(R Z5853 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R (R Z7836 u46 46) u110 110),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z507 74),Z4076,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1251,Z5097,Z1251,Z1251⟩,⟨(R u44 Z2235 44),(R (R Z6950 u18 18) u82 82),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z708 74),Z4532,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,(R Z5317 u36 36),Z1516,Z1516⟩,⟨(R u121 Z2523 121),(R (R Z7316 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3298⟩,⟨⟨Z821,(R Z4785 u8 8),Z821,Z821⟩,⟨Z1646,Z5567,Z1646,Z1646⟩,⟨Z2682,(R (R Z7529 u18 18) u82 82),Z2682,Z2682⟩,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z826,(R Z4790 u8 8),Z826,Z826⟩,⟨Z1651,Z5595,Z1651,Z1651⟩,⟨Z2688,(R (R Z7536 u18 18) u82 82),Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3787,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z4909,Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R Z5863 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2892,(R (R Z7841 u46 46) u110 110),Z2892,Z2892⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R (R (R Z1332 u10 10) u18 18) u25 25),Z5120,(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R (R Z1332 u10 10) u18 18) u25 25)⟩,⟨Z2276,(R (R Z6957 u18 18) u82 82),Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1528,(R Z5330 u36 36),Z1528,Z1528⟩,⟨Z2542,Z7349,Z2542,Z2542⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z4826 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5689 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z7566 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1178 85),Z4940,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),(R (R (R (R Z6800 u18 18) u46 46) u82 82) u110 110),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u44 Z574 44),Z4228,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),(R Z5156 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,Z7029,Z2398,Z2398⟩,Z3199⟩,⟨⟨Z759,(R Z4636 u56 56),Z759,Z759⟩,⟨Z1547,(R Z5380 u36 36),Z1547,Z1547⟩,⟨(R Z2590 u82 82),(R (R (R (R Z7405 u18 18) u46 46) u82 82) u110 110),(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z4862 u8 8) u36 36),Z1025,Z1025⟩,⟨Z1813,(R Z5747 u56 56),Z1813,Z1813⟩,⟨Z2792,(R (R Z7721 u46 46) u110 110),Z2792,Z2792⟩⟩,⟨⟨Z391,Z3876,Z391,Z391⟩,⟨Z1203,Z5005,Z1203,Z1203⟩,⟨(R u121 Z2102 121),(R (R Z6869 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z640,Z4380,Z640,Z640⟩,⟨(R u91 Z1430 91),(R Z5189 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R (R Z7093 u18 18) u82 82),Z2427,Z2427⟩,Z3247⟩,⟨⟨Z780,(R Z4716 u56 56),Z780,Z780⟩,⟨(R u91 Z1584 91),Z5447,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2624,Z7460,Z2624,Z2624⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3694,Z175,Z175⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5789,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2836,(R (R Z7785 u46 46) u110 110),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4009 u8 8) u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1240,Z5070,Z1240,Z1240⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6926 u46 46) u110 110),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R Z3100 u123 123)⟩,⟨⟨Z679,(R Z4476 u36 36),Z679,Z679⟩,⟨Z1501,Z5253,Z1501,Z1501⟩,⟨(R u40 Z2455 40),Z7165,(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3277⟩,⟨⟨Z809,(R Z4765 u8 8),Z809,Z809⟩,⟨Z1628,Z5509,Z1628,Z1628⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7513 u18 18) u82 82),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R Z4794 u8 8),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨Z1655,Z5635,Z1655,Z1655⟩,⟨Z2693,(R (R (R (R Z7553 u18 18) u46 46) u82 82) u110 110),Z2693,Z2693⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3810,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1156,Z4916,Z1156,Z1156⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z6717 u18 18) u82 82),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2900,Z7846,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z524 27),Z4116,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5128 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2294 37),(R (R Z6995 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3160⟩,⟨⟨Z733,(R Z4568 u36 36),Z733,Z733⟩,⟨Z1533,Z5354,Z1533,Z1533⟩,⟨(R Z2563 u18 18),Z7365,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),(R Z4836 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,Z5695,Z1759,Z1759⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7674 u46 46) u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1183,Z4967,Z1183,Z1183⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R Z6804 u18 18) u82 82),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u74 Z592 74),Z4272,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1402 27),Z5171,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2406,Z7059,Z2406,Z2406⟩,(R Z3209 u110 110)⟩,⟨⟨Z765,Z4652,Z765,Z765⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨Z2594,(R (R Z7409 u18 18) u82 82),Z2594,Z2594⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R (R Z4866 u8 8) u36 36),Z1035,Z1035⟩,⟨Z1847,(R Z5761 u36 36),Z1847,Z1847⟩,⟨Z2801,(R (R Z7754 u46 46) u110 110),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u104 104),Z3882,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5026,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2119 44),(R (R Z6873 u46 46) u110 110),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z648,(R Z4408 u56 56),Z648,Z648⟩,⟨(R (R Z1469 u21 21) u25 25),Z5201,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2431,(R (R Z7122 u46 46) u110 110),Z2431,Z2431⟩,(R Z3259 u123 123)⟩,⟨⟨Z790,Z4732,Z790,Z790⟩,⟨(R u91 Z1591 91),(R Z5467 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,(R (R Z7477 u46 46) u110 110),Z2632,Z2632⟩,Z3388⟩⟩,⟨⟨⟨Z183,Z3752,Z183,Z183⟩,⟨Z1111,(R Z4892 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R Z5839 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2841,Z7791,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z497 74),(R Z4024 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1244,(R Z5078 u36 36),Z1244,Z1244⟩,⟨(R Z2222 u123 123),Z6937,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3105⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4504,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1508,Z5285,Z1508,Z1508⟩,⟨(R (R Z2485 u104 104) u110 110),Z7298,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,(R Z3288 u56 56)⟩,⟨⟨Z813,(R Z4775 u8 8),Z813,Z813⟩,⟨Z1635,Z5525,Z1635,Z1635⟩,⟨Z2675,(R (R Z7519 u18 18) u82 82),Z2675,Z2675⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z4798 u8 8),Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5650,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2697,(R (R Z7557 u18 18) u82 82),Z2697,Z2697⟩⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1168,Z4923,Z1168,Z1168⟩,⟨(R u37 Z1970 37),Z6745,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u91 Z548 91),Z4156,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z5135,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z7007,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3180⟩,⟨⟨Z749,(R Z4584 u36 36),Z749,Z749⟩,⟨Z1537,Z5361,Z1537,Z1537⟩,⟨Z2570,(R (R Z7383 u46 46) u110 110),Z2570,Z2570⟩,Z3312⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨Z995,(R (R Z4845 u8 8) u56 56),Z995,Z995⟩,⟨Z1763,Z5705,Z1763,Z1763⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7688,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3861,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1188 85),Z4986,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R Z6833 u46 46) u110 110),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z603 74),(R Z4300 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1422 91),Z5176,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,(R (R Z7083 u18 18) u82 82),Z2414,Z2414⟩,(R Z3233 u59 59)⟩,⟨⟨Z771,Z4668,Z771,Z771⟩,⟨(R u27 Z1560 27),(R Z5408 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2604,(R (R Z7438 u46 46) u110 110),Z2604,Z2604⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u82 82),(R Z4875 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5775 u36 36) u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2805,(R (R Z7758 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨Z406,(R Z3976 u8 8),Z406,Z406⟩,⟨Z1231,Z5039,Z1231,Z1231⟩,⟨Z2170,Z6892,Z2170,Z2170⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),(R Z4432 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1476,Z5221,Z1476,Z1476⟩,⟨Z2435,(R (R Z7139 u46 46) u110 110),Z2435,Z2435⟩,Z3264⟩,⟨⟨(R Z799 u8 8),(R Z4751 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),Z5481,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2644 u123 123),(R (R Z7502 u18 18) u82 82),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3437⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R u85 Z1124 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),(R Z5848 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,(R (R Z7833 u46 46) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u74 Z501 74),(R Z4040 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1248,Z5085,Z1248,Z1248⟩,⟨(R u44 Z2229 44),(R (R Z6947 u18 18) u82 82),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u74 Z702 74),Z4520,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1513,Z5296,Z1513,Z1513⟩,⟨(R u57 Z2497 57),(R (R Z7310 u18 18) u82 82),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3294⟩,⟨⟨Z818,(R Z4781 u8 8),Z818,Z818⟩,⟨Z1642,Z5535,Z1642,Z1642⟩,⟨Z2679,(R (R (R (R Z7525 u18 18) u46 46) u82 82) u110 110),Z2679,Z2679⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z4806 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5677,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7562 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z297 u69 69),Z3824,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1174 u21 21),Z4932,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1974 37),(R (R Z6779 u18 18) u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z557 91),Z4180,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z5144 u56 56),Z1394,Z1394⟩,⟨Z2382,(R (R Z7024 u46 46) u110 110),Z2382,Z2382⟩,Z3188⟩,⟨⟨Z754,(R Z4608 u56 56),Z754,Z754⟩,⟨Z1541,(R Z5376 u36 36),Z1541,Z1541⟩,⟨Z2581,(R (R Z7387 u46 46) u110 110),Z2581,Z2581⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1011 u18 18),(R (R Z4855 u8 8) u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1788 u36 36),(R Z5716 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7699 u46 46) u110 110),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1194,Z4995,Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z6845,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4344,Z618,Z618⟩,⟨(R u91 Z1426 91),Z5184,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,(R (R (R (R Z7089 u18 18) u46 46) u82 82) u110 110),Z2420,Z2420⟩,(R Z3237 u59 59)⟩,⟨⟨Z775,(R Z4696 u56 56),Z775,Z775⟩,⟨(R u27 Z1570 27),Z5415,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2619 u59 59),(R (R Z7455 u46 46) u110 110),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3689,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4883 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5784 u36 36) u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2829 u56 56),Z7768,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3996 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1235,Z5061,Z1235,Z1235⟩,⟨Z2207,Z6899,Z2207,Z2207⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z670 u69 69),Z4460,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),Z5242,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u40 Z2444 40),(R (R Z7159 u46 46) u110 110),(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3270⟩,⟨⟨Z804,(R Z4759 u8 8),Z804,Z804⟩,⟨Z1622,Z5494,Z1622,Z1622⟩,⟨Z2649,(R (R Z7509 u18 18) u82 82),Z2649,Z2649⟩,Z3451⟩⟩,⟨⟨⟨Z191,Z3780,Z191,Z191⟩,⟨(R u85 Z1131 85),(R Z4902 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1901 101),Z5854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2886,(R (R Z7837 u46 46) u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u74 Z508 74),Z4080,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1252,Z5099,Z1252,Z1252⟩,⟨(R u44 Z2236 44),(R (R (R (R Z6953 u18 18) u46 46) u82 82) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z709 74),Z4536,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1518,Z5320,Z1518,Z1518⟩,⟨(R u121 Z2525 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3299⟩,⟨⟨Z822,(R Z4786 u8 8),Z822,Z822⟩,⟨Z1647,Z5589,Z1647,Z1647⟩,⟨Z2684,(R (R Z7530 u18 18) u82 82),Z2684,Z2684⟩,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28145 ok28145)
