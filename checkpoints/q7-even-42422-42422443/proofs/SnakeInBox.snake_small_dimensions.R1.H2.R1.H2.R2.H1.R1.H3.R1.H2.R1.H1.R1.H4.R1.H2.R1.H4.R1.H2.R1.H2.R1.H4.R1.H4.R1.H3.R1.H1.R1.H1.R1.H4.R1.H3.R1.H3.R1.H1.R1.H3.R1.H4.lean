import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s24855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355549569144) (lf 57349) (lf 57349)) (node (lf 1515699) (lf 6174670899) (lf 1515699) (lf 1515699)) (node (lf 70925010313249) (lf 1071953475719888944) (lf 70925010313249) (lf 70925010313249)) (lf 3457321)) (node (node (lf 96217938927759) (lf 7084360464600666636328) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953575583) (lf 74772965195784) (lf 12953575583) (lf 12953575583)) (node (lf 1941739) (lf 999906875724759108) (lf 1941739) (lf 1941739)) (lf 3211615)) (node (node (lf 122606218043535) (lf 1112496869227397128) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495625) (lf 1062927584633257998) (lf 13490495625) (lf 13490495625)) (lf 8121131109) (lf 878296495538143256)) (node (node (lf 15906250925) (lf 12013142048) (lf 15906250925) (lf 15906250925)) (node (lf 16711950551) (lf 999907975236206618) (lf 16711950551) (lf 16711950551)) (lf 70927023595583) (lf 1135014320561684532))) (node (node (node (lf 1597603) (lf 837761899331797032) (lf 1597603) (lf 1597603)) (node (lf 3825639449) (lf 1071986461069115443) (lf 3825639449) (lf 3825639449)) (node (lf 15906676963) (lf 1062946276331094064) (lf 15906676963) (lf 15906676963)) (lf 3522871)) (node (node (lf 1728659) (lf 8412580083304722071596) (lf 1728659) (lf 1728659)) (node (lf 35737953509409) (lf 8781541966586139164680) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091565) (lf 1071965570348056646) (lf 139104396091565) (lf 139104396091565)) (lf 3260781)) (node (node (lf 6778331171) (lf 98415820357646) (lf 6778331171) (lf 6778331171)) (node (lf 15906480325) (lf 78071500242958) (lf 15906480325) (lf 15906480325)) (lf 16443547829) (lf 1026927928028200990)) (node (node (lf 131403519221903) (lf 891811144321777712) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794139) (lf 96762392346656) (lf 1794139) (lf 1794139)) (lf 70927023611969) (lf 1008913531800387648))) (node (node (node (lf 13355786375) (lf 1135012668878323776) (lf 13355786375) (lf 13355786375)) (node (lf 16711622809) (lf 792708304429334536) (lf 16711622809) (lf 16711622809)) (node (lf 16175128805) (lf 1062957271447273532) (lf 16175128805) (lf 16175128805)) (lf 3227973)) (node (node (lf 7895918115861830975622) (lf 8265006138411358617658) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1728707) (lf 78067473268750) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 1071978764487606364) (lf 140203907735783) (lf 140203907735783)) (lf 3473785)) (node (node (lf 11745419427) (lf 1071934784022142990) (lf 11745419427) (lf 11745419427)) (node (lf 6107603027) (lf 107756703186970) (lf 6107603027) (lf 6107603027)) (lf 8389615723) (lf 1116999921246863400)) (node (node (lf 1369129474381414440) (lf 5369200691) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1826911) (lf 107758314094624) (lf 1826911) (lf 1826911)) (lf 3227913) (lf 1144024269602144328))) (node (node (node (lf 900803498022609030) (lf 1080987066072563736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11658900736126696767540) (lf 999873890375434248) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16711753897) (lf 1062971565098647612) (lf 16711753897) (lf 16711753897)) (lf 3293521)) (node (node (lf 1302559) (lf 1080987070233313366) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 1071934784021987342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 958563) (lf 107213659177000)) (node (node (lf 12416524425) (lf 12013240346) (lf 12416524425) (lf 12416524425)) (node (lf 2007253) (lf 96765613572122) (lf 2007253) (lf 2007253)) (lf 68727732019293) (lf 900827139535339566)) (node (node (lf 7084346957107568115856) (lf 1112497972765573188) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 140202699579551) (lf 122052099670048) (lf 140202699579551) (lf 140202699579551)) (lf 3277083) (lf 1035951072684589152)))) (node (node (node (node (lf 155655) (lf 1144050657881211000) (lf 155655) (lf 155655)) (node (lf 2023609) (lf 129754385449040) (lf 2023609) (lf 2023609)) (node (lf 7181475939) (lf 882802290162434096) (lf 7181475939) (lf 7181475939)) (lf 3457327)) (node (node (lf 927837191354318991) (lf 9371846801737359360040) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325179) (lf 74775381114888) (lf 17114325179) (lf 17114325179)) (node (lf 1925347) (lf 8707863109667572662340) (lf 1925347) (lf 1925347)) (lf 3514795)) (node (node (lf 122058542669974) (lf 98415418146824) (lf 122058542669974) (lf 122058542669974)) (node (lf 1486246157188874250) (lf 882783597659455502) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 8389566549) (lf 954870333587488792)) (node (node (lf 26941189316623) (lf 122057803939872) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711950549) (lf 122052099571738) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634616894) (lf 954870335869190202))) (node (node (node (lf 565253) (lf 900814493138354220) (lf 565253) (lf 565253)) (node (lf 8120705081) (lf 639585915622244360) (lf 8120705081) (lf 8120705081)) (node (lf 15906676933) (lf 1062946276331192368) (lf 15906676933) (lf 15906676933)) (lf 3473723)) (node (node (lf 1745049) (lf 7896107278036934131756) (lf 1745049) (lf 1745049)) (node (lf 106115624272048) (lf 1062924286098538504) (lf 106115624272048) (lf 106115624272048)) (node (lf 9298240007368015970476) (lf 1062958372301406278) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3285391)) (node (node (lf 6778429485) (lf 98415820636174) (lf 6778429485) (lf 6778429485)) (node (lf 16040714439) (lf 78073916162062) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 1144021518340046878)) (node (node (lf 131403384938639) (lf 96765009952816) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 1071953475719790624) (lf 6241869851) (lf 6241869851)) (lf 70926620958785) (lf 1116999922857476160))) (node (node (node (lf 13355901063) (lf 131954818285640) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665754) (lf 74772159610888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16712081639) (lf 108857825738812) (lf 16712081639) (lf 16712081639)) (lf 3162439)) (node (node (lf 1261038684137005078) (lf 8265042170506912530496) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11953868501719538221060) (lf 891790796242763790) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9372026984762366017742) (lf 8781713150650979549278) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 7986216986) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698586323) (lf 122052099178522) (lf 14698586323) (lf 14698586323)) (lf 8523833403) (lf 878300894926897196)) (node (node (lf 132503030849705) (lf 12013240380) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701855) (lf 107760730013728) (lf 69825498701855) (lf 69825498701855)) (lf 3211535) (lf 1035944475614822484))) (node (node (node (lf 122891) (lf 7084324430306089467934) (lf 122891) (lf 122891)) (node (lf 1564735) (lf 792708305234821128) (lf 1564735) (lf 1564735)) (node (lf 1117019166727536808) (lf 130850474541116) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3359063)) (node (node (lf 52229017165851) (lf 1144046261780856928) (lf 52229017165851) (lf 52229017165851)) (node (lf 1646665) (lf 7305703364793423233038) (lf 1646665) (lf 1646665)) (lf 2007267) (lf 107215269789760)) (node (node (lf 12550791331) (lf 96760446189600) (lf 12550791331) (lf 12550791331)) (node (lf 12618104422856248672278) (lf 122052099407898) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889361469) (lf 1035935128356700206)) (node (node (lf 483379) (lf 135802840121412) (lf 483379) (lf 483379)) (node (lf 9371954918371161129118) (lf 1062971565098647584) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490079) (lf 1117015865977405536)))) (node (node (node (node (lf 548883) (lf 810734804009386014) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 130853897093200) (lf 1564839) (lf 1564839)) (node (lf 8634112179769926238370) (lf 882802292578353200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873)) (node (node (lf 97316511015049) (lf 6862999537914772619308) (lf 97316511015049) (lf 97316511015049)) (node (lf 1581121) (lf 8191237149027105013768) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 1062957272789778500) (lf 68726792478765) (lf 68726792478765)) (lf 3359079)) (node (node (lf 53330676293657) (lf 999897532694511624) (lf 53330676293657) (lf 53330676293657)) (node (lf 1925325) (lf 8781532962685419290638) (lf 1925325) (lf 1925325)) (lf 16980582645) (lf 1116999920173121560)) (node (node (lf 61026049777679) (lf 135805524607008) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950537) (lf 129749620588570) (lf 16711950537) (lf 16711950537)) (lf 1148555360443547838) (lf 1035935129162006586))) (node (node (node (lf 2617319431) (lf 864786795630952494) (lf 2617319431) (lf 2617319431)) (node (lf 12953526453) (lf 7305550239107557474312) (lf 12953526453) (lf 12953526453)) (node (lf 1892455) (lf 8781650074967428808752) (lf 1892455) (lf 1892455)) (lf 3195197)) (node (node (lf 2080579607) (lf 9371846803936382615596) (lf 2080579607) (lf 2080579607)) (node (lf 106115624272048) (lf 1062924286098636808) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826438324327) (lf 8590688336) (lf 69826438324327) (lf 69826438324327)) (lf 3391859)) (node (node (lf 10773348927599370584068) (lf 78070694699022) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 16040714383) (lf 78073916260366) (lf 16040714383) (lf 16040714383)) (lf 2023655) (lf 878307491728326696)) (node (node (lf 26941189365801) (lf 1062946276330856496) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846151899) (lf 5369200672) (lf 16846151899) (lf 16846151899)) (lf 14167680481138641207360) (lf 963880284506996808))) (node (node (node (lf 40134926082057) (lf 131955757809750) (lf 40134926082057) (lf 40134926082057)) (node (lf 68723839311931) (lf 1071931485487054856) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712081637) (lf 6174670908) (lf 16712081637) (lf 16712081637)) (lf 3195211)) (node (node (lf 1253527) (lf 9298167925027583557696) (lf 1253527) (lf 1253527)) (node (lf 954875284611965122) (lf 792711602964267022) (lf 954875284611965122) (lf 954875284611965122)) (lf 9372026984762097385646) (lf 3359103)) (node (node (lf 3825606697) (lf 96765009592346) (lf 3825606697) (lf 3825606697)) (node (lf 51132995625029) (lf 96761050169370) (lf 51132995625029) (lf 51132995625029)) (lf 16980599003) (lf 963877534184423468)) (node (node (lf 132503030833321) (lf 129754385449020) (lf 132503030833321) (lf 132503030833321)) (node (lf 12913153249393756520478) (lf 1062958370958917664) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326223) (lf 1144030866671910996))) (node (node (node (lf 1679533) (lf 8412490003615593103390) (lf 1679533) (lf 1679533)) (node (lf 8523358271) (lf 792708307382304776) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 8707755023276515573828) (lf 7449976939) (lf 7449976939)) (lf 3490135)) (node (node (lf 52231030448159) (lf 74774776856584) (lf 52231030448159) (lf 52231030448159)) (node (lf 44535120437257) (lf 8707655914397899292686) (lf 44535120437257) (lf 44535120437257)) (lf 2056419) (lf 123158389719136)) (node (node (lf 128655344107682) (lf 107756703342624) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430134471) (lf 891820483057057818) (lf 14430134471) (lf 14430134471)) (lf 139105000128748) (lf 1144021519413788718)) (node (node (lf 1532083) (lf 1112518863486812228) (lf 1532083) (lf 1532083)) (node (lf 53332690051153) (lf 129750962896928) (lf 53332690051153) (lf 53332690051153)) (lf 3277089) (lf 131956697751652)))) (node (node (node (node (lf 1335431) (lf 1008893187614048286) (lf 1335431) (lf 1335431)) (node (lf 2023591) (lf 129750358917212) (lf 2023591) (lf 2023591)) (node (lf 64328745918533) (lf 8707755012281399296048) (lf 64328745918533) (lf 64328745918533)) (lf 3408183)) (node (node (lf 1812127763) (lf 9297996777246626889772) (lf 1812127763) (lf 1812127763)) (node (lf 35738222010401) (lf 891787498379329544) (lf 35738222010401) (lf 35738222010401)) (node (lf 13429788191944845590572) (lf 1071965570347958342) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539303)) (node (node (lf 1297089473536073752) (lf 1112518859460280328) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1794243) (lf 8191246159524894654478) (lf 1794243) (lf 1794243)) (lf 16980549861) (lf 878307491057238046)) (node (node (lf 12819243183) (lf 96761050193968) (lf 12819243183) (lf 12819243183)) (node (lf 1008923978503880856) (lf 1071986461069115418) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841377) (lf 1144021520219095098))) (node (node (node (lf 4764852231) (lf 1135009370343440442) (lf 4764852231) (lf 4764852231)) (node (lf 12953526425) (lf 8707502788712033533960) (lf 12953526425) (lf 12953526425)) (node (lf 13208400238163494748198) (lf 891820483057057852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408193)) (node (node (lf 5838725143) (lf 8265006135112823734324) (lf 5838725143) (lf 5838725143)) (node (lf 680003) (lf 8781650052977196253192) (lf 680003) (lf 680003)) (node (lf 1648386740300103782) (lf 1071986461069115472) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3252619)) (node (node (lf 6912548903) (lf 135799216242702) (lf 6912548903) (lf 6912548903)) (node (lf 22549241928) (lf 8781713106670514438158) (lf 22549241928) (lf 22549241928)) (lf 2040053) (lf 1008913530189774888)) (node (node (lf 11215908654132681343016) (lf 1071953475719815216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1567305453124927572) (lf 130849266171936) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 3514795) (lf 131954817695755))) (node (node (node (lf 9740205152083657170950) (lf 131956831551590) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 68723839311925) (lf 882780298318970888) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711983273) (lf 8590590012) (lf 16711983273) (lf 16711983273)) (lf 3178833)) (node (node (lf 12416393353) (lf 9371954905720602493000) (lf 12416393353) (lf 12416393353)) (node (lf 56630687899719) (lf 78070694543374) (lf 56630687899719) (lf 56630687899719)) (lf 16175194289) (lf 3539327)) (node (node (lf 11879653543) (lf 5369126938) (lf 11879653543) (lf 11879653543)) (node (lf 1745107) (lf 96763197653018) (lf 1745107) (lf 1745107)) (lf 16846119099) (lf 1116999921515298860)) (node (node (lf 106114751733905) (lf 12013535292) (lf 106114751733905) (lf 106114751733905)) (node (lf 123710025195679) (lf 122052099571744) (lf 123710025195679) (lf 123710025195679)) (lf 3522841) (lf 1117010368419266646))) (node (node (node (lf 1215997189164187654) (lf 8265006123018195828766) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4228243487) (lf 792708309798223880) (lf 4228243487) (lf 4228243487)) (node (lf 8255299691) (lf 999906875724660804) (lf 8255299691) (lf 8255299691)) (lf 3277149)) (node (node (lf 52228882882575) (lf 806241099449761800) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646791) (lf 891790796243042318) (lf 1646791) (lf 1646791)) (lf 1728691) (lf 16107724944)) (node (node (lf 7315267629) (lf 108856349188128) (lf 7315267629) (lf 7315267629)) (node (lf 15101255893) (lf 1062957271447273498) (lf 15101255893) (lf 15101255893)) (lf 139105000128748) (lf 1008913530995081268)) (node (node (lf 11363716799950966136882) (lf 135802974240838) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332689952801) (lf 96762392444976) (lf 53332689952801) (lf 53332689952801)) (lf 3195173) (lf 131956831969382))))) (node (node (node (node (node (lf 155653) (lf 138554572824700) (lf 155653) (lf 155653)) (node (lf 1564857) (lf 12013240400) (lf 1564857) (lf 1564857)) (node (lf 70925010214945) (lf 96765613670448) (lf 70925010214945) (lf 70925010214945)) (lf 3522857)) (node (node (lf 113811198713999) (lf 7084387486198430908456) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114341567) (lf 999873890375663624) (lf 17114341567) (lf 17114341567)) (node (lf 16040943843) (lf 1062957271447470148) (lf 16040943843) (lf 16040943843)) (lf 3277151)) (node (node (lf 122608365592719) (lf 891787497708085256) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490495625) (lf 1071934784022216718) (lf 13490495625) (lf 13490495625)) (lf 8121131093) (lf 878297595049787416)) (node (node (lf 1941677) (lf 6174433312) (lf 1941677) (lf 1941677)) (node (lf 15101255833) (lf 1062958370958917658) (lf 15101255833) (lf 15101255833)) (lf 69827243532351) (lf 1144021519816441908))) (node (node (node (lf 106663500726406) (lf 864783497096069160) (lf 106663500726406) (lf 106663500726406)) (node (lf 8120639541) (lf 1071986465699643500) (lf 8120639541) (lf 8120639541)) (node (lf 15369789637) (lf 1071953475720052784) (lf 15369789637) (lf 15369789637)) (lf 3359035)) (node (node (lf 1253523) (lf 1080969475228434476) (lf 1253523) (lf 1253523)) (node (lf 70922862469153) (lf 891787501600555016) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127590573) (lf 108860241838150) (lf 139104127590573) (lf 139104127590573)) (lf 3309933)) (node (node (lf 3557138473) (lf 98415820406798) (lf 3557138473) (lf 3557138473)) (node (lf 1679557) (lf 999877188910710798) (lf 1679557) (lf 1679557)) (lf 16443416757) (lf 131954482855966)) (node (node (lf 11745419407) (lf 98418102501424) (lf 11745419407) (lf 11745419407)) (node (lf 6376104027) (lf 96763197653024) (lf 6376104027) (lf 6376104027)) (lf 70926889590881) (lf 1026927930309902400))) (node (node (node (lf 10134610055) (lf 963880281084444744) (lf 10134610055) (lf 10134610055)) (node (lf 1531963) (lf 74770817433608) (lf 1531963) (lf 1531963)) (node (lf 16711999717) (lf 1071964470836232252) (lf 16711999717) (lf 16711999717)) (lf 3260741)) (node (node (lf 1253401) (lf 9298059835337991585850) (lf 1253401) (lf 1253401)) (node (lf 1859779) (lf 792711602964217870) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 122054381387868) (lf 132507192058031) (lf 132507192058031)) (lf 3506553)) (node (node (lf 15503515811) (lf 1071934784626606094) (lf 15503515811) (lf 15503515811)) (node (lf 5704933395) (lf 108856349032474) (lf 5704933395) (lf 5704933395)) (lf 8389615675) (lf 1135014319756378152)) (node (node (lf 106114751783085) (lf 12013142076) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034775) (lf 999906875724562464) (lf 53332690034775) (lf 53332690034775)) (lf 3293449) (lf 963886881576763476))) (node (node (node (lf 900812294115631238) (lf 6420241643651337650206) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11658900736126696767532) (lf 1062924286098145288) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1117024664420122824) (lf 122054381387836) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3342673)) (node (node (lf 18144022454295) (lf 9150621006130030886998) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486430125394151096454) (lf 78073915768846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811091) (lf 107213927612460)) (node (node (lf 828759099802173576) (lf 129754385448986) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1761367) (lf 107756703416346) (lf 1761367) (lf 1761367)) (lf 68727731888189) (lf 954870335063883822)) (node (node (lf 8855301943827497320616) (lf 107764152664132) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9371954918371161194702) (lf 129749620588576) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293467) (lf 131956428505099)))) (node (node (node (node (lf 286727) (lf 1144052856904466556) (lf 286727) (lf 286727)) (node (lf 1564851) (lf 129750358917200) (lf 1564851) (lf 1564851)) (node (lf 7181492323) (lf 8191237171017337569328) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 927837191354310790) (lf 1080987067146305576) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226783) (lf 7305793433487435923464) (lf 12819226783) (lf 12819226783)) (node (lf 2056427) (lf 8781650085962545086532) (lf 2056427) (lf 2056427)) (lf 3375461)) (node (node (lf 122058542669966) (lf 135798813491208) (lf 122058542669966) (lf 122058542669966)) (node (lf 1695949) (lf 882783598464761870) (lf 1695949) (lf 1695949)) (lf 8389566517) (lf 1008913529116033048)) (node (node (lf 34637904994319) (lf 129749620252704) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101239449) (lf 129749620490266) (lf 15101239449) (lf 15101239449)) (lf 140204578824415) (lf 963877535123947578))) (node (node (node (lf 1105927) (lf 1026915282704957484) (lf 1105927) (lf 1105927)) (node (lf 3825541145) (lf 639585916024897544) (lf 3825541145) (lf 3825541145)) (node (lf 16443547845) (lf 1071953475720151088) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 1745077) (lf 8486403088396713525292) (lf 1745077) (lf 1745077)) (node (lf 106115624272048) (lf 1071931485487497224) (lf 106115624272048) (lf 106115624272048)) (node (lf 9298226494919463764140) (lf 122052099670096) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309935)) (node (node (lf 10773132750418941853700) (lf 882803942785318926) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 13893165199) (lf 999877188910809102) (lf 13893165199) (lf 13893165199)) (lf 974935) (lf 878296496611885096)) (node (node (lf 131404458745999) (lf 999895880608145456) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255168603) (lf 96765613572128) (lf 8255168603) (lf 8255168603)) (lf 14167680482238421467232) (lf 1135014321366990912))) (node (node (node (lf 13356032135) (lf 1117002668415320136) (lf 13356032135) (lf 13356032135)) (node (lf 137451705688242) (lf 74772964917256) (lf 137451705688242) (lf 137451705688242)) (node (lf 16175128777) (lf 999907975236206652) (lf 16175128777) (lf 16175128777)) (lf 3211591)) (node (node (lf 1261038683667218440) (lf 9298059838636526469184) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11953940559313576148996) (lf 78070694494222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9372026984762366017710) (lf 1062971566440939614) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3375485)) (node (node (lf 1384489) (lf 16576151578) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 129749620097050) (lf 14698602707) (lf 14698602707)) (lf 8255266875) (lf 878307491996762156)) (node (node (lf 106114751783057) (lf 122057803939900) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825364451359) (lf 108857020432416) (lf 69825364451359) (lf 69825364451359)) (lf 3244303) (lf 131955624009812))) (node (node (node (lf 221195) (lf 7379472335485979164702) (lf 221195) (lf 221195)) (node (lf 4362592315) (lf 7231916385199915925512) (lf 4362592315) (lf 4362592315)) (node (lf 1117024664419893416) (lf 891820483728162884) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3408215)) (node (node (lf 18144022421519) (lf 806222407751811080) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535120453701) (lf 792711605111881742) (lf 44535120453701) (lf 44535120453701)) (lf 2007251) (lf 109964250185800)) (node (node (lf 102266259734690) (lf 98418102239264) (lf 102266259734690) (lf 102266259734690)) (node (lf 12618104419007622332438) (lf 129749620326426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68727329366109) (lf 131954482987054)) (node (node (lf 417827) (lf 999906875724562483) (lf 417827) (lf 417827)) (node (lf 9371954918370892693662) (lf 1071978764487606304) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178785) (lf 1135030264486920288)))) (node (node (node (node (lf 548899) (lf 837756401773658142) (lf 548899) (lf 548899)) (node (lf 1564823) (lf 135805658841168) (lf 1564823) (lf 1564823)) (node (lf 1876069) (lf 891809488611885104) (lf 1876069) (lf 1876069)) (lf 3326257)) (node (node (lf 11879456905) (lf 7084360466799689891884) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 8707745983091911983112) (lf 35738356162593) (lf 35738356162593)) (node (lf 1639378441399517284) (lf 108857825820742) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408231)) (node (node (lf 1297089471455674392) (lf 1062924286098300936) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1695939) (lf 882783600880680974) (lf 1695939) (lf 1695939)) (lf 16712114405) (lf 1135014318682636312)) (node (node (lf 61027123585039) (lf 130849266098208) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101141145) (lf 130849266434074) (lf 15101141145) (lf 15101141145)) (lf 1148553160883421374) (lf 131954483085370))) (node (node (node (lf 4764803079) (lf 864790094165835828) (lf 4764803079) (lf 4764803079)) (node (lf 12416622761) (lf 639585919246123016) (lf 12416622761) (lf 12416622761)) (node (lf 61029808136231) (lf 999895882890199088) (lf 61029808136231) (lf 61029808136231)) (lf 3309885)) (node (node (lf 5838675991) (lf 9150422825756193669166) (lf 5838675991) (lf 5838675991)) (node (lf 12953518256) (lf 1071931485487595528) (lf 12953518256) (lf 12953518256)) (node (lf 61030076833839) (lf 1062971565098647632) (lf 61030076833839) (lf 61030076833839)) (lf 3424627)) (node (node (lf 10773348927599370633220) (lf 98415820800014) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1071978770998018190) (lf 8707863079980758712334) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023639) (lf 900827139132686376)) (node (node (lf 35737416622125) (lf 1062947930162167856) (lf 35737416622125) (lf 35737416622125)) (node (lf 137453853434066) (lf 6174507040) (lf 137453853434066) (lf 137453853434066)) (lf 3162371) (lf 1008916280780783688))) (node (node (node (lf 9740061028098481635332) (lf 131956428898400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33539064504365) (lf 74775380836360) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175112393) (lf 122052099571772) (lf 16175112393) (lf 16175112393)) (lf 3260747)) (node (node (lf 12416393353) (lf 9371954901322555981888) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878649893058) (lf 78069352366094) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9372022478413690945710) (lf 3383707)) (node (node (lf 3288670217) (lf 107764152565786) (lf 3288670217) (lf 3288670217)) (node (lf 64327672045637) (lf 882802288551657498) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971) (lf 1008900880973791243)) (node (node (lf 106114751766673) (lf 129750358917180) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288357932669026334) (lf 1071965570347876384) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3391763) (lf 1008923977362178134))) (node (node (node (lf 13691617424) (lf 8486276979910565527582) (lf 13691617424) (lf 13691617424)) (node (lf 4228341807) (lf 8191147077034557440008) (lf 4228341807) (lf 4228341807)) (node (lf 7315742819) (lf 8781541999571487998020) (lf 7315742819) (lf 7315742819)) (lf 3539287)) (node (node (lf 17044242358287) (lf 74770213502984) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490512069) (lf 8781442890692871716878) (lf 13490512069) (lf 13490512069)) (lf 2056403) (lf 125357412974692)) (node (node (lf 128655344124066) (lf 107764152565792) (lf 128655344124066) (lf 128655344124066)) (node (lf 14967038151) (lf 107757508788250) (lf 14967038151) (lf 14967038151)) (lf 139105000128748) (lf 878307492533633076)) (node (node (lf 1466531) (lf 1071964475467087940) (lf 1466531) (lf 1466531)) (node (lf 70925010329693) (lf 130850474541088) (lf 70925010329693) (lf 70925010329693)) (lf 3293473) (lf 1117018065000661092)))) (node (node (node (node (lf 1597575) (lf 1134993977180651550) (lf 1597575) (lf 1597575)) (node (lf 9076653869361316282518) (lf 135805524607068) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7315693637) (lf 891809491833110576) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 5570256915) (lf 7379562415175108132908) (lf 5570256915) (lf 5570256915)) (node (lf 35738221944865) (lf 891787499184635912) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399468076) (lf 108860241739846) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3178861)) (node (node (lf 1335331) (lf 1071931485487259656) (lf 1335331) (lf 1335331)) (node (lf 1925315) (lf 8707754993589701623822) (lf 1925315) (lf 1925315)) (lf 16980549845) (lf 954870333990141982)) (node (node (lf 11879702671) (lf 98418102337584) (lf 11879702671) (lf 11879702671)) (node (lf 1117010369560772760) (lf 96761050169376) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841345) (lf 900827140743299136))) (node (node (node (lf 9597689991) (lf 900825488254632000) (lf 9597689991) (lf 9597689991)) (node (lf 16711688377) (lf 8781289765007005958152) (lf 16711688377) (lf 16711688377)) (node (lf 16040911047) (lf 107757508788284) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 10671562903) (lf 9298023803242437673012) (lf 10671562903) (lf 10671562903)) (node (lf 811075) (lf 999873892657643528) (lf 811075) (lf 811075)) (node (lf 1648378493627318318) (lf 129750962896976) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3375481)) (node (node (lf 6912598055) (lf 1062927584633184270) (lf 6912598055) (lf 6912598055)) (node (lf 22549364817) (lf 1062927585975828494) (lf 22549364817) (lf 22549364817)) (lf 2039993) (lf 1026927928699289640)) (node (node (lf 1369121227842879528) (lf 98418102894640) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1567320846489067610) (lf 8590426144) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3383707) (lf 131954818703432))) (node (node (node (lf 9740205152083657170948) (lf 138554572406908) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 68723839311917) (lf 891787497707929608) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712081609) (lf 122052099670076) (lf 16712081609) (lf 16712081609)) (lf 3211601)) (node (node (lf 10404368998033136959498) (lf 9371972920119112007752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027664485213765386246) (lf 78071499849742) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175177905) (lf 3309953)) (node (node (lf 11342766217) (lf 12013142042) (lf 11342766217) (lf 11342766217)) (node (lf 14295916741) (lf 999895880608120858) (lf 14295916741) (lf 14295916741)) (lf 9372081034554964132026) (lf 1135014320024813612)) (node (node (lf 132504104607913) (lf 8590909500) (lf 132504104607913) (lf 132504104607913)) (node (lf 140202833862871) (lf 129749620490272) (lf 140202833862871) (lf 140202833862871)) (lf 3162395) (lf 1135024766928781398))) (node (node (node (lf 1215997190170861578) (lf 8265042151815214858270) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8523341871) (lf 882780298319200264) (lf 8523341871) (lf 8523341871)) (node (lf 16040960235) (lf 1062957271447371844) (lf 16040960235) (lf 16040960235)) (lf 3293533)) (node (node (lf 52231030431759) (lf 98415417982984) (lf 52231030431759) (lf 52231030431759)) (node (lf 13490512009) (lf 78070694772750) (lf 13490512009) (lf 13490512009)) (lf 9224480056518695862450) (lf 136352529252472)) (node (node (lf 59927477755949) (lf 108863664209952) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711868629) (lf 1071964470836232218) (lf 16711868629) (lf 16711868629)) (lf 16980541676) (lf 1026927929504596020)) (node (node (lf 134152768102578) (lf 135802974339142) (lf 134152768102578) (lf 134152768102578)) (node (lf 70925010329633) (lf 96763197751344) (lf 70925010329633) (lf 70925010329633)) (lf 3227941) (lf 1117019164512288870))))) (node (node (node (node (node (lf 286725) (lf 139654084452478) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 16576643152) (lf 1515687) (lf 1515687)) (node (lf 1843422) (lf 7305793455477668479024) (lf 1843422) (lf 1843422)) (lf 3408175)) (node (node (lf 927828394321764486) (lf 9298023796645367906344) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819325103) (lf 1062924286098374664) (lf 12819325103) (lf 12819325103)) (node (lf 16846282987) (lf 1071964470836428868) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 104464276177038) (lf 891811141637423112) (lf 104464276177038) (lf 104464276177038)) (node (lf 1646729) (lf 78073915998222) (lf 1646729) (lf 1646729)) (lf 8121131061) (lf 878307490654584856)) (node (node (lf 15906250925) (lf 12013240352) (lf 15906250925) (lf 15906250925)) (node (lf 16711868569) (lf 1071965570347876378) (lf 16711868569) (lf 16711868569)) (lf 69826438225983) (lf 878307492936286266))) (node (node (node (lf 73733) (lf 810742500590780460) (lf 73733) (lf 73733)) (node (lf 4362543145) (lf 1112519965682810988) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681093) (lf 96765613834288) (lf 130307497681093) (lf 130307497681093)) (lf 3391803)) (node (node (lf 1482899) (lf 9298023798844391161900) (lf 1482899) (lf 1482899)) (node (lf 96716463925156082222497824) (lf 74772965359624) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9298240007368016167116) (lf 8707863110767084290118) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342701)) (node (node (lf 6778363945) (lf 135799215751182) (lf 6778363945) (lf 6778363945)) (node (lf 1941709) (lf 1062927584633421838) (lf 1941709) (lf 1941709)) (lf 991351) (lf 1116999920575774750)) (node (node (lf 12819226767) (lf 96763197677616) (lf 12819226767) (lf 12819226767)) (node (lf 6241869907) (lf 999895880608120864) (lf 6241869907) (lf 6241869907)) (lf 70926889590849) (lf 1035935129564659776))) (node (node (node (lf 11208351879) (lf 1008916277358231624) (lf 11208351879) (lf 11208351879)) (node (lf 34638710399003) (lf 882780298318921736) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504023753) (lf 107760730013756) (lf 15504023753) (lf 15504023753)) (lf 3293509)) (node (node (lf 18143619768329) (lf 1080987068354265146) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 78069352316942) (lf 1613893) (lf 1613893)) (node (lf 140203907735727) (lf 129750962896988) (lf 140203907735727) (lf 140203907735727)) (lf 3539321)) (node (node (lf 11745419399) (lf 3422814234) (lf 11745419399) (lf 11745419399)) (node (lf 6107619411) (lf 5368971290) (lf 6107619411) (lf 6107619411)) (lf 8523833451) (lf 1144021519011135528)) (node (node (lf 132503030849709) (lf 7986610236) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 1062957271447273504) (lf 69825498701911) (lf 69825498701911)) (lf 3326217) (lf 1008922877850550356))) (node (node (node (lf 900812294652502150) (lf 6641602572536254922782) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11658900734477227950124) (lf 1071931485487104008) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1117024664420122792) (lf 1071986461069115452) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3391829)) (node (node (lf 18144022454287) (lf 1117024664016584800) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486466154191170060422) (lf 792711603769704462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 111830139851395718072385586) (lf 107214464483380)) (node (node (lf 11745468579) (lf 130849266098202) (lf 11745468579) (lf 11745468579)) (node (lf 52232641470535) (lf 108856349261850) (lf 52232641470535) (lf 52232641470535)) (lf 70926889492573) (lf 1008913530592428078)) (node (node (lf 8855234388183685070992) (lf 135802840023108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8265145767599913156766) (lf 130849266434080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326235) (lf 131956428505155)))) (node (node (node (node (lf 548871) (lf 774706006990356510) (lf 548871) (lf 548871)) (node (lf 1466535) (lf 135805524607056) (lf 1466535) (lf 1466535)) (node (lf 15504023779) (lf 8707746005082144538672) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 9731956873) (lf 7084333445201925619756) (lf 9731956873) (lf 9731956873)) (node (lf 17114325167) (lf 882780299124572168) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 999906878006476868) (lf 1941613) (lf 1941613)) (lf 3391845)) (node (node (lf 35736342749209) (lf 74772965122056) (lf 35736342749209) (lf 35736342749209)) (node (lf 1679555) (lf 8191237152325639897102) (lf 1679555) (lf 1679555)) (lf 7852564565) (lf 1026927927625547800)) (node (node (lf 61027123601455) (lf 129754385448992) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711852233) (lf 130849266335770) (lf 16711852233) (lf 16711852233)) (lf 1148555360443678942) (lf 1008913531397734458))) (node (node (node (lf 1006706695) (lf 1116987275252531244) (lf 1006706695) (lf 1006706695)) (node (lf 8120639529) (lf 639585917903945736) (lf 8120639529) (lf 8120639529)) (node (lf 134706081079493) (lf 96765613932592) (lf 134706081079493) (lf 134706081079493)) (lf 3522875)) (node (node (lf 116560313385106) (lf 1080973873275011116) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953567416) (lf 74775381278728) (lf 12953567416) (lf 12953567416)) (node (lf 9298240007367613317292) (lf 129749620588624) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3482023)) (node (node (lf 10773348927599370633250) (lf 891811142040076302) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 16040845519) (lf 1062927584633520142) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 878300894658461736)) (node (node (lf 8781505959783715618958) (lf 999897535378866224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376087579) (lf 107756703416352) (lf 6376087579) (lf 6376087579)) (lf 116061638510497148659564608) (lf 1144021520621748288))) (node (node (node (lf 7305658333200028598407) (lf 1135017066924834888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35738222026805) (lf 999873890375385096) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175128745) (lf 1062958370958917692) (lf 16175128745) (lf 16175128745)) (lf 3227975)) (node (node (lf 10330428900450345598984) (lf 8486511185782886891584) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940565910645915652) (lf 1062927584632979470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 3288670247) (lf 96760446189594) (lf 3288670247) (lf 3288670247)) (node (lf 8043744303020015894674) (lf 130849265942554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147) (lf 900827139401121836)) (node (node (lf 132504104607919) (lf 135804584968252) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364418591) (lf 108857825738784) (lf 69825364418591) (lf 69825364418591)) (lf 3260687) (lf 1117009268907638868))) (node (node (node (lf 1417361) (lf 7895981169550786134046) (lf 1417361) (lf 1417361)) (node (lf 4362592303) (lf 7305703361494888349704) (lf 4362592303) (lf 4362592303)) (node (lf 1117024664285675688) (lf 891820484533469252) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3424599)) (node (node (lf 34636831121423) (lf 74770213453832) (lf 34636831121423) (lf 34636831121423)) (node (lf 40136939708425) (lf 792711605917188110) (lf 40136939708425) (lf 40136939708425)) (lf 2007219) (lf 116561319952468)) (node (node (lf 128654538801314) (lf 4026949664) (lf 128654538801314) (lf 128654538801314)) (node (lf 12618104422856248573974) (lf 130849266171930) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68726792364093) (lf 1116999921649516590)) (node (node (lf 417811) (lf 999906877402497092) (lf 417811) (lf 417811)) (node (lf 9371950412022486253726) (lf 122054381387808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211553) (lf 1144037463741677664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864777999537930270) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2023615) (lf 12013535312) (lf 2023615) (lf 2023615)) (node (lf 59930162520133) (lf 891809489417191472) (lf 59930162520133) (lf 59930162520133)) (lf 3391797)) (node (node (lf 96766755192968) (lf 9297969755648862617644) (lf 96766755192968) (lf 96766755192968)) (node (lf 70922862583841) (lf 8781532959386884407304) (lf 70922862583841) (lf 70922862583841)) (node (lf 1639370194860933164) (lf 999907975236288582) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3457383)) (node (node (lf 1297089473536073758) (lf 1062947927477813256) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1794255) (lf 891790796914212878) (lf 1794255) (lf 1794255)) (lf 16712114389) (lf 1144021517937393688)) (node (node (lf 11142112670088899641358) (lf 130849870561312) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711950489) (lf 1062971565098647578) (lf 16711950489) (lf 16711950489)) (lf 9408965512754617893054) (lf 1116999922454822970))) (node (node (node (lf 1543626759) (lf 1135006071808557108) (lf 1543626759) (lf 1543626759)) (node (lf 16711622837) (lf 639585920051429384) (lf 16711622837) (lf 16711622837)) (node (lf 13208400242012121219142) (lf 8781713125362212110384) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3350935)) (node (node (lf 2080563219) (lf 1080987067548958766) (lf 2080563219) (lf 2080563219)) (node (lf 565315) (lf 74775381377032) (lf 565315) (lf 565315)) (node (lf 69826438324271) (lf 1071978764487606352) (lf 69826438324271) (lf 69826438324271)) (lf 3506547)) (node (node (lf 1368103) (lf 78073312182286) (lf 1368103) (lf 1368103)) (node (lf 184724396580936) (lf 8781650056275731136526) (lf 184724396580936) (lf 184724396580936)) (lf 13872528070710259515448) (lf 954870334661230632)) (node (node (lf 35737416622121) (lf 1062946277069520944) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718605909) (lf 122052099407904) (lf 68725718605909) (lf 68725718605909)) (lf 3195139) (lf 1026930679290298440))) (node (node (node (lf 9740205143286557491204) (lf 1135030261064368224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 68723570860085) (lf 792708304429383688) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175112361) (lf 129749620490300) (lf 16175112361) (lf 16175112361)) (lf 3293515)) (node (node (lf 1253513) (lf 1080981571735568456) (lf 1253513) (lf 1253513)) (node (lf 1026937276964839618) (lf 882783596853854222) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175194349) (lf 3408255)) (node (node (lf 3825541129) (lf 135802839924762) (lf 3825541129) (lf 3825541129)) (node (lf 1531287651155091538) (lf 891809487940616218) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114816731) (lf 1026927928967725100)) (node (node (lf 132504104607917) (lf 130849266171955) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913288357932668993566) (lf 108860241657888) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3375385) (lf 1026938375871692886))) (node (node (node (lf 1171471) (lf 9297933719155262193694) (lf 1171471) (lf 1171471)) (node (lf 4228341791) (lf 8707655911099364409352) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 891820486949388356) (lf 8255283307) (lf 8255283307)) (lf 3178845)) (node (node (lf 34636696870927) (lf 98415417753608) (lf 34636696870927) (lf 34636696870927)) (node (lf 13490512069) (lf 792711608333107214) (lf 13490512069) (lf 13490512069)) (lf 2056371) (lf 16107307019)) (node (node (lf 1417261) (lf 107760126033952) (lf 1417261) (lf 1417261)) (node (lf 14967038103) (lf 107758314094618) (lf 14967038103) (lf 14967038103)) (lf 16980590836) (lf 900827139937992756)) (node (node (lf 1466515) (lf 1071964471440556100) (lf 1466515) (lf 1466515)) (node (lf 53332690051105) (lf 882802288551755824) (lf 53332690051105) (lf 53332690051105)) (lf 3326241) (lf 1135032463510175844)))) (node (node (node (node (lf 1335443) (lf 774711504548495400) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 130849266434099) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 96763197915184) (lf 7852564549) (lf 7852564549)) (lf 3473719)) (node (node (lf 10109185075051814371347) (lf 7822284272944942678060) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 70922862567473) (lf 8191246156226359771144) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 999907975236386886) (lf 139104396091621) (lf 139104396091621)) (lf 3195245)) (node (node (lf 1368227) (lf 1071955126732570632) (lf 1368227) (lf 1368227)) (node (lf 1925339) (lf 8781541969884674048014) (lf 1925339) (lf 1925339)) (lf 16980549813) (lf 963877533244899358)) (node (node (lf 16040468655) (lf 96765009690672) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867253129368) (lf 882802288551657504) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023808609) (lf 954870336271843392))) (node (node (node (lf 10134560903) (lf 1026926277821235264) (lf 10134560903) (lf 10134560903)) (node (lf 12416524441) (lf 639585922467348488) (lf 12416524441) (lf 12416524441)) (node (lf 15503777959) (lf 107758314094652) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 10268893319) (lf 9298059832039456702516) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 8781713103371979554824) (lf 1614019) (lf 1614019)) (node (lf 1648386740300103726) (lf 130850474541136) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3408249)) (node (node (lf 11745435815) (lf 1062947927880466446) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580936) (lf 96760244731930) (lf 184724396580936) (lf 184724396580936)) (lf 2056315) (lf 1035935127954047016)) (node (node (lf 1369129474381430828) (lf 107764152565820) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1567320846287716436) (lf 891820483057057824) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3178761) (lf 1117002671837872200))) (node (node (node (lf 110512261177481) (lf 6346391613663047041048) (lf 110512261177481) (lf 110512261177481)) (node (lf 68723570810925) (lf 74772159660040) (lf 68723570810925) (lf 68723570810925)) (node (lf 16712081577) (lf 129749620588604) (lf 16712081577) (lf 16712081577)) (lf 3244369)) (node (node (lf 10404369013426501148682) (lf 1144046260170244168) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12027736542807803314182) (lf 999877188910317582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507124990128) (lf 107212585435160)) (node (node (lf 12416589993) (lf 7986610202) (lf 12416589993) (lf 12416589993)) (node (lf 16443416773) (lf 1062946276330831898) (lf 16443416773) (lf 16443416773)) (lf 2072701) (lf 1144021519279570988)) (node (node (lf 132503030800529) (lf 16576938044) (lf 132503030800529) (lf 132503030800529)) (node (lf 140202833862815) (lf 130849266335776) (lf 140202833862815) (lf 140202833862815)) (lf 3195163) (lf 1144031966183538774))) (node (node (node (lf 9961448981879698046982) (lf 1080987066475216926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953575611) (lf 891787497708158984) (lf 12953575611) (lf 12953575611)) (node (lf 15906726115) (lf 1071964470836330564) (lf 15906726115) (lf 15906726115)) (lf 3342685)) (node (node (lf 86441664369572614550798358) (lf 882803942382665736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13490512009) (lf 78071500079118) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 138551552508028)) (node (node (lf 7315365933) (lf 108859637678112) (lf 7315365933) (lf 7315365933)) (node (lf 14430150809) (lf 107760730013722) (lf 14430150809) (lf 14430150809)) (lf 2089087) (lf 131954483036212)) (node (node (lf 466983) (lf 1062958375723958342) (lf 466983) (lf 466983)) (node (lf 70925010313297) (lf 999895880608219184) (lf 70925010313297) (lf 70925010313297)) (lf 3309861) (lf 1135033563021803622))))) (node (node (node (node (node (lf 90119) (lf 1135043458626453624) (lf 90119) (lf 90119)) (node (lf 1515671) (lf 129749620490291) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 882802289357127728) (lf 6913040483) (lf 6913040483)) (lf 3440943)) (node (node (lf 927837190414786694) (lf 1080973873006575656) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819325087) (lf 1071931485487333384) (lf 12819325087) (lf 12819325087)) (node (lf 1958123) (lf 107760730210372) (lf 1958123) (lf 1958123)) (lf 3342687)) (node (node (lf 122056462221454) (lf 1112497968739041288) (lf 122056462221454) (lf 122056462221454)) (node (lf 876635) (lf 7305793436785970806798) (lf 876635) (lf 876635)) (lf 8389566565) (lf 900827138058944536)) (node (node (lf 1433647) (lf 122052099334176) (lf 1433647) (lf 1433647)) (node (lf 15101239497) (lf 6174670874) (lf 15101239497) (lf 15101239497)) (lf 115457138711704186634747966) (lf 900827140340645946))) (node (node (node (lf 4630585349) (lf 864785696119324716) (lf 4630585349) (lf 4630585349)) (node (lf 4362543129) (lf 130850474541107) (lf 4362543129) (lf 4362543129)) (node (lf 16443613413) (lf 999895880608481328) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 1482905) (lf 9371810775139363586092) (lf 1482905) (lf 1482905)) (node (lf 96718788228421268288241712) (lf 999873890375827464) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8855504637150434525356) (lf 999907977518104646) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162479)) (node (node (lf 6778429481) (lf 806241099852414990) (lf 6778429481) (lf 6778429481)) (node (lf 14966972615) (lf 1071934784022380558) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1135014319085289502)) (node (node (lf 16040452239) (lf 98418102599728) (lf 16040452239) (lf 16040452239)) (node (lf 8255152219) (lf 1062946276330831904) (lf 8255152219) (lf 8255152219)) (lf 70926889394241) (lf 131954483134528))) (node (node (node (lf 13355835527) (lf 1026930675867746376) (lf 13355835527) (lf 13355835527)) (node (lf 11585104751533025091634) (lf 891787497707880456) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504023721) (lf 108857020432444) (lf 15504023721) (lf 15504023721)) (lf 3342661)) (node (node (lf 31338296188937) (lf 9298167921729048674362) (lf 31338296188937) (lf 31338296188937)) (node (lf 55531042054213) (lf 882783596853805070) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773452463) (lf 130850474541148) (lf 140203773452463) (lf 140203773452463)) (lf 3187075)) (node (node (lf 15503581351) (lf 12012748826) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 6174277658) (lf 14430150867) (lf 14430150867)) (lf 8523833435) (lf 878297596391964716)) (node (node (lf 106114751783081) (lf 16576544828) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690001951) (lf 1071964470836232224) (lf 53332690001951) (lf 53332690001951)) (lf 3162383) (lf 1026937276360065108))) (node (node (node (lf 900812294652559497) (lf 6862963501421172195358) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11658900736126696718380) (lf 74775380885512) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1080990369708572840) (lf 129750962896956) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3490133)) (node (node (lf 34636831121435) (lf 1135039062526099552) (lf 34636831121435) (lf 34636831121435)) (node (lf 8486466157489704943750) (lf 7231916388498450808846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056437) (lf 107214867136570)) (node (node (lf 12550791341) (lf 135805658841114) (lf 12550791341) (lf 12550791341)) (node (lf 12618104422856248672326) (lf 5369200666) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 70926889492541) (lf 1026927929101942830)) (node (node (lf 434227) (lf 107764152762436) (lf 434227) (lf 434227)) (node (lf 9371954918371161194654) (lf 8590688288) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3440927) (lf 131956429316192)))) (node (node (node (node (lf 286739) (lf 783713206245113886) (lf 286739) (lf 286739)) (node (lf 1466519) (lf 130849266335795) (lf 1466519) (lf 1466519)) (node (lf 15504007331) (lf 8781532981377116962864) (lf 15504007331) (lf 15504007331)) (lf 3244337)) (node (node (lf 11879456911) (lf 7379481350381815316524) (lf 11879456911) (lf 11879456911)) (node (lf 17114325151) (lf 882780299929878536) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 8781713136357328388164) (lf 68726792478821) (lf 68726792478821)) (lf 3457381)) (node (node (lf 53328528793625) (lf 98415418245128) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794253) (lf 8707745986390446866446) (lf 1794253) (lf 1794253)) (lf 7852564533) (lf 131954482806808)) (node (node (lf 61026184060943) (lf 129750358917152) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711852185) (lf 8590589978) (lf 16711852185) (lf 16711852185)) (lf 1148555360443678910) (lf 1026927929907249210))) (node (node (node (lf 1543577607) (lf 1135001673762045996) (lf 1543577607) (lf 1543577607)) (node (lf 8120639513) (lf 7231763262812585050120) (lf 8120639513) (lf 8120639513)) (node (lf 1099008066820260036) (lf 8707863098672456384560) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178813)) (node (node (lf 1677910035) (lf 9298059827641410191404) (lf 1677910035) (lf 1677910035)) (node (lf 12953567408) (lf 999873890375925768) (lf 12953567408) (lf 12953567408)) (node (lf 1957999) (lf 130849266434128) (lf 1957999) (lf 1957999)) (lf 3359091)) (node (node (lf 10773348923201055637508) (lf 1112497969141694478) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 14966972559) (lf 1071934784022478862) (lf 14966972559) (lf 14966972559)) (lf 2089207) (lf 878304193193394216)) (node (node (lf 1450033) (lf 999895882286219312) (lf 1450033) (lf 1450033)) (node (lf 14967070931) (lf 108856349261856) (lf 14967070931) (lf 14967070931)) (lf 14167680482238421270592) (lf 954873085252239432))) (node (node (node (lf 1122313) (lf 1144024266179592264) (lf 1122313) (lf 1122313)) (node (lf 35738222026797) (lf 1062924286098096136) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711999657) (lf 108860241657916) (lf 16711999657) (lf 16711999657)) (lf 3162443)) (node (node (lf 10268893321) (lf 1080987068756918336) (lf 10268893321) (lf 10268893321)) (node (lf 8412670172896167502018) (lf 1071934784021938190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9372026984762365821102) (lf 3441021)) (node (node (lf 2751782921) (lf 98418102239258) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 8590196762) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 954870334929666092)) (node (node (lf 132503030849681) (lf 129749620326451) (lf 132503030849681) (lf 132503030849681)) (node (lf 12913288357932669026390) (lf 999907975236206624) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3293455) (lf 1135023667417153620))) (node (node (node (lf 1679505) (lf 8264916051025648255006) (lf 1679505) (lf 1679505)) (node (lf 4362592287) (lf 792708306576998408) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 8191246189211708604484) (lf 1925227) (lf 1925227)) (lf 3473751)) (node (node (lf 52229017165839) (lf 98415417704456) (lf 52229017165839) (lf 52229017165839)) (node (lf 44535120453641) (lf 8191147080333092323342) (lf 44535120453641) (lf 44535120453641)) (lf 2056439) (lf 117660831580246)) (node (node (lf 128655344124076) (lf 12012978208) (lf 128655344124076) (lf 128655344124076)) (node (lf 14967038163) (lf 8590426138) (lf 14967038163) (lf 14967038163)) (lf 114852675792889672658419772) (lf 1135014320159031342)) (node (node (lf 1482931) (lf 1062957276212330564) (lf 1482931) (lf 1482931)) (node (lf 1843297) (lf 1071986461069115424) (lf 1843297) (lf 1843297)) (lf 3244321) (lf 1035953271707844708)))) (node (node (node (node (lf 1204359) (lf 900806796556959774) (lf 1204359) (lf 1204359)) (node (lf 1368215) (lf 122052099670067) (lf 1368215) (lf 1368215)) (node (lf 6778806341) (lf 8191246178216592326704) (lf 6778806341) (lf 6778806341)) (lf 3359031)) (node (node (lf 1204243) (lf 7084387488397454164012) (lf 1204243) (lf 1204243)) (node (lf 35738222010417) (lf 882780302345797640) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441399517228) (lf 1062958370958999622) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506535)) (node (node (lf 10625756967207516225560) (lf 1062924286836965384) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1925327) (lf 891790797719519246) (lf 1925327) (lf 1925327)) (lf 16712114357) (lf 878294296917508126)) (node (node (lf 11142328850567662002214) (lf 12013535264) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711753881) (lf 1071978764487606298) (lf 16711753881) (lf 16711753881)) (lf 70927023841401) (lf 1135014320964337722))) (node (node (node (lf 2617368583) (lf 864793392700719162) (lf 2617368583) (lf 2617368583)) (node (lf 12953526441) (lf 8190993954647226564616) (lf 12953526441) (lf 12953526441)) (node (lf 13208400242012121219110) (lf 1062946277673500720) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375425)) (node (node (lf 5838659603) (lf 8264979113515059462196) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 8707863076682223829000) (lf 581699) (lf 581699)) (node (lf 69826438291503) (lf 122054381387856) (lf 69826438291503) (lf 69826438291503)) (lf 3539315)) (node (node (lf 3154452519) (lf 98415820898318) (lf 3154452519) (lf 3154452519)) (node (lf 184724396580936) (lf 999877191192526862) (lf 184724396580936) (lf 184724396580936)) (lf 1693419988264583224) (lf 963877533915988008)) (node (node (lf 35737416605737) (lf 1112518862144634928) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839492374438441861204) (lf 129749620326432) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3416479) (lf 1035937878545055816))) (node (node (node (lf 9740205152082650513412) (lf 1144037460319125600) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35738221977645) (lf 74770817482760) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711983305) (lf 130849266335804) (lf 16711983305) (lf 16711983305)) (lf 3342667)) (node (node (lf 1515673) (lf 1080987069293789256) (lf 1515673) (lf 1515673)) (node (lf 1630279) (lf 891790796242812942) (lf 1630279) (lf 1630279)) (lf 132507192107185) (lf 3441023)) (node (node (lf 10920724719606218145800) (lf 108863664209946) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295916741) (lf 96762392346650) (lf 14295916741) (lf 14295916741)) (lf 17114816699) (lf 131954482970668)) (node (node (lf 132503030833297) (lf 8590426163) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025195735) (lf 6174670880) (lf 123710025195735) (lf 123710025195735)) (lf 3490073) (lf 131955758227542))) (node (node (node (lf 1215988393071165446) (lf 9371720695450234617886) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8523341883) (lf 8781442887394336833544) (lf 8523341883) (lf 8523341883)) (node (lf 7449960547) (lf 107758314192964) (lf 7449960547) (lf 7449960547)) (lf 3195229)) (node (node (lf 52228882915343) (lf 135798813097992) (lf 52228882915343) (lf 52228882915343)) (node (lf 110514274869385) (lf 882783596854083598) (lf 110514274869385) (lf 110514274869385)) (lf 1859763) (lf 16107307075)) (node (node (lf 4094042157) (lf 135802839924768) (lf 4094042157) (lf 4094042157)) (node (lf 9076798001593970114710) (lf 999906875724562458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980590828) (lf 954870335466537012)) (node (node (lf 1482805) (lf 108863664291910) (lf 1482805) (lf 1482805)) (node (lf 70925010329681) (lf 891809487940714544) (lf 70925010329681) (lf 70925010329681)) (lf 3178789) (lf 1144039662764933220)))) (node (node (node (node (lf 1597587) (lf 810740301567524904) (lf 1597587) (lf 1597587)) (node (lf 4362543157) (lf 12013535324) (lf 4362543157) (lf 4362543157)) (node (lf 13134604257418382426180) (lf 999895880608383024) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506487)) (node (node (lf 1237139) (lf 8265006130714777223212) (lf 1237139) (lf 1237139)) (node (lf 70922862567457) (lf 8707754990291166740488) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057823917) (lf 1062958370959097926) (lf 132507057823917) (lf 132507057823917)) (lf 3244397)) (node (node (lf 1859747) (lf 1071931486091722760) (lf 1859747) (lf 1859747)) (node (lf 1053962173398220994) (lf 891790800135438350) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16443547861) (lf 1008913529518686238)) (node (node (lf 105015240155279) (lf 882803945067020336) (lf 105015240155279) (lf 105015240155279)) (node (lf 1117015867118911640) (lf 891809487940616224) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808577) (lf 963877535526600768))) (node (node (node (lf 11208302727) (lf 131954281414720) (lf 11208302727) (lf 11208302727)) (node (lf 16711622825) (lf 74768938385416) (lf 16711622825) (lf 16711622825)) (node (lf 9076870067985174806694) (lf 999906875724562492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)) (node (node (lf 14429708439) (lf 9298167918430513791028) (lf 14429708439) (lf 14429708439)) (node (lf 1630403) (lf 1062924287440945160) (lf 1630403) (lf 1630403)) (node (lf 1648386740300070958) (lf 1062971565098647644) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3449251)) (node (node (lf 15503532199) (lf 1062927585371848718) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 4026794010) (lf 5839167571) (lf 5839167571)) (lf 8523849851) (lf 131954482937896)) (node (node (lf 1369129474381430824) (lf 108863664209980) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1567320846489067604) (lf 107757508788256) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3211529) (lf 1135017070347386952))) (node (node (node (lf 756688309946753158) (lf 7379472332187444281368) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11658630518499585720364) (lf 74772964966408) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16174882985) (lf 8590688316) (lf 16174882985) (lf 16174882985)) (lf 3260753)) (node (node (lf 10404369013426299748362) (lf 1080987070099095636) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8486466157489772093634) (lf 1062927584633028622) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1007733) (lf 107212988088350)) (node (node (lf 11879653513) (lf 16576544794) (lf 11879653513) (lf 11879653513)) (node (lf 1745093) (lf 1071953475719790618) (lf 1745093) (lf 1745093)) (lf 70926889607261) (lf 878307492130979886)) (node (node (lf 132504104607889) (lf 891820490371940420) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202699612319) (lf 8590589984) (lf 140202699612319) (lf 140202699612319)) (lf 3244315) (lf 1026943873429831776))) (node (node (node (lf 96216999387271) (lf 7084324435803647606824) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953575599) (lf 74772159889416) (lf 12953575599) (lf 12953575599)) (node (lf 16846266603) (lf 107760730112068) (lf 16846266603) (lf 16846266603)) (lf 3162463)) (node (node (lf 86441664369572614550765582) (lf 882780301741817864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646789) (lf 999877188910546958) (lf 1646789) (lf 1646789)) (lf 8389599349) (lf 139651064135806)) (node (node (lf 1450157) (lf 135802974158880) (lf 1450157) (lf 1450157)) (node (lf 15101255881) (lf 108857020432410) (lf 15101255881) (lf 15101255881)) (lf 70927023726687) (lf 1116999922052169780)) (node (node (lf 93696104730989123072213014) (lf 135802974634054) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555735073) (lf 1062946276330930224) (lf 53332555735073) (lf 53332555735073)) (lf 3375401) (lf 1144040762276560998))))))
set_option maxRecDepth 524288 in
private def p24855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ace01d8cd28d6314ac6a146ad80d63532351c5290d451a9e1938d0a887314a421c44358a5210d221bc529086d0b2615a82c8859b0ad416642cb856a0b2a1b3c52b06cd0da629583688d1314ac66b45358a4a14d229bc5250a6d0dae295836a8b13149c2c445878a4e161a06fc06b01bd037603580dc85bb0adc16e40db80d6036a03dc06900f501f6034807c80ef01a403b42db856e0b6a327c3311b1118ee0208d5e8c5b18ec31646038c76180a2ecc63b0bb118d635f864e8ba71afc2e945e58c6a17922e8c6350ba1187e364861e802b1b2400a45f98d9217e2338c6890ce1199e34486668d1f1ab4347468d8d9a1ac204ec6cd01391a16366868c8c4b1b34312467f8d0a1b6a319c6850c65193635c864c8c371b1c30d45b38d8e16ca32ac6c70d4d194e363867e89cb1adc27246518d6a1392327c6b309c90c2632983088c3f1944184461d8caa0c2230dc64f061107fe30f81fe8c3318740ff45d38c3607fa2dac61903fd02762e9809c802b16d400a45b38b660052670c06919c115ee297857a99c714bc68642e7857e0b9a16fc2bf05bd1636297858c8b2b14bc2ca458f8a5e163a1a6c2c106990b4615e82d08b2714bc2c941478a62051a21fc531087d0b9615f82e485c30afc170441185861042167c2bd059d0b5615e82d485a70af416948e38652338a1bbc53306ed06a619881a88d53149447144c7857a131a341c6a90d0536f617d80609b7718fc2df4d41864e3502355c6850d5510ae211842b09f536e62bf84bc9b6f154c0b8403d807a00fc10d460783fe186c35f8607032d36d668484948b8b18d42e24db385de0ce26d8c56d0775339e0ff84e519ce18620d4c0450352021a6d7c30500c134be0b0821a8c4307fc31d86208bbb1b242ee436186b20d8427d46779a5e19da206c46d08d6103421f45738a2215ca6d6c2a30aca21026d5cc3d0aca3112668c1f119a136a63d087ad0b3a1ea233cc6790d52190a6d3c56d092d369601d805e849707c4143824a8e8f1cac3a581b50e8d368e30681c09b4310041dd4d9f83e2092a6cec40111a1366e2b3856d166136662b3856d17cd365e0fb80ac9b2b0a6c0de4d93890e05ba309c6350c2536461dd840118b11ac635884e49b03069c2438d809ae30a745ef45e98d1217a241fc83f00da228a34ec69d0d9235c26c7cd6f0cb5016e34e86c90cb5016602d800100b117060e085c10d72183a336c6bf0cd936361618489063d362e01d808d010d36260d38d6c9b0f00ec04680629b0b198c2fac6350be9120e242848309f5360e14d81149b0305cc00c808a9aff0af418082d29afb00640b94d7b848605c26bcc4e909e215e26bbc2c309f518c636486309aeb0fcc1dd4d73869e0ef22f8c6a90be135c630681bc9adf1b2433b4d6d890e133a6b5ccff077535a6243831e9acf00ec04680849acb121c0b94d63914a01b44204d618c2219826afc30d06160bec6854d5d8012015a2f0c6a90bc1356e1f3867a9ab307d40f980229aaf069c04346118d0a1842666c16101a60192351c13919990fae1ff833c87cf1a14351431587d60c541f34d218a5e0a2469045918a5e16422e3c5c70d8e16f232bc6570611355631f865a9aa71ae42e04d518b92353e364869c8da711741ce424983d20922103c20704060412368c6d30da135361d680f701b5352e2e4863f8d9218fa6a4c2170209351e33f86c70cb135162948ccc8c47035403046158da6188a2dbc5b70c2a07e2210c42109f5350e05c833f06d5042e08581f8842714bc1ed859104260dda6a0c37307c934fe14082b09a7b0a342664d39846e0a0c0ed82aa8cd314942818cd70a6e34e43344d0781fa07fc68385e683f3079c0fc4d3b8a5e15342c646658d9a1992698cd310195185e0ff85370c2e34e636986ba9a6f16dc31282468d8308b429286c08c031ab43004d35894215da699c5190ae934c62dc86c28d83055c29b86010d5a1b02085cd230d79041e0838213021534be36485ec9a5b0d840564d2b8a3a15d2694c2830561349e33786958d5a1a52357c5d5019116ee2dd86af09c9349668785d49a471b3430a4d218aae164268fc5bb0c2e07fa348c6d30d2134760648ce583fe33942ea4ce999d2335a68dc4f5043534662a684fa8baf18dc15245b98b72175a68bc1f10a5e155c27d41fb83de07ea68ac0d500c9344e1398d118a86091e0f482469a1f1b4c334457b8a9a163a2bbc57b09ce15da159c51b0af10abe1598203055d343614185909a170dcc1704d098d3e190635c864086db14ac1b64d078d7e186a171c2bf05c5341619180728c131ab43044d03863a0f8a669c085010e018c03080bf051608f46694d01833a133267fc6a90cf133f615a841b00520b2a67dc183094d33e632285fd8d0a17f267bc03919eb063c03c4cf38052054c1768cf18066015a03cc06900f133be00c815f00c533b611c82b099d70da4674c4e50cd6339e36686b08c931b1c3244ce58da6185a671c021003210ec1714ce1807201e266fc28f0a9a335266ec6c70b8d176e36385da99b7177436485c88bf71ae42fd4cd984d607a4127824699af0cfc1b44cd58a5e0f742c840a38146008a669c531027e086a668c2890aae092a667c3310115131e19182d282bb14bc2638147828e10fa0acc15d02b2086a471c5290a56238a459c26b04da22ca666c407086d) (q (ReplayFast.packedGroup 6 0x1be6de85cd0d06172c32685c91ade17742488afb1a6e33a41918c3b056a0c9462a8c5100d22ec44e089c500de01c45b383a901b6037400180090132026c12180d50c76314c1fa8e0307a6187c1dd835304ee152423884730aca1a3436a85868c7718fc1918c3b056a0c9462a8c51062201a44e089c5078218ec623861f08ea38ec0b882e9003201826f3c03900ed36f657d8ce9092201bc6f38bb118a639040158039188e03546de4de79bce2bec69b80769bcf33a42488afb007218ec623449189222d9a6bdc3a7074a009c17682db00aa02cc71d44919af617242ee8afb1a6e33a462883a901ba090c2e58d531ade17445d88a7f064630ec15a832518aa01a403780711bce314c08383f5101a195c24883ba9bcf00b41918c3b056a01a430f832518aa0c8c61d831108e2315c0b7819d1bce2fe26bdcafb14fe1b6c69bcbb101ca2d9a674cafb1bb630ec6748b67009e0ad40348bb101ca34dc62983ad18a20fd46bd85c90b9a177430f85f10d5a037408981150132152c135822701961754714c615048d35ee5d880e51a6e314c62883f5075a390401580090072386462385dd0d020bec73883d117f20d8c71982e09a6f2ec407282b500d227044e28c5107523a4462380391a6e0d3c03b8e570b92000c04d85dd0c7e35bc30f82cd01ba0ee41de854b0812100424785070d9716ec3654d37807231441d483c11762039415a80691382271403b8e570b92172c04b800f0006026404d85dd0bf218fc30f864d01ba152c12180d5015a35ec71d82e900da07dc7388bf908de34dc62a8171003233340fd84271c5138ee16482cb05b60b741a9840719d534de0bc8d369af701cc0ba80d5015a07dc095814b060a019a69bc41b026133a65b38afb00d2376c61d8a7f176200b46748c5301de39042e485cb1aa619342e685f1075a177406e86ad0132026c6bd8683056a187c2a58c5107ea0f4408a836b04d634dc3354d7b804e2ec417682dd00aa015c09c80c70c7e0ad45d889c1138a187c16482cb0a96102c28684e50c42314413583f5022933a65b38afb1bb630ec53f8ce9188e0dcc5d880e518a20ea419382bf056a01a471d86a705be006421d8c570db617242ee861f01ba11bc7468d7a9c7738ec674cbb101ca0f040168027056a01a44e089c505da1b6c2e485cb0bba18fc6a9864d00aa0b6c16e80c518a20ea472b861f0592037404d854b08160d4c6744ddb85fe376a73ac35f1ce93a666b3828b1b153a5e19781031acd3a560c7807a9d270bec359c32b00820b8c35982e09d23010415f82fb0d4d3a3e2b28401077d14d611185349d1b11c47424e8b85f21ada744c0471d0f0afc17c86a68513155c144858e9d0b060c62a4e83812606140394e8189160d5a724c0ef07ea3922212c425085a13ea73fce031c8239f62e8867c9cf7122c18f4e798d56173a73bc0e50db539d617982d09ce70c8c738c0931cdf05fc0394e4588363982697c15b1a5d036606c8e449cdb0b1c3d14e6b88e2195a701c3f51c0539a61fa8e6787460f42365c6cb0add399606181129cc7025c06d4e6188e21252316c62d09c9386607483ad01b5199e2098e1908cd194633386509c5b38b418f4e5f867e0da41aa86650cd539761908dfc9cb7188433983690d120e941dc4e598d7e036a72bc3a901ca37c406d4e5588360b32729cd1f0bfe055a728c4cf0882134a727c0d701a2086a726c0c71c9718843394e499c82044c723c5f10b990b3e21482ce9c8b033c10d4e438096086a720c0ef00ed38fe26d84a69c7b0dbc1a64e3b85f2311a71cc02d00a938de0b68171027a38d614281ac887b10f41724e3386520c9c62b8c53031e38c2208c11f082138c607b807a9c5f09fc1554d578662355a716c47f08fb11f427d4e2b85ba061c21884cc9c5314742554e2788fe11f41ab4e25834e05ca711c61f0d01388628885749c3f049402b4e1d8302129a705c3211c15334e23d832909aa334a70dc481030205b270cc43105b9385e07b80769c2b060c0394e138662359a35bc3290d6d384624081811bf1165614485570b29108621384209c1f0c2c18b84a69c1b05bc6fa808a9c1710a41694e0989b612a21aec47b09aa129a06fc09701bd0d5e1ab835d09f5381e1968d209c0b0ea406f4e0387460ee2700c125059537fe1428d9e9bfb0d7c1804dfb8a3615d26fcc32109b610a42534df78aee20ba6bec46f08e2315c19881a7063e021c6be8df58ab2092a6f9ccdd00ed37c62f085cd00ed37be0a581ba9bdb159424d4deb802e01826f4cd2109a5379e1968153004e33cc02b8c4705d20dcc6f2c43b05bd378e20982f5098d372e269843105ba372a6f0c2d305a20d5c28f842309f5377e03c8ddd8b9e18440dd4ddb86be0b426ecc18700f10c0618082d09baf01040114dd586e60b7a6ddcdbb0595374e20d84949ba3054c0dd4dcf82fe34126e6c02d19e9372e21d8c469b931a343494dc7833602226e2c32b008e061c0454dc38752037236cc62d0db1370624b8307077536fe007812e9a87176c1d48d4301b536261d1861e9b03174c36b4d5f8746186a6a6c5db0752037c6a1c0110c353436272862d048d342e2438cd78652334e21d84cc8db700b403b46cd805a01e2364c32b008e022a363c0f70d5a1afe0048076897b11c40c784bc8d730be417146b788760b8a35ac3311b01) (ReplayFast.packedGroup 6 0x31ec0a581dd039207440af8a931e722c3c64884030676196466e8f3d8db63cee0728b789e7301cc18580870112320c015804701c231c41778db30cb619742ee8d5300ae000c78d8b789e6f0ea407280dc9e6b0ff46484f3381ca04542f58cdd00f53cc600480da9e5f011c35b4f2d865e0212795c32b0cc21964355865307a60f3c070836301160b9c0c38431097d3ca61f8833a9d0b0c3c7424f2783d209d43104f2582723c8e20384389e4303bc44946d781da1b6a2c4c6d70b1138ae01c8cdd0c9238ac03c419b811e01cc185819a9e3f05fc19280729e3b0a6c0e04f1b8752036a180c32306013c661fa83a31b613c5e02d84949e2b009c17882c89da300ec0468e999b163a647684f13880e11d46e48d4487cb192466e803905b601dc1b183e49e2300cc16e4f0f857e0bcc3534f0d84420322785c0b90d1110f6025843c9c87012472142358a2e08d40fd4f0986460b4244ec89d058e2282783c6c50a6d3c160168e7b9cf60152781ce3306753c0601982ed00a93bfe036889e9dfb00740564efb83be0aba77cc33f06a93bde0e5816c99cf101c6734ef5808e0cac1704de586523792779c5370d0a1af2778c125024e099a777c2f1066d22660e982ae912f03dc36d489587ba0a3c2c94893805a398c02b48919122229444a824d11312246448889704aa224a448c25104b22242776c0271b763bae178802700a93ba632c83389dcf196419d46c78bb633743634e298a8609d471486ba9dcb355419c45358a0a14d2771c5310a5e1322770c0251dbf00b402b4edd837a314c6704cdb9c62336c356403d807a019276dc4710c353b66070836307a90f9607083e49daf011c3534ed587520eea769c03905b93b460308063027a0362767ccff077d1ace2bf83d285b700e416d42f785ee1aca766c1831d9712040b84ec98cf20ef2763c3bb1d8b179433e4ec385d60faa760c48f07753afe01982da81eb009c15a83a900d6196c32c865d0c7e187c66e8d53059211cc23a807700aa015c1a983510d1a03cc07a822b026e16d275ecd5505913a0e1928e829d770cc46c54eb980a21b0275bc0231ab2050410d454f8a9e154418f4eb585e6382a759c27b0b0d3ac617e80410d6d3abe17583369d5b141429b4eab84fa367a2bdc28d098a15ea754c4c10b253a9e19a8d47079d3a9619c8e3300f13a8e23d84a89d4315342c84d75874635d232bc06901ee0eb432b80769d3f0fc419a4e9d9b7a36ca23ec3fd06690d361a6847c9d3711bc2ae84a89d2f186c34d84969af700cc1d18d7a9d1b0a342bd4e85863a129a73dcdfd066d398e6f985bc895b33fc1db447d895a129c2a7847c9cab10a41ae4e4b9be6196271dc3ff01ca388c19b4e338ba2198a712c61b0cb1388e32c8cdd0db5383607280769bfb17143314dcb802a027604e85b49b7b193432e4daf8cc20ce26a5c3a90c3d315e32e833498ab392c1b44c5399ba182a628c3231bf930ee23d84ce8caf174432b4bb1804e0bb436d8d4b059529fe29081fa9387121c712487b8596191432385fd0b8a04bc069c00b00ad01be03789c30656011c15f80d314fe3154192818309020c7c43d82e905c20b8c1b883b30aa212ac5b3c441095121ee0378a7f18aa0c940c1807313860cac0238481057e0c7c7068081176231445b380d318a603a41fa82f9080a21ea53fcbb100de270c1958c5116ce0ea453f8c3b056a011c0698c5301d20fd403582f90d6e0b8462b836308e22fe671183d094ff0c8c73a89c380de270c62a832517f229fc6d2c08d1c29311e06a8dae97f3270c62a832518a236946238bb101a6314c1fa8b67075201bc01382ed03061204039808f17f233cc2df863f1ade0b2c1dd8413138f157425549c58aa6367a4e1c06f138a29fc01d808d13860ba431149c39b4a270c20d802902ea01bc62880d318a62d9c5d880e907ea0ea403582cb0c8a18f41f385db0c92194c6a18e4501b60f4c2378c57001215f419881a71b95270e03789c514fe31446d28c47056e2d9c1d4806b138e066c6c58bf9034e315c0bc89c2938b31446d28c47056e2d9c1d4806b00de271419889c718ae05fc2388bf90c3616f467949c78616271c03949c5938a369636a8c3a9b2310a46bec2ff098d33e617f8afb8826131a4e3cc5101a6314c15b8b67176203a41d4806b00de0c5c198808318ae05bc23882430cae179406e40d395f63a440378afb011a034c62a8165864a3852069cc5102ca30ec62382b700de2bec1978d8b16ce0ea403580d302ea069c62b89c388e218ec72240d3938e270c0378afb1d2e0cbc6b381011b16023401d8073061a33e410d80d31a5e017a0b2c06f15f602346828e85188e0adc0b24cf98076050409e80a31b490596628806f15f602346828323057a0cbc6b380e11b1600ec5b383a900d635f40b28657004617947314afb80de3a2457d4ce999f204ba0cdc08f02fe066a57dcc4715f633a462a4d378b8a015a674c3250daa30ec53f82ed004e31445b383a900de2ec40c1848100e6023c5fc8cf30b7e18fc6b782cb082612ac2ae8d9095f71b5461d8a7f00de0cbc4e2cc4705da009c57d817f138a2fe257dc06f15f62fe4047819b833601cc0438311003205b257dcc4705da009c4e2ccf3083636ea4e0c3b11cf510961d883af08491b561918dda8c770f9c30e449187620c7a038c0291ca9))) (q (ReplayFast.packedGroup 6 0xdc427d431786160c5c2554e458a6602fc10d4e3f84623d5271ec44703c535561658d551d3d33a60148ce89bc30bfc6f04d4d80d635326a1c06b1a8538c61788eec9b6b140429b4d4784620ab269ec2231d5931a61d78e3c891336d416542d586460b52208c48908212506130894098c70c5c2544c5f867231666aa82ca989f172c03c496580822592622c2a30379300e13f81ac9777104c71f4b6f88e212ea513c3a307e212d47948d4707a5288632d8f46941f0fcc35946a7857e1a9a4eac1ed03d238124dccd3d0991259617d8d148bc70ff419d4261941e26e40f481e7132627544b28a1d05363cdc2f1863304c215a45134a0f941e2dbc016891b1d06288450e81e9132627544b283ff0ada0ea47638f3696df07b44c98a1d1cae2592582c0331dd52a261778f10909f05e4722481781b20192009c81700260c14544481798b22dbc4278b05102e03945dd484f909e004c544803b0c45205e0098a89109e311440b807518be300c6274c5f9d22041a601c0391dd201da427cbbb00de213c1ff8c5e909f004c544806f011a2c145b78bbb01ca024c6018c45066e196466e865300ee01ec0158039031e313c6348e910652318c17083ad109d31165b78013151201bc7b88093011a300c5dd8b051c6231446224e3180262a241758c4f00823a4435b8f6d18c631a40c78f031c613dc603780131512314462282eb189e3dbe0208c469edb004c54483f91d22318a7b5c2eb19f9004e0098bba9e1f01bc6bbc2f118cf3b9467e4c5785e20cdc32d89dd8c7e33f24edc4d107a527661b982f91bc9275e0238e8a8d9700b4720448f87460eea1a4c2c11aed004e62c8c5f07fe004c62282f1004e0ad44eb89db06920d4c1a883370cb619646b7863f0596276424783a916dd123e1dd861b091e10242a086ca93b301ac5b7458b877611bc4e3434985e23c54017c64118ad004e191806f00260bbc73a8c4e80272dbc5dd8c5f0692196466e80131b22319c03789d713b60ffc73b8b05011e300c0bc802e86930ce403740139a0a05fc0128013189e01bc30e8c0280273c3c2638dcf18063c242098d0502ea3644633834918d23984009869b065633746e68b0486933c3c78483291b9e341415e83231ad2317c1a484871806054c012806f098e147c209817513ba27642118f2f09f62c142aa89c10b163944631812f16de061c0078cda9e1f0bcc682806f189e05fc6018d8d804a18760a982a080273644633802502a6004c19189dd13b23632009c47102f20e847308b6f0d3e0f9c03585fb0c3a004c0974e81808e3c3a6c6c2bd063e36347404d01890e13646804f6986420b527b3c1831a093d96240816c9c47388c1f54ce999d20b2a2c5c02d0bee17f466e86611b9a01e47948c69030e318c194858b1ca13d8e0ba816c9c270fe419b4d3785da0b6a36cc0ef07ea0e8c709450f9a6e191a268c2770a92091c36c85868997134418b84ca83f3143c0fc4f61878e3c2a7afc05102ad3d7628581f89eb708c40fdc51d03f53d6614685929eaf00d401b85d29eab0a041564f5399ca032a7a6c6f100453d0611d8d289c273d041e8423d847a086a629c07b03a3314c0de404599062f1463d8f4d1e8e0ffc33185f516f207445498045181a3d4c07080e51c262c3a7a9cd8318813aee0d38eba9ea306ec11281bc9e9f05dc6ca4f4d808a1372779cef3083d3d2e35e85369e73011c0114f3582ee3c720e8c1d116f137766e6818f1bb937a66f48d649dd3337477441d19e722c3c0228c0d1e6a37346478c7b0db603dc64481d102a600941508c7106e6379279acc8319ba196463d8f3506753d1e1ff833a81bf090c06f4f3983a200940228c0d02a6320c5e28c7b07fe0a8463882bf0656011c17083631e72196432986a719120e8c1e880e916f13ce615f8c7b1e521a9c64442a180660bbc150484f86c60f420e8cf4b03a10a8679c8db28527054c79f41d185d200940228c0d02a631ec19e865d1aa6015c01982f918e100be0128153067a196c330865d0bf218446a981c11e3a015c1508293001600bc018812b025e16d428785b6833f121c2694045909e01141748c7b03a23d1c63882ef152602440cf4f4798f60afc02282e9109e011c3538c8906560b8c2188f4b09b2323c648857f06763cae02386611e561aac18384b8909f31ec5878f4715263d2c4274dd5864e3752427c84f06753d2e63d8c9107fa320a427c02d0cb233744274f498082018a7a3c04505d207440498dc69e7b0d8c173404598f60ce40228a930cb233745e2819b1e7a2c3a022c30500893d1606181189e870c440b84f3b87fa15a423e8ed79b1e0eea712c31b004527c67128334833705fc0cd404598f62f140228339011e2c3c32c8cdd13e1398e15f8ed6908b00d40758076808b2f140228c7b108a100c6484dc781aa019a425ce6300a9011663d81d107de0cf432c8cdd008a2c3c4258bc5161e27c60498f3d1525212e1f7833d0cb233744258a93005a213e03b8f3b1789212e1f7833d0cb233745e2806300563cec03b419f8076018a022cc83011e10141978c7b178a0fbc19e86630bea196c6b784d9192227bc4f8884f008a03845bc83a9022a166c1dd4045810a02240218045039a067c10d883b0a76167c425484f909e22546e34f418d0e174403b41d183a22f1279fc02d06723ce66fe805683a3) (q (ReplayFast.packedGroup 6 0xf4a208c0e9075a0f4a1aac33f069e26d44d889b3136e0f0402c868909ba19ac232868d0a7214f420884fa852b384c7438c2e814300c45d38a750142275c60c40a181423bbc2018c36814300cc2578027136a26c432d86610cb2197431f867f0c92354c78a82cb1d7e3c445828057083a105c19f80b30d4604e406386930d2e1a643488c370cca1a3433886210d76100c14a83550abe0da42c185370b5900c663380310d6a028419c49cf82a6009c15040a18cba354c6798bd10656009c0a98057000e00ac33086110cb20ad45f18e8b1d0e0be45f78be905c20fc41d18d5f06c63a9c25a81bb02ee2eda02cc0a118d100c635a8c670672009c32d86610cb2197433186110ca6354c2fa8f5302a6016402b80070062031406380270c7e0b2c20b81531e2a143479a8e890656011c16b82b518c20fe466789cf13a631746cb82f906a20e8c6c4847905c213941b1862101e20f427a9c65d1aa619843088cf302a63cd46264d9798ca33241fc890517310dd61ba8d82999f3a2c62646b58d6a319c531491780d63e6a489c3f114c11ad66338913122e1ad455e83390cc2198c30885f515620ffc542829b1e6a3d3c6c1811902a205340c680b11ea51ad619c80290cb6198c318863f0bea0b241a78ab107fe069c54281770536360c08c80e101861ad46678243002e365c12f4ef982a2038c0654651867e194477c4fa982f63e9e2b68fa588e2125a7d1c17b0ada37027d0c68d0d261a8a7cfc6910d7614da0cfc3310a5e14c40d3819e9f3b15f42694f9b87523b6a7c9c1f503de02b27c4c3ff184d3e0e19783051da13e0619c8f799ac206ea6e2c4b107a5367605d821a9b2b00ec48349f982f63652488c305102d241e1828d14920b03a46c1448988e212221bac1bd061303846e2409f813e24440d5830912160bb44fc430985e20bac48341ab86560dd204fcc47013e0c243228611120a06ac7c18d9d1b4f0f9c20d8179154a37b45564d9d85da2f2c0bc81531f2529ce0bd8da6920b311c04f83090c7a194c32285fd07ce0ba4023832b05c20d8c4828bdb1d0e32cc5c580e9075a32b41fa83d0920b0ba40238f2f056a241461184711d0e307c7bc8b56920b0ba40238f2f0bb63a1c4278bdd155632d40138153083605e4097800f1c322e3204fc3090c82197417882eb188e241404f833b08062a8a48ec3a90771241662382f10612190432e864507ce0ba4023832b05c23cbc4828a631d0e3dc455b4905808e241452a8e871ee229ca482c0471d0e213c7c4430986122414488890905da27dc48ac2bf008e3562488c2e900760234311490585d20bc41758d9d122a23e447a89051e5e011c743891d1f0224426cec4f709da0b1401d8d9d13fa02346ac842f08361bca6cec03b0c9f0afc6ac43098612193c6238f831b3a0bb45e58c9303560bb40a9841b02f2326c7ccc2a31f1a37b26cecf830356297420d817914922a941d4806f053615b47cc8aa514ba2ab42bb82af1b393e661f783bb155a19ec1f38dec9d2f11c474b4f83992e0bb45544d0d8cf60f9c24d41ab94de0bb460941038356040c6674aa185460fec08a464f86120ad417882eb0c9e343404f8a9f148e3e0c5508a9b1f2f01ac1d48f471f0b3b6c32c4f8394da0cbc0d384871f06333c044801900da05b27c1c0e115360ffc53e8f471b7f36146c14d0d8c9e0cbc7c1464f85d60bc418482e9056a311c04f8a9f14da2a741fc8f710cb2198c32985f5148e01ac07483ad1ef20f441e98edb08de0d8c2be8aa10c9e0cc40d384d3154611241518071022e0d3c061839a988f023453bc03b188d0c260238a771f0a3a1c19582e9008e0b841b18f2f056a0c246108a0719722f6c5058cb3171601ac07483ad195a0fd45fc83d108ee11e434086871ade17742fa83b91b86360c08a835106a609ac686430986560ba402382e106c63cbc15a8dbf1742307c611847116ae01ac07483ad06121a0c1e883fb18493e561f384989b7f0ba47978dbf196a2a9c5ec815302f2213c35286131f2707047c8c29b00dd3e3e07483ad07a136fe19582e9008e0b8c2188f2f1b7e11c415a884f0d3619547bc84b90afe2e3a7c6cf8d038136fe0bc841b1556054c0138bdd171a03a46578dbf093615b40374dbf8d361a7c2ed85fb1b7e3c6a7c6cd4f0c193e2e31285b497f30e8c1fa8bf89ef301ac7bc4a7786560ba402382e308623cbc1788f851f1629dc52a8e8714e60fe47b88f2b0afe29e27c5c2f106560ba402382e308623cbc7c58a63157a3a1c55b83f91ee23cac2bf8abe9f17011c7438f2f008e0cac1708f891f16298442783e70cc20cec2018aba9f173e0442783e70cc23ca452f4f819ee23e0432d4f8986c6299455c83f91ee2196c32c8d4f0ca63e1c18383d101d229427c3c41b02f212527c2c32b1f070ba47684f819a9e213a78bcf171ee119de1fa8f190cee360a7bfc4011c3b0a7c08a430f861e0c7425443758a6214cc02382e682030ea41d18a4c81a3299c1fe8a5e8183120470e409f85e20bac52d4043808604041ba809f01a203027bec3f107fa2fb27bdc53105cd318e1858c6298b331647094f79875a186a7bbc3a907462e227bac3ad01d20372661c3f90806330a7b9c2eb06713bb62ae8eec9bff05c46ff816c9ee30fe419d4f6d805e0b22776c48109553bae187831d09553b1e201833a9d5b) (ReplayFast.packedGroup 6 0x22ec4b089571d8631444a948118416083c08280e509ea13b40f981f103de07d442680930dbe204c4088023005601dc66e86591e8e15e440d89c8909b0394461890f07fe0ea442685eb0cea044c1dc80c3069e3e4a461c0e50db6337432c88bd11861ae450f48c385e21b544f348bd81ca1b6c45cccdd0cb23d1a40dc255103522be465864e909b33742ed86be8d470ffc013892107d63c1432d80c30c7e1a8c7c9483981ca254a41ac64f116e23e44c28839124e25cc41a88f505e2123427a84ed041a083c0f881ef12de15e42b6884d1ab2013417c88c3117a094c03688ae909b07c40f787810f2e094c036875a9073249c4b9883511ea0bc424684f509da0834107898512de15e42b686fd109a356417c804c906b123427a81f103de024c45c8985056625bc2b68839106a094c0bf882e924f0af46ac802b124608340f9820f03e2314402682f31e12131c4c2834f082605fc0b8892708de124c34d86a119ba33fc03b83bf077a03841f783f1074235044c449278aca265a47cc98d119707cc0f881811d95231e6b783b8917f15741dd48b78336193a42ac56d10a906860d0833108f6135c266485b880a0e62327c85b057e35644b5885b117623e432789ad116e0fbc0158047124e390466e86591dde1b544cf48bb857e07cc0fa8dd690b7268442d82ef05d623e44cf835f1171216e4d3864f135a22ec4b58e9f0cb635bc2ee899b091e09547ba894e8c9f22ec45b83ef12d6269c45f88f90c9e268417783eb0cb6198c6b785f51336253c1d483b907760d3c12c8f451f25193e4b588bf11f2269c3278047124e025442d8e2301ca253a42dc9bb134e13d427682e905e237544cf843b1c1626cc2b884dd10b5230601d8fbe917f269c45b896b09ea13b41058201056226ec74888b913420e1c1af899f05d6266c2ba829f0ad2232a45dc20b04020ac44b589a7137613d427681ef133615d414f8569117522e606a8f928c47010431148b7917225ac27a84ed04160804154899b134e0ffc45b81650af122e64b58eff080626ea45bc1f103de22e445b88c7049a22fa45bc1f103de094412c88b6917307c40f788b9118209544684eff9336082c10082a912d607c40f789bb053e22e446082531dfd3f2e10282110559001e003800d1db50c265b7830907a13f2665b83f519613f1e7d283e70cc236ca7e2c9170cb1389e2b4829f0b5d37160748dc49bf30bb463343e987d20de41f6446580660bac32d86590cba18fc3248d5305962a2402b84130862052c23242cf859e389c6fc42cf86420bfc1674fc38aba3bc26c0c3a914e90a6614c8d809f831a6c7304fbf857a35627dec06101523c227ddc749024e1d527dcc05b1cc1289618383d29447288c512821a99870ffc6614fb7880232aa68dc4ef1a351afe07286bf1e353ed659a8eb116313ade75b814504353ece4ec8ab29f6336dc6ff4faf896616d41d3861a9d0b136c7424fad830212a27d5c5691ae924be496892f09f53e6e73b86d70139347613c8d1c9f0b15a41df4e85882603021a6ce8506993d860728f1a805f00bc1654f5388062ad2707c4db1c1d1ace1d680f70d650b8621882e09b8f3b4c16d8de719c204ec6a28d271ec129de1828dc68123024453b4f498a6214b42354ecf8032241a762c15f12c9079626c819d03c93af636d810f066d35b60ce8d6c90530be44144267853e099a753cea719360bb45564ea785d60bc45514e9783e207cc0b94e678ace3e926d7cb6f0d5636ba2afc41b0abd37262b28fa49b4f30d45184da19d8a0ef26cbc04105c9212e016884a9abb3e1419c485b8aca216a1dbc307076d342617c884899d7104c62f436f88360dba667c5471b9131a675e8338986f0bf47a44c35865210ec68044998836126253ac5651b41282e29385290971123e1fa848e90af134442b49d3854604621d5c4790756186a4dbc14b120d26d62018ca29363122c0b646b988060cf235ac1f103e63592351c34f1e291a5e31e8cfc8d270d8c0708e668ccb05ec2b6849a8bdf1a8c34b85b90191170e33985d90191120e24189b88b0b02cc72f40b786561ae204fc4871bd100c604f8c47006202dc6108ba119fa106c322864307ce33fc60e806f02fa15b424c830707761004612455f8596342424c40b78abe02dc0698bda816f157c05b80d3004e32cc0a98cad00de2e2c1fa80e9120a17b42f785dd1aa6357478d40b78abe034c05b4583856a19246bd861a81a7009c67e841b02f2054c3238ce90b8a034a05bc55f17b632b45c58585197202dc32385c519e6160a05bc3a900d6282c50383c1004e0ad416582c9082e3a2464b8cf30b7e16f430d85dd0c9211e475f85b5016e02e478d45b586a60d4467545ad8ce20da22c2c15313ae325c67985c30c223cd403745839d12325a2afc55f0c8a2aa46d38a6e8abf33f4554443382f615b474b43598506164a02cc35900b10dbe2b3849a86ab054c02b4031988e027c633803085c3061c26542958cba36ca078cecf0c8502861b784fa806300c45d380a11832011c14a832b008e19643298e8705f230bc17083f906c63e3c5ae40a1806202845d38a751b6630d40198027136a26c432d86590cba35bc31f86490ca6354c78a82cb1d7e3c4458280570826107420b80b3067e10c421980c702960d5461783f9185235ec5ff83bb0ac61a342da80f10b0a)))) (q (q (ReplayFast.packedGroup 6 0x12040b7412d804a014a002c133000a04b22afc5591bfd15265ca80ef159913c667e84f10c860c1c6b544f18052157a212c4e709e210ba084c3dd02110a9e15e84251c5900be612802f05d20a9c61989d10a9100be0178c24939b23f41f5402f93de273457a8bab185a0ffc5b083a91412306c761865b1ade0eec2ae806b056a187c2378031064a0594036808d095629e42098027005d28261538c33139a3a2457a49cd985a2eac1f5865b0cb2177466e86bf16c103d619c80f51d4918de6f38e331d5d0d6e1ad89cc854f2eac6168c2507e20a9c57a83c1080a18dc5b049fd86c600ac36c463781de0f0436381070bd619d440c8115091e01b4437825b00250a9e31b8c1b054e206c60842a7984a18dc60d8c2d122a29e45d583f11dde196c32c86631ade17742fa8b610ca60e8c1534915811a2452153c2a7091d27ce76d8ee68c6f18dc4f7c6d5182118de31b8c2493cf05940184637985a0fc417586371d3e196c32c86631ade177432985f51756123c1538b608c6f0e8c6164549909a3042153c0e91eea0f4c089811504ee094411382a70c6e18542a4496192c20c8c196849093bf3ee419d49d38066253a4e8c2f114f20bac4e84491857a12446f04961862225824e8ce91183527364e0842a910f08cc0fd453582a6221a282c505021614d24e5ce131c6639024e4ce411c663dc24e1c02502a633c248ac9151d2526fe1ff8f7c8a9309dc2a442f791820bda05bc047016d26060fa8980937707d450449b388323c4a4b9c97300dd22d645a8f5911d126b6513807a934f22e467b497392e61b54620497392e62eda4c4ccdd0c92371a4b9c9a7150a25cc5b589ad131203944cd49ad87fe31724d3cbb710422c044d38c5d07d6196c32c85dd19ba1afc5b549a785d631344d38ec517fd269e1758c4d1d220b3c7588c6510422c045db89a181de3dc47198e94933700b47258eee9313066c580497397fe01bc0188293160125ae0348cdd0c3600347204953856e3b6a167c2cf12a62bfc046896b02ca31824b5c2cf12a62bfc246882112e5254e5da8c5b00de3d1c32d86590bba337435f8b6891fb196c47e8658859f01bc5418953059e2bfc0478bb517fa25ac4c48c4b0066316c1f5865d1aa60d560128354932f060c255498d859619e41dd498980de0b3c57f8953176a316c1ff896b011e2ff40098405055e0a8c17c88c892d725ac6308a8300de0bbc1788c4b1d6a30fa42ac5e701f90b3e42a8bb5150625ac6308185059e01bc5b48e3b18b5215603a8989187e25ac630818310a926265fe8a8300de0a4e178802705252616047803092f7054c770496b92d625ce36a8c3e92d73c3c5414963867237f471c4961890a37824a9ca8312a60c94630806f064630fc1788c6700dd255e0138d530c82380476f42cf80de27344e582f1059e30fa4a9c95317fa3c7c4ab4089866202224abca8318c23c3c6ed8c3e92a72a0c0378ddb187e0bc470a80d318c1253e1778e7a927b39846a88cf6926f0a8c009492f85da38aa496c15f14ed02266ab8487034e006400d831f011237d46b2492b898a0a342c74929850a05c2493c1c7046e38ba490c41305a9243e0cd803091fb177466e86be91f70ffc7a3865b1ade353c7d148f9822a094424748f581ca379a477c0b11e4e3c1a475c529080e3e8205ecc63099d021605d80bd010922de0d38cd2915f021c14580848a9315241234855812a3412423c40113a521060fa89e2907b3a745444839808e0cac17140db8bba036a41bc2f9087611aa419c1531f01208e17883391c663732410c0910061207e2408e968d6b061c35a481383e607c44e1464f9b0a0452232c02708c913e60ba82b383e607c476541f5902207d445d86d5056613e44b989ef13be193c4958839007201dc4de85cf0c2227e40f981f1030e063c6b289f28c9f25cc0d7820b040200ec046864f1ab113e60fa88bb056606bc27b84f509da13e40188813127a1a8c497481389ee13b436a82b303ea22ec40f842f035e00c4105820103e607c441a82a910420bac01c8c6713a2208c6b28187102520864fe89bf08360a6c036883c903f07d445d897b131a1a8e1758c668c9f0aa44de829b0dd107d632782b3035e07d441a464f85661b5441b864f035e082c10082a9041a058c0ba81831066054c0f881ef103e208412686a2906726f46bb89d08c9f06bc1058201055208340b184f709da07bc47a88fb02ee0a6c413864f106620f4251842e906f01b415981af012a07d64088201041a0acc0d781630daa07cc0fa803113de23f40bc8153004a1cac1508f3913bd203e036880e906b083410581f303e205ac0b88487035920ce0f881ef106620dc12a8840904708341058201041e288c49e818f10273d3c305861119ba198403c8f47126d20460f981f11d991a8e43f806d1045193e411812710650ace32788b7106a22bc351881102be024c27b84f909da13d4762892f127a0c1403382b3125610bc175841b108d0ace049893d09ea0c041c58937056624a41ff885490231a8c49e88eb10220bc4177892b103624b2408c20d03e6083c0fa83390cb618fc67e892b057a23e401146a390221a8c45d895712c6204c32d863f1ed639cc4a946a390222584408820d041e23bc3518953057a356447cc81b0099230e174884d86be3c2240dc3231ce91a8e17886a29027) (q (ReplayFast.packedGroup 6 0x1605a8b3d0a6a2d0c0028a3f004a054c1508b44800b2d1419a83231afe104c29a8b43016a2cf44a289490786023419c8ac10cb6198432c80391a9e17e43088cdd0c923a9424a8de705b63b4c0c5818908e602e421b86990c420544002821f03810f0e05a8b3d06062d3c1578b3f053a20ea19ac3231afe104c1818f090a6a2d0c15b894b128e24cc560808d1b0e00ec5a2845500c23b4473087b906fa0cbc34d83e71db623545a4866107860cd2499c535168600e405a8b3d031e3a945a2453585ea131c2098535147e3ac45a28b4d1243398402d83388a6b0bd426380b5167a00940a98921169a14d46ee8ac08a6b02d459e8839088e110429a4835816a2cf40158047106a2b02490c41305ea3cbc5608edf0b7e2d1c6a78ded169d232e79f8ea50672258c0a781550cb2337403b860784f202c430345878c7a28244658e2a816b25144a48b450da228fc0cd817f158201a40168b470b0e2d2c2408e1109b60c945a084a709520ad401382f108263ec471882cb023618f4323864119ba16cc2e2865d00ee01e405a8edf1d3e09e4115814f1a0d161e36a858691970cb45a446d182be024c53b45879aee2d022a2c6d10a8a16ec23b85869123140c19f868c8af30a2c6ce44f987620f8a066c0b3019913de059833f06d6349406544f382be30da0f9c34f1241041608281f307c113b61768f10820b07d403783e1033607d40be841b03e213dc276848d085e26041f0820b041e24cc082895b01ca05fc4384485805a195a0f9c8cb137507c61f081f509ea13b40f981f103de232c0bf8dcf137605ac0e5857900de05f444841d1890a13e40e8817509e6137227cc4f903a1121646581f5137607440be806e83a312140cd81d091831104229883883a312140bf848503a2024c0f981f11e8601ca0e8c1d1090a05fc24281f303e234140e7816a83a307d40e8848503e607c426d89331212278c4dd802d08e2106c24a869b19ba05fc6ec816a9177061c0b941d183a222160fa8a109027165c3d64485890a07d44d181d11422204c0a58933031e377c0168039121222ec4fb448583ea268c0e8881309ea082c100881f090a00ec6ac898108ba163c50a82b105461eb43a587a9110712842cb87aa903f083410081628b130bc479f4547909e001e238869b0caa282c352861319ba063c25e8cf500f606f47a88271000e0f2c7ab85470b1114fe2388a0b19ba063c25e8cf500f606f47a8853f04e2001c1e58f570b11204e1f0881303a2083410581f51422054c4848a031b2a06b4499881f13c6397418188bb137624cc4fb84c7082624f240fc8830836207c4dd488383a2284440f8069056a26ec2388e610d36186c1d4895a910300e441ac18f1bbd204e0e884dd03ea28544d1820b040207c40f782b3055601bc250829d1102220c12a88848d6b0a74151896e8d3b1bfc2c8c59f0df513ce4098834890b208446089e283a307d440981d1121213644d189330d6a00b40a98dde8857159c14e869d0935074626a84d903a22084460884083a307441f0c1f51345074675881f303e235940c381f513ee2854499806f19c20a740e8437780b60cea05fc3e1051e02fc2c884f306ed0d1e17a8de50622121416882d3068e10aa5cdc2f1004e049479f442d84f202c468f42a7885a0a9a5b5c2f112c52da60168e3096c30ff42008bbe96a30c442458de0933b2e944ce8ba29603156c1a44aff8d762a1257ac27f03960ac2572c27f039a0ac2542c22d0a6d09ce1398246817b11ec05e4a8380623032534ca69023a05140b54a69823a38940b84a27861a0c6c2554a1f80de29ec1778c38933b0fd41f88ba093330c94252440f881e0be421f48b9917236ac4b948b98ad2159c64146cf863600840b944f182fa15b427846238aa63aaa302c6250c090bde04682f68b0705845cd43b9922e3f020b0cbfb00de0584572858317ea00c41dc81648b07058457283ff077234140ba832305fe364426389730826277c45c456f860600ec7de416182c20ba42b7416182c229a401688af16a105862c18bf5077203540338deb02c20d7c6be8a7f0159160e2c186cf17ed160e1ff83b90b063bbc1f58a6905d2188a2c1c65b0cb2177466e86bf16a10ee62c1899917ee0bec4cc83b917ed26662c1806f011a2b945cd8bfb143e2fd4367c2eb0adf27345a843b98b062e6c0378bfb00821adc6008e91059e28842c18b9b011a2b940778bfb074601bc03483ff143e2fd415a899d133235bc6c483b9077611e42388477144e0d4c1a8863500f61b3c2e68b510ade1a0c3594a7980d217b42f58d8919ba26b250fcc510b05253e2b28d748b0701bc5fd8a69143e2fd42c18bf705e2253c5cd809507fe0fac7448ef50cb20b3c1b186531f1e2d42511c0310129287e426894f85f20bfc5fb858317e922e60448c008b87009c17680331d5e253c32d86590cba18fc3248d5305923afc02b8351016608ac2e183688b0701bc53482ed004e00cc4ce899917362fec76183ff0cb6196432e894f1ade18fc32486531aa6031416482cb1e223afc6bd805706a60d442038b5100d6160c1dd854111d637142da48af81ca22e403b423d82f237420d4c0ef1d290216198803b0352018403188af010a08f2504c63d0c823374324865d1bce0b6c1e3833693df06746c949d1880200ba09ec13d0359190e0c18e548267) (ReplayFast.packedGroup 6 0x3a0c04781ab18ea2f2454b8b1305de321c71d8b7c83570cd401780871e3e023c0c28e83057e070c0d58b1f147a009c2c386410cba3b0c59841ab866a00bc0438e83030a3c7c04781c3057e3a9c0d58aa3004e161c31e86470c8233742e2865d0db638e40878eee83570cd401780871d06061478f808f038606ac2c38027156a294c47e8ec283570afc753803913960c64189863d0c8e19040d58cdd0b8a197455d8de71d5e043c5824587866a00bc0438e83030a0afc753831b061a161a0e1c2bf1d4e0c6c1868a671246009c0e1858797760b2a0e1c2bf17aa0c641898a0903562fb2043c335005e070c049808706360af401082bf0dce161c63a8a9716260bbc01989ce8b0f1d2419a802f0386024c3738013010e0c6c010816d030e05f455f858716751d2619a802f03861b9c18d802102da073c3ab46e7866a05fc01742538dce1d2c12987728dcf093c126874883870cd45a14087861a006c189808f010e01cc0e181670dd21b9c00982510aee1bf24e7c16d030e3a9219ac2bd169e2f245a38b4b057a2d3c5e482bf17aa00847b9865919ba0cd457189cf0856299a4e7c2bf169e2f5415e89cf17910cd601c833500f12eae37286f3024e1b825a7c1af055e004c14d86e900da2d360bb874a9697319c5f84b4991fa3d1a5a3c2bd057e2f541758bc8968b221c05642959aa60a525a1c02f061a39ba02fc14b0186017a153c321054d2d061fe8f84967f391c6c14b3d9dd233da57dcf09098e0d3c2098d0d07791dbe1d48da11b8515ce2a685728edb1dbc2d2876c958308bc6988ac0821302ec14781089583140c29b48dd816209bc68f48899112237446dc1d5055d22265608888838f09fc0e382b0911322c444488dd08a2049446d4ac188ba237251fc0b31e19285629581ff0ce20db2508c22f1b69280e1108f5c93ef14a409d842c93c700a4634410b821634f24d1c45300c926361038d3e930323f419d497b84da04dc1128e52873311ec26a84c881430e7c1cc8539014125be2008f8492c70ff41bb8dec91cb239447385a5119d256e26a8ea292973374238861b001a33d24a3c5330a620b7a491c92306360c34010894702fe3bdc0394947855e248e56c892312b60af456a80290596190432e82bf1ee62b5a491c2bd15aa248c20d8adf128e136c5718ad1053a2b4a4a3c2bd15aa106c56f841312460c6c18684a715a62b8c14e818515a11416111850492470af456a82bf15ae252c3cd87a71246114c3d1492392462b7c15e841b15a9248e4b1874b12462b44492c17715a5248e4a3896306360c3416180210582249449184db094e109c6db84fa92c7251c4a4c4a10f4d251e5698ae3128e15a456d494795a6251c0bf894892b70af456a82bf15ae252e1758ad892931d6c4a4817d15bd252618d830d1c11251e5718ad315a20abc14e87aa90f7009c43d41a3823a068c7b249458306120419881a71eca05bc00c8021011637d4321493d85de0faa359c4a9094e1574209898c8c570fec35945e98bd218aa2a0c29d02ee06f225fc57f1b7212fc1838431079e0d8c6cb44098a0e150420484e4926701dc71983ea91ab35bc30f8e9b077507960bf81e49177010417e8064916f023c78f484d82f2160a41dc17902a6377241ac8bf09551ee67d884a88c871204192831e8b8f05dc4b940db81b617222c4c0290b1106ae175863d0c820f9432e83ef1d5d02d649281ab12fd001605a8b3d000a05dc59f458785e200b44ab8c4e8a6b05040d644ad804e36ec76f4335830e00d60c18f64800b2d140028b4b006a2d3405a8b3d066a2d0c6698eb51d62061c5a08a3f05e212b4560802d12f6171c03c44ad806a2d3400288b716950cd60028b4b064a00d45a683350c862d0219ac0b5167a00a419a8ac1106a187451f433585d600a40028b4b064a00d45a6847b09aa0cd4165841303060d7219ac2eb0b0d00d60028b4b016a2cf419a8153147e39745a084ad1582063c01a8b4300722d1403c84399c663dca01acb4505ae12b456080b5167a0cd40a98a3f029a054401a8e91169100d605a8b3d031e25144a485350676198432c86110d5633740de80791d2a09bc01a86210d322d3c2bf8db9097e11dc21c44ad800a2d2c05a8b3d066a054c2158a3e866b00145a58335147e2d142568b43016a2cf441d8ac1031e06ec30886610f7120ee19a8a3f106b00142158b4a8f730cec7488b490a6b0fdc5a744ad816a2cf44408ac108570c946d24335804a2d1419a82a116850cd65a280b5167a37745608025000a2d2c1928eb516820bc419c865b0cc218fc30882cb0376104c0c38183090204cc36484ab03170a1c4e24005816a2cf44a58947000a0ba40c58a3f02a60cd45a082bd0646131c2098b4505de2d0c6f08b4708562d344ef883507e23a1c5a4442b891602d459e8f2f0d6e238c1948d69158200ac2ac88bb1bbd0f0e1d18ded0aca0fcc25686a0866b062c51f800505e22d120c5c00505d22d140c58b4d1d622d0c175884d1681062e5a2800505d202d459e8945031602345608007109e398457d8b40800f063c34d86a507ce001c32a86130cc212f40de85a10675062e05a8b3d168a0014246818b16820bac427803116861a945608c370c26063c6f7418b800a0ba405a8b3d128a131c2098b3f031615bc560418b9cc2063c2158006800b00145a08c671689))) (q (ReplayFast.packedGroup 6 0x1cdc10881090e4a09bc3a48227021a02c435485d301fe130426289cf02761db207fc135010e1d2416182bf087e273c09d81390eda28241468f5903920f040d6807501fe17a41234211810e1d2416182bf0a5214ac4e787d9098210fc1ed82110b251aa604385a502121c94128826f0c4e3442084c0870e6e13e41488749051e2ffc1ee8ea9098a273c3b6828f07ba021c2d282750f2a2ffc26288b3057e02fc75486a90fb2042404385a5027609440f48711044e02cc2e986271a252d361478cd4937b0e54032499f82ce021c3f487c508a2252616387de91b7059c22c845d11731fc416387ca9107141c3d687ab0b321e82342c6850f4d1fa640185a70fcd1cbe3978da88e6f1cdc2d2859f10151e46297854d03a20d223c5c7e70b522002397c72f0fda167c3f4472f8b5216844044685900a16843f344278eb201b437d41678e5e109c0b386850f55059e15e808702ce22e2397c2bd010e059c45c86850e5e021c403859f1016109c3a4831b00421e2c3c8816c90270b0c15e8123024a1e043fa8521085d1e4618d80211256155c0b8478b80da1bf239ec1d70df91cbe34282350e5e1e040b38b4d0d1f0b0c15e868e8e5f1174401471788a2200a347c513085d1a2e09487808d0b059c2bb44c3900220142cb8802884f107c0b38087057a15dc45c8802883f3bec1ccc30d11b601ca13ac3dd1a4108260ea831b004207340b641fd95ea05b20b3c16704120aba0b3c30d02ce0e643d38087063600840b881fd1f6212aa0fec2c30582114424e84270f521eac68b881282cf1a2c38b823509860e6404387ab0f52168c3d084ff03fa08b429286850f46220c3a4848d02ce051c14684c50f0a1e942c98bfd03d204e420383db0e32107c3cf82750d1e02e430c44c38732021c34582351802220a0a3c2c3057e130c0a3471787322522345c3990ee60e640fe8685024e1e8a342c399093e1e9a2e2cfbb024604943bd44578f36171422b87488c8f17143a484570f75171622984511245070e0e187be8a0f141c40585a10fd5141e2d3859b0fd913e65db88070b521faa1ccc209010e0af45fa8209010e0af45b041fd8412021c15e831317f6141c0fe86470a5a144411a868b07120dec1c68841069230942a685c509f20e64342873887330af4189845d089e0e643978c43059e15fc402468b846a14b438b8511057a1a2c22e8461089e1cf41a4854d100a1eec3fc85a105b21f9c1c087d68e7b267c14e89bc8e5f093438b87870f220b643c5468b803e1a1439c839501591a162d0873f0af61d12323c1fd0a0e2fec04382c3057e191c342857b02ba0a342318ea10782200411485a90fce337c1ed87230fae02e433483870f951a1632381fd0a0e2fec246808705860afc34284d50942051c34587410fe61d6409488870efd1a2e114859f0fee1ffc28084071de51a1618d830d094e3044400464783fa141c043849d0c8e141c2c7c4a3084e0c6c16180210582345c0b841fd8a0e2fec2c7808706360c3416087310e7a1cbc0fe852f0af6153425382b3084107f63d4848d0f5a1e9c2ce849d08be11343d087a30f361e942808407083e1a2c34286910d7a140429b81fd045e3c8c38282d907061e7a39ec58f1292141a39bc8090b36201a283c50703062df238bc2bd057e301414e8c388a0f2fec2c7848d010e0b0c15f87310e8628245a785a702ba1cfc39c873d09aa116c22888951eb21ccc39d871707820f6c28384070e6e107c16c80b90d16343c1b64bfb8b1e2fec398831b004205b40b98c1b09421cfa60dc08719a22d3a5fdc31b004205cc60d8bfb184b154c7104c1b863600840b9816d0b1e021c60d8cd111071ea43d688830f4d306e18d802102da021c6008c11101220042cd84a1100d30462d2859f101612844024c0186360084668817297ff021c5db85a50b3622544044bfd810e1eac3d485970b461eb444a87a097f70c6c186845d08b212925fbcb6117eb2fd41518bac96c30a7414f8b9c8b1f082418d80210b1e08dc5b04b7d86360c342548455144d1cbe18d830d08ba1164253458f8b1e1cfc250849d0e561cec7ad81290e59163e10480870e861cfc26a8b7d0e82165c2d187450e720a0c2c788950aae1c5c3978d2904621cb412a8e291a792df6104823b16f92eee39f82370f4d2ede2d285a70fd12ed638885a50e092df618d802116c338bc155827d02e52d3e3a1859b0e892d363fa81270e852d1e297854d06912d0e3de87bf0b2e1f023b6c76d0ebd28265048742939f273c3fe4a098e6216943a049cf8ff616943d249238f361ef42d287be8b0f2014400859f0f4d082626d80870b0e082410a852d0a5e2014400859f055a1e9a3a5cb6118ee100c5e04749900620042d287a68dcf1b9c3f3458789b60c6c18685871f591b9e40185a31001161e15e88410b0d191e402859f100117163bc85a10f05161e2c3831b004206040b8458789b60c3416085530842030219ac8050b36200a0e1c0510e2504fe01482ca811f04fc21f40878b0e01b40e18087011e0cd42c38985165232ec15f8c9b063600840498ea702fe05b40c38ce113ba17222c3c30d00e605fc0438bdf005e0abc7c886e8866b0cd426d8335030a0c6c18680210f710cd60c181c3805e021c5ef8013055e0a6c5a641ab9cda1e72047c087057a31fa043c2bd057e0cd401780871e3e) (q (ReplayFast.packedGroup 6 0x345c3c28161014e1c120b0c0870e9211545048161017e1ea41168525057a23bc38c8bfd09aa109207fc0bf0f4e059c228845b01561e8c07f879c84eb1e9c22887a308ba049c39841c585e22a6a028c0bf010e15f402884c3038a165c3d480870b2e09be13782ae832b0c6c010823115ca06540b9426f83be1bea0e2c08700a215f426180bf0f560abc0ef86fc83870c6c18c821504fa2c020abc28107d101462be815700a207bc0e24051810e070c13783890f96059c3be838107220e543eb87bb0e1e22e4110845908861cfc3fc805105b213da137c8030b321f9a0e1c45b08a209bc3fa857d02ce0c6400d8313057e1efc16387cf04ea112422e838f06f61fac3fe874300ca070c3ed83e3078a0b6454e426f88a207440ab857d010e166413787df038a0e541c4801f015909be22d80870b3215f4293831900360c4c15f826f04e609d43e2838f06f61c2c22e87d307c6112439c806501661f84028822b05b204e47928903153a1a642c0862084eb07440ab857d038a0e243bb812708ba1cd2139c7b307121eba137c1d102ae15f40b382c708ba1ccc0e2821f824e1dd20e2c52d06360c6428b81b38692156c0cac27d1a8d055e2be80bf02ce021c44183890f4e1e7422883910f4603fe163879a817f059c0438291017e15f42cd88830e6e0cd41c8838908a21efc066c7cf058e1fd205fc0bf1016021c0668291100e08a407f87f50a02055c7cf811082af02fc4058087019a13e41488807045203fc3fa815712460dfc3ed85010a4a225414487270f2e09bc0f480b90c2e021c3a4816108be28220abc80702ce021c16387cf1b6a1aec36286911a1e044444a872705121e5c0ab83790fb5055e29280b91e4e04d604382c3057e04d421f89cf02760b643b6836d07823d62088c749095e1314260876d139e04ec6a240ff82ae021c14880cd017e202c3a48441139e13e4403822901fe0444504816112460a34262892b0b2622542ab83c107b61c9c3cb87db04de07a416c80b91429055e0438291019a02fc40587490882273c403822901fe044450481611246059c3b681b503661d6c0e28157043e12bc0ca421f8c061b142ff8691086e138429b41c5857e0bc417686fd03ae304a0d9c1b504520afc0d9815705e20bb440984db182506ce11485ff0c061854362853705860b0426f84fd19b2345c3cb4195893e1cf426e41618e9204e409b89cf028e1db2088c08708aa1d2207fc0cd010e0a442298748819b02fc38b80bf02ce021c3fa80cd01fe1fa2066c0bf0fea059c06687eb01ff0e443df82c707121f3a066c0bf101611243fe87f502ce0b0c160845d08b61d0c3df82c70f9e0e3c28a87131a2e04443cb81390a5209ac0f4838f0e26089c028837b0fb602cc67280cc817f021c2d380ff017e1fa422887df08ba1ce422d87b3133e049c0558778817f02fc07f8167071206540d98391028e07241c0828d098a24ac44a85930a7a155c1e0839508ba07140b0826f044a1cd43e487090f86087c3c44225858e1cec3f7870d0faa1e3c10fc225027202cc16c81e91429071639987af0f6a1c1c3d887870f6e089409c8509016614ac19f81e904d6339a0d9c19502ce22e40e24195810e0a4416182c108b2144c221839508a20cd43e5873f0e1e1fe41c08d17044a14a409c87d70f260cfc05981e904d607fc338836b05b2191a05fc0ff010e059c0ca80bf0712087c0d98335072211440e441b382ce0c6c189838104ea22545a6853d072a0e440d9844308a213320d9c4af03661eec39987af0f6a1ec43c384c10a120cfc0f4826d91d61eda0d9c8b9098209b416387670e761fbc38687d503661e3a136c7630e6a1f2438487c30f1206ce0da852900a202cc0d9421f8722117446d87ba83931f043fb82c70fa102fe04385a7057e141c3f48765017e1f4c22e80870fd21ce41128137036a1124228845b0fc21f7c3d9899f05b20e3c791870b0d32180c7af419581fe021c2d381950fd21d9438f845d0e7206d404387e90a0e0b0c160844908b61f843d98529133e0e3c28a870b1a2e02c4028878d036707a44bd419581fe072422e80ff071207240ca84510722059c224821f0f8e1d9c39087b50e761fbc1c081b3044a04dc3ea80b9067e0b641b583950cde1c343008f5e843f087c1638210843f04943994211824a1cd20e4c0ff010e0b0c16083350ed61c8c1c4838104da1f2c3eb852b03921fc422c85130e7e0e5468b8225026e06d43878793021a07a412888dd0bad07260b382c7038b0e443dd419581fe0e4400d83130116071422e8194838b1d3403686ea832b0e240b381950dda0b1c22886f2832b0e440b3819503ae065e22883890eaa0b1c3a74195803626f404a41618e420b1c38d41098f6e113439940ff810e169414887490e6e03fc3ca85571256109c18d80211ec503fe0848087052216942a1825103922ed407f821f014e1dfa07fc087032e13e40f4824305221cdc108872504de1d240ca8f5907b61f6405c82730eb2071412386270ba603fc151816084e70c6c010817502e106560cb81e90e4a09bc14882c3057e1db437d806d0eb206cc13986270c5218943048639054a065409a813b087e273a0cac5d301d606520cbc72504de1cdc1488749095e130426289cf0eda04ec37d806d0eb206cc1398605032d0726128854303d20a4404385a509f2) (ReplayFast.packedGroup 6 0x1efc11580b30a560cfc2888b4709f61f0429e85530f0e07a413b841f0f36088c0e781d70ec21d3409b8f8b19b1088e05387bf0a5a074416182c10a2213ec2a98787044612843a681b7049e160a111c0a70f7e14b40e882c30582144427d85530f0e07a429e84510f6a1374257844904d90426084845d0f79042605d81dd014e1efc10987b502120abc3cd41098a02029c3df80870296042405d81dd03a208a42cf85370f821aec2bd8b470d221d8428e813b0eea351409484af0e9a128426e42138a3208b20fcc2130f9902ee37c825d044607e437686f903a202ec28d8b47055a1a74043425594b60bac52e42238712088a109c7bd058e1fca0fcc34f02ce07e412e8213072a0a0412a421383f20974152838104260a041a782ad02ce021c37981c9058e167c3de421384ba02ec16082bf0a9a084a140c2ad010e164437c80bb0a320a02152c1f9069e1be412e8223073507e6156825d07220dfc1c981f9044e08a438841f9817607e415285190de50a9615686f9010e0a942cf84530fe50a9637c81d101762d1c22987f684eb146428e877a83f31be40e880bb03f21bec13a8321168d09d604382ad0b3e1bfa0fcc6fb0a1a0ab437c8087017614dc35e86c31a4616e409481f9053e09d469a875084eb1be405d8a3f1a6a1c020f7c1ef0a3a13ea138c5a9010d097612e808684d709c41358798845b0b0c15e822c84bb097415286e904ea1bc219ac78b0f4d0a9605d8511054a1bc2190c51d0dc90ab612e86e8854b097437480bb0b421be4140c7910dfd09d62d486fa84df14445a3425d87321be2123c51b168d08e61768aa6845b1274217422382ce11441c8825484130bb4104421b80622bca104c2eb14dd023e16182bf011d079e11782270f51076e2a1826b04a2091a05fc0bf014e1eaa028c0a700a2202a0eac3c70fb907360138f008287050c20741c7864239520e1c1051081029e2ae80a682c307b47cd415d88e226ca07fcf49081902ee37e80a781fe021c0b080a70dce02ec0ef80210036007c37d85a31e99029e0ae80ff00a2029c0e182ae814f029c0ae80ff055e34e40ea81df0dc21b8c22981250de5070e0ef86fe82bb014440280ff05060ab40e180ff047208c4387877d1a7a1af46918a0304ba1d5c44c86f882930c6c010815c814f029c0a481c382c220020aec1d302d9052607f8051014e201414180bf09fe1eec05d81af055a0b0c15f823917761c3c75c813702721dac0ae87f881770abc07f40a782c203fc028816703a2029c11b81db1a7211340e382b110121ffc3b8828104fa070c29284ff02761ca43cc84550392148c3c1822311de0cd2053c16101fe082405380bb03ce0aba05dc0bb0dd6077c44c8d290e9a08c413a40bb88820a0c29781d102ce008400d81cd04720e0c5728d29029206bc0ef821b01761bec27f838b022208b46878afe845b1b0417686ef0dbe1ac437641cd888209bc27f81cd026e0abc0d781df1d721b720e6c4ff055e06bc0e687030ed204e475c40a781fe01440538771039a0aba053c0510412021c0b08b430e8a029c3c1880909fe03fc0b38137054a08e411682b103aa048c3ae422d845a1494140827d0e521e641c187dd150a02e479386c4854b1d1409b801b0e2a019475c81af03621bfc3ae849f1445029e0288161101213fc0e880ff0462148457281c30ee20ac409b81af014e3ae438a420983a2058407f805102ce021c104880903921fdc5a1874509fe0a945728771026e049c3c185230716070c38a82b1035e3ae219ac38b0e290a963fb87450462049c3c142098412006c07f82a5047201940b383351132289c5114335854a08c45d54209841203fa152cd2903aa077c37086f3024a1b8a148c5c50e761cb4094872a84eb048c3ba42558de61bac16386ec82c3058407f8051100a08ec13a41b392921f120b0c0ff00a2007c12a81b303ee0a44444839702c10a4611d8d2903be116c37541b381fe08ec148845b0365095607f823b05d2095414881b388a2074429680ff00a2059c18d831903921e0c28a81b2852303fc13ac2830559095607f823b08a2014422e8255024e1fdc694812303aa1d5212ac7451a52079e0ef86e0822304dc09c876881ff02fc07f877304ea04420b0c38d0159044604380bf0f52168c3d08111080904d607b8004822302fc04387a90b461e8407f87730446142c0f380510f5a0f041ed83dd0f3e1c6405c81610f0a09540888705026a248c152868905210a9605f87a9044616dc3354291870e1e7209ac0bf0f52079c11181610f0a04d433886c31a7904d605f87a901721494043874900a21eb41b682d90f4a23bc260813482c302e405f87a90a4a021c3a480510f5a0b0c16085571a2e0a2449584af09821db44e78279027618640ff86950ce2351434487a30a3e1e72088c0bf00a21eb404387a90b461e841ed879f07ba1c6405c83c101fe1dcc111838b0cd21e7207fc0bf010e03fc3d484ff0b461e8405f808700a21eb4055879d02c2248c1bf879f0522139c2908b4d0f461c6405c80bf0f52021c3a480510f5a117c504822d0a6e19a435d83c10d2204442c642918f52248c1bf879f0a4a1d240f7852f05860b041a48d170a7a1e140f4845708be112c3d18a09139e101c11688911e95058605f80ab0f3a02fc0f780510f5a14bc0b382c305820b1c3d185210692))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c4b08bcf07862f520a4c1f501a60bc45de832312fe37846c88bd1173e054c17484c70826122c0bc8bcd1bba277c56b83f1179e0cbc24840d3973e054c012811117a2034c5de8f3f15ae006c5cf8bd102f225fc0fa832319f2048c1988129834e121c094831e828f13ac1d9412986460bfc6f084c70aaa3942091c92117a504462408025064a060c6c88bbd0672317c32d84131ade12ac2ae8bd5179a0ff4085ced5000904260f581ed0b6504167678f6481ff082460982f114d9033671981a8817f08cc53f40bb91b20d6446440ab844e237435740a985de270a053c17d1099023e23880070929006e0b3801b011e02fa043ceaf1b7a0b7202ec465066d00860138b6a803f00e436c401b8036008400f808f00ba021a047c149055d02065278ab114c6273451c405d8d0a116c397401f80360e4400f80210176021c69a88990b0d007e0108087003602ec1c8801f01560c64189837f080a0fb471f805d0b0e0f042bb839307de0c1422f844b09b602540fd8081043a023c2c180a7022202a414f87a90e0a1e7c28186c1018a19a2054c2bf174229545d185c3173d029e3a280a90e81023e3a3808f014e1d14054c59f0e61029e0db81b10ebd023e3d481b70e81007e00d8393003e0e1c056405d8fa21f342cf879c804300842bb4051872602b2010c30d004206bc26d810504560302010c01b011e117c230805d00420e4c028405d8036023c05d805d103e091a047c52f0a9a04a405d858f00da0a42028c087066a0a0c6764021803e14bc2a681290159006e00d80bb014e008402880bf1e82077c4014021803602ec18d80210152023c11d81fc811f02a400d851106360c34066808f0a9a087c2538570811f006c04380cd01fe1174224808e81ff03fc00d408f819a02a4084801b0a22023c29682c30582119c0e884fb0aa6048c0d5810b04d6065c1c084050782089410887c68247033405480ab05210336054808f010e006c22881230d0a0e2406641238a222d1c1598572819b007c11a80ac8153006c05d8899019a02a42518576819b021c1c48dfb0a9a34d434240a99a6a0652047c01b02120e3c066808f0152128c25088b8815302ec02880bf03a63d02047c0cd00360c6c186808f0a22144c255408f8246033400d824102120c6c1868395070a023c054831906260afc5a38f55055e0f8c0ea8e83028e0bac1788a9c828f08e464a4123819a006c1c78087017e14441ca82b3168e042c2288684819b006c1c78147019a055c09140cd80360e3c053852d02120b0c16080a909f61a3c28880cc82af006c084821f0d1e22e20a3c01b071e029c08484f509ce048c5a3868f0199048e00d8395071e1a3c085c087021202ec0e481b30b42075c45c40ff8d0a0e240ca408f89561144254401b821602ec043808f0b0e006c0ec82ae8037042c047801b010e02ec2c3831b06260afc15781cb1ca23f2c07f40a98402082c111408f8036042c10980508037042c04780a90216023c043858703a2048c0fc851b0582042400d838b06f208b41a782c3080a055c2348531028e13ec2a986ce82af0c6418983ed01c2161c15f855d017611340ee81e7012a0bc4176803119262dfc250876f110e094c037408f82160c6c189841f08da023c49384ce8037042c0ab801b01531cbc043401b824602a400d806502be0aba0abc04f045a048c084810b0632006c18983790716333468a815f049e113404381e70562055c20241e7845e08a440487110fb21fec0f380b305b2101c06585d50d22343c21a857f06d908a628082290b3e14dc3ee82310e2908be3d4879f0e0a02cc1178d311421093e00d8ccd021602ec18d8313011e133c57a8587010d08b608587f3045a021a118c6c3016616e4065422d8fee167c3d1841f0fe1075611687ed03aa1ca2116c22d0e3e0f1438e422d87920f343e941f982160142091c109032a042c0e481f90176048c0ebcefb0355048e2cf8086811f11b404784628217048c08581d708da02ec05f822d05060764158422d817e08dc23641ef83de0bb41758aa883df2a7c1788c9683af15346fd81230216065645c810882530b0c16081ee8247042c091822b0402082c08281af02520aac3d34129824608ac08286b5010d048e0538803021702ec0e8810b03be029c094822b02461e041188d288247074411580bb1132029c3ad8d3902461d0a094c10b014e02ec44c81290eb61fd40ca868a825302ec0858899063600842bd816c8217074408480bb017e15ec5a38247045613f428e81f9035608a408587770f8e1d8c094874f03ae128426e84af09821f2409d8f9f1a89042e084822d045213f4163810b04e908b628e822d058e1ddc12b8d350e9d08b613a82571a6a1d52115c519168d087e0e8824e82131eec0e8821f021208ac116824f84de02fa116c109043e1e6c3d982710f7908ae3cd87b30f821684043421f821208ac0a4821f050633b43dd81d1168e146c288839e843f04243d987c10f76021c2ce87bd08ba114411a87b5043e1cca0a4c0bb0396052405d410982121eea115c0a70f7d088e08281af05610426084873304461ef405d8087014e1efc10987b5045a08ac25084dd08d213043e0859f11321e6a115c73304561ed2116c0bb03ae08ae092874c84471ccc05d81d107de0b0c160852d072a11441c08273014e1c1c3da87b10a1a) (q (ReplayFast.packedGroup 6 0x35bc6a783bd0776262424d412995aa1a8c56f410b979a2f043518be280cb00f4044809502162ef45d78177060a00a423d83250306256c1ae8fb10826035408d801900ca052c443812f1dfa17f41a786450599042e04a810b025204f600d818300720adc192800503ea13541ae8413027a25dc0a08bc3065a190c4e08157875e10820a0c3a900d60fc470b88d50b9104f6175802918bd04a656a82eb08f60c940c1892512b60d747d88413023600644db8ce882172f04079c2eb064a060c0148ceb06b900f60028089012a00f462880f2820b3ea40bd800681e703cc5cf8ba917462e745d382b71f8a3dca079c06b011203cc5e98bbd175e2f345e882b5075210ca079c06b056e042c0ab83a901e610cc5e280fd15bd03ce5e386a317dd00f604480951cba001401e8ba3019f160c052c3a9005e028e2f1856907fa3b5a01ec089007a2f4c5d78bcd15ae063c5ea85e31ac2150201ec0890216006c04481570902060c0fa8193014a03840678643066603cc0c3803d050a0a340b88019020a00e409480790b963374326865905b60cdc1b183ef062900f600d8481035a04f410c8205028200fc7d880a318c60c5c229803c81e702240c980050752060c03581f5006a04cc00c811d023e334421f81a104fa06c40798129167a264c4ca80d5060a217c44d88ab111e04ec05541b1856e2b8456a810505d63dcc32d861f060a12d445841a19b3e27142778c63062e11542298816819f064c24081ab0032033c0c38105007204a4752410595aa3dcc3308611136e06ea067c4810356047c00c801d0326001409985591b3e085410180cf01ee04a40828a7f03f63baa094c2eb178e26dc440410583ea2cf45f583af01aa34b427d40cf95aa0bac01489e318be0d3c209810501aa2d1477540a5803612040c181290c86033c0c580a5040609fc14288690362219a052c01b031606b410b8219040a050475b82a91f620294434887504b221920c5c28b1a9206b2067c183006a04cc0d08019023a062c1258287040e318c18b8d1b08aa033c4d141298902060c09481a1035604740b48c03035a219c434820303630944126887503f621920d5c55f02e106860c18005006a04cc431811d023e090c668843f1b8621dc43985e1096e17346f38ae082af055c5694193924a05dc0abcbb901fa2eb20a4cdf11b8504a62408df5026605c4145853482172f0456d8be501fb10e467b4089833603f40858323011202e407e810b011a006c47b8323066207d4094410b81fa3aec08580b913ce2962085c0fd0172023452c8945006103f60858c5101f904461d183f1077503f608580fd017229940888a5a821703f42468031177a2e745e38bc1056e001423889170d3629cc5d640fd821602e407e81650ade298a07ec0fd085620845e240fd8172296c53180fd14b1042e05c808d14ca296c0858a63130a2964088ca5f00360c8c15b88f703ea044419c8f2905d229842638f09065e0d6a088c659122e0012085c0b9011a296c07e8d9114b103f62408183064a00a41758f7318be196c2098d6f0956157452f80d10215034e24087b8817302e40ab80d303561b5401282ef01fa059c56a40fd895e0bbc6fc80fc8173055c0a480d305de06ac0c9811106723f1c41e85291b3202e20c9c2ef02fa044419c883d0a5202e65d9896d01722b4a088c1af05de264c4ca811115c103f64ba8971178203f419b874b179102e6034802505de0adc32d865919ba19246708de715123afc15081910966064c05c81550c3e357c0db40fd80d2009401982ef056e196c32c865d19ba19246a98ce11bce2a2475f8057027609e405c81550ba618842f38699086e102c30f8d89075203f20cbc3fd1791055e0698149004a00cc17781f5107a36cc15084310cb219740a5814f02aa354c02a81b109b2055c0cb899117c6258417f8f0908d60e244df88d6832f06140e3415789b212bc17786491d7e02cc66e814b0862055c5e28185064a06844ad847b15aa33840cb8e2b030e15341968ce303c506c61778db30cb2192475f80330cba354c02a80b319ba196c41e8529056e06c40cd8e1115be262c5f18bef00d233846f384b30326362430f81b78ba60ea442a41b185de36cc32c86491d7e00cc32e8d5300aa02cc66e865b107a14a415082b7033606dc0d881c9064a136c060841318be25c456a806919c212cc0c9861f1b1207fc1d285ac8393262c56f80c919c2379c21685d4836f2f045f18c5f03670c9474241b182ae2f1a0d5c19b0291065e0198cdd0c9201e41708a88832b0eac328414981a6052436a82ef004a36345ce8ba702cf106c62f41578bde317a0a4cd9101a60524012861d173905260698149004a0c9417782b71ee60a8462f89e3107a196c32c865d02a605540938413024a107420b83510a5218c431f86491aa625a475f8d7b039a02cc2c180c90306120400285d5095601ac2dd855d04ca152c30f4149804a18745d140d381a61b545de4111805a009446540d382922f4408884af01a606bc4be897905e2106c67e863d19ba066c56b802d095a2da403b8079029e055430341498222034c26c8025064a11ec0c284a7038e104c5de812385e2317a088c11105e2230c5de411182222f446338bbd19f2048c0be8bae81a7034c1788bbd05d22e7c4bf81f51b22131c7848bd108260d3c5e681790292) (ReplayFast.packedGroup 6 0xd3c1b1814b024a0484209834d03ce025c1c88753002903ce0428e8301e5079e32d86590c7e192433382ca81e703cc042413f8cb618fc09f40f3807a079c0cd8d91151e2c2c17780f30cb2337447a8b7483cf136c7b982eb0cb618fc0f341fd804e0bac32d86590cba18fc3248d531e2a0b2c75f8b05083a16120f3c029026f0b2c20980bb864a120467d40b3853624da042c0b3017600f407183051cba135423d81f5010a04dc0f38ae703fa160a0ffce491cfe0d8c1a780c310b507f65a9802f11ea03940f5ce471efd079e09b81f5060a135423d80851cba079c26a8177053607aa0fcc5ed030623520f5c2af107d079e57b8b4916c504de0fa830509aa11ec0428e5d03c62c2c60481371879078e2018c86826f2dd447a80e5167d049e49e8dfd015102ee05980bb007a049c7a38136838f178c01741379cba32146048c47161633dc0c785cf0c223d3c61e41279cba196c32c85dd19ba049c09b842b15ce1afc5a9413799ba177472e842b026e269c0a6caf7158e0ea40518b12826f2c4435f8b7a824f196466e8c85181233dc2158b0a817702cc01e8d91024e0ffc19d803d1b22049c1ff865b0cc2196432e8d6f0cfe19246a980bb14d60bbc01980251d7e015c02a8155018a160c0178b611f5615a45a086690b6102ee32e8d53007a07d405d80a9029a19746a9865b1ade0ffc19280a90902060c09b84a91522157424740bb8cba354c01e80bb0152053654a89a7145d02ee330867f0cb635bc01e83ff064a07d405d82ef152a2a5c1518183026e2a442bf85af0ad2287a05dc65d1aa6198433f865b1ade0ffc19281f501522a5454b82a30902060c09b8a91080a15fc05d85af08a6271a09bc48112020cbc0c9814107420ebc2108834824f302454782ef0152354c32e80f38d72321a059c0f3016503f61758039139600a432d86590c7e337432482cb0592211416d841d1cbd02161988ee3011a0212071c945019702540b240b3805200f4059814d05d63b0c32d863f05960b2407182eb1d86196c31f82cb082e104c1ff82b70196049c21580fc824f0bac761865b0c7e0b2432c864919ba0adc03489cd0072272c4228ce11da60b6c08489511f5d03f61928d6f15860ea40ca83bb08de060c4e340cb81fa104c76186630bea1984308865b0c6235bc1ff804f05d60c14623813702ee0a6c6c18f351e9e04640a58151024e02c468a825f019600ac0f485d513ee021a09bc325158a0ea424081831069038e76180e316be311c47e8af281c70d4476186630bea1984308865b026e10ac07141379d8619643248cdd05d600e44e5893319c23b4c0e382da81c7250431883ff056e2c0c4a18acf0536360c79a8f4f032a039c0718151026e3bc43108408829b02cc0a6803d05d60ce4175865b0cc21964318863f0c22337416581e316b2311c47a8aec83c703f42158413064a2bf4240818305363cd47e184aa829b00f40598c47165e053431b8403198d05360728b92816700a401e80b305d63b0c32d863f05920b2c0f1835106a6105c76186630bea198435586110cb618c46b7814d014b160c0528a40829b05340c1832508260ffc0f3817705363cd46c18ef10232054409380b10aba158c065825f095617640f4846f141613920f3ca4309020ea441a414d87fe247c48d8a8705363cd47a78d83023205440a6842d0162175406541e385d600f4761865b0c7e0b2c150803d1d86049c092865d1aa633cc209865b0c620c942c18481030612ac2ae8267005d06560358d4a81673dcc32e8d5303c6060c1928f730cc2184432d863105d6317c20980b314e20a6c79a8eed1de102ce1758c5f082e3dcc32e8d530cb21924634850d056e33cc75f81cd135226946158b59016601ac0ca8e5e83c7160c6798a8083bf0cb40c941dd832e0eca00dc01b0c8506de00d8d58832f006c2a74193803627020a0c01b063d008e00d8022827b196479440b99b92016c2f1408f937e2f9a01ec0b90079022666884d91ad900f6047803d125a0222094cf3b17e5042e7e28338811f023c0858b9f177a064c5e6410b811e042c00281b7032e06dc1d482eb1e762d2a05ccc510111023e01e8164811300f404480b91456296c52f813d1b9e34140ba808f1ece298c52b8a5514ca23dc0fa814105d204a41d181e2828315b453281e70282196c1838d4f14e504f65158a5914be1a8c531808f027a2992047c1dd14b234140ba808f14aa3c7c0ef8a62811f23cc67b8cdd0cb20ce417484c7082610a40478a6283bb03f452a86a31e3e298a01ec03d012602e452d81dd14c61a8c36a8a5883cf23dc0fa8e9f03c7258453041df94ae15b4238817d092e0f9c33085e314cd077601e8e11064a00f404980b914b6296417584db018200a467541d9831e3a920ebc56707ee0ddc24d41d59ac20cea0e9c007109d07466338ade83930a7444f41c79e1606246938d44836f2eb43518972836305e404741a19c663a7a01ec089012a314401e412982f615b457d403d800a00f45cf8ba30b062e741d482eb1e7600ba032ced7066d00f601e808900ca042c0948bbd03272f445d7817b0836258c5ea4129825200140c98bad032f2f142b681a1032e0cea0d0c3a90cb635bc0cb83ba8283050419c4193800a0bac1d48c6712e600a417584af1ee6278c62f865b0cb226246b783bb0ad22fc20a0c65b0cb2))) (q (ReplayFast.packedGroup 6 0x10e01d8907008634ba10bc2a308020452050c5751bf613a4050421381ee0522104c0e50291051e0cb81470ae9080e037805f1ae22e820ccc19901b907fe6b7848e83fb009c28782ca83cb0ea46d840a988fe02a206dc0db1bcd007e01c83c1003d04f66af813c8123024459641e387460fc476b8f2883c32a0c5784199848627ba0b3c19b1459057e1218132827f0ffc01e41378c7e04da09dc1790b8d00fe16b803e824f077c2ba411d8ada0edc53940a987620502048c0311905021e0138c58810b0c941918c8280cf3abc32d863f1ed5018e0a98f3480bf02cc017829f0b05017626d80ba803f07fc00f403f80ba021c031803d007e021402f809100ce02a207ec17d01b315b41ff8f470cb635bc6a78dc0815300f402f8039115e2d4c5b1817d0ada024c0544091807a019c01e803911f622bc5b1405f80be0242054c17f1bed0246054809101520adc5738ac70126057c7cb81e51621024615b808d012200ec5a98f971aae303a054c41b027d017e35188fb00be02a45b1405f8d4605e41ff833b0cc617d433086110cb617746b7865911f60adc0fa80d9122e0ea40ca8a7508de03f41858b13011a00ec6c58d67030e03840dd805f022503f657b82cf011a00ec1978f2d028203841ec83df10ae370a06ccb77158e25547c140a9856e0ffc19d865b0746198c2fa86590ca6177447d891701d23dd455089da80c7018c043cc510109018e01e803f00c60ffc4c08b7900cf3d1c32c8cdd108a33843248039139201a41ff82b705d604fc01480871eda0b6c20b81090a5204ec34485b50cde0e9c34a81fd13e1018e01f808500c600f41818f09069e0c8c6bf83ff1e8e049c32d8d6f123a2b32031c03f010a018c03388210da22bc2033cb0f01223032031c03d1e8e198430885c7060a018c5878d8702963c744b940639e8e198c2fa86610c22196c6b783ff009e0adc1758821027e00a47b6893b127e0d4456683a9032a0eec20485d912e63cd46c18ef901f900fe042803d015231440b381e303ea1a8c4f48c090126057c738817f062204741748cef00c6019c0b6803f0332036208ec15f007207d4752818702de05b40f0827d0032047448841e38d4630f45ba88f501ca17342f881e31b05059e6288c831ee6196466e88f5172102a6042803d0152059c19183031afe3c247388203024e2bb2101c323007a35fc20983031e1205e40938203165e277c2018b30840705e41918d7f082607d4101865b1a9e126c6cd8afc840724e47b88202824f023401d812682cf02a40fa86a313d22c2c04680910076302461e816706723dc41748c81065e3a620b3c6610c223cd40a58d94824f361c030844708aa0df442c884905b22142054c1f514362cb4046803b1042320c19183031afe3c2474c8d8700c20cbc22a838b197e0fe44294085807a0214054812702ce1b5401e8039115e29120b3c93d0cb233746708649151204ec29482ef1d7e19746a9865b1ade388c07580ed0072272c03483ff056e009476f810902aa396a093c03d0152021409381670daa0822108c17d1f4d0826517803d0412066c535420991f629ea103c3a914ea2a5a0b3c03d010a02a409386d51525049e1778033127a196c33086590cba19fc3248d5315123afc2188167024e009402b805502aa031436a82b7040e08240cd810b158d082610484d902fe082e0ce8d0113de381c265420983362c42103cd6f07fe0adc103810b16a5081e5738c0f0662121c0d384d30afa00bc2b285ab1d1e253c3344167824e059c36a819b161d059e36a8c0c8153021401e80a902ce081c6d982ef0072272c0128069056e196432e8cdd0c9204246a98ce1108a1b5c5448ebf1dbe14a409d81550c421a64339836909c60d144a98436840f1b5464140a9810a02a40cd86d51615080e4b08b2a815302a40b3c6d5151d02a614a80a90daa302207ec29b0231021601e82eb01fa0ffc761865b0cb218fc66e8649010a01d40348039139624cc67088451da60b6c076813b0a52080c7b58080810b00f407e80851d86196c31f8f6b02ce066c51c41679d86196c31f82eb00520b2409f84171ed619746a986590c920ffc01989d315123afc02b80c5029e04940b383c10336041c566840502fe03a443741678a520adc344866f0d2a10dc0cd893b0b6a11e40ca8acc81fb00f404282eb01fa059a0f3c64d1a6d059e17580290336059c596408583ce0212101c2b7004e274c78a81091c9a3c2a0f3cec30cb2192466e865b0c7e00c417582b7027e00a47b584170592079c0348039139633844228ed305b604243448529027616d433783a70d2a187c0fec479086d079e51c812715e103f601c89cb1ee6196c0fe863f1ed62ac2042c08501fa3dca042c0310d462cb202ec0851d060172079c0d510b50176042805d01e504fe175813f1d8501760c2803d09b636440cd805d03ce080610085e3152d080651788fd1489079e19283ff056e0bbc019893d0cb6196432e8cdd0c92354c5448ebf0a5200944e98057018e03140a7814d00d2272c36b81090c42235433983a506d1017619282b705d63b0c32d86590c7e3374324805d00520b2c1648413082e129c2378195145201a401c89cb108a3b4c16d81090c3e14a41d385b480bb3b0c32e8d530cb2192432d863f05d60ffc15b81f50066009c02e8f151d7e015c165852d0a72) (q (ReplayFast.packedGroup 6 0x23e17c843b106e118c0a5841304a500ee0178ccb04e232dc01d808f04ee0254124826d1a11092617c884904920ffc13ec40510a509de13b8bec83a705e40e94277996e00ec0478eb104e209da13cc18f16dd09de0bc827704f20ffc50b8c810a8e2caa13cc1790676277c32d86610cb2106c6a786110d562c344f5853f1f4909de59a8cc116922e5a138ccb71036023e01e803f193a023c652403b806232dc01d8c8919022f0c047c8fb059d00ee65b803b04e20cac02382f505c6131c223808f080a2aec0a9888a84e300fc653406182f2277a01dc3030076023417b8f0900c200f41c5803f193a0ffc429426d97860bc4530424984e23202113c5d10475040e081826d044e2f641168248844f089c1368405080608d2113c26d02062e941168405059e0abc1134123804e048a13ac40301ca193c763426d820608b42028e8304ea0b3c78f829f119e072c1364275880a08b40818bd91786298401e82f105f2235a135cec5007904361b1843105c9040e08683fb080a08d40868103080a007c037829f07f609ac741801f155604d40cd8b26826b03bc3658e47026909ae2bf826a821b040c202822d003e2f742bf826b11d2165469d88c511ce09440374103820604340d783f70493101411a410d87ee00f40868277021a15fc08183f7003e101412442698676198432c86ab0ca612fa124c26b116a0a740c78ad2821b040c1fb801f035e101415782271771040e1fb801f080a040c0cd810d046b0abc02f88ce821b007c13a8ba882070fdc11a81030afe23a413585930b2a0d642c68d3b04d20a3c462853d11ce239443e825104f203a40868249007e21843138385071e19b447086b111bd09e643e808b15a5040e1fb810318562bcc5d480ef0676198c2fa8f7f0b05040e13c83f70fca040a13cc94117ca26545708e830086299211ac3f704f215fc4748593051e08d443e410384fa3a0c081427d87ee3bbc32d86591ade33743658b2f1f562c0a081c3f7150e2acc51d829f064a06141d1806901de040c08a4279962232145e38c0f01de3a0c54a86db0b9a17c47bf8c4284ef0cec0acc32b008e15fc1fb815884eb15fc1fb803d008e0cac19d81598cb205647958653030e10c43648ed905cd0566195804707ee15fc33086591e561aac32984311b720b9c183815884e700fc602427185e22aba137cf031b9904de09b865a84db0c940c18481017612a409985531a6509ae4748359119d099e1b882de84cb0ad4242425f87fa0fdc640422984523ab417341278752049a12ec1af014d021e178808684af100471342258a5e08920d5c31d0355094e17884ac84470cac111424f8a5619420f6c069129502760f6809c848f14ac2da42418a4e15120aec52902b9088611084f6847701a473541c5992607146364239807a2f2a118cc1315d207c45cf422f9e7a0f3a116c231045a08bc7db8bd8846b08d45868bc301ca2dda11ac08b15aa03a45634231811e3f245ef422f87f60fcc5eb422d880626fc1fb8be0845726741fc8f88845314cc7bd4227853a233a112c51b1a3103461fc8a5e811f330c04740bd87fe034200fc945017a007c065404381f6010a088cd8f0221088e023883906fe0b9a10fc325012a01ca10ec3ff122508661aa802b1d1505661b183ce80933a2c0248e4302b214ec41b420987fa2a8a07dc0f707e2266a021c2f1056a0094016806907e23a7c4cd865b0cba03e407d863f1aa63c541658edf06a205540a781211b95007e021801e840b17d4482412781ca0fd40798904803f3ac400f40f38bda17ac2ee8cdd1cb1028607783f907a1007e00f80a1162a0c9423d8127003e3a0c609806f19262f2c64a83f501de360c2f685eb1ade194c6498bcb192a03bc7018e69069e0d8c18280f28143007c01e8e83040a2ba40508b1907f22c5c192818312b61574247867d0bea2be44828ac8814307d40504205864a07d4050818312b63a0c00f803d0aba08240c18219193a0b3c1ff820501ca2e0210cc18301de0fe41028c49091e19d43638b648413305c60a848f0cea1b1c5aa40a1864a11ec1968141075e0354050420582ee0a6c6c185ed0bd618c466e826302be01ea0fcc40307f2329a0f8cc1516922d520efc2050551070e60a89cd16a9057e0c3815e82b71b1c773401f817a007a09ac3fb1c3902fe01c8208817b135c0ce8181041627bc6688d6d017a02fc70740e383e2070a05fc6231c79007e07180bf007e08645d083e1060a03546238aeb003e307c02c80a0824f0cb40a083af026902fe05f80590269028623d8325065a050426a8ee303be0c1421080a113320f5c0938dfb0a720e6a09ac4d508f60cb477183251022060c09a40bf988e00fc192806f09aa086415b8f77017e2b2c56c8b2300d603a41fa81f91b05040e46a85ec817f311c083803f04323ddc03780bf17122f640bb80e5020502fe0458de70b9235bc06a832509aa060c05d80d312b600642ae8907017e35cc77e413583be10841ae40a189aa11ec0ef842101421292081c203055e060c434408b81de04d2021c03b036e135423d83311dc603541828907008633340ad81a7099a30ec045844f051e3914202839c808700ec0db81030085086601f8c1d128a032c01f8945164201bc0bb832509aa397463b8bd70052060c05d80d3170e104c08d801911ea17242fc89b7025d) (ReplayFast.packedGroup 6 0x259c057c327015d04265dc8005075204a2076c2f117de27345cc40eb9d0e00f200ac08500420bc4772817f05e2009c16584131aee01741e08027005a01a401f82f1056a00541ff89cd1c460fac78280eb01da196432e80c719ba04244ab8b8300f20dcc17c8191142a22a200ac98f13160052043c069004e0bc415a83391aba31a4091865b076a353c5cd8fa48043048404280211aee2cb45958adb0366021a010c0851aee0082090c0851aee008459684db030a00fc58b802705e20ce4091865d1aa63a1c17c802b1c3e22b2057c325015202ec0ab801a804300b4034802705e20ad46348339024616240108659082605540a7812119ba16cc1a180af00ba28640b08be285cf04fc62b427186e60fb2123c479048d00560168069004e0bc415a833918be1624010865b0cb205540a7812119ba005436d8079015e34720a6c2e7005d0216042814d181202140a6803f10363052042c08504e2053454742bb807e2a2a138c14d010a09c415d42e1807e2a7a15dc03f153509c6042814d01c60aec1388eb5156109c65598a5f1ea62a040be82e0810b05340e38c350336053404281c78daa09c2042c14d038e021440d8b0b190a320c5e08b751cee173434182ef190218ac64342ef830a136c743801901a5071e40d8b0b1782321401689c919020dcc19382f91d0e05fc6ea80190862071c73b8b74838f11c42e78cdd0d56196425c84bb067615f40c383ef1a0605b20a6c1c7029a09ce36a8272838f071c36a814d1d12302c1f88b9d16a60be477a83631f1e1a0c32f82bc85cf056476342e58afe00ba0e3c6d5029a2b9c5ce8b5311fa071a0d0c1a1112d0b8e45e8b5e85c3378c4ef42df86c633743298079079e0b760c38f9c841f0afc10742d999ba0b6216dc16714ae2d2452142d981de26b415842c387e22ada160ca3914c62d2452742bf8aca078a0a6c6d502990aee19482f3128e136421d83471372012215ccacf003e2b32155cb1d003e2c6a124cb51064e12420a6c14d0336080452c421189b623520a6c19b029a00141d48bad01462f220ffc47107520cec4f9865b0cb20aec15c8d6f1a9a0eec688856b057d05361558211029a2d2401f8b7916e2061419284db0902034c25480190aba3a1c5bb81ff144108461ff833b0cb635bc6a78249117a08445b142bf8ac218b215ecf471e5200f47448bc281fb2b5407e8af685570aac54a803f186a2a2a158c3a312d50aae0cd82a905560ab661a803c8557066c15588bd007e30d45b842ab807e30d458342a9978e2c4445e8b7a854b060409942a1817231d20edc0e907ea01ac15a834f06a60d4442d836317f239a423b84790d021a1c31a8d6f0bba17d4313848f1eea076c08a4299855e15dc6b14297911a01b441840f1864a12040c180bb0952104c2ae80f105990a567d4818f0d4a184c4fc42918ada106c03882910c8a0c1c7ca42919d9201c2147c3f501de2cfc0d44285807e305213dc327032509de2b38569185109c601f8c6c84d30fdc134424f807e31c2124caf703ca2b1a117c03f15d1088e0c78cc882a30a5c0a881b8836f0fe457681b714e1083e1fa83a31e32083c33a847112d5083e07783a31e3219d433e8cdd0ca625ac2fa8e41108a01ec1e98475022a00dc759827b0531083601d802e836f03bc4cd41b18296259203bc08b00ed03e614d8814809b083c106804d036d00ee36a80f900763242089ceb1191d00ee07c8cc5006203e401d81130362288c1118a3905e200fc6848b1a844700fc1f88bf101de266c54f8223019a2af2111c2f91d1627f46f241b1822600fc01d83f1006203e40d88adf16360cec330861112ca052c0ddcf3512e506c601d811301f206c413b40cd819a0cea0d8ceb107e225940a581b11e52196447e8cdd03522e620d8c5c717de0cec0c78f78822732ec07cc6d50226321c01d80f902261b541178f290cb206c41278223034e06ea111c3a307e209c417c822304923bd20ddcf290cb2194c330861107e22a540bc81530376061c17c826c849f00fc63a41b1807e0a2c79486590ca6337433086110cb6353c1d1828503620a3a117cf290cb200fc1d1824f00ea023448a86f70dea3b6c117424f9e52196c6a78659007e0e8c1458eb1051e093c7d48af6851f07b45e388fb18850a2e01e828791f630e2142ca2f02f2054c0dd81871a162c4413ec21115ed093e48a8eb1162108be6398ebb160d06c61d183f1090e335c21d8329030e132403c857d005608ba089c0f904fa044c6bb8ab4822709f401880f90076013c0bc841b02263ac40d8833b13be196c32c8b2f17ca28746a7863f0ca63c5c24d8071060e11d42398509049e0282089c41b005205e401f8bcd162e0fe47b889c901de3c5c32d86590cc6002c18385f90c7e194c2fa8131014201c4110811284fb03e401d83f1050a288c13e428581f200ec01882851d623ca432d8d4f050e213c5dc8b0316922db2143c41b0cc90a1601e88fb0025069e24381a719ad03e636a8c7f196200c4594803b050a2f7a055c0f901550a16129806e844f0ad411381a8850736c46ad866483e707cc0f6424988620d8c1244281807e327a13bc03f195106c61f883f917ca260c0d88ada83e712f41e58e94823b19940f9811c84e31f8c3f28eda81a30fc4068426d9dea1a4c364411182223a7a129c0ef0ced092632986550611)))) (q (q (ReplayFast.packedGroup 6 0x61c6f440cb98ce021e04380151562032c0328049010e032c00a8ab71e52196403482b5027a11bc1d1803f153e00dc0108abc81970054043803f153e00dc4ec8abc80430ca421d8e8b05f200846f24049802a021c02181af006228d40438043035e00c400a8049146e28e415f8a3c8093021c00a8043035e00c401f8a31006e276451d4015802a0a4c024408987fe0fe459540818ace0a7424b81bd0b5e11bc16e40499aee021c00a81af006200fc178803705562ce419c865d1aa6086201bc08100d2010c01b80cb00920ad4052833b13e6198432c86ab19ba12f474a83cb02022aba01bc081008600fc0658049056a00dc17480d1007a022454d4081808606bc0438031010103463538dd5005610c467a8e7904f100de021818f0196012419c81d91b5e196c00485290bba00dc0f4890d1c0a23b2065c0870092032c55840cd80ca2adc0668a628197010c0248087035e00c41604081809212bc04382b51456020451a40a581a2087455740899f2e291a024c015035e021c5118d7705e20ce432c86530cb606bc41182c5012200c456f803f02460bc40138c690a1a0ad41ff8351159a24fc49d8b1b0bba065423b84790d1a19ac0448b331c3201247c7408987820dcc1b382f9108500de0c78069007e0ad419c81d91aba36bc3308001006e1aac62f8c69097a106420a8f230682333a043c089007e029453e8a9b148e0ea40434089808606bc0658111003e02945438a6514a2010c55983ff1d12022455c82050cf90446052811102422abc0218a8114be03447b880cd0cc228d4308808f030e3d3a090c04301f60444052821d0676196c6b7808986560c942408183003602241d083bb016e15745b3411180863a2407d404b9d0e060c02540ed831e3d3a025c4810032012c0b88e351ec90296052801505e20ce43308611007a044409f82f106721984308812308260c9401f818301da018c5b24111807e018c624410b8902265a052c10b014a00540ba81af043d042e0528123082605d4044c32506561204744801b011212aa07dc1af0195029600a82f1014a06bc04a8183105103d60a981c0814b0bc405240bd85360dd2052c015011e061c419408f86561b240c1801b1bea04ca044c32b028d01961618ab08087005402180850112066c16282b5007e02f4032808f14962ac40e28aaf00d60eb40688c3513e62aca047c19b007e023c1568da71692290c47888ed149a083c527408f814a0192040ca2914723e5c51d40658102023c10e810101ea15b403240f594ae290c4e68166817b05fc0cd82b509020444192821d020202f407a8a2900d2084451040f5864a087405e810109b601ac46a8a20817b0404515800514c2136c36384a90cea22fa047ca5f14962abc04786591c25022600a8043010a048407d808903360292044c17f01110296088810b014a294451d8b4914c9029605e80f508e2196c16d8d6f1a9e15b405283be821725cc5278a631472042c55f40fb833603ec0404089865a02244f740fb822202f407d856508fa0b6c32d86610cb2198c6b7867f19ba17d41df81e5000a28a414f8845026f046456085b08243010c0bf819b002a02141928f1f007e04a400c81211d0e095453e8a311d4e042c5234121864a12040cd81208253386c0e780d2824300fc08880fb0242028c16d412187420ea40a08327148d04465408a5f149628d455a810b853e09d207dca67147a273452940f5817a0cea067c17d1ba502be4ec8a46814b0b1c249408f955e1b1c51a408781462a8a021c015014a29c2010c02b05bd005600a8085004202bc043822b1dde196c17880270c7e0b2c1628031056a010c56880f51585021e043808f006200fc17880cf13b2070c57440f59ade0ffc1d489cd032a3b040f040cf85c6086a047c03d13b22ea2043c4af05e2023c0438d77139a2e9a010c03f002a021400f80cf174630546158021184e05340db4021802a033c01080ca819f021400a80cf04560bc40138eef0cb618fc1658413064a060c24080ed09562d6c2ae8110819f005406580cf007e3a245aa40af9aee30a2021c0af16b625344a88042815f00b417880fb135626bc07a8c2e810f2d740438b5e811f00c416282b503c2086c0858ac2804300fc010404981320daa010ce89182900560cd80150092008401f84af186a0aaa010c021002a021461a82e68093008400a808501c6023c01f801f05e2012401e89cd1705023e04280af0029012621d832909b20be4047894704ce14e424180488213276401e40af855a0bc420d8cfd16d218f43208cdd0cba3af200ac021010a009c17880e3002a02bc0848b3507e2355474f84130cb6048459c8325030a03b415c412185e22772084c109004e0bc409084db026d048674f83eb15b90426013803f05e207441ff83eb0cb6198c31f85f5059235dc5998b1b127624fc17c8acd020703a473281da81db0ad477780b50cb502be05780ec816b35bc1d4858b032902be26d8027007e0bc408480b5015e00f2076cd77159a25cc1d480a316750056010808505e20054076810317d606840024103805a0bc44e689cb172d03b6042802705e203b426d8103021304dc1f54103858a136c081800501f62fb2076c087005a0bc407689cd13962e52076c0871316263c0218be8802b021401080e31aee005407684db007e0bc408489cd170a) (q (ReplayFast.packedGroup 6 0xae0218ae7188e0052003c015007a24545684001802a00ac16b804d000e0114027804907f203bc4e4833b0016000432d86590cc6353c2fc863f19ba194c2fa807b00b605e420d8f87026204bc0388307036a0284110811680b7160c20d80a70262126c12c8114809300540158eb1009a001c022804917722ea40bd841b03ae2fca024c04d000e0114024841b014e277a024c01500563ac4031804d000e0fdc01b402b80c601340038045007a0fe419d803f0cb635bc6a782af00be10142bb88d1009200ac62480130836029c4b1402b9f4600aa024c58304ee00ba022c043002a029c0248eb100b60fe419d8045181e310c1298c84808b1964021804505b2302202dc043173a25c45e38bc1020a2eb2024c03d009203640e3400780c6013400a82cf000e016c7588085012230c447d8cc08123024419d8f470456285c0e940918cb6353c23880ce810b2e944c381d317d5016e031804d000e0b3c01e803f182e05e40fc8ca70676016c1b74007859e005402189eb1816029c01f8c6f1d62322c0038e671919020625c810d07a90196135801480c701340318065010200c4042841b002a3a4401f8179010f258c58f4085802a3a4401e803f169223ec5b24081802a3a4401e8065002a3a4401f817919463b1c32d8d4f06de3122032c0151d2200c401f823080c3106c0304063802a3a4401e81c700c600fc021828680c700547488272809b1b4400a404b802a3a4401e4049808600fc61c404398a20052015c5671945008601f8b6501da00fc0f84015802a00ac02482bb002a01240158a8f00420ffc52c4021809200540158a8f009200ac00a8a590402012400a808500562964010804b15223ca447d865b0cb2010c6b785dd0ca629146c0841109a23dd2025c049002a00ac52c80211cc60ba419e865b148a35bc103404380920054042802b14b223fc010833b11f6196c32c85dd00862912024c81b005600fc54d803f0056082401f802b009629f2022c6610cb21aac66e81f2808711c403589d503fe039c6a1402b8092005401f80450daa00ac6378b0718ea0fdc19d865919ba225c5b8402b85f21b540228049008610ec1948e8b11c600ac0268015010a00840bc81531bbe061c04f404d802a02140108b0d162605e41fb833b0cb619846a786110cfe020457b40438daa01140248063009a008400a8085005a27240bc81531bba377c4a089f50086062433086590cba184466e8d5303821b6c055812c80c7012402286d5009a00545888b0b002a0084794865b1a9e09f2026c021002a0214586883b1915011636a8015007e01146368015010a054c01081790daa012401f804518de3ca43308611038231d4151803c808b0be44eb86d5009200540428021009a018c5e0817902a6011415e803b0cb2061c329826c80c73bd41b1801507f23dc433086590ca63e3c031818704da2dd2031c611002a021411e8020809b005404280211902322c4f589ed1786011447d817902a600ec5bb818d00d607fa024c04913b2018c0268049002a021401082f900ca0344585817901722c4a032c01505523212031c04905ea0c8c1698423064e251c16881f504f60d5a026ce890093012400a8085007e008436a8c6d18e605e415040498092005401f804d18da0054042828b0041013601f8015010a008417f804d098e258420989fb02f2258c4ff404b80420054042833b0cb635bc6a7811c80930054042803f004208e40fa804b18da04fc024817902a607540e0404b833e2582024c03f054631d2021cc851e52322a01bc4dd04190086010803705c200fc01b8021002a36445454037802a021401f8021006e31c446183390cc218440218972806f005401f8021003e00dc6c88c72806f0054042802103ea00dc6c8803f18da31bc79486610c2200fc61c804380c600f201bcd91007e31b4021832f006d010e01f89e1064a006c0c983a1075e31d421085e307fa042c32d855d1ade0eea01bcb0704de0ff463a4021802a00dc0248a931562010c51c891903ea021c55e804b156e01941d18f290cb20d1c0104087809200dc0218a39002a0214066804b806e012400a8a93064609ec00a803700922a4c191891903ea3782024ceb50086007c01b804b002a02145178a951522268452c4043808600dc00a881b1525010e75a8037002a2a3c00a808514b23d1c33185f50cc218441ff8a7b02ee02f201dcf79067500de36a8037008600540428b0f19060be401d8c8900923ca413786590222323a01dc153161e2764647813b1bb900de40d80750086005404281af0122021c6478037191200ec7944037808601d401b40438086005407d80848097005404281af003e012a022c3f107fe2f0a021ceb51d12011405286110cc2010a052c015010a06bc0478187037e2fdc0598bc8808b00540a98084807701140d78c8902b200ea043c045034e2c3a024c1af008a32241fb803a80870cec00a825f190e00541f88c8c806f00547448b0e802b010c00a804914be021c557803f153600dc55980cb05d21adc01589c8810f0054021803f153600dc7d94043810e005405780a500860cec32c8cdd0242032c17582e9021223ec53e8cdd02020122084c049020200f2057c0430242012406582eb002a04245a480ae8243021c00a803714ca23ec543411199ba040619484871d1610ec471802b00f2) (ReplayFast.packedGroup 6 0x1b2c2e485dd0272028c1d6819882c3090c0bf89ee827301bc36585c91ade3c6461a813882bb01d40db8095020e075a09cc6cb0b9619340778027005a0ad40b0806701220bb469b84ed1762195c7908365027205720ecc01f03b10776438887503b714646bc842e83b3076403a8107036e10141168001055e21e20ecc6d1009a051c084806101de022403783a31e3219d42ed819982fe06620ebc405045a20620e6c1d700dd072619682ed039a07242de41d782f60a6c0e9c06f0aee0abc0e98d6283ab227444d400b801604c20dfc179023906de0db81be83a7159c2b6811683a30adc034861b08de38aa0e4c3e5063a24ba0a0c1dd0281071e0728868836f03940db41c58cf20b3206ec5db1e6203720e1c1950b9238320c0c3a903d904a60c0812882bf05f4148415182ee0542085c3250215037666e85db00fa057c06e41bf811604320dcc29b02ee06e20ddcc0304fe077a010c0e50042263414b41b781de027a0dac1771db906ce2098bb08003000410141b180023dda0d3c00112b906860008958833f00044844193800232e20c6c00112150626000895e82eb0004506416780022812037c00100dd05860008a0082b700045ee4159800224d20abc001140d05360008a12828f0004554413f8002325a09ec001196504ee0008cba826f00045ed412d80023082091c001180d04860008c22823b000460e4119800232b208bc0011961044e0008caa8223000465b410d80022f62084c001154d04160008a8c8203000463d40fd800231aa07dc00118ed03b60008c7881d7000463f40e780022efa06fc0011611036600089e481a3000463e40cd800232d2065c0011555030e0008cae817b000465e40b98002307a058c00117bd02be0008bd6815700045b940a580022b2a051c001171502860008b8c813f00045c4409180022e1a046c001171d02260008a48810f00045bf408580022d5a040c001193101ee0008c9480e3000454c40678002324a032c0011825018e0008c9a80c30004552405b80022ab2026c00114b9012e0008a6e80930004593404580022b62021c001164501060008b20807f0004498403d80022c5201dc001146500ae0008b24802b0004594401380022baa003cba1000300546238015007a001c0098001003e12340218b1100562cbc15a832507fe00fc1558e91166a0e8c7b78b030572041c14d817700d603a448285ed0306235477d88688057001c0098001003e00547418af2800f00f4015803b1ee2198c2fa86610c2200540008e83000e3a4411684050306120448a8325060a07d400f80b3055e08d408c80c311761b4c0a58e37089a117422a8371037e047c466839f021612dc11288d2807b0054003803b122a004c56d8ae30746028c569403b805600540038e91122a004c5958add07fe0cec32d86610cc635bc33f85f500260054748891515ba2cac1ff804f166e211c10b80b100760b3a015c01500023a0c003891500263a445778aed074600bc0518582800f005400080070856005401e803f0026013c58b813f1e8e196c33086631ade19fc2fa8af90536360c08c80b100762c7a003c01500023a0c009800702c9008e0b880df0045008640788628027004c010802b008a010419d86590cc617d40248b49009603bc6c18001003e2db2025cb490002007c5cb40498002007c66086c717250116000801f07fe0fe46604041802601340108001003e30ac5a48b5e80570084009803f0002007c00a8e9119422d245c24021802600ac01089a1031e0b3c7a786110cc2330c19d4021802a3a440158013009a010419d86610cb2184466e8e9501ca0082020c0151d2200fc1ff89b48057004c0268015008a08ac19d86610cb21aac329804900820bec02580ef05ca00aa025c013009a01146138b4916b5012601f828505b2305a022c03f002a3a440f8403b853e25bc2b48136805728940404013809601940158001064a005401e801f0902060c009804517c9004e00a803d05f6016c0c7804900b600ec0bb80128077005401e822d036200ea02dc001002a060c2408325007a2e8c022c1e30aba042c254845512c900ae0008183174a0b3c0bb822d080a2fb415781c88003000400a802b1042011401f805b00c22c6c74889651666052c7b886610c2206ea030c01500c6016c000802b1042011415a89731d223ac409d806117222e545cc854907fe29e46c14061808a0a6c00080e518a60184111406380b6000402281af007e25cc140813b0536018a030c0610089018e4b98ca90ad20a62030c3f91ee203bc6df405b802a0114000802b007a208456f82fd1d622fbc0c7804101d62fa40248bf0808b01140268001002a00ac4108af1007e30647488c2f07f2056c5ae404984d20052022c01504d600045d3402b808600040158015178a00fc6388e91122a322458789a1022500ae0008043002a303404984f3049d001e00a808d045d000600a8001000e00ac022882100923dc432d8d4f109e016c7588b2f11f62c0a02dc001000e011400a803f1042106c0bc8087162d012603180150002001c01580451042022401f80611f690116015803f002a010c0228915050e071a022c04301fa2c2a015c043002a00f4758891515aa2b6c57082b5083605e41dc8004800f0004031804d002a08ac003802b056a20840338aed15d23ac45798f971585))) (q (ReplayFast.packedGroup 6 0x2aa008ccdd00f2061c0c480ed00d2017c05582b50b66186c08d83a102ba05aa001c0110006003c0168017034e15b4238806900521a6c34f8cdd0c36354c03c86d7108a0e940c8809d018e0554029402983321b540554017802e018a005c009064a3a0c78f806f030a04a408d800b005207242468069006e364401c80ab036206dc04f82b50db60fd410885c8806f0094016848d00ea0ea407280dd029217dc12182a5039e072c0608413026209344348039020d00a60048e8300de0614005848d007206c40db802919ba037436d8088805317ac7bf81110cea17ac1fa81150043096c247400b891a003c0268039005a04340db80770b9a1a0c09d80b08013002c007806f00123ea414a869b03020012004c03900de0024007800b031e03b403a813d013e060c0db8107021a0a6c0bb886903760082004c00b001e00a42e48d4f001200dc0518fa900dd00de07680090782003c00580290b9a1a0c07b813b006d0026007800b001200a60458e94801300240f482430016003c037828f07460f040c780ed00ea17242e785cd1ade17743088683000a03dc35682450276025c04d8099020e05940c18095026629a406a8e5d180606b40bb815101ce0654434828d10ba032412888770baa0ef41a982408013002c007806f051e063c0048213000900260048138801701d4037807b025a00e40c180b90362021410f808b0d8e001c72e80f30bee19d41fa8123022a00a4247855d04a2096412d810b0426104c005407b80f60214007847100ea001c04a805d00c602e415b8e9100c901ee0078165025a0214003800d801a018e1d48471038608ec00485e51ec1017678c82b10ce9003600680178022395a007c0ed0142005c076805d0326106c162800f019a03dc0378075020e03b40ad8193019a094c2b6817d024205fc0ee405d81da003c066806f02b6049c0908e83019604d405e400f8072003c0be806e801f003c00bc6d500f5003e01c800f069e057c037400f81da056c050800f0b96177c35f400f80de03b40ad8039091a003c0658e910da201f2007c0390c8233f417485fb01da056c05080e50052106c1e08bb101020dcc353843d002e006400785e10b9a39da007c0e501da053444282611e363cdc007809904860914097813102a6053c0aa81f702422854056817f10da035c2bc816a807303b402e8175026e26ec03a80391d220dcc0a3802d00be040415a82f91d0e10f400c80a301ca070c0a4846f048605c40b9817f031604b404a8c0301f201ba02fc323049100e602e813f00ba00e40a3805d026e028c07283a901e61b4406d812c807300e415b80ed00ba064c0ab8137078200940518e771cae17242e580990c7e193436a810105da02341648d370386105c123405d80be013c2408183064a01d402c821f02ca04a408f806302de38240c18075009e087c40889c50aa6085427d851900b9018e0c18075009e087c192816502520064743802d00de061c0e780790b92173431f85f11b2202ec20980d101d60314043814500c503ae05580eb028b03947bf40d18472039c062c025011b0bb4165405f818a12040c180ed00ea0724741805f006a38dc49481ad028a241a02fc1c91d223a0c03783c100be000411c8007031e06d202fce83055e006400e807501aa3974037848103060c94076805f01a2104c1828ccd120e29fc22a80ad09520d3c6fd855302de061c0c581c5005e02340bb81c6838b100479980ab00520712068ce8300be035403784810306042c1828ccd03f602b46fd855302de061c0e684011e6603440da8084839b00bc0da8062839301bc0268089075203940798f7f00b503460688086818b03b40ad81c903060c9403a806f043e02840b280e50252006474380c5010107260768e910102056c03780a101ca031606280bc832b039c00282b5032907160e2896e80ab0bb4013802d0b7e17243258055108a338436b8d37018e064462a419982fa12620b0c4130aba042a0aec289064e09c209dc3a3141d04e666d800481a30224748809e80f701ec068410f9f52356c6d840fd80de0404082825d01a2054c7d4829b1f1903be151829b0a0903b636a807a818b07ac6f340a7803e040203dc01f014e01ec08080e7039a048a05fc12301ce040407680ef00de19dc07d40a780f6039c05380fb0156058405f89d901f9029e073810101da1b4408286cb0b9235bc07d8f1900dd01ee00f807b014d01f603780c502f6019403e811c814f029c051812d023204dc07283a901e6036e10b813a814f029c062c00103a501f6042802f11ea39f46c0407b80f601f40628137014604641d480e502ae009c016804f056a12bc4ec81ef027e02fc47a8bb101b6224c0e185cb0136152c326841d11d613b2062c9d9018a0014057823907520bb44ec823909b20cb40e88696818b2764062808713b2019c072802d00c636046f98674818b066426c83c1018a01bc17684f107de043c0e440c585da009c04880e511ea2ec442585c90b961064062863f027101f603d89d90da201340a3806100e200e4044807d0cea360402d407d81ca33742ed807d1e6e061c121817f1b2504e61648e5f03cd01ee00f81d900f6013c0ae8075020e136409b81b700de05fc61a820b0472106c0be82ed10e21114435407b83b2013c0ae8139027a06dc61a807b0333106c5d8413981de) (q (ReplayFast.packedGroup 6 0x24000800d8022005a004c6d5002a002c004815305da01bc0bb800c802b005400bc6d50015005600880af000700bc00140139dea000a008c90f0005003e05b8002800f3a2400140058656000e0028011004600540038003003e15dc009800f012a0abc6d6401580de0a7c2008003003e004c2b2802b0006007c00981e50cf618cc0bf8487033a05bc121817d04c5000e00180288003005c00a8009009e000408e4017916e0056001801f0051000e01380130306000c0038027043e004a001c005000e009c009802b07520c940c28073004600540128ddb005a136c24081290032000c00b82ed0d6610040084003800a0ad41d4806b0046009c0098325003a000c17c8e8700420fd407888d50bda040a013c06f0daa00b400284710ada06643508cff004600ac6c08010801b00cc013829b0b82015a004c00d001100be2158000801700b400580e7001a00bc01880fd01f500c6016800101f500be03780a702f6007c073829b035e074a001c00302b100b600180de8057000c052402980060122011c003008900860018042803b000c01f4017800600f200ac0030075004e001802a8023000c00a400f8006004a006cc47000f000c00a8003000e003401586d1008a004c15180410aca01bc2bb82af02f622940368a76800f000c0208003002a0c14006802b000e1b44009817902963e64022400d80061b44009804500de0a6c0c18041014a0ea40bb8015055e10042b488a3114a0eec24e867b114218443198ef10381001e00184130836131c06f400180023644003800b8336048a003c0011b2200240a980e7004a210400380b300de02ac0bb83a91b46060c24085f90c62002c01a816f0236090c097816104c5002e2fc85dd0306068c0b283250902069403f80831c9e008c08d811f025e04ac20981f702163bf40cb8360800f364406c40018016066c004800d0472001c03781770002003a006c00b033600c4004800d0c1618bc31e8011016601bc0bb80f48023002401380ff00ca0b2c019806f010a104c08580110aba0004778400d8016066c018801f0012009c15a8649001a03fc090806500663c44037808502ca01ac1d4861b096212cc0088017011a191433f8257005d005e0c1801f0826049408580bb1df600044538e8d111900460c18325004e0ad40fe8057082616fc4e880b4801b00c40c18153004e003419280b300de05dc00780870752004400b8413003a034c08d812f0bf6183c0e0401d88aa3bec43f401781763bec0e08ea71142183420082c7118d004643d841301763bec43f845f1135003e0a9800e801b00c40c18153001a05dc037400f8b8233ca006c1a3103a058c1198237047e209441380ef1059002e0cd8031030600c4047832b001605a40d5801a8017007c023848102e2047c74382b30656006c005855102162304187400b8656011c1d984eb069608a40a18ef48013000c01d8009020a243c0c180030016042401d8059065e06340cf800d08420c94054400d800600ec00581090336012c0048105009a0cbc192810b001a02a40378dfb01660abc0bb81d4801b000c01d800b0212066c0258061090201341978325021602a40378fb11bf6016c05982af1a5605dc00e840100a2227a005c0030012041401d806103360ad4025801f01960e8c026806f01120fd414d806b01d205dc08a85ed0be617ac30f86110ca6104425a81bc80130024030800b0006066c01d400b86be04241d1804b0016007c0a382d5009a104c1fa828300dd002e08480cb1b22051c02583a3009a01bc1fa810e8013000c01d818d033e018419780090196066c1af80590016051c1538f688017000c025803b1d0201c415b808900d60ea4219806e8013067c0c68960800b0104001c003000a03b4061800b001220ec03040098006045c0058003035e02bc00280ed018600240898e9100ce33dc2e78611031e06fc622400b81da000c061800301c60474001800b0da20182005c00302ce01bc004811301da05fc00580671d0e017c00c80fb001a061c0b5816d13620c74125815c801b001423886cd0b92353c067400b80060014037817d00160094002841b05da1222004c0030122000c004800b8daa03ea004c00501da000c061847104ca002400180610da20472004c00906be000c1808060801306bc1e08005091a02fc005800501da000c06180090121002e00180ae80130eb411340058012000c0058067000a01bc0018e8300c202bc1928f1f025200647438113026a045a005c003015e00147418061064a364426d80fb012203940d980c0800b000c05780ed018604740058061001a06a467b8004801b000c08e80ed0186063c05785cf0c223d3c037400b81da000c061818f015e054c6e685cf0c2206e4037400980060462002c1131d22019a001c06f0016003c0348003026e15b400283a908e2002436a80e680130ad431d81988007002c0048003001a028c0bf8dcf0ada02ac051817d083620bc0ed882a801b002c004800f00ea0ea400680e501e600e40bf813d020e0fd4363880d022a19d401040038016002400780930006022400681468007002c0168003014600e41d480e51cee04f407981490b920fd46b788f8800700b40368009035e038c007806908e215b402e80170342069c04f8003004a00a434d8d4f19ba1b6c0708011010e254c36a83a500aa) (ReplayFast.packedGroup 1 0x3400080050006019a002c6d500160044002800f000e0be40098371064a12040c1801b02823bac220830e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24855 : (runProg 6 (evenMask 217) (s24855,get4 s24855 0) p24855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h70 h74 h78 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u77 := (R u78 (R u74 (R u70 Z702 70) 74) 78)
  have u80 := (R u78 (R u74 (R u70 Z708 70) 74) 78)
  have u94 := (R u78 (R u74 (R u70 Z714 70) 74) 78)
  have u110 := (R u78 (R u74 (R u70 Z715 70) 74) 78)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4712 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1378 91),(R (R Z6605 u104 104) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2451,(R Z7641 u94 94),Z2451,Z2451⟩,Z3512⟩,⟨⟨Z334,Z5341,Z334,Z334⟩,⟨(R u91 Z1585 91),(R (R Z6833 u94 94) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7754 u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3752⟩,⟨⟨Z768,Z5992,Z768,Z768⟩,⟨(R u108 Z1859 108),(R Z7125 u94 94),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2948 57),Z4064⟩,⟨⟨(R u85 Z1125 85),(R (R Z6318 u80 80) u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2255 108),(R Z7365 u77 77),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3221,Z4464⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4787 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1397 27),Z6701,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2568 116),(R Z7664 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3579⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5458,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1623,Z6854,Z1623,Z1623⟩,⟨Z2794,(R Z7785 u110 110),Z2794,Z2794⟩,Z3814⟩,⟨⟨(R u18 Z887 18),(R Z6106 u77 77),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 Z1937 101),(R (R Z7146 u104 104) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2981 121),Z4232⟩,⟨⟨Z1184,Z6458,Z1184,Z1184⟩,⟨Z2276,(R (R Z7426 u80 80) u104 104),Z2276,Z2276⟩,Z3274,Z4528⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4857 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1430 91),(R Z6767 u77 77),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 Z2674 116),(R Z7694 u94 94),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3635⟩,⟨⟨Z560,Z5656,Z560,Z560⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7053 u77 77) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,(R Z7835 u110 110),Z2837,Z2837⟩,Z3862⟩,⟨⟨(R u91 Z973 91),Z6161,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u57 Z2070 57),(R (R Z7297 u77 77) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3110 57),Z4304⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z6501 u94 94) u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2382,(R (R Z7447 u80 80) u110 110),Z2382,Z2382⟩,Z3353,Z4588⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5038 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1523 u14 14),(R Z6788 u80 80),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u116 Z2693 116),(R Z7724 u94 94),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3694⟩,⟨⟨Z724,(R Z5819 u56 56),Z724,Z724⟩,⟨Z1813,(R Z7080 u80 80),Z1813,Z1813⟩,(R u57 Z2916 57),(R Z3988 u8 8)⟩,⟨⟨(R u116 Z1035 116),(R (R Z6270 u77 77) u110 110),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z7342 u77 77) u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z3166,Z4384⟩,⟨⟨Z1248,Z6536,Z1248,Z1248⟩,⟨Z2427,(R (R Z7474 u80 80) u110 110),Z2427,Z2427⟩,Z3446,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4728,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1382 91),(R Z6618 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2493 57),(R Z7646 u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3540⟩,⟨⟨(R Z350 u69 69),Z5381,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1592 91),(R (R Z6838 u94 94) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7760,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3763⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5998 u104 104),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7129 u104 104),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u57 Z2952 57),Z4088⟩,⟨⟨Z1154,(R Z6330 u80 80),Z1154,Z1154⟩,⟨(R u108 Z2261 108),(R (R Z7372 u77 77) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3234,Z4480⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4803 u8 8),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u27 Z1401 27),(R Z6732 u77 77),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u116 Z2579 116),(R Z7675 u110 110),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3594⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z5465,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6860 u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2803,(R Z7795 u128 128),Z2803,Z2803⟩,Z3823⟩,⟨⟨(R u18 Z901 18),(R Z6126 u94 94),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 Z1996 101),(R (R Z7151 u104 104) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4252⟩,⟨⟨Z1193,(R Z6471 u110 110),Z1193,Z1193⟩,⟨(R u37 Z2285 37),(R Z7432 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3283,Z4544⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4864 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1470,(R (R Z6771 u77 77) u104 104),Z1470,Z1470⟩,⟨(R u116 Z2678 116),(R (R Z7699 u94 94) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3642⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5710,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1734 u38 38),(R Z7059 u77 77),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2853,Z7846,Z2853,Z2853⟩,Z3868⟩,⟨⟨Z985,(R (R Z6235 u77 77) u80 80),Z985,Z985⟩,⟨(R u121 Z2096 121),(R (R Z7302 u77 77) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57),Z4320⟩,⟨⟨Z1234,(R (R Z6510 u94 94) u110 110),Z1234,Z1234⟩,⟨Z2392,(R (R Z7452 u80 80) u128 128),Z2392,Z2392⟩,Z3384,Z4604⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5211,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1553,(R Z6818 u94 94),Z1553,Z1553⟩,⟨(R u116 Z2697 116),(R (R Z7732 u94 94) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3716⟩,⟨⟨Z728,(R Z5849 u56 56),Z728,Z728⟩,⟨Z1818,Z7109,Z1818,Z1818⟩,(R u121 Z2932 121),(R Z4008 u8 8)⟩,⟨⟨(R u85 Z1079 85),(R Z6301 u80 80),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z2193 u44 44),(R (R Z7348 u77 77) u94 94),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3174,Z4404⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6548 u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2432,(R Z7480 u80 80),Z2432,Z2432⟩,Z3465,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1387 91),(R Z6622 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2537,(R Z7651 u128 128),Z2537,Z2537⟩,Z3550⟩,⟨⟨Z385,Z5431,Z385,Z385⟩,⟨Z1606,Z6843,Z1606,Z1606⟩,⟨Z2762,(R Z7767 u128 128),Z2762,Z2762⟩,Z3784⟩,⟨⟨Z796,Z6010,Z796,Z796⟩,⟨(R u101 Z1892 101),Z7135,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2973 121),Z4112⟩,⟨⟨Z1167,(R Z6340 u80 80),Z1167,Z1167⟩,⟨(R u108 Z2266 108),(R (R Z7385 u77 77) u110 110),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3260 u128 128),Z4496⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4815 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1421 91),Z6739,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2594,Z7680,Z2594,Z2594⟩,Z3599⟩,⟨⟨(R u27 Z518 27),Z5472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6871 u110 110),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2817,(R (R (R Z7807 u104 104) u110 110) u128 128),Z2817,Z2817⟩,Z3835⟩,⟨⟨(R u18 Z908 18),(R Z6137 u104 104),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u101 Z2000 101),(R (R Z7162 u110 110) u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4272⟩,⟨⟨Z1202,Z6481,Z1202,Z1202⟩,⟨(R u101 Z2316 101),(R (R (R Z7436 u80 80) u94 94) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3290 u56 56),Z4560⟩⟩,⟨⟨⟨Z161,(R (R Z4879 u8 8) u56 56),Z161,Z161⟩,⟨Z1504,(R Z6777 u77 77),Z1504,Z1504⟩,⟨(R u116 Z2684 116),(R (R (R Z7706 u94 94) u104 104) u110 110),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3663⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5736,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1760 u66 66),(R Z7070 u80 80),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2857,Z3880⟩,⟨⟨(R u18 Z1000 18),(R Z6247 u77 77),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z2122,(R (R Z7332 u77 77) u94 94),Z2122,Z2122⟩,(R u121 Z3137 121),Z4340⟩,⟨⟨Z1240,(R Z6522 u94 94),Z1240,Z1240⟩,⟨(R Z2404 u39 39),(R Z7458 u80 80),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3390,Z4620⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5216,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u27 Z1560 27),(R Z6823 u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),Z7738,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3722⟩,⟨⟨Z734,(R Z5967 u77 77),Z734,Z734⟩,⟨Z1831,Z7115,Z1831,Z1831⟩,(R u121 Z2939 121),(R Z4024 u8 8)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z6309 u80 80),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2198 108),(R Z7353 u77 77),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R Z3205 u110 110) u128 128),Z4420⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6560,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2437,(R (R Z7487 u80 80) u128 128),Z2437,Z2437⟩,Z3472,(R Z4680 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4777 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1391 91),(R Z6663 u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2558,Z7657,Z2558,Z2558⟩,Z3574⟩,⟨⟨(R u1 Z417 1),Z5452,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1618,(R Z6848 u104 104),Z1618,Z1618⟩,⟨(R Z2778 u38 38),(R Z7774 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3792⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z6020,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u101 Z1898 101),Z7140,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2977 121),Z4212⟩,⟨⟨(R u85 Z1176 85),(R Z6449 u94 94),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2271 108),(R Z7395 u77 77),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3267,Z4512⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4847 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1426 91),Z6745,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2618 u52 52),(R Z7688 u94 94),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3615⟩,⟨⟨(R u27 Z531 27),Z5601,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6876,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7815 u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3854⟩,⟨⟨(R u27 Z945 27),(R Z6148 u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z7170,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,(R u116 (R u108 Z3092 108) 116),Z4288⟩,⟨⟨(R Z1222 u8 8),Z6485,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7442 u80 80) u94 94),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3337,(R Z4573 u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4894 u8 8) u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1513,(R Z6783 u80 80),Z1513,Z1513⟩,⟨(R u116 Z2688 116),(R (R (R Z7711 u94 94) u104 104) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3689⟩,⟨⟨(R u108 Z611 108),Z5773,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1773,(R (R Z7074 u80 80) u104 104),Z1773,Z1773⟩,(R u116 Z2892 116),Z3886⟩,⟨⟨(R u116 Z1022 116),(R (R Z6261 u77 77) u104 104),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7337 u77 77) u110 110),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3150 121),Z4360⟩,⟨⟨Z1244,(R (R Z6530 u94 94) u128 128),Z1244,Z1244⟩,⟨Z2412,(R (R Z7463 u80 80) u104 104),Z2412,Z2412⟩,Z3439,Z4640⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5261,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u27 Z1570 27),(R Z6828 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2714 37),(R Z7743 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3746⟩,⟨⟨Z742,Z5982,Z742,Z742⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7119 u94 94),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2944 121),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u18 Z1108 18),(R Z6313 u80 80),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u108 Z2250 108),(R Z7359 u77 77),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3209 u94 94) u110 110),Z4444⟩,⟨⟨(R Z1330 u10 10),(R Z6572 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2444,(R (R Z7635 u94 94) u104 104),Z2444,Z2444⟩,Z3489,(R Z4696 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4716 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1379 91),(R (R Z6606 u104 104) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2455,(R (R Z7642 u94 94) u128 128),Z2455,Z2455⟩,Z3515⟩,⟨⟨Z336,Z5352,Z336,Z336⟩,⟨(R u91 Z1586 91),(R Z6834 u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2738 101),(R Z7756 u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3754⟩,⟨⟨Z770,Z5993,Z770,Z770⟩,⟨(R u116 Z1860 116),(R Z7126 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2949 57),Z4068⟩,⟨⟨(R u85 (R u70 Z1131 70) 85),(R (R Z6325 u80 80) u110 110),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u108 Z2256 108),(R Z7367 u77 77),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3227,Z4468⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4788 u8 8),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u27 Z1398 27),Z6702,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u116 Z2570 116),(R Z7665 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3589⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R Z5460 u56 56),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1626,(R Z6855 u128 128),Z1626,Z1626⟩,⟨Z2797,(R (R Z7786 u110 110) u128 128),Z2797,Z2797⟩,Z3816⟩,⟨⟨(R u18 Z894 18),(R Z6110 u80 80),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z7147 u104 104),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u121 Z2982 121),(R Z4240 u56 56)⟩,⟨⟨(R u85 Z1186 85),(R Z6462 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2278 37),(R (R Z7428 u80 80) u110 110),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3276,Z4532⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4860 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1447,(R (R Z6768 u77 77) u94 94),Z1447,Z1447⟩,⟨(R u116 Z2675 116),(R Z7695 u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3637⟩,⟨⟨Z565,Z5670,Z565,Z565⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7056 u77 77),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,(R (R Z7836 u110 110) u128 128),Z2839,Z2839⟩,Z3863⟩,⟨⟨(R u91 Z977 91),Z6163,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2074 57),(R (R Z7298 u77 77) u80 80),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3112 57),Z4308⟩,⟨⟨Z1229,(R (R Z6502 u94 94) u104 104),Z1229,Z1229⟩,⟨Z2383,(R Z7448 u80 80),Z2383,Z2383⟩,Z3357,Z4592⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5208,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1524 u14 14),(R Z6790 u80 80),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u116 Z2694 116),(R (R Z7726 u94 94) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3696⟩,⟨⟨Z725,Z5829,Z725,Z725⟩,⟨Z1814,(R (R Z7081 u80 80) u128 128),Z1814,Z1814⟩,(R u57 Z2926 57),(R Z3992 u8 8)⟩,⟨⟨(R Z1036 u82 82),(R Z6282 u77 77),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2170,(R (R Z7343 u77 77) u94 94),Z2170,Z2170⟩,Z3168,Z4388⟩,⟨⟨Z1249,(R Z6538 u104 104),Z1249,Z1249⟩,⟨Z2429,(R (R Z7476 u80 80) u110 110),Z2429,Z2429⟩,Z3447,(R Z4657 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4732,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1383 91),(R Z6619 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2499 57),Z7647,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3545⟩,⟨⟨(R Z352 u69 69),(R Z5399 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1596 91),Z6839,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7761,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3775⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z6000 u104 104),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u101 Z1889 101),(R Z7131 u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2953 57),Z4096⟩,⟨⟨Z1156,(R Z6337 u80 80),Z1156,Z1156⟩,⟨(R u108 Z2262 108),(R (R Z7374 u77 77) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3251,Z4484⟩⟩,⟨⟨⟨Z88,(R Z4807 u8 8),Z88,Z88⟩,⟨(R u27 Z1402 27),(R Z6733 u80 80),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u116 Z2581 116),(R Z7676 u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3595⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z5468,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6861 u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2804,(R (R Z7803 u104 104) u110 110),Z2804,Z2804⟩,Z3824⟩,⟨⟨(R u18 Z904 18),Z6130,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u101 Z1997 101),(R Z7158 u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4256⟩,⟨⟨Z1194,Z6473,Z1194,Z1194⟩,⟨(R u37 Z2290 37),(R (R Z7433 u80 80) u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3285 u56 56),Z4548⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4865 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6773 u77 77) u110 110),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u116 Z2679 116),(R Z7700 u94 94),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3644⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5715,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1735 u38 38),(R (R Z7060 u77 77) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2854,(R Z7847 u128 128),Z2854,Z2854⟩,Z3873⟩,⟨⟨Z989,(R (R Z6236 u77 77) u80 80),Z989,Z989⟩,⟨(R u121 Z2102 121),(R (R Z7304 u77 77) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3123 57),Z4328⟩,⟨⟨Z1235,(R Z6514 u94 94),Z1235,Z1235⟩,⟨Z2398,(R (R Z7453 u80 80) u104 104),Z2398,Z2398⟩,Z3385,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5212,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1554 27),Z6819,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2698 116),(R Z7733 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3718⟩,⟨⟨Z729,Z5958,Z729,Z729⟩,⟨Z1819,(R Z7110 u104 104),Z1819,Z1819⟩,(R u121 Z2933 121),(R Z4012 u8 8)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z6302 u80 80),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2194 u44 44),(R (R Z7350 u77 77) u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3175,(R Z4408 u56 56)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6549,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2433,(R Z7481 u80 80),Z2433,Z2433⟩,Z3469,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4772 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1388 91),(R Z6624 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2541,(R Z7652 u104 104),Z2541,Z2541⟩,Z3551⟩,⟨⟨(R u70 Z391 70),Z5432,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1614,Z6845,Z1614,Z1614⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7770 u104 104) u110 110),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3786⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z6017,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u101 Z1894 101),(R Z7136 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2974 121),Z4116⟩,⟨⟨Z1168,(R Z6341 u80 80),Z1168,Z1168⟩,⟨(R u108 Z2267 108),(R (R Z7386 u77 77) u110 110),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3262 u128 128),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4827 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1422 91),(R Z6740 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2613,(R Z7681 u128 128),Z2613,Z2613⟩,Z3603⟩,⟨⟨(R u27 Z522 27),Z5529,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6872 u110 110),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2819,(R Z7809 u104 104),Z2819,Z2819⟩,Z3837⟩,⟨⟨(R u18 Z909 18),(R Z6138 u104 104),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R Z2009 u104 104),Z7164,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 (R u91 Z3041 91) 121),Z4276⟩,⟨⟨Z1203,Z6482,Z1203,Z1203⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R (R Z7438 u80 80) u94 94) u110 110),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3317,Z4564⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4885 u8 8) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1505,(R (R Z6778 u77 77) u128 128),Z1505,Z1505⟩,⟨(R u116 Z2685 116),(R (R Z7707 u94 94) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3666⟩,⟨⟨(R u74 Z605 74),Z5737,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1761 u66 66),(R (R Z7071 u80 80) u94 94),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2858,Z3881⟩,⟨⟨(R u18 Z1001 18),(R Z6254 u77 77),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z2134,(R Z7333 u77 77),Z2134,Z2134⟩,(R u121 Z3138 121),Z4341⟩,⟨⟨Z1241,(R Z6523 u94 94),Z1241,Z1241⟩,⟨(R Z2406 u39 39),(R Z7459 u80 80),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3403,Z4624⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z5217,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u27 Z1564 27),Z6824,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2706 37),Z7739,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3724⟩,⟨⟨Z735,(R Z5969 u80 80),Z735,Z735⟩,⟨(R u108 Z1846 108),Z7116,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2940 121),(R Z4028 u8 8)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z6310 u80 80),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2201 108),(R (R Z7354 u77 77) u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3206 u94 94) u128 128),Z4428⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6562,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2438,(R (R Z7488 u80 80) u128 128),Z2438,Z2438⟩,Z3473,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1393 91),(R Z6664 u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u18 Z2560 18),(R Z7659 u128 128),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3575⟩,⟨⟨(R u1 Z424 1),Z5454,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1620,(R Z6850 u110 110),Z1620,Z1620⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7775 u104 104) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3810⟩,⟨⟨Z830,Z6021,Z830,Z830⟩,⟨(R u101 Z1899 101),Z7142,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2978 121),Z4220⟩,⟨⟨(R u85 Z1177 85),(R Z6450 u94 94),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2273 108),(R (R Z7423 u80 80) u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3268,Z4516⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4849 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1427 91),Z6746,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2626 116),(R (R Z7689 u94 94) u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3620⟩,⟨⟨(R u91 Z544 91),Z5606,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6877 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7816 u104 104) u128 128),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3858⟩,⟨⟨(R u27 Z954 27),Z6157,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z7171 u128 128),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u116 (R u108 Z3098 108) 116),Z4292⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z6490 u128 128),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z7443 u80 80) u94 94) u128 128),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3341,(R Z4576 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4899 u8 8) u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1515,(R Z6784 u80 80),Z1515,Z1515⟩,⟨(R u116 Z2690 116),(R (R Z7718 u94 94) u110 110),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3690⟩,⟨⟨(R Z640 u14 14),Z5778,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1787 u39 39),(R (R Z7076 u80 80) u110 110),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u116 Z2898 116),Z3891⟩,⟨⟨(R u116 Z1025 116),(R (R Z6262 u77 77) u104 104),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u74 Z2152 74),(R Z7338 u77 77),(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3155,Z4364⟩,⟨⟨Z1245,(R (R Z6531 u94 94) u128 128),Z1245,Z1245⟩,⟨Z2414,(R (R Z7465 u80 80) u104 104),Z2414,Z2414⟩,Z3441,Z4644⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z5270,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u27 Z1571 27),(R Z6829 u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2729 101),(R Z7745 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3747⟩,⟨⟨Z744,(R Z5986 u94 94),Z744,Z744⟩,⟨(R u108 Z1853 108),(R (R Z7120 u94 94) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2945 121),(R Z4040 u8 8)⟩,⟨⟨Z1110,(R Z6314 u80 80),Z1110,Z1110⟩,⟨(R u108 Z2252 108),(R Z7360 u77 77),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R (R (R Z3210 u94 94) u110 110) u128 128),Z4448⟩,⟨⟨(R (R Z1355 u82 82) u94 94),(R Z6580 u110 110),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2445,(R (R Z7637 u94 94) u110 110),Z2445,Z2445⟩,Z3491,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4720 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1380 91),(R (R Z6608 u104 104) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z7643,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,Z3538⟩,⟨⟨(R Z348 u69 69),Z5371,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1590 91),(R Z6836 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2740 101),(R Z7757 u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3756⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5994,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7127 u94 94) u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2950 57),Z4080⟩,⟨⟨(R u70 Z1137 70),(R (R Z6326 u80 80) u110 110),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u108 Z2259 108),(R Z7368 u77 77),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3231,Z4472⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4800 u8 8),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u27 Z1399 27),Z6704,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2573,(R (R Z7666 u104 104) u128 128),Z2573,Z2573⟩,Z3591⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z5462,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨Z1627,(R (R Z6857 u104 104) u110 110),Z1627,Z1627⟩,⟨Z2800,Z7788,Z2800,Z2800⟩,Z3817⟩,⟨⟨(R u18 Z896 18),(R Z6112 u80 80),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z7149 u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4244⟩,⟨⟨(R u85 Z1188 85),(R Z6469 u110 110),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2281 37),(R Z7429 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3277,Z4536⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4861 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1450,(R Z6769 u77 77),Z1450,Z1450⟩,⟨(R u116 Z2676 116),(R (R Z7696 u94 94) u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3639⟩,⟨⟨Z570,(R Z5689 u56 56),Z570,Z570⟩,⟨Z1712,(R (R Z7057 u77 77) u94 94),Z1712,Z1712⟩,⟨Z2841,(R (R Z7841 u110 110) u128 128),Z2841,Z2841⟩,Z3864⟩,⟨⟨(R u91 Z979 91),(R (R Z6233 u77 77) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2076 57),(R (R (R Z7299 u77 77) u80 80) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3116 57),Z4312⟩,⟨⟨Z1231,(R (R Z6503 u94 94) u104 104),Z1231,Z1231⟩,⟨Z2388,(R Z7450 u80 80),Z2388,Z2388⟩,Z3359,Z4596⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5209,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1525 u14 14),(R Z6791 u80 80),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u116 Z2695 116),(R Z7730 u94 94),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3708⟩,⟨⟨Z726,(R Z5847 u56 56),Z726,Z726⟩,⟨Z1815,(R Z7107 u94 94),Z1815,Z1815⟩,(R u57 Z2929 57),(R Z4000 u8 8)⟩,⟨⟨(R u85 Z1069 85),(R Z6285 u77 77),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2181,(R (R Z7344 u77 77) u94 94),Z2181,Z2181⟩,Z3172,Z4396⟩,⟨⟨Z1250,(R Z6540 u104 104),Z1250,Z1250⟩,⟨Z2430,(R (R Z7477 u80 80) u110 110),Z2430,Z2430⟩,Z3449,(R Z4659 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4769 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1384 91),(R Z6620 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2516 121),Z7649,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3546⟩,⟨⟨(R u70 Z380 70),Z5420,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u91 Z1597 91),(R Z6840 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2753,(R Z7762 u128 128),Z2753,Z2753⟩,Z3776⟩,⟨⟨Z783,(R Z6005 u110 110),Z783,Z783⟩,⟨(R u101 Z1890 101),Z7132,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2954 57),Z4100⟩,⟨⟨Z1157,(R Z6338 u80 80),Z1157,Z1157⟩,⟨(R u108 Z2263 108),(R (R Z7375 u77 77) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3258 u128 128),Z4488⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4810 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1403 27),(R Z6737 u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2584,(R (R Z7677 u110 110) u128 128),Z2584,Z2584⟩,Z3596⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5469 u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6862 u104 104) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2805,(R (R Z7805 u104 104) u110 110),Z2805,Z2805⟩,Z3830⟩,⟨⟨(R u18 Z905 18),Z6134,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u101 Z1998 101),(R Z7160 u110 110),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4264⟩,⟨⟨Z1199,Z6474,Z1199,Z1199⟩,⟨(R u37 Z2291 37),(R (R Z7434 u80 80) u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3287,Z4552⟩⟩,⟨⟨⟨Z139,(R Z4866 u8 8),Z139,Z139⟩,⟨Z1501,(R Z6774 u77 77),Z1501,Z1501⟩,⟨(R u116 Z2680 116),(R Z7702 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3645⟩,⟨⟨(R Z590 u44 44),Z5733,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1737 u38 38),(R Z7065 u77 77),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2855,Z3875⟩,⟨⟨(R u18 Z990 18),(R Z6245 u77 77),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z2112,(R (R Z7305 u77 77) u80 80),Z2112,Z2112⟩,(R u121 Z3132 121),Z4332⟩,⟨⟨Z1236,(R Z6516 u94 94),Z1236,Z1236⟩,⟨Z2401,(R (R Z7455 u80 80) u110 110),Z2401,Z2401⟩,Z3386,Z4612⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5214,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u27 Z1558 27),Z6820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2699 116),(R Z7735 u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3719⟩,⟨⟨Z732,(R Z5965 u77 77),Z732,Z732⟩,⟨Z1822,(R Z7112 u110 110),Z1822,Z1822⟩,(R u121 Z2934 121),(R Z4016 u8 8)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6305 u80 80) u94 94),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2195 u44 44),(R (R Z7351 u77 77) u94 94),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3178,Z4412⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6551,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2434,(R (R Z7482 u80 80) u128 128),Z2434,Z2434⟩,Z3470,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4773 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z1389 91),(R (R Z6626 u104 104) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2547,(R Z7654 u110 110),Z2547,Z2547⟩,Z3564⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5441,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1616,Z6846,Z1616,Z1616⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7771 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3789⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z6018,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u101 Z1895 101),(R Z7137 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2975 121),Z4120⟩,⟨⟨(R Z1169 u21 21),(R Z6343 u80 80),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2268 108),(R Z7389 u77 77),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3263,Z4504⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4836 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1424 91),(R Z6742 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2615 u52 52),Z7685,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3613⟩,⟨⟨(R u27 Z524 27),(R Z5568 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6873 u110 110) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2821,(R Z7810 u104 104),Z2821,Z2821⟩,Z3840⟩,⟨⟨Z936,(R Z6139 u104 104),Z936,Z936⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z7165,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,(R Z3074 u52 52),Z4280⟩,⟨⟨Z1206,Z6483,Z1206,Z1206⟩,⟨Z2335,(R (R Z7439 u80 80) u94 94),Z2335,Z2335⟩,Z3319,Z4568⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4887 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1507,(R Z6781 u80 80),Z1507,Z1507⟩,⟨(R u116 Z2686 116),(R (R Z7709 u94 94) u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3668⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z5764 u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1763 u66 66),(R Z7072 u80 80),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u116 Z2886 116),Z3882⟩,⟨⟨(R u18 Z1003 18),(R Z6256 u77 77),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7334 u77 77),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3143 121),Z4348⟩,⟨⟨Z1242,(R Z6525 u94 94),Z1242,Z1242⟩,⟨(R Z2407 u39 39),(R (R Z7460 u80 80) u128 128),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3432,Z4628⟩⟩,⟨⟨⟨Z300,Z5220,Z300,Z300⟩,⟨(R u27 Z1565 27),Z6826,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2708 37),(R Z7740 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3742⟩,⟨⟨Z738,(R Z5970 u80 80),Z738,Z738⟩,⟨(R u116 Z1847 116),(R Z7117 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2941 121),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z1095,(R Z6311 u80 80),Z1095,Z1095⟩,⟨(R u108 Z2203 108),(R (R Z7356 u77 77) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128),Z4432⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6563,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2439,(R Z7633 u94 94),Z2439,Z2439⟩,Z3475,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4784 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,(R Z6665 u110 110),Z1394,Z1394⟩,⟨(R u18 Z2561 18),(R (R Z7661 u104 104) u110 110),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3577⟩,⟨⟨(R Z429 u10 10),Z5455,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1621,Z6851,Z1621,Z1621⟩,⟨Z2790,(R Z7782 u110 110),Z2790,Z2790⟩,Z3811⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6022,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1901 101),Z7143,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2979 121),Z4224⟩,⟨⟨(R u85 Z1178 85),(R Z6451 u94 94),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2274 108),(R Z7424 u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3270,Z4520⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4853 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1428 91),(R Z6747 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2630 116),(R (R Z7691 u94 94) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3632⟩,⟨⟨(R u91 Z546 91),Z5615,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6881,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2830 u39 39) u56 56),(R (R Z7817 u104 104) u128 128),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3859⟩,⟨⟨(R u91 Z967 91),Z6158,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7295 u77 77) u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3105,Z4296⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z6494 u94 94),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7444 u80 80),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3351,Z4580⟩⟩,⟨⟨⟨Z186,Z4922,Z186,Z186⟩,⟨Z1518,(R (R Z6785 u80 80) u104 104),Z1518,Z1518⟩,⟨(R u116 Z2691 116),(R (R Z7720 u94 94) u110 110),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3691⟩,⟨⟨(R Z642 u14 14),(R Z5785 u56 56),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1788 u39 39),(R Z7077 u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2909 u104 104) u128 128),(R Z3976 u8 8)⟩,⟨⟨(R u116 Z1033 116),(R (R Z6263 u77 77) u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z2157 108),(R Z7340 u77 77),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158,Z4368⟩,⟨⟨Z1246,(R (R Z6532 u94 94) u128 128),Z1246,Z1246⟩,⟨Z2418,(R (R Z7466 u80 80) u104 104),Z2418,Z2418⟩,Z3443,Z4648⟩⟩,⟨⟨⟨(R Z326 u39 39),(R Z5294 u56 56),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u91 Z1580 91),(R Z6830 u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2732 101),(R Z7746 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3749⟩,⟨⟨Z747,Z5990,Z747,Z747⟩,⟨(R u116 Z1854 116),(R (R Z7122 u94 94) u110 110),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2946,(R Z4044 u8 8)⟩,⟨⟨(R u18 Z1113 18),(R Z6315 u80 80),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u108 Z2253 108),(R (R Z7361 u77 77) u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3211,(R Z4456 u56 56)⟩,⟨⟨(R u27 Z1364 27),Z6590,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2449,(R Z7638 u94 94),Z2449,Z2449⟩,Z3495,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1381 91),(R Z6617 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),(R Z7644 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3539⟩,⟨⟨(R Z349 u69 69),(R Z5378 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1591 91),(R Z6837 u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7758 u110 110) u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3757⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5996,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u37 Z1885 37),Z7128,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2951 57),Z4084⟩,⟨⟨Z1148,(R Z6329 u80 80),Z1148,Z1148⟩,⟨(R u108 Z2260 108),(R (R (R Z7371 u77 77) u104 104) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3233,Z4476⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4802 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1400 27),(R Z6709 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u116 Z2578 116),(R Z7673 u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3593⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z5463,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨Z1628,(R Z6858 u104 104),Z1628,Z1628⟩,⟨Z2802,(R Z7790 u128 128),Z2802,Z2802⟩,Z3818⟩,⟨⟨(R u18 Z898 18),Z6122,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1995 101),(R Z7150 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4248⟩,⟨⟨(R u85 Z1190 85),(R Z6470 u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2284 37),(R Z7431 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3280,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4862 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1469 u21 21),(R Z6770 u77 77),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2677 116),(R (R Z7697 u94 94) u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3641⟩,⟨⟨Z582,Z5691,Z582,Z582⟩,⟨Z1726,(R Z7058 u77 77),Z1726,Z1726⟩,⟨Z2850,(R (R Z7842 u110 110) u128 128),Z2850,Z2850⟩,Z3866⟩,⟨⟨(R u91 Z980 91),(R (R Z6234 u77 77) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),(R (R (R Z7301 u77 77) u80 80) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3117 57),Z4316⟩,⟨⟨Z1232,(R (R Z6504 u94 94) u104 104),Z1232,Z1232⟩,⟨Z2389,(R Z7451 u80 80),Z2389,Z2389⟩,Z3382,Z4600⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5210,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1526 u14 14),(R (R Z6792 u80 80) u128 128),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u116 Z2696 116),(R (R Z7731 u94 94) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3713⟩,⟨⟨Z727,(R Z5848 u56 56),Z727,Z727⟩,⟨Z1817,Z7108,Z1817,Z1817⟩,(R u121 Z2931 121),(R Z4004 u8 8)⟩,⟨⟨(R u85 Z1070 85),(R Z6288 u77 77),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2191 u44 44),(R (R (R Z7345 u77 77) u94 94) u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z3173,Z4400⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6546 u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2431,(R (R (R Z7478 u80 80) u110 110) u128 128),Z2431,Z2431⟩,Z3463,(R Z4660 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4770 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1385 91),(R Z6621 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2529 121),Z7650,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3547⟩,⟨⟨(R u70 Z382 70),Z5421,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u91 Z1598 91),(R Z6842 u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,Z7766,Z2758,Z2758⟩,Z3780⟩,⟨⟨Z784,(R Z6006 u110 110),Z784,Z784⟩,⟨(R u101 Z1891 101),Z7134,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2955 57),(R Z4108 u56 56)⟩,⟨⟨Z1158,(R Z6339 u80 80),Z1158,Z1158⟩,⟨(R u108 Z2265 108),(R (R (R Z7376 u77 77) u104 104) u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3259 u128 128),Z4492⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4811 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1404 27),Z6738,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2592 u82 82),Z7679,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3598⟩,⟨⟨(R u27 Z515 27),Z5471,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6869 u110 110),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2806,(R (R Z7806 u104 104) u110 110),Z2806,Z2806⟩,Z3833⟩,⟨⟨(R u18 Z906 18),Z6136,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u101 Z1999 101),(R Z7161 u110 110),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4268⟩,⟨⟨Z1201,Z6475,Z1201,Z1201⟩,⟨(R u101 Z2313 101),(R (R Z7435 u80 80) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3288 u56 56),Z4556⟩⟩,⟨⟨⟨Z141,(R Z4867 u8 8),Z141,Z141⟩,⟨Z1502,(R Z6776 u77 77),Z1502,Z1502⟩,⟨(R u116 Z2682 116),(R (R Z7704 u94 94) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3661⟩,⟨⟨(R u74 Z593 74),(R Z5734 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1759,(R Z7066 u77 77),Z1759,Z1759⟩,Z2856,Z3876⟩,⟨⟨(R u18 Z992 18),(R Z6246 u77 77),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2117,(R (R (R Z7306 u77 77) u80 80) u128 128),Z2117,Z2117⟩,(R u121 Z3136 121),Z4336⟩,⟨⟨Z1237,(R Z6521 u94 94),Z1237,Z1237⟩,⟨(R Z2403 u39 39),(R Z7456 u80 80),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3388,Z4616⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z5215,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u27 Z1559 27),(R Z6821 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,Z7736,Z2700,Z2700⟩,Z3721⟩,⟨⟨Z733,(R Z5966 u77 77),Z733,Z733⟩,⟨Z1825,Z7113,Z1825,Z1825⟩,(R u121 Z2935 121),(R Z4020 u8 8)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6306 u80 80) u94 94),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2197 108),(R (R (R Z7352 u77 77) u94 94) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3180,Z4416⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6558,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2435,(R Z7486 u80 80),Z2435,Z2435⟩,Z3471,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4774 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1390 91),(R Z6653 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u18 Z2551 18),Z7655,(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3572⟩,⟨⟨Z406,Z5443,Z406,Z406⟩,⟨Z1617,(R Z6847 u128 128),Z1617,Z1617⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7773 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3791⟩,⟨⟨(R Z802 u8 8),Z6019,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1896 101),(R Z7139 u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2976 121),Z4192⟩,⟨⟨(R Z1170 u21 21),(R (R Z6346 u80 80) u128 128),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2269 108),(R Z7390 u77 77),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3265,Z4508⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4838 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1425 91),Z6743,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2616 u52 52),(R Z7686 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3614⟩,⟨⟨(R u27 Z528 27),Z5591,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6875,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2824,(R (R Z7811 u104 104) u128 128),Z2824,Z2824⟩,Z3841⟩,⟨⟨(R u27 Z941 27),(R Z6146 u110 110),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z7166 u128 128),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R (R Z3076 u44 44) u52 52),Z4284⟩,⟨⟨Z1212,Z6484,Z1212,Z1212⟩,⟨(R Z2350 u38 38),(R (R Z7441 u80 80) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3331,Z4572⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4888 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1511,(R (R Z6782 u80 80) u94 94),Z1511,Z1511⟩,⟨(R u116 Z2687 116),(R (R Z7710 u94 94) u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3670⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z5770 u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1765,(R Z7073 u80 80),Z1765,Z1765⟩,Z2889,Z3883⟩,⟨⟨(R Z1014 u52 52),(R Z6258 u77 77),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2145 108),(R (R Z7335 u77 77) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3144 121),(R Z4356 u56 56)⟩,⟨⟨Z1243,(R (R Z6529 u94 94) u128 128),Z1243,Z1243⟩,⟨Z2409,(R (R (R Z7462 u80 80) u104 104) u110 110),Z2409,Z2409⟩,Z3437,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5221,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u27 Z1566 27),Z6827,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2712 37),(R (R Z7742 u104 104) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3743⟩,⟨⟨Z739,(R Z5972 u80 80),Z739,Z739⟩,⟨Z1848,(R Z7118 u94 94),Z1848,Z1848⟩,(R u121 Z2943 121),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u18 Z1106 18),(R Z6312 u80 80),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z2222,(R Z7357 u77 77),Z2222,Z2222⟩,(R (R (R Z3208 u94 94) u110 110) u128 128),Z4436⟩,⟨⟨Z1307,(R Z6570 u104 104),Z1307,Z1307⟩,⟨Z2443,(R Z7634 u94 94),Z2443,Z2443⟩,Z3488,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4786 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1395 27),(R (R Z6670 u110 110) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2562 u52 52),(R Z7662 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3578⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5457,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1622,Z6853,Z1622,Z1622⟩,⟨Z2792,(R Z7784 u110 110),Z2792,Z2792⟩,Z3813⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6023,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7144 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2980 121),Z4228⟩,⟨⟨Z1182,Z6454,Z1182,Z1182⟩,⟨(R u108 Z2275 108),(R Z7425 u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3271,Z4524⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4855 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1429 91),(R (R Z6764 u77 77) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2646,(R Z7692 u94 94),Z2646,Z2646⟩,Z3633⟩,⟨⟨(R u91 Z557 91),Z5636,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6882 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7834 u110 110),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3861⟩,⟨⟨(R u91 Z971 91),Z6159,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),(R (R (R Z7296 u77 77) u80 80) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57),(R Z4300 u56 56)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z6498 u94 94),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7445 u80 80) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3352,Z4584⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4956,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1521 u14 14),(R (R Z6787 u80 80) u110 110),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u116 Z2692 116),(R (R (R Z7722 u94 94) u110 110) u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3692⟩,⟨⟨(R Z643 u14 14),(R Z5798 u56 56),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1812,(R Z7079 u80 80),Z1812,Z1812⟩,(R u57 Z2915 57),(R Z3984 u8 8)⟩,⟨⟨(R u116 Z1034 116),(R (R Z6264 u77 77) u104 104),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7341 u77 77),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,Z3161,Z4380⟩,⟨⟨Z1247,Z6534,Z1247,Z1247⟩,⟨Z2424,(R (R (R Z7467 u80 80) u104 104) u128 128),Z2424,Z2424⟩,Z3445,Z4652⟩⟩,⟨⟨⟨Z332,Z5316,Z332,Z332⟩,⟨(R u91 Z1584 91),(R (R Z6831 u94 94) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2734 101),(R (R Z7747 u104 104) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3750⟩,⟨⟨Z749,Z5991,Z749,Z749⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7123 u94 94),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2947 57),(R Z4048 u8 8)⟩,⟨⟨(R u85 (R u70 Z1124 70) 85),(R Z6316 u80 80),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u108 Z2254 108),(R (R Z7362 u77 77) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3219,Z4460⟩,⟨⟨(R u27 Z1377 27),(R Z6600 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2450,(R Z7640 u94 94),Z2450,Z2450⟩,Z3508,Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24855 ok24855)
