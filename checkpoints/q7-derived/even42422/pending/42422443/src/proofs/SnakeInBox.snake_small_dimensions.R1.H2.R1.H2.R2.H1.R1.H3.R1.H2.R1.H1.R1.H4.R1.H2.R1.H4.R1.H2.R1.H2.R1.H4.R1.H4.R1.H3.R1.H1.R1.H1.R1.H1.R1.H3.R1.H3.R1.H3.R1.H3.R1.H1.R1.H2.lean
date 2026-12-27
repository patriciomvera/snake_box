import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s16358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153051255569743880) (lf 57349) (lf 57349)) (lf 1564839) (lf 13429734148749317144620) (lf 15034024003)) (node (node (lf 1812127763) (lf 8707908114877520871436) (lf 1812127763) (lf 1812127763)) (lf 140750441922744) (lf 8389566549) (lf 1080987067951743028)) (node (node (lf 6375596047) (lf 8117360116132747804708) (lf 6375596047) (lf 6375596047)) (lf 14832804051) (lf 70926889590897) (lf 1044912086343639052)) (node (node (lf 59926672416781) (lf 999920069864292412) (lf 59926672416781) (lf 59926672416781)) (lf 59930430971941) (lf 3440961) (lf 1044912086343319560))) (node (node (node (lf 1089541) (lf 738667308729532428) (lf 1089541) (lf 1089541)) (lf 16711622837) (lf 131957436235950) (lf 1008901984511967260)) (node (node (lf 954862087519273092) (lf 1071934784022216718) (lf 954862087519273092) (lf 954862087519273092)) (lf 127008023060679) (lf 2039929) (lf 131956429357168)) (node (node (lf 11208532131) (lf 122057602613296) (lf 11208532131) (lf 11208532131)) (lf 8120885333) (lf 3547567) (lf 12013830180)) (node (node (lf 97318524477583) (lf 1153030364848586822) (lf 97318524477583) (lf 97318524477583)) (lf 9003074085041038983332) (lf 3260753) (lf 999883785980035080))) (node (node (node (lf 4764803079) (lf 129751768203276) (lf 4764803079) (lf 4764803079)) (lf 68723570860085) (lf 62129454063665) (lf 1008923975550156840)) (node (node (lf 3825410057) (lf 129752707727386) (lf 3825410057) (lf 3825410057)) (lf 1941701) (lf 70926889492541) (lf 1135039062526099568)) (node (node (lf 1368103) (lf 122058944790596) (lf 1368103) (lf 1368103)) (lf 1567303803656110108) (lf 3326223) (lf 15839158380)) (node (node (lf 12953460911) (lf 8707863122861712195676) (lf 12953460911) (lf 12953460911)) (lf 9076870067985174806694) (lf 3391845) (lf 15570108424))) (node (node (node (lf 1206988890263601156) (lf 8191246158425383026700) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12819325103) (lf 2007267) (lf 8855301941074556616748)) (node (node (lf 51129237069837) (lf 1153006175592775706) (lf 51129237069837) (lf 51129237069837)) (lf 184725470322766) (lf 141304358985967) (lf 806229005090111500)) (node (node (lf 89464347826477860678582308) (lf 122060555403356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 123160269340830) (lf 3211569) (lf 1044956071842349148)) (node (lf 1466515) (lf 136905372803301) (lf 3359091) (lf 999906875724562440)))) (node (node (node (node (lf 90119) (lf 8781289767206029213708) (lf 90119) (lf 90119)) (lf 1515577) (lf 16980484325) (lf 1008901984243531800)) (node (node (lf 14161207443) (lf 6493992582353198022670) (lf 14161207443) (lf 14161207443)) (lf 565315) (lf 16712114357) (lf 123158725607482)) (node (node (lf 122606218076303) (lf 8117459195324550135844) (lf 122606218076303) (lf 122606218076303)) (lf 1761367) (lf 141304359002361) (lf 806229005224329230)) (node (node (lf 59927477723149) (lf 8560280149878373056580) (lf 59927477723149) (lf 59927477723149)) (lf 107598678076773038304280612) (lf 3227973) (lf 693632409685573640))) (node (node (node (lf 2483134469) (lf 8117306059743079727116) (lf 2483134469) (lf 2483134469)) (lf 12416524441) (lf 62129856946281) (lf 123158725361692)) (node (node (lf 10268893319) (lf 8117459183229922230286) (lf 10268893319) (lf 10268893319)) (lf 126458200121478) (lf 141303956185273) (lf 1080989268317175908)) (node (node (lf 55528357437477) (lf 13153894460) (lf 55528357437477) (lf 55528357437477)) (lf 189121772027928) (lf 3227913) (lf 999897534573559844)) (node (node (lf 131403519221903) (lf 8781650087062056714310) (lf 131403519221903) (lf 131403519221903)) (lf 61029808136231) (lf 3227993) (lf 11006148616))) (node (node (node (lf 13355835527) (lf 891789696731414540) (lf 13355835527) (lf 13355835527)) (lf 68723570810925) (lf 141303419363565) (lf 9150611973642008690728)) (node (node (lf 85232590831888008332066826) (lf 990876586591354906) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1941645) (lf 114852675792889672658419772) (lf 8855473108646722584676)) (node (node (lf 11745435815) (lf 120959567364166) (lf 11745435815) (lf 11745435815)) (lf 1135030266232471708) (lf 3178785) (lf 107764152565820)) (node (node (lf 12953460909) (lf 9445795936206219739228) (lf 12953460909) (lf 12953460909)) (lf 57731273498665) (lf 3457383) (lf 882802288551657480))) (node (node (node (lf 1171471) (lf 999876089399083020) (lf 1171471) (lf 1171471)) (lf 17114325151) (lf 2023603) (lf 1035951071141085228)) (node (node (lf 6241624093) (lf 9445723842328297963546) (lf 6241624093) (lf 6241624093)) (lf 184725470322766) (lf 141304358756543) (lf 12013633548)) (node (node (lf 101716705222821) (lf 129757271130206) (lf 101716705222821) (lf 101716705222821)) (lf 140752589668572) (lf 3391797) (lf 1071984262045827123)) (node (lf 12416622757) (lf 9150666052579047833768) (lf 3252619) (lf 990900775847247880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7231817308207136849932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362543129) (lf 1957999) (lf 123158725328920)) (node (node (lf 14295670931) (lf 108861181181966) (lf 14295670931) (lf 14295670931)) (lf 1459221260487139394) (lf 991351) (lf 1080987068757049408)) (node (node (lf 2080612377) (lf 990882084149657636) (lf 2080612377) (lf 2080612377)) (lf 122609976631495) (lf 141304224751841) (lf 882803942785318926)) (node (node (lf 129753983254668) (lf 8560289157077627813956) (lf 129753983254668) (lf 129753983254668)) (lf 130307766132901) (lf 3211591) (lf 78069352218632))) (node (node (node (lf 11074117765) (lf 96766418878476) (lf 11074117765) (lf 11074117765)) (lf 67624059232283) (lf 62129856913489) (lf 7084360464600666636328)) (node (node (lf 10671546503) (lf 8781641049076476379150) (lf 10671546503) (lf 10671546503)) (lf 15570903238) (lf 1121531563521933496) (lf 1117024662405972080)) (node (node (lf 125906229469349) (lf 14898937916) (lf 125906229469349) (lf 125906229469349)) (lf 8255152219) (lf 3195149) (lf 13289021510)) (node (node (lf 1450033) (lf 1044957166320730192) (lf 1450033) (lf 1450033)) (lf 131407277777095) (lf 3277149) (lf 1071946878649925640))) (node (node (node (lf 1188972292462395396) (lf 1071933684510588940) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 4362592315) (lf 141303419363505) (lf 6862999537914772619308)) (node (node (lf 102265185861787) (lf 8117450182627737239578) (lf 102265185861787) (lf 102265185861787)) (lf 7449747535) (lf 1153060609606975724) (lf 98415686025224)) (node (node (lf 15503581351) (lf 130855172161606) (lf 15503581351) (lf 15503581351)) (lf 12913288357382577635406) (lf 3293473) (lf 999906881429028932)) (node (lf 8855301943827497320616) (lf 66528037642341) (lf 3260781) (lf 107756703416328))) (node (node (node (lf 11745353871) (lf 1152998479011381260) (lf 11745353871) (lf 11745353871)) (lf 4362575921) (lf 1859795) (lf 123158725509166)) (node (node (lf 14832345229) (lf 108862657576996) (lf 14832345229) (lf 14832345229)) (lf 14430134419) (lf 9445881521099734106334) (lf 882782500765073420)) (node (node (lf 828759099802173604) (lf 8191246178216592326704) (lf 828759099802173604) (lf 828759099802173604)) (lf 17181712604) (lf 3424567) (lf 738667307118723080)) (node (lf 93696104730989123072213014) (lf 8255299691) (lf 3187075) (lf 122052099571720)))) (node (node (node (node (lf 1204359) (lf 8559982881516640485388) (lf 1204359) (lf 1204359)) (lf 8120639513) (lf 110621361578709332299202606) (lf 1117015863091724312)) (node (node (lf 954848893111255172) (lf 129751902421006) (lf 954848893111255172) (lf 954848893111255172)) (lf 1026937276696404100) (lf 2040055) (lf 9298239982621621616704)) (node (node (lf 158331687895064) (lf 107763951239216) (lf 158331687895064) (lf 158331687895064)) (lf 1108007568553951382) (lf 9482761497348356702400) (lf 882803943590625306)) (node (node (lf 11142112670088899641358) (lf 990900775847329862) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 130307497435301) (lf 3195211) (lf 84666422083592))) (node (node (node (lf 1105927) (lf 9395896332) (lf 1105927) (lf 1105927)) (lf 35738222026797) (lf 62129722695761) (lf 1035937876733116456)) (node (node (lf 1677910025) (lf 107762474844186) (lf 1677910025) (lf 1677910025)) (lf 647179) (lf 16980598971) (lf 1080987070233444438)) (node (node (lf 8412490009117514285188) (lf 17180917820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8255135771) (lf 3326221) (lf 2023504)) (node (node (lf 11216124835161333661736) (lf 1071986461069115472) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 131407143297191) (lf 3211615) (lf 13288128520))) (node (node (node (lf 122891) (lf 8560172032700990390284) (lf 122891) (lf 122891)) (lf 4228243487) (lf 974965) (lf 7084387488397454164012)) (node (node (lf 1946378253) (lf 8781532969282489057306) (lf 1946378253) (lf 1946378253)) (lf 5302181903) (lf 1153060609204256988) (lf 108863664209928)) (node (node (lf 57727112241161) (lf 15570108496) (lf 57727112241161) (lf 57727112241161)) (lf 140202833862871) (lf 3457321) (lf 999907980940656710)) (node (lf 417811) (lf 13282160193960349040680) (lf 3375473) (lf 127550328635400))) (node (node (node (lf 11812323468) (lf 9445723834631716569100) (lf 11812323468) (lf 11812323468)) (lf 96718788228421268288241712) (lf 2007157) (lf 8855464071760653877294)) (node (node (lf 2080595983) (lf 127554355527716) (lf 2080595983) (lf 2080595983)) (lf 6241820741) (lf 2105473) (lf 76973800554508)) (node (node (lf 33538393350181) (lf 9445723854422925869104) (lf 33538393350181) (lf 33538393350181)) (lf 126459139874978) (lf 3277117) (lf 891789696731021320)) (node (lf 1515671) (lf 68727060930661) (lf 3383707) (lf 1044957166320730120))))) (node (node (node (node (node (lf 90117) (lf 78074720927756) (lf 90117) (lf 90117)) (lf 1564823) (lf 13429788193594314407980) (lf 8855139800492854706200)) (node (node (lf 1237139) (lf 8781713105571002810380) (lf 1237139) (lf 1237139)) (lf 140750441922736) (lf 7852564565) (lf 1117015864970772532)) (node (node (lf 87421577519247) (lf 8191147092427720228900) (lf 87421577519247) (lf 87421577519247)) (lf 14295916741) (lf 70926889590849) (lf 1062947927746248716)) (node (node (lf 33538124849165) (lf 1044956066809086012) (lf 33538124849165) (lf 33538124849165)) (lf 57731139018789) (lf 3522881) (lf 1062926485121237000))) (node (node (node (lf 872488965) (lf 7231862344203410636812) (lf 872488965) (lf 872488965)) (lf 12953526441) (lf 139654084812974) (lf 1008908581581832220)) (node (node (lf 2080579607) (lf 8117450176030667472910) (lf 2080579607) (lf 2080579607)) (lf 126458200129735) (lf 113643749955258445950943288) (lf 136354475868280)) (node (node (lf 15235063971) (lf 129754184122416) (lf 15235063971) (lf 15235063971)) (lf 5839167513) (lf 3383707) (lf 882803944261713956)) (node (node (lf 131403519221927) (lf 8191345269503022563398) (lf 131403519221927) (lf 131403519221927)) (lf 1892455) (lf 3293521) (lf 1044919782924828680))) (node (node (node (lf 4764852231) (lf 130851279847436) (lf 4764852231) (lf 4764852231)) (lf 35738221977645) (lf 70926083956785) (lf 1117015864165466152)) (node (node (lf 12349284502) (lf 130852219371546) (lf 12349284502) (lf 12349284502)) (lf 1613965) (lf 70926889361469) (lf 1144046261780856944)) (node (node (lf 3154452519) (lf 129755526299716) (lf 3154452519) (lf 3154452519)) (lf 1567320846287716380) (lf 3162395) (lf 15972810803)) (node (node (lf 16174686383) (lf 8781650099156684619868) (lf 16174686383) (lf 16174686383)) (lf 1908841) (lf 3359079) (lf 15838576648))) (node (node (node (lf 1206988891270258698) (lf 8560181039900245147660) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12819325087) (lf 2007251) (lf 9298023798844391161900)) (node (node (lf 51131384569883) (lf 8560280126788628873242) (lf 51131384569883) (lf 51131384569883)) (lf 22549241934) (lf 141304358985951) (lf 1112473779751305228)) (node (node (lf 97318121824421) (lf 127558113624156) (lf 97318121824421) (lf 97318121824421)) (lf 139653010940062) (lf 3244337) (lf 1062970470351863900)) (node (lf 1482805) (lf 136904835899593) (lf 3391859) (lf 1044942872669356040)))) (node (node (node (node (lf 155655) (lf 6051225687487578062860) (lf 155655) (lf 155655)) (lf 3825639465) (lf 139104127590573) (lf 1008905282778464280)) (node (node (lf 14161240211) (lf 8707601871202370748430) (lf 14161240211) (lf 14161240211)) (lf 581699) (lf 16980549861) (lf 1080987068354396218)) (node (node (lf 122606218043535) (lf 8191246171619522560036) (lf 122606218043535) (lf 122606218043535)) (lf 5839151175) (lf 141304359002337) (lf 738668407637180430)) (node (node (lf 97318390243469) (lf 8707854102468317904964) (lf 97318390243469) (lf 97318390243469)) (lf 107598678058756990325784612) (lf 3260741) (lf 738668406630367240))) (node (node (node (lf 4630618117) (lf 8191093036038052151308) (lf 4630618117) (lf 4630618117)) (lf 16711622825) (lf 70926084202605) (lf 1080987066475347998)) (node (node (lf 14429659287) (lf 8707754993589701623822) (lf 14429659287) (lf 14429659287)) (lf 128106595147973) (lf 1153058410315284712) (lf 1117018065336205412)) (node (node (lf 95119098552483) (lf 13288128572) (lf 95119098552483) (lf 95119098552483)) (lf 189124053745688) (lf 3260681) (lf 12013928496)) (node (node (lf 131403384938639) (lf 8707908146763358076998) (lf 131403384938639) (lf 131403384938639)) (lf 108203214782563847118798886) (lf 3277145) (lf 882795691481792520))) (node (node (node (lf 13355901063) (lf 990868890009960460) (lf 13355901063) (lf 13355901063)) (lf 95509714830349899919622172) (lf 132507192107185) (lf 8855473075661373751336)) (node (node (lf 85232590957989897477251082) (lf 1062934181703024666) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 129757137633420) (lf 141304224719085) (lf 9150621013826612281444)) (node (node (lf 15503532199) (lf 122059079008326) (lf 15503532199) (lf 15503532199)) (lf 1826911) (lf 3211553) (lf 1112497972765573188)) (node (node (lf 12953460905) (lf 8707908159957497610334) (lf 12953460905) (lf 12953460905)) (lf 66528037642343) (lf 3309929) (lf 999895880608120840))) (node (node (node (lf 9961593097067773902854) (lf 1044912086343876620) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1581121) (lf 2056419) (lf 1080987067414872108)) (node (node (lf 51131384569869) (lf 8781713113267584204826) (lf 51131384569869) (lf 51131384569869)) (lf 22549495889) (lf 140204578824415) (lf 16577036300)) (node (node (lf 128104984289445) (lf 140752387571806) (lf 128104984289445) (lf 128104984289445)) (lf 15101313244) (lf 3424565) (lf 1071984262649856104)) (node (lf 134702591025317) (lf 9150666052578913616040) (lf 3408249) (lf 999907975236206600)))) (node (node (node (node (lf 1106053) (lf 7305604284502109274124) (lf 1106053) (lf 1106053)) (lf 8120705081) (lf 110621361578709332567834702) (lf 1008922874964770840)) (node (node (lf 12147990681) (lf 9530114062) (lf 12147990681) (lf 12147990681)) (lf 1459212463387459588) (lf 1040503) (lf 1117015865776078912)) (node (node (lf 4362330141) (lf 8707854084876131860516) (lf 4362330141) (lf 4362330141)) (lf 118211661586583) (lf 9482770506747171700928) (lf 806234503587856410)) (node (node (lf 1433647) (lf 8707863109667572662340) (lf 1433647) (lf 1433647)) (lf 134705812644037) (lf 3227975) (lf 1062927584632881160))) (node (node (node (lf 13221601413) (lf 9395732492) (lf 13221601413) (lf 13221601413)) (lf 94905178124558541550665754) (lf 70926084202577) (lf 7084387486198430908456)) (node (node (lf 14429708439) (lf 90170288537626) (lf 14429708439) (lf 14429708439)) (lf 15570903236) (lf 8389615707) (lf 1008923978502946900)) (node (node (lf 125905424130181) (lf 15570108476) (lf 125905424130181) (lf 125905424130181)) (lf 6241869851) (lf 3244301) (lf 655411)) (node (node (lf 26941189365801) (lf 1071978764487606352) (lf 26941189365801) (lf 26941189365801)) (lf 131407277777063) (lf 3293533) (lf 11811553288))) (node (node (node (lf 1188972293469052934) (lf 7305793435686459179020) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 4362592303) (lf 132507057856689) (lf 7084360466799689891884)) (node (node (lf 102265051635858) (lf 8191237158922709663770) (lf 102265051635858) (lf 102265051635858)) (lf 5436465167) (lf 1153060609606975708) (lf 98416625664008)) (node (node (lf 8486285992611741450374) (lf 140750776959046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12913148743045081579550) (lf 3326241) (lf 108863664291910)) (node (lf 434227) (lf 62129454227497) (lf 3309933) (lf 108856349261832))) (node (node (node (lf 95668115988614) (lf 8191345237617185357836) (lf 95668115988614) (lf 95668115988614)) (lf 8657575997) (lf 1859763) (lf 1026943872020545582)) (node (node (lf 120956816408716) (lf 11006509092) (lf 120956816408716) (lf 120956816408716)) (lf 1744981) (lf 9445881521099733975230) (lf 891811141905858572)) (node (node (lf 1044936279962468516) (lf 8191345257408394657840) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 6913040483) (lf 3473719) (lf 9395339272)) (node (lf 1515699) (lf 1941613) (lf 3219847) (lf 127550328799240)))) (node (node (node (node (lf 1335431) (lf 8707556834106585333772) (lf 1335431) (lf 1335431)) (lf 12953526453) (lf 140203907735727) (lf 1135030261601239064)) (node (node (lf 954862087519273106) (lf 130851414065166) (lf 954862087519273106) (lf 954862087519273106)) (lf 1630279) (lf 2089207) (lf 123159531028564)) (node (node (lf 158333969612828) (lf 108863462883376) (lf 158333969612828) (lf 158333969612828)) (lf 1108003719927611542) (lf 3252619) (lf 891811142845382682)) (node (node (lf 11142328850567662002214) (lf 999907975236288582) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 9003074085041039229124) (lf 3178833) (lf 882790193923571720))) (node (node (node (lf 1006706695) (lf 120955675049996) (lf 1006706695) (lf 1006706695)) (lf 35738222026781) (lf 70926084186193) (lf 1080973873006903336)) (node (node (lf 1677910025) (lf 10335420442) (lf 1677910025) (lf 1677910025)) (lf 876635) (lf 17114816699) (lf 1117015867252473942)) (node (node (lf 8412526037914533249156) (lf 108864805060676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1810525) (lf 3162383) (lf 14765416540)) (node (node (lf 11879702701) (lf 1153051255569743952) (lf 11879702701) (lf 11879702701)) (lf 9076870068535266394278) (lf 3277151) (lf 655368))) (node (node (node (lf 221195) (lf 9445615748240659480588) (lf 221195) (lf 221195)) (lf 8523341871) (lf 958563) (lf 1008908582655574060)) (node (node (lf 4093878299) (lf 891797393983979546) (lf 4093878299) (lf 4093878299)) (lf 7449862223) (lf 2089087) (lf 7986610184)) (node (node (lf 26940786647049) (lf 15838576720) (lf 26940786647049) (lf 26940786647049)) (lf 123710025162911) (lf 3359023) (lf 120958292295760)) (node (lf 1482931) (lf 132506789404901) (lf 3441009) (lf 130849266171912))) (node (node (node (lf 1441934) (lf 8560289126291302236172) (lf 1441934) (lf 1441934)) (lf 141300197744817) (lf 8121131109) (lf 1008908583192444980)) (node (node (lf 4228112411) (lf 129753378816036) (lf 4228112411) (lf 4228112411)) (lf 7852499029) (lf 70927023808625) (lf 990868890009886732)) (node (node (lf 26941055082509) (lf 990899676335603772) (lf 26941055082509) (lf 26941055082509)) (lf 1876069) (lf 3309885) (lf 76971182751752)) (node (lf 1564851) (lf 62129722662957) (lf 3473791) (lf 1062971565098647560))))) (node (node (node (node (node (lf 155653) (lf 7231763265011608305676) (lf 155653) (lf 155653)) (lf 1368215) (lf 13429788191944845590572) (lf 8855148807692109463576)) (node (node (lf 1269907) (lf 6051225688587089690638) (lf 1269907) (lf 1269907)) (lf 1153027620231119024) (lf 16980582645) (lf 1135030263480287284)) (node (node (lf 122606218076311) (lf 990882084149493796) (lf 122606218076311) (lf 122606218076311)) (lf 14832804037) (lf 70926889525313) (lf 1071955127001006092)) (node (node (lf 59927477723173) (lf 8117459212916736180292) (lf 59927477723173) (lf 59927477723173)) (lf 64328745918533) (lf 3547567) (lf 1071933684510195720))) (node (node (node (lf 2483101701) (lf 7305649320498383061004) (lf 2483101701) (lf 2483101701)) (lf 12953526425) (lf 1144046262788341934) (lf 1008911880116764700)) (node (node (lf 10268893331) (lf 8707745986390446866446) (lf 10268893331) (lf 10268893331)) (lf 117661167575174) (lf 141303956283625) (lf 139653010751614)) (node (node (lf 1017911383462019235) (lf 130853695766576) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 8120885273) (lf 3178761) (lf 891811143516471332)) (node (node (lf 105015240155279) (lf 8707854103567829532742) (lf 105015240155279) (lf 105015240155279)) (lf 61029942616135) (lf 3342673) (lf 1062934181702746120))) (node (node (node (lf 10134610055) (lf 8781442889593360089100) (lf 10134610055) (lf 10134610055)) (lf 68723839311925) (lf 111225898279995991730552880) (lf 8486529186987256873000)) (node (node (lf 1269787) (lf 7231916395095520575514) (lf 1269787) (lf 1269787)) (lf 1941725) (lf 68727329366109) (lf 1135043460572610680)) (node (node (lf 6912548903) (lf 130855037943876) (lf 6912548903) (lf 6912548903)) (lf 1567320846287667228) (lf 3195163) (lf 15973376110)) (node (node (lf 106114751766697) (lf 8707908158857985982556) (lf 106114751766697) (lf 106114751766697)) (lf 62129454243941) (lf 3408231) (lf 15972810760))) (node (node (node (lf 9887652997285959254020) (lf 8707754992490189996044) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 17114325179) (lf 2007219) (lf 123158725492780)) (node (node (lf 4093878285) (lf 8707854079378573721626) (lf 4093878285) (lf 4093878285)) (lf 184725470322766) (lf 141304358887647) (lf 738667308125552652)) (node (node (lf 128104447402149) (lf 129757136912476) (lf 128104447402149) (lf 128104447402149)) (lf 139652943757470) (lf 3309873) (lf 1071977669606621276)) (node (lf 11363716799950966136882) (lf 9150666052579048063144) (lf 3473779) (lf 1071964470836232200)))) (node (node (node (node (lf 548871) (lf 84671790792716) (lf 548871) (lf 548871)) (lf 8120639541) (lf 15906676909) (lf 1008911879848329240)) (node (node (lf 12147957907) (lf 8781388847497343172622) (lf 12147957907) (lf 12147957907)) (lf 811075) (lf 16980549845) (lf 1135030263882940474)) (node (node (lf 122608365592719) (lf 8781541981979301953572) (lf 122608365592719) (lf 122608365592719)) (lf 6376054855) (lf 141304359002305) (lf 738668412200583182)) (node (node (lf 130304007577765) (lf 8781641078763290329156) (lf 130304007577765) (lf 130304007577765)) (lf 128108474425541) (lf 3342661) (lf 9529573384))) (node (node (node (lf 4630814725) (lf 8560027917512914272268) (lf 4630814725) (lf 4630814725)) (lf 16711622809) (lf 62129856946257) (lf 9372026940224896368670)) (node (node (lf 10671546515) (lf 8191345238716696985614) (lf 10671546515) (lf 10671546515)) (lf 13490503876) (lf 9445854497302812360888) (lf 1080990367828803686)) (node (node (lf 125905424130211) (lf 655420) (lf 125905424130211) (lf 125905424130211)) (lf 6376104027) (lf 3326217) (lf 1466428)) (node (node (lf 131404458745999) (lf 1044956066809086032) (lf 131404458745999) (lf 131404458745999)) (lf 108203214755541699262988326) (lf 3178845) (lf 990882084149297160))) (node (node (node (lf 13356032135) (lf 999876089398919180) (lf 13356032135) (lf 13356032135)) (lf 95509714830349899516968988) (lf 141303419363561) (lf 9150620980841263448104)) (node (node (lf 85232590957988797898440714) (lf 1071941381091983386) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 5436465223) (lf 141304224653533) (lf 9150666049822886068324)) (node (node (lf 11745419427) (lf 127556637229126) (lf 11745419427) (lf 11745419427)) (lf 69825364451415) (lf 3244321) (lf 107764152664132)) (node (node (lf 16174686377) (lf 8781713150650979549278) (lf 16174686377) (lf 16174686377)) (lf 62129454243881) (lf 3178861) (lf 1044931877552914440))) (node (node (node (lf 9961593105863866925062) (lf 1062926485121794060) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 4362592317) (lf 2056403) (lf 1117015864433901612)) (node (node (lf 10537361549) (lf 11006345252) (lf 10537361549) (lf 10537361549)) (lf 6107603027) (lf 140204578824383) (lf 882782497342382092)) (node (node (lf 128105521160357) (lf 130857453863016) (lf 128105521160357) (lf 128105521160357)) (lf 140752589668572) (lf 3359031) (lf 639588113840177160)) (node (lf 1098979476296319140) (lf 7449976939) (lf 3424633) (lf 1062958370958917640)))) (node (node (node (node (lf 1204357) (lf 693631313797922828) (lf 1204357) (lf 1204357)) (lf 3825541145) (lf 110620845065368920025317422) (lf 1008923974476415000)) (node (node (lf 12147957893) (lf 120955809267726) (lf 12147957893) (lf 12147957893)) (lf 1459221259480481796) (lf 974951) (lf 1135030264285593664)) (node (node (lf 4362330137) (lf 8781650068370359042084) (lf 4362330137) (lf 4362330137)) (lf 122609976533143) (lf 9482770506746634698944) (lf 12013748250)) (node (node (lf 61026184060943) (lf 8781650085962545086532) (lf 61026184060943) (lf 61026184060943)) (lf 128108474179749) (lf 3260743) (lf 738675003700232200))) (node (node (node (lf 1351813) (lf 107761535320076) (lf 1351813) (lf 1351813)) (lf 137451705688242) (lf 62129856716849) (lf 123158725460008)) (node (node (lf 14429642887) (lf 7231862351899992031258) (lf 14429642887) (lf 14429642887)) (lf 745551) (lf 8389615675) (lf 1080987070099226708)) (node (node (lf 6641602578041397330052) (lf 15838576700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8255168603) (lf 3260685) (lf 1466448)) (node (node (lf 62126769446959) (lf 1153043558988234832) (lf 62126769446959) (lf 62126769446959)) (lf 128108608413863) (lf 3342685) (lf 491528))) (node (node (node (lf 1188972293469052932) (lf 8117450174931155845132) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 4362592287) (lf 141303419347121) (lf 1008905284120641580)) (node (node (lf 102265185853586) (lf 8560172040397571784730) (lf 102265185853586) (lf 102265185853586)) (lf 6375989319) (lf 1153060609606910172) (lf 1466376)) (node (node (lf 1384489) (lf 14764703824) (lf 1384489) (lf 1384489)) (lf 12913288357382577569822) (lf 3375401) (lf 135802974240838)) (node (lf 483379) (lf 66527500738601) (lf 3285391) (lf 120952453562376))) (node (node (node (lf 11879440525) (lf 8560280119092047478796) (lf 11879440525) (lf 11879440525)) (lf 8657575993) (lf 1728691) (lf 1080987067549089838)) (node (node (lf 1302559) (lf 120957285662756) (lf 1302559) (lf 1302559)) (lf 5704933445) (lf 9445881518900173848766) (lf 76971183071244)) (node (node (lf 1044936280432255142) (lf 8560280138883256778800) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 15504023779) (lf 3522871) (lf 76969840574472)) (node (lf 1564857) (lf 68727060930667) (lf 3416479) (lf 1062970465587003400)))) (node (node (node (node (lf 1335443) (lf 8781343810401557757964) (lf 1335443) (lf 1335443)) (lf 12416622761) (lf 140203773452463) (lf 7084306414808068325404)) (node (node (lf 954862087250788484) (lf 882783596854083598) (lf 954862087250788484) (lf 954862087250788484)) (lf 12027664488512300269574) (lf 2023655) (lf 123159665246294)) (node (node (lf 158333969612824) (lf 11811815472) (lf 158333969612824) (lf 158333969612824)) (lf 1108007568553853078) (lf 3318163) (lf 990890334647713818)) (node (node (lf 91277957943850287122137102) (lf 1062958370958999622) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8707908163813707907236) (lf 3211601) (lf 84667764260872))) (node (node (node (lf 1543577607) (lf 122055186694156) (lf 1543577607) (lf 1543577607)) (lf 68723839311931) (lf 62129722499121) (lf 1117002670025932840)) (node (node (lf 3825410057) (lf 120956614574106) (lf 3825410057) (lf 3825410057)) (lf 12175328519692063621130) (lf 2072701) (lf 1080990369439416422)) (node (node (lf 8412526040113556504708) (lf 13153992772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 51133398294557) (lf 3211535) (lf 15570108467)) (node (node (lf 106114751783081) (lf 1153052355081388112) (lf 106114751783081) (lf 106114751783081)) (lf 9076843046387410583718) (lf 3318163) (lf 14764703752))) (node (node (node (lf 1155085) (lf 891789697402585100) (lf 1155085) (lf 1155085)) (lf 12953575599) (lf 111830139851395718072385586) (lf 9297996777246626889772)) (node (node (lf 6241361947) (lf 8117459189826991996954) (lf 6241361947) (lf 6241361947)) (lf 6375989263) (lf 70927023726687) (lf 120958292295688)) (node (node (lf 57727112224777) (lf 15972810832) (lf 57727112224777) (lf 57727112224777)) (lf 140202833862815) (lf 3440943) (lf 135805658841168)) (node (lf 1532083) (lf 128108608659625) (lf 3482023) (lf 891820483057057800))) (node (node (node (lf 1441932) (lf 8707863078881247084556) (lf 1441932) (lf 1441932)) (lf 141300197695665) (lf 8121131061) (lf 1008911881727377460)) (node (node (lf 6375596059) (lf 130852890460196) (lf 6375596059) (lf 6375596059)) (lf 7852433477) (lf 70927023808577) (lf 990890333708189708)) (node (node (lf 33538393350157) (lf 1071964470836232252) (lf 33538393350157) (lf 33538393350157)) (lf 59930162520133) (lf 3350935) (lf 990868890009567240)) (node (lf 1466535) (lf 68726792429613) (lf 1080969471201927232) (lf 1062977062656868360))))) (node (node (node (node (node (lf 548869) (lf 8117206980551277395980) (lf 548869) (lf 548869)) (lf 9076653869361316282518) (lf 16175177957) (lf 1008900884731887640)) (node (node (lf 1728659) (lf 90169483231246) (lf 1728659) (lf 1728659)) (lf 140750441873584) (lf 16712114405) (lf 1008911882130030650)) (node (node (lf 105014032031887) (lf 8191237164420267802660) (lf 105014032031887) (lf 105014032031887)) (lf 1098999269653364932) (lf 70926621089857) (lf 1153019920293822476)) (node (node (lf 59926403915789) (lf 8707755023276515573828) (lf 59926403915789) (lf 59926403915789)) (lf 59930162274341) (lf 3195205) (lf 1152998479010824200))) (node (node (node (lf 4630585349) (lf 738667310071709708) (lf 4630585349) (lf 4630585349)) (lf 16711688377) (lf 1974385) (lf 8855301932278463594524)) (node (node (lf 10671562903) (lf 8781532962685419290638) (lf 10671562903) (lf 10671562903)) (lf 126457260597382) (lf 136905641238713) (lf 1035953272043389028)) (node (node (lf 1351717) (lf 140749300564016) (lf 1351717) (lf 1351717)) (lf 8120868889) (lf 3211529) (lf 1112497970618089508)) (node (node (lf 131404458762415) (lf 8707863110767084290118) (lf 131404458762415) (lf 131404458762415)) (lf 61029808365639) (lf 3211609) (lf 1071941381091704840))) (node (node (node (lf 11208351879) (lf 882782497342455820) (lf 11208351879) (lf 11208351879)) (lf 68723839311917) (lf 132507192107241) (lf 8855464068462118993960)) (node (node (lf 50029859676187) (lf 882790193923850266) (lf 50029859676187) (lf 50029859676187)) (lf 1810573) (lf 68726792364093) (lf 1144050659827368056)) (node (node (lf 6912598055) (lf 13288210502) (lf 6912598055) (lf 6912598055)) (lf 14832803997) (lf 3277083) (lf 15972884590)) (node (node (lf 11879686313) (lf 8781713149551467921500) (lf 11879686313) (lf 11879686313)) (lf 66527500755045) (lf 3424615) (lf 17180917768))) (node (node (node (lf 11611119757) (lf 990868890010124300) (lf 11611119757) (lf 11611119757)) (lf 17114325167) (lf 2056439) (lf 1026930677746794540)) (node (node (lf 6241361933) (lf 8781641055673546145818) (lf 6241361933) (lf 6241361933)) (lf 184725470322766) (lf 141304358887615) (lf 9395658764)) (node (node (lf 128104984289447) (lf 130856648556636) (lf 128104984289447) (lf 128104984289447)) (lf 141302345490653) (lf 3375413) (lf 1153042462899437660)) (node (lf 11363716797751741530148) (lf 8855486620552901755048) (lf 3539315) (lf 1153029265336860680)))) (node (node (node (node (lf 548883) (lf 693631312455745548) (lf 548883) (lf 548883)) (lf 4362543145) (lf 1135039063399366828) (lf 8855301930079440338968)) (node (node (lf 12147990675) (lf 107761669537806) (lf 12147990675) (lf 12147990675)) (lf 1613893) (lf 16980549813) (lf 123158725656640)) (node (node (lf 999903581552459926) (lf 9445624768634053771300) (lf 999903581552459926) (lf 999903581552459926)) (lf 5839052823) (lf 141304358969537) (lf 12013649934)) (node (node (lf 130303739076749) (lf 9445723865418042146884) (lf 130303739076749) (lf 130303739076749)) (lf 130307497681061) (lf 3162439) (lf 792711602964119560))) (node (node (node (lf 1155205) (lf 8707601870102859120652) (lf 1155205) (lf 1155205)) (lf 1531963) (lf 62129856946225) (lf 7084324435803647606824)) (node (node (lf 14429642899) (lf 8707854072781503954958) (lf 14429642899) (lf 14429642899)) (lf 127556839325892) (lf 1153058410315284664) (lf 1117019164847833190)) (node (node (lf 95119098552453) (lf 14764703804) (lf 95119098552453) (lf 95119098552453)) (lf 6241869907) (lf 3178765) (lf 13154803780)) (node (node (lf 855780697969049742) (lf 1153042459476590672) (lf 855780697969049742) (lf 855780697969049742)) (lf 128108608643271) (lf 3195229) (lf 999889283538255880))) (node (node (node (lf 1188963496369373188) (lf 1044912086343712780) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1564735) (lf 132507192074417) (lf 9150666016837537234984)) (node (node (lf 86871888846994) (lf 7305793443383040573466) (lf 86871888846994) (lf 86871888846994)) (lf 6376005711) (lf 9445872513900345131228) (lf 9150666050922397696102)) (node (node (lf 15503515811) (lf 129755660517446) (lf 15503515811) (lf 15503515811)) (lf 52232909938719) (lf 3277089) (lf 990899682174271556)) (node (node (lf 16174817457) (lf 8781713156148537688168) (lf 16174817457) (lf 16174817457)) (lf 66527500754985) (lf 3195245) (lf 1071953475719790600))) (node (node (node (lf 10671480967) (lf 1071933684510752780) (lf 10671480967) (lf 10671480967)) (lf 4362575929) (lf 2056371) (lf 1135030262943416364)) (node (node (lf 14832345243) (lf 107763145932836) (lf 14832345243) (lf 14832345243)) (lf 14430150867) (lf 140203773386943) (lf 882803942651101196)) (node (node (lf 128105521225897) (lf 130857722298476) (lf 128105521225897) (lf 128105521225897)) (lf 17181712606) (lf 3408183) (lf 693631310173929480)) (node (lf 466983) (lf 8255283307) (lf 3449251) (lf 120952453726216)))) (node (node (node (node (lf 1335429) (lf 8117261023746805940236) (lf 1335429) (lf 1335429)) (lf 8120639529) (lf 110621361578709332567638062) (lf 1080987066072694808)) (node (node (lf 810733705035399300) (lf 127552879132686) (lf 810733705035399300) (lf 810733705035399300)) (lf 14295834821) (lf 974935) (lf 1144037463540351040)) (node (node (lf 1297071879068287000) (lf 11811651632) (lf 1297071879068287000) (lf 1297071879068287000)) (lf 1108007568553951430) (lf 9482770504547611443392) (lf 98416625942554)) (node (node (lf 61026049777679) (lf 8781713136357328388164) (lf 61026049777679) (lf 61026049777679)) (lf 134706081079461) (lf 3162443) (lf 10334978056))) (node (node (node (lf 1613957) (lf 108861046964236) (lf 1613957) (lf 1613957)) (lf 35738222026805) (lf 70926084186217) (lf 1026930677478359080)) (node (node (lf 1253401) (lf 8781388854094412939290) (lf 1253401) (lf 1253401)) (lf 876623) (lf 17114833147) (lf 1117015867118256212)) (node (node (lf 8412526040113757855906) (lf 15972810812) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 6376087579) (lf 3293453) (lf 974928)) (node (node (lf 11216124835161333678124) (lf 1153049056546455632) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 131407143526599) (lf 3162463) (lf 13153894408))) (node (node (node (lf 106507) (lf 8191237151226128269324) (lf 106507) (lf 106507)) (lf 4228341807) (lf 141303419314353) (lf 9297969755648862617644)) (node (node (lf 1286173) (lf 8707745992987516633114) (lf 1286173) (lf 1286173)) (lf 7449731143) (lf 1139548161054703836) (lf 107764152565768)) (node (node (lf 26940786663433) (lf 14898937936) (lf 26940786663433) (lf 26940786663433)) (lf 12913288357382309134366) (lf 3408169) (lf 990900781685899334)) (node (lf 417827) (lf 66528037642281) (lf 3309935) (lf 122052099407880))) (node (node (node (lf 1163404) (lf 8781641047976964751372) (lf 1163404) (lf 1163404)) (lf 8657575985) (lf 9224480056518695862450) (lf 1117015864568119342)) (node (node (lf 2080595991) (lf 122056797306916) (lf 2080595991) (lf 2080595991)) (lf 51132995625029) (lf 9408965512754617893054) (lf 98415686582284)) (node (node (lf 1417261) (lf 8781641067768174051376) (lf 1417261) (lf 1417261)) (lf 15504007331) (lf 3391803) (lf 882782497342062600)) (node (lf 1515687) (lf 68726792478765) (lf 3539325) (lf 1071977664975962120)))) (node (node (node (node (lf 89070240841860) (lf 90169349013516) (lf 89070240841860) (lf 89070240841860)) (lf 12416622745) (lf 139654084813030) (lf 1008900885000323100)) (node (node (lf 954862087519223940) (lf 1044913185855340558) (lf 954862087519223940) (lf 954862087519223940)) (lf 12027736546106338197510) (lf 2023639) (lf 125359359590500)) (node (node (lf 158333969596440) (lf 120958090969136) (lf 158333969596440) (lf 158333969596440)) (lf 9076798001593970114710) (lf 3326211) (lf 1062947928685772826)) (node (node (lf 11142328850567594819598) (lf 1071965570347958342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 9003074083391570215076) (lf 3244369) (lf 990876586591076360))) (node (node (node (lf 2617319431) (lf 127552744914956) (lf 2617319431) (lf 2617319431)) (lf 33539064504349) (lf 70926084153425) (lf 1008922876038512680)) (node (node (lf 204809) (lf 127553684439066) (lf 204809) (lf 204809)) (lf 1810629) (lf 70926889492573) (lf 1117024664016584816)) (node (node (lf 8412526040113757855876) (lf 120959433146436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1567320846287716436) (lf 3260687) (lf 15570231400)) (node (node (lf 11879702697) (lf 8560289170271767347292) (lf 11879702697) (lf 11879702697)) (lf 9076870068535266164902) (lf 3375461) (lf 14898937864))) (node (node (node (lf 1206980094170578948) (lf 8117459182130410602508) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 17114341567) (lf 2056437) (lf 1008911881190506540)) (node (node (lf 33537051025421) (lf 990876586591518746) (lf 33537051025421) (lf 33537051025421)) (lf 7449731087) (lf 115457138711701987074490430) (lf 122057803939848)) (node (node (lf 57727649128457) (lf 17180917840) (lf 57727649128457) (lf 57727649128457)) (lf 140202699579551) (lf 3457327) (lf 999920075568562268)) (node (lf 1466531) (lf 136904835915977) (lf 3539313) (lf 107757508788232))) (node (node (node (lf 1204243) (lf 8781650055176219508748) (lf 1204243) (lf 1204243)) (lf 106115624272048) (lf 8389566565) (lf 123158725558324)) (node (node (lf 6375596055) (lf 7305703376888051138596) (lf 6375596055) (lf 6375596055)) (lf 64327672045637) (lf 70927023743041) (lf 999897532962947084)) (node (node (lf 59927477755949) (lf 1062958370958917692) (lf 59927477755949) (lf 59927477755949)) (lf 59930430971973) (lf 3375425) (lf 999876089398525960)) (node (lf 1466519) (lf 13429788193594314408036) (lf 15034023947) (lf 1071986461069115400))))))
set_option maxRecDepth 524288 in
private def p16358 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x154166843d12fd04de0b68206802f04fc00b81368917122c26b45858206081a2a9c02b0a35057e02a815f0aa6299c02a815f0aa6251a2baca5b05aa0b5c4d94553859a0b3c21e89a68a9f07c42c28574833f145452b851682bf29242a982cd0a9e067c084815e8a9f154c52485cf04e2153a2a2c5f30a89153e16685cd0b8e1eea295c52b0a9d173e16685cd098e256a2e6c2cd12a9171e15a85c68b5f047c47185ae8aa7154c4a345c7868616bc05f85f30a96047a2a9c055149210f44d2827101d2291c3f680bf023e154c2be8a2305f20b0c4c345b18af2203c06e884a8af3036407388c88acb149c298c5f30a6109de13b89388ac316c42ea858a8aa3131c201454389ce06b421145298a6217cc2938459817e013a226c0e501b603a440b42b984e206da105c5ef0b8d06e605f811c80ab14a41668055125902062f1845c80ab14a416a82cd12ae14a415c8a47149214a42fd8055059a0424040819f81b603a446f408180aa042407a817f059a0adc0cf84030b9a173c2e885f10be617542a1854b0ac215e4138824d04960b5c16c82cd036e06e408b820b0db602043ce420b8416095c0a181d30172056c22c419f898e255202ac2d9059a057c02a889282bf035c06d80e913ea237a02ac17f059a0adc15a8565059a0b5c4ae855104e205fc0d884c1098e26bc3f780bf00aa057c4d6844d033e268c301455182fe0b3415b82b50aa2159620185d10baa16c41a189548aa30b34017827102fe0adc26387ef017e015408f815502b6152c2a889110be616f42e78565080206dc1bd819300e6019c313c01b027117ee16682d911250ae6166895a833f189c330408182860b5c16c82b9056a092c12681d50416095c064808103e217ec0cf462780ce189a533c2d512ad14ae2ea852a94cb00ac1bf851a94c702fc0294a3d817e04622b5c3410ac729342ce45298ad624aa02ac271017e06e42b185e90a52014e02a800100a5282e17c8a0a9347193c112820304fd2376053864e9153161c2a5423583ba08d22b5c9470ad60b3c52488a91346131c4d348a98ad60b4c52488a914c603d4084894f098e28f446e4a638ad6292453289a50fda09c40748a6294cb131c3f4827114ca237453180d713e928f606d8a61147a154a532c27101b6298e05f82eb023e1694455c57d0aa522a645584c711512986138811a94bf04ec52ec1e9040d296e4d4899f05b6266a4d4c2d1059e26a252cc4e50845295e24284d6897312e411a4a55817e047a2b5c56b128d294e08489f4948717542bc4a3f8afa14e22b5ca430ad625fc15b8a3e94a31134527c4e10845292e2ea854e8ad7292452182b7149615aa526c5f30b5d292e2e885d50b62292c4a4456b8806253a22cc4590bde15740cf44598ae215ac0f8845903cd292e15a8a408637127c18d4a49858e291e0d8807c948b13941b38362948724ac0bf894e948303a41a14a3f8806173c2f98472947b15f42d282ea9477008c03044738b3a0baa1ddc1fd08e60eea51cc3b1146f113c21044a7894e11da51ac02300a1151e2ea8546946711442114a31889a28be1d8841e945b131c0c480eb0806274c03145b38806174c2d94a2b83c2077c00f4a2993a6100a513c3b105560a9a512c5bd0ac9288e2d285b505c60ad41a04a21828a04ba2e9c5bd0ba508a611480c2943f02bc18c49fd893609944fe44f3893613ca50ec5870b39286e0158a1980c2285e1718a158a7215f42d244af893212ba509c5e90a5128462f985ce846707541194a0f8a7a161e2f98586941b27542974a0b8512281e0158a0700bd28261448061140f0a4c502c5390afa16322fbc5b70be2166a2c1c5830b0a17da2f5c14b077907962f581e493f7126411589fa9407099c21049d982c207c44ec855483cb074c0f245dd893612dc27845598bba15622c0c5810bdb17bc2f645eb8ad217aa500c11913ff14c4471c5f30a95123e24784d28c63123c31845218a42160a142c25f0509178647180d910e917262ee85c8895b126424482210959148e29185e108b90dd61ba83bc8ad317d42b449fd897613ca2b6c5230ada07c22e1c5f90b8527ee24284ac8c6711bc1034631896e134a0f6c1db03d91876094816089b3170c2fc855482a704840a944d589b2117c26a423f8c3a18c411f863293f3127c05582ef063118fe24684d68aff07c44ec857e8743126431f439d893a053c1bb83ba850f0e7423083a085070a1c0fa828293ef1a5c36185070d8d05ce0fa820102e527d604280ce8b9709f413d82068a3b14742e545898bd216222d3c5870be6169a4f9c19d03e217ee2ae85ef0ae1157e22f846d060d137e249825b09be06742fd85dd0abd27c605580c28c8308ac25846138c26186231fc22d096118563218641064218fa309c6150642184a4f7c15106ea0eea255c487095527b6059835f04d20c6423684f293d70a241bf80270529146e03085330a36162414a49e984360a024f3c53513cb17542d849e385120e1c14a49e185120e1c016829493bf00940ae805080c3015c03049dd80820142036c05900d9276e2fa85e28b1f17c42c749d98bf215b24ebc04300d914ee2f8853a93ab17c42a149d38ba616f429b46cf893a052c103464f844a030a326c64f0d9e0f4c326464f878a0f2432749d1878a1ac20b7c16f02ce081a097c373075504ae095812f003d) (q (ReplayFast.packedGroup 6 0xb92587c0f500e52c3616682e295fb00d404e801d803a04ea2f3c2d90bcd23ee16982e28cc70c6419146518312194231ecafd0c7a0f2c31c465d831224ca32cc2cf05c5195e1d88421035e0124329c319055119460c188fa815302a43318657046e1972054c0a90cb2090432940a9847a091432840a58152029400f4b0b943a0b8a584c027009d2c1e169806c8163076c0f080b08e47009c0128722960b0e1c1c08858940b0dfc14a488180562812057c0af003d20b6416838711010c9634e8611064a1a8a174c2cf05d12c0e16982e4960328741724a9d88fa2a7257fc5ed0bb52bf61eb83cd0d5d28260158a088d77127424d841e8d6f00ec02846b381be018a309c04b054d0c9e01a80968647184c19386bb06461ada193c327064a1aca54dc035013602640ed8a9a95f72bec57e86a907aa1ac257ec3d307ae1aaa57dc63b0c7a0f4431b4af987da0b442b84af7887a0b9a510c03b144214ba519c4e514650d5e07a830906ad2bd62f880c895e7038419980c895e3131c199834295df0cb416782bc95db00ac5624a2994520192575c04105392ba617c82e315cf28741494ae58056017a571c46909e207d422f84ae829b007c515814d040d2b8611680c293a700a41c089d28aa70a242a945f78bee0d4256fc2d305ca15040364add896e13ca4f1c32d0685149e29985310b12278c293829495b700a40c3806095b3112c2104ad785a210c41724ad589ca1092569c041074a10c4556caaf0b8129f60738aad05c5164621982e08a4f01042938591009e014414f821514f9098e13189f48b570dcc05e838982c20e242d5855695a312442c08278959f15041714acd81da27d2565c23501a92b2650b8ac780462b16073805e9587284c0af4ac1859a2afe0af8abd95620b8a55dc3330681126624c83e4957328842cd4ab781f22ad61698ab505c515062a085a4956b166c29d897e9567166c1704ab18a5a16924eec9dd053d2abe2c9859e955b285402f49d38802274c0304aab942a0182554c333057927761e489dc93db009c4f64a0f941e0a5254dc083040d153619980bf0232152c2a68545142603240028a9a954f02dc04e4aa5804e2a8e17c8561952e15841494aa186662a5a54fc04305b201aa539c0d314e6033a54ec20d09212a6e005804e84c7098c069457f8afe09e2295c52b02312a6607c897e952f0be41a04a9581ea27d22d3c2930b4e0ca2549c2db0ae129ae0738a6a952301cc547c10b021a081a546c0ef151702140694a8980462a1e543815e9417057c02082d5061a282a538c09f020629c2543c5270a62268a542c0b702312a0e07e833701912a060228047040d0e9616b83a48b0b041c2c24a7f81a6041c25c4a7d828a13642514a7b866603e429f80c894d70a2c5354a79803604ea53bc4e506e115962b2815e8beb03bc2fa4a75809a081a16ec2dd020201aa539c2630971029e01b83050132027c0538a71843e030a537c02b06fe2816502805e94db05ec0304a5b8912296a535c2f90ba92816502829494d30a7c0c983a30841299e186829c8b8f14cc50985c694cb111c4c34a5b844212ba050c01d0271026e0508015013517162e285ab0711098613084b88997132c23b44bb8a32145c25b84f484cb099425d84f483e317240f84a5785de0c62524ca3f00bd16561c1829486a70d4c2dd8594944f009c2c489ec816300bc04f40ad815a02c400f4a218a7601aa29fc5470a7e01aa50fc3b10545282e292858f0539020604085c4940f050c0cd49ef8092064c03949ed85f20a4a4edc121003d032e19980ca93af100c4e8c2bb068526a64ea83330192003c2b843a5874a0a7a4d2c03b009d268e011805e930f0ec4210497f807601aa471c03b00d917e602480728beb021404c45f38976099411a4195832a238a2f8c00b00d517be1d882a68bd3012451345e780860a722f2c03b0a5e14ec03645d580ae281a2e0c2cd05c916f602b8a0a8b6f0a24532451b8512146a251c495144104be24a812e875b12541d643ab892a0eaa149c28905250a461448290852b0a2414a44918922128a066c05b0199032e02d80ca853f0a2c14f457d878e2742064c05b0191079e0e981e680d70164035429d85160a7202fc05700bd018e02b806280cb015c03244b983ba12e22bac575059a26a22b7c5ef0add00462be80108a8315f42a042bd8be60af2040c5f5010116ae2fa85c08aef17d42bb455b8bf2156a2bdc5bd0af516a62ea85aa8b3317a42d445938bd2164a2b8c5f10ae1165e2f885b688bb179c22e45738bca117215ec599057915c62cb82bc83e315cc0f8456f8ae207c228fc56f03e1004628f801091c70b6402c89d68bd712742f542f185e2287a1bac49d06e9232624d89ec8957126425546418932190227bc49d13dd13c624d84f089eb126c27b44b1893212c2234c49b09e90ef624e83bc878312741e043bf893a0efa092c1df02490c5e24f8316863f127c18f4319893e0c6218ec49f06390eee23483ba8b7717542dd46db8b0e149a2ebc1a102a50e4e2de85d6871b0e341c98476882f137420b466183521082301c193082917ee01a81388a3700ac0c383870a35136626c81608bc71694027852d8afa14b229cc5390afa169417245cf830e23b22e6c4c70685171e0208a3482bf010422c405582be0154496413f83e211744ed856e80ab) (ReplayFast.packedGroup 6 0xb1c492858b149626ac496492593da2552491ca4b14a9246e06e83331549240e12f846889b300d452e405580fa015426c890305a22492481c055058e25c43d948ff804e075a26cc055124627144bc84d90092009c147891b12060b3c4848309017e169c17982f9005e23fc4b94903920619642ce8587058e271a481c9c11205246e02a8923138a25e426c8049004e0a3c48d8971059e25cc4e5890892e3009c4e6491b8062271402a892312f213640248027051e242418480bf0b4e0bcc47fc0f1013113664b8841112360b8c01381d70b3a161c4f084d911fd246e4b88411024e0b8c4b8802703ae246c26cc0270b3a161c14a859f1426166c2c78041053e2c2402884a38946051405e84d8938f278409782f9120125e64e2892300aa271c0248027051e242418482c713e20bac21c843b017e169c17c897512f2139451849f18b3a161c4f6891e939b2ba448f49c7938a01542a7891a938b01543d949c1961627822d5c3a90b55248e02a892292130a9415483b10565153e0138ac088bb0ee4154429385f20a4a176c54f05da117215cc9ed12110266178809f0132087c4f841b984e20ae40c981b89357036c05f8b3c80ab015421e8ac305d60b1c013859d0b0e27b42d18a25087a24bc1388bad057101565618055058e2ec4588865905c6271c4e682b5154a035c06e8a5311d501565618027058e2984213844308822ec432c82e3059a270402a8049138a26ac1d882a913970c244e4c0bf174d27164e489c509ca28ba4e0c0271382272c4d380bf05f201241d886270b4d26ae013828f13560acc05f82f900922ebc1524a6197620baa0dbc1b714c12ec62ce858713da25925d7c3090b4d0dce0ab8372975b064c2d288ab0b3e284c05f8459023a2c3e01c8b0e837317e407a81b89753016c5d44bab87da100a561c7c3087a0bac3e1859d1422293421e82c70f7a1ed44ebc17f098e03a44eb4a8b8f7e294c3cb45c581da2a2a1b9c3730b8a0eaa553c43d004e1704561859e80ff01fc5534aa193ca2a825d4c33315f12e9e17c85a6974b13941b385169747076c0ef813a92e30b341678970974307840ed809c973f00145944b9d805a2ba215cc17f05712e6e21c82ea8c070b441f686030bf106de0db89ef81ea27ba5ccc10d035a17e252ec0ef16b2021404f8103020e29722a8c17f0aa12e5e178801e972b0ccc06e834082a71614038815296a7016c1998b5297272be42cd413782ca04da4d4c2e71352166a2d9c3b302a515de59384c70b65147e2bb851e9723021407680989707016c5c14b8f84e6046a050c01501412e360b481e9002d2e2e2d880f281c30ccc07083429303127424f8049055115e606b80e50af2294c4c047a186660cb43d04b8980562aae55582e495d70b5c57549dd808227725c3c4550352296253fc08514fe27d25c2c2cf17070cdc2b84b8188a629d21d2c04107492c7658e834281a707840ee80d296ff0be45044b7d821206ec0394b7b82122d62149c293143b28741754b798b3a0ba25bbc53900bd2dd615982a696e701845b8c2d10a712dbe24f80b3040d126624e849896db0ec456c441785b6105a5b5c29516d3287432c4b67897a103a599c189166529ee06e8a7a9353016c4d4429d85aa0a724e9c18713a51646168859096cb009c22c4a2d80ae28b21f7c02307dd1ace0c486b28b9f06242e74ad983522b625b1c02d0b292d86012859496630f2459844a38792128a178c49f05e12d7e1728a1d05292d7614a8b5b943a2b5a501ca03083d29a601581d985a62ba20ebc43914d10046169828900b207640eb803b004e0b9400885a496b303bc4fa4b0980822c225abc2cd053d2d1e1738a15168d2d5616882e296a72be4559408d811a007a513ca270a65297625a8a5c96a30c241954b4f80760b725a6c03908b12d2e07385bc9693009c5744b1d856a0b8a549c0ed14a5299e020847e9443279458e4a17942e268a4edc15d004a2ce22d8c08501a913261968a92896b01344ed447f85aa299a1fcc47f096a0fe4264456f889a16c2244c583099108ce25a823284cf099c234435385a628844d142218912088425841ed844212240f642d985b20d4a2aec56f0aba066a142c2270a1e0a125a3c0e700c529b60148a6c968b0ed40a94b4380c214c42ce8b10968314ec5594b3f84e203a452a4b3d84e2047a59bc041166e170220cc0490b4610641c982bb0825189e18482a88ac7158c1a140138026189a59dc01b073a0a9a59cc2d300760b9459bcab100a12cd612989f294c303a453049e793ce018a1cbc397071e11da20cc5a30b360e4c2cb835506a203d418480730552064c1d184189667131c1f68a28966305141d6c373075928de0d48a3693bb009c2ce859b0b3e161c2c78a1313ba0a52597c2d1085a0b9a596c0bf16252cae16882e494d32c045024353808614ec2c78a6900d90a76020830d06a60a72594c33301ba0322593c0e9065a17321f7c0e500c904be013829281030dcc1bf83ef010204ba14fc041053d2c9625e83fe830306040304b238046039c5434b2181660c6253ac391081d29261a18a490b692836506805e8097012c53a4b1f887e0baa58ec5a105c5206e06d80e510352c6e06c8ae4963301241524225844a0a0258bc20303ea030a58ac2d3142d2c4e01d82d3157b2af40274a79802629e2588c2d1086a))) (q (q (ReplayFast.packedGroup 6 0xc62233c4670c65173e2e785d68cbb039c06c879e8c7b18f435886ad079e18ea2f8c0d901ca232a2f2c2730495175e32889348b8705a40b182068b6f03e42f88b288b6703ac2de457585a2286a261c4c313c50ab615683ea8aa703243e1452989860d12293c0d9021904a60948a628a3729cc207451196ce2c72250c58d0a5a116224cc0c912690d3e2cd82e28573109c22b8a0f135d078e12f842283432854576415f81ca039c3ea401b806a2e8c00d804514bd045e0ed89c6821b14a402f40c98192045c08685b68193045c0648958822f032408b802b0f820dfc50285890b3e2c0c5b58a6f01ae0364545878c822f03240af81e3034216dc0d889cd005601844e58535149614cc509851b0362253439f873d126617e407a8116849b01240b183b90bad0686064815f005616dc0d0889683c703240af85b7139a064c2f28897035225b20d0cb1500c1057e064865d02a710e450e89ea819303243dd80c91766054c0d0815f03620f0c01580610942078c2fc89570572251a0afcbb302a6032425081a103c617e414480570056018429783ed082215d42b88535149614cc509815f083a015c264858f125a0934575834f0331093646d899882bf00ac0af899a83c700ac14481a912ba06a4030852f00ae0fb44ab851109922d644aa41a1976603240a984a1005601842998a1307fa2ecc0a98499019200ac2a9837b00c214cc50984a10e6a1ce449680e5034a06840b585370af628240af894711c606ec00b8b8d03c6081c126831512be0d9c1b0451192ba0fb450644a181ea0f0c0d8892d0056018429a8a4b0a66284c28d87330e6e045a24cc51b019223ca15cc02b0a4d045e07280bf16ca298c08b803d007e083c13689d88333039451e4153819204360c4892c821727fc02f40c98192042c08682cd0f7104365d38a1a821703245d9802b051e2604024851b021606a422783b100e6242421280b304d20d7c464810f063211d40b78ba70aa601841bd853107ca1674254865902a61eba085c02b174e2dca064c1991766146c0158ab303620f0c03089cb019214c42ce85ef0cb2042c0b5810d089e06a42a9837b006a2e8c24c80cd00560184298859d0bde14cc509828f055a0fac15c83fd969a01ca15cc02b00c214c42ce865912a6252c118c4a9151d0436015806103620f0c55989cb12a1042e01580610a661624486890b07fa243c22784e5084a0ecc0858a450571042e22787250e4e043408582070b9612a45d282b8819b011c2d940c98332154c1bd8bb3051e260402484a102d603245a285f9019a113c1d88909084a0f94059826906be2324254831908ea081a066c0c90bf203d40158ab300560184298859d0cb214d452585330b1228241798049006a28ac4c080bf13da04642bc80e501b2297446640c98056154c1be8385156606a40158061130214d452585330b12284c29789d514120bcc3a287470e8602fc5b28a6313da0bd450d800b007a00fc4b38035056a297449b88c301ca032408f80cd01f6083c118813e894300ac0cc80610a62167432c8bb30092260429a8a4b0a661664559855306f6146c14783fd0bf2144422783b11212109418480b304d20d7c39480bf02de0cac25083e48a2303d448a8109017e2a9445b43fd835223f20ccc1890332153c49541998b8605ac0c4817717660a3c4c0804907fa2d142fc8199089e0ec40e88909084a2324059872d0b9506660d883c300d20a6c1fe85f901ea06640c4893687fb06a41fe869900e2144234cc02b0a6614c42c4859d052a0fec17545119346035c06c89f511850ff614d816b02ee01a41e181b1005610b459781990b3a168c29885870726268c14a81c10386044c1bd83fd17561a6434880170a22296a2e1c1890a3623b20ccc51b005610b4597859d0b46167c2d285870726284c455829508b200fc05f8a63023a083c0b085550b86156c1d6841504a60662126c4c104e609322f7c43b05d5179601582d30bde17940304bb380ba01da5d3c1890f69273621689cc971313045d348fd971223f2309c3b1143e184c20f8a03063211b42794bb188da133a5d7c04b062a0aa2581c43916052eb624d842497272e4c5974bab83a20f940c983a308291f5e19687d69753283c4aa4ba788562eaa5c4c3870aa52d6e2ce8a1117110fa622b83b107d2184c5ad816e97130fb4216840288030fb4216840087d3115c1f44ae795ce0b925b9cab30f892cce25c85f30a29283e0758b3291c70be44aa45ef807600ac1698adf11c60fec50743e9876217bc1f48613009a12a41038b5b834e139c21249cb8056272a293c2d50a4d2cf625f83429623124c24a841296171efc20e879696132d6c5b14b01942a268a561c42d05a22c02559c42d16e52abe02e807c91b72d6446d4aa581b204621a4c0ef069129861678a1a946315640b04a0d92ae107445d49f181b228344f84a2f8246007a19ac3f1066a15c24f8c0d9150510561688414939b0b445c449cb859a149a4e3c21b040d107616d8b828837106c20e83e4882b0fb420a49c585e604ba4e0c1e9013526ae5d4842d05a22aca4bcc2e912e72abc23f49258b3a1962253c207026e129c1f240e3898e038c1a145af8b3e0ba202ac05500fa247449287bb12b60b1c4ab892d04e202fc2d7895492e3012448445af964e03a42d74925924a2a4c45d49258f76) (ReplayFast.packedGroup 6 0x14c41c989a3082a035c0c980990bf20c0c590400d827200b4187800d0ee60fcc06382ca81ef00240038458818f0f0c1688b7b01561bc43768811017e0b8c2ce859f0b4a284450988ab00a6031c07b80fb81b6211a07bc119023e0cc407d80f7041e2cc40a281f0818f2dec408842d07da10041ff884701b6091c08f40ab96f6012421682d107da06c401386e905ca16742d1859b0b3e16942c38393142622ac097829516220dec1be8385017e116417a8053007e00f400480c7006a28ac05540c78dca202c063832e81570554168842d07da2c440d8880d01561b9441080db065d02ae4c0842d015617e40c981a5037610545c6812107462eba055c0f50232036c419400d82720c3c3b98139061e00b4597859b0b3e284c1ca836b0156215c42a832d00121164001800715f10026004800d15f102ae2d288ab0b3e166450985a3072616742c3859b078610b416883ed0362009c09786e9052a0bcc1bd837d070a085c1c580ab15d2205a055c049006a28ac0b58981085a021425a809f0bf2070c31581c1034a06ec34886a117562e3408a83df040e185c05582a8813f021401a80f50b0a07a404f809d01ae2a121cacb2f106a167c2cc8a130b460e4c2ce85870b360f0c0248981085a0b441f681b1004e04bc374829505e60df41c28217006a28ac52e880d07170a242cd83ed00b62e1441e4217851220ac37280bf16ca0bd40298009007e085a1c4cb7b16560d662ce85311346039406c88c6861f0c3c597859d0a620d6407280c90fa10d66572806303121f42187c0c9085a0b44172859d0a62268c0728928827300b44a381390ef60fb4496830f01921f7c1ac87f308520afc51687ee86b303243ef8125057e1e743f784c701c216d451f86b2861f1fc41878359057e1fba1acc18901ca015c1f68b270b5a16d42648a3f000e019219ac52b00a5058e024898102c605a419a42b993aa10740078a82846303a42d7413990720ea415f813904620ae41c54335951e1cca15cc42912b108c601182bf009200dc515898107da0aac58c82a7062a0ed4092869900be14dc2e9833504620dc41ad835908ae172c2fc8733034a081c25483eb0e6e144a118c023024a1a6402f853513ca14dc2e9803707da24b41c482b904610cd601182bf024a1a6402f85370ba6012415582a7076a2c6418a8037145626041f683f3084e10ac19a837106b60d642e585f90e66069410384a907d6144c1bd8395097a173c2024335884e008c092869900be14d44f285370ba600dc118c699125a062411889af15e22382118c04905560a9c1da8b19062a28ac4c083f30b960e9c25e840506f60a6431f84e304620d8a092c04905560a9c1d783b516320c5401b8a2b130202140848b7d003e1ccc0928395024104e61d482bf02720e94011805707da0cd4214838b925a008c5d443358a66284c29789ad1362132400684588273008c1d482bf06d60aac58c82f102721a6419a4139925a039402f892d082214dc29a85d313ca0e2415c813907150cd61b58037125a03cc0c480990c3e0c0c0dd83348273012401b82ab054e0ed458c8a2b0272080c05985f903822ccc06a43a9819224f21d3c5190a2a12a42748206874b2b1c4aa438b935e2c9c4da438983122e221a6c539158d0d16003805e8387070c2fc433987460f3c5a882a8822717e40e181c10c0a044c3074335964217e2198c42d165e168c2d288ab072604644f78414827301244c085cb027212a425d8517034a09a42fc42318462145a063c0c7067204742b9820f1461085e2b88b11066a15cc2e48559075a05842098217069a0caa197c11f0232083c12a89d8861f03243ef41398b0a081c0d28072809f02145ac80ef14e217d2016c075027200b402782bf0ee60b5c185c2c10f850b5e597859d0a622e9c0af8062827300b409c87bb0f6e1dcc0d087bc827300b402782c502721f0a137c0c90f6d04e609c87d101921dd209cc13903121dca09cc773085a03945b88062809f1eec016c07505ae04e439c802d0582013a0a6c42d07da03a426385bf06860ffc1a28185065e0cc4241838a809f04e40a6804e84db0214079404f85ae0b8c2cd858f16ae0e9c1d4849515d61694455859d142229343738841107620cc1f6842d0e4e03a41a183ff068a2954187830b0662120c027414d857e00b601681390e7a20d209fc0d911a104e641c892d01ca2a22027c26f04da04fa016c0750a9e009c147804105ae0a2c0d8892d027200b406480e50baa2b94440852f0a66120c2c78a13074a0a7c51a804f07520e9c05e8565071104e6496802700820b5c14581b1024e04e41f9883901ca175457288810a5e14cc241858f14260e9414f8a350b56013a09cc8390192256a016c02d104d048601a8b8d0272004c0508121029a2a422b2c28f0ac91cfe5778b788b7f10b42638b5b05c1148e084807286c304241b0438b8a4616fc1c5473d85ae1ce60118abe8e6f0dec59245938b26299a399c1bf00e5159603a802d927a1eec4968839005a03942b28ae48e5304242d847279066131c41d47258666037459e45e5898217922d7c4c706890e061c084008b27164c2d746eb91de061c41a414d834a0532374cac313c11b8e37186e1040d1ac637586e9040d194e16882cf10fd0eee23a83bb0ca51a6606c80e711bd06860d08b0c8c67039c2bc45d786b6)) (q (ReplayFast.packedGroup 6 0x1cea04dc0f501350386013870911f62c4c017859d016e161c4e28ba0818f07740f080f501f2035438c409b83ba078406a871c8133009c0ec409785e62e82005c1df03c2002c04c809b012e012401b801e812f077404b86df0da21b6439482cd0da6036401b81f303fe030c1718ba10b3a0bcc1828a4d15761b7204bc03703fa07ec0f981ff03ba076c0f080c7059a02c437f87290dc6030c5d0809705e60c1406b86fd05c60ccc2b540c7806e28ac01c81dd0de61d6401187290a4e1c6a058c2cd0e71026e04c800b0e561cbc04d80ab01920b143a040ab83fa07ec0f981ff0d61026e0fe81fb03e607fc0ee809b0dfa1bfc36886ef0e52246c371409b83ba02ac36b87510e9e1ca40738ac70e3214d419989e506820bcc0f981ff03b6030c079809a815702ac0ee80b10dbe1b7439480e715da1b4c550853481632d2c0ee875f0ec61ca438e80d9134614bc298858f0b3a02c45aa876481632e1c3b38ad907460bac5ab843f0eae2db43b040ab81561d3c06486fc8157077405586d70ea21bbc56387290a6a1c644f280e1098e1d22055c1fd03f607cc0ff81dd01561ca406486e312361b42055c0c90dfd026603a872a80171cac04c8075015607ec0ff834b021e1c5436a833701fa002c37e80b1053a1bca058c34b08de07ec23a81ff0092070c2fc81a90376070427a8705001a1c0c0588707099a0c641dd840f0a260f8c58c40b189ba10cc316400b804627c406c800b021902ae03a86d5059e07f40fd81f303fe2b2435840998daa1cac04c873b059e07f40fd81f303fe2b2403a86b08133077454640878b421962041c0f10161015e017804f8186025a006c02d027200340278837085a0fb402b8083057e1fa451687d28107015c21682d1069a021a02bc099085a0b441a680c9130a2dec06388ce809f003409c842d005a015c43082e90b3a29340278853057e217c5938848809f1de421682e90b3a161c526859b07da0a24374812f083a20941798813006a2124593804f10bd015e21683ed00ae020c3f582e90b3a14c405582bf0fd2039c1a28aee8157020c04cc0c90fb9020e21682d1069a020c043c2bf1291020e064893a801b02643b980990106003409c80ab051e00dc07b80fb02222cbc2cf8599142601240898115017e021a08ac2d1085a0fb459785a307262c442ce8a11149a21d4380884f029a0a345a94113822a212c05f844d06610446024803701f62cbc2cf85991426206405f805306720cc4226880e81f72cbc2cf85990b460e4c2ce8a11009210b41f68411010a042400f85f9073a064c15484150e4e20fc18480bf06560f1c1ff40f7827200340418099057e02ae1f982cb009210b41688b7b05660a9c1d182e50b3a161c07b80ab017e03ec19840ab93d602aa07bc81113d6206204cc0830272026415f82d7057e047a04cc26f07e6026416540c785ca03645804099819210b41c44083801a04e421682d107da031c088808305c21dfc2ce859b149a02643be809f964e1dd204cc77f006e0c1402787750ede036c15c4083801a04e40638111057e0dac04f82bf01060bcc597859f14261674526859b013221cc118884c813303dc40b8b27101d020e04f82bf165e168c1c980370105021e19c805281070124216841101e6026415483a3073a105400f8193010e020c2fc810f162e026c1108662813f0afc2088b2f0b4a22ac01b8049085a021400f8b3b013e2cbc2cf8a130b3a284452682d1022620ac439884d030a16fa089c113024a213c05f814582ba014a092cb27030a0e0443a411390522c9c410409f852e012401b8085096a28ac4c0809f0bf2070c06a81a509721c9c36040f785a20fb419b80f7170504464c0842d07da04443bb86d10efe1e04144837f05d216742cd8587083a278450282910ede1dc400182f309b22bbc3be4111885a0b442088b2f0b3a168c2c3851d00920acc09282a7006a0e8c088882310b22c140ae83d882230fcc01381d7105a0a52063c3ed018e044c597859d0b3614c415f836b0222197402f80071615044620882bf165e1674298859b006e015c024842d010a007c1ce82a90222017c0038af90f7a0cb43df41218fae1f52089c411018e00dc024842d05a20d3415f836b165e167429889a301b20444154839d003e021445e411181ae00dc04c830313f20c6405981c30226044431540c78822031c597859d0a622b6c0908035024b01241598b1916762e5a090c0c90f55031e21682d1069a032449f8049085a0b44063830105660b9458c82a70b460c641d183930166180a063c0c9085a0fb40638359165d031e064898101de034c26c80c705d216742988adb11dd031e4c889d3120d00360248139001a0aac15f82a70746031c0908125028a1df43b7811581ba10b416883ed02aa2d4c19880f5022a17e40e181c10bf9051602482a707462c64184842d05a20fb459785a30b3e16941c985991156105420981930bf203d41ad814502aa02fc195811d0d4213f422b887882ab03744d44145965e1694455859f0b32166c40b80bf0232180419485ff067a2be2090c139001a012415582a707462c6415f8037085a2cbc2d18393082a064c2fc80b306d60c64181829907b61a82063c2bf018e0b5c08fc34b085a0b441a68b2f0b3a14c42bc89a2818f0afc16b804905560a9c1d18b19006e10b4597859d0b46) (ReplayFast.packedGroup 6 0xeee07a80f9159a239a02dc05b15510ede21d8b76876b13941b5429185f20a421d7c2cd1739032e29f80ca84bf12745d641a594ee0d920c3c25f0a1a2b72041c083028e2cdc0d28215030d0eb65478352874f0e9c0f843ab956219621d4c0eb0b990e9e2238057035206340b5842303a212dc286848e874b052c1ee8374853b0b0414e43998732221c47982cd05c6166c2c783a511662a4c47b8a670f510e9647982cd05c61674526833301ba2a5c16188ee873323cc14680f501f22b3445942b98a0e0ae21cacafb06ea18f21bbc17f125109e6072818900c5097601381a4844f097c113850f050109463d287f501ee1e4a0dac1b506ed07fe128823d04f106ae0ff825c805f00bc5c840cd8356033219ac42d16a502061f680808037011c00d425d83f22eba0f1c25d03c50b8641a82e112510b662e383ee81f70b6407d4187866a15540b0418591f2061c0c2884e871f03a426141e1804e2daa045c1e101160e5a1c5c15106ea107a1c4c3bf070313bc21142d785ae1aa21bcc2ab143d0ae610982b90b020dda13fc0b30bad088e205848a838b088c0e2827e86ef094c13c436380960aa21a9ca8100e5054620f81510845007e069801e826b0b4c09a82e6869f111c20f42a38d7e1b0428186908303060450a8af683eb127c24e82a282eb05ec555410d840207d40ba406b85a60434035400185a60764171800115710d360128ac0854f0c44154404d809a0ee4153434585662c621a0c36b06e20cf62248a5883db142456e40b5806a07b2057c0b5015d0ce616982d11011065629d8194841b01245ba41e5841a079219bc193160d0b9600587348367009c01d82d307f60b9456f81a51672166c0a182150a7606cc0358555066b0964051856c86630364474432f9076247c0bd88f4827f04fc42a432984be13ca0d2c2d303490c3e375894285bb178416e80e710310b7606e85e085330b7414c4307903624d2182c0e912690c0e02a807a860324a4074893e85eb013422e42e18312250a08bc49b04be045a16ec57d0d5e0f4435642998d561a9c1e586a8852f0a5c32686cd05321b2a16bc63b07921ab2055c0ab05ae0f3435342d78c6e02ae1e283d30c7102560c484c70155023604a808c85ab00ac0738032857b04242fc411f85a603e453d806b001e14f429d859b023d0ae623d83d1092100ce17c803315d10ade34282370d290a762388461060d0a661e68648852f0a5c14c8647078e192a14cc3d5079e1b2210ec21d09210a5e1eb83cb07a21912105c4450bb6082c2f683ab08b6124207bc2d301ed0a3654f8541161909be298892484c7008c5054171808205c211fc1ad00e5087657f8444842f141411e82790b060fe20d9c143036618720edc1db043a081a0f2c47d03ca2a720fec1f7040a030a0fdc6590a820b720b2c0bf066903360b280cc83870e3c0e141f3810a098a0f8c18d170102061c2808083bf0b6c20c41dd93fe2b920cac2cf069d04e616681390329075e07a8acc829b0b54020814c826b167409a859a8387048c1db8378837701d402a41a585ca2ac44d2417985560fa20bbc025165905c61668abc82b7280c0d7415589b60d420a7c82d06fe0e0c417414d92e60b8a053c085014d04f60138b2c81a32e2c0684139886a2d0209ac5450a7616da092c3ed085e154208ac10906c5044e4f6802700761282070c43d05ce16745268a1113ad034e0a783770779031e07c8a9e8157018c29b85350ba627944e8840481530f84255409b81361a4c27f86c68137141c27d8696812f002c3a64083955a2d5a033c4390052061c4e982b71555015e0c6816b0722005a027c4af07c90086567806c80170084523800a80670ad42b04021801606c403d8033005e1c8401080330016077c0f0801f0072012436a872302b60144509859f161a1cc2019c021001606c40fe81f303be076c018807b006604f409a81750722013a019c1b1031e00ca027c00b036201ec019c0550e5d0086396800b00ae06c40fd81f304fe00cc0ff81db03c21d040bf802100ce013a010c46f08ca07740ed80a90042135a02bc057001606c40fd81f304fe1cb4138872102f206c40fe81f302e21b540ad81dd03b618bc033823e80af00cc0c7811280430c14041400b801600843878bb301f614ec02b80ab05a6025c36e809b12fd025e05580c701a603b405580c70e3e1b4c0708719006607cc0ff88fb0b3a293438b80c3012e08c2069c0d30da60b0c070871880af015c063c0ab018e0b4c56782d312fe1b42055c2d30156045437e80f781ee03ea08fca4d05a6016406e833305ce0af41fa8342822b03e4169802f156e1b7406e833301ee15242d68119068202dc04b410d8a7603ee2cd88fa81e30b4c07c897f0a76166c29e8a4d0076016406e833314f60b9c1a1800f07ea0af2055c0ab00af07cc0ff81db03c203c402b4021801607f40fd81f303fe0b2401086b10e1e036407c83530da903de29d89d50b6d0086164800b0041031e07a81dd03c20354370402183ba00845468714804303ec07b870f0da21b7416988fb01ce16742cd85310a76017c0318001004200a40bb806b01ea031c086811383be076c1cc813c821b07742d8871281f703dc08680fb0dfa04460118b2c81f70b4c0ee8ab5159203ea086c2c10e2103ee37080f50b6103de0fe81fb03e607fc358870f14d2)))) (q (q (q (ReplayFast.packedGroup 6 0xd404e826d02ad02de004895a81630b24004883880a308041ba8a02805f0624497400980a22c342ce802f0a62002413c87b4815319643fd402f8f860b04017406b80d61eca017c02f00a302c4004402f8f6e0024017804380d22eca017c009059a010c2a9802b005e0142021c2c5008501ae0be87b48087010c49f806b059a2b24004406b8f6e010e2a780430f7900be0c0802e80a301543c9404383420022020c0e51269002600482bf00a220d402883988013014441d80090086014416680f705c601ac0fd859b01ea163c2f38309107a203408f836480130144401800900a202dc56988430536002416682e30b36163c14f83a307860ac4020805105162b64071836b01c210e435084510151038e1d181a9001200441b886610153073431a83c9079e1a7c05486a2803b0ccc0714015802a0072145c05100f905d6014844102e908c61608964833717642ad819a82e3060c50d415589b6108a0a6cae910ed03ee184815481c311fc43e40c78a622b1205bc0510ee5020e196856305d1014616380b7029a01441618082816f0b0c0a6893f029a0b0c48c82c9059a01ec05b80e1125101460b880fb00a210e406340fb82e203ea0ddc0f711ad05c60a682c3008601ac07a80f7051503ee07d8962829b01741668009029a05c447f87bc82e3053402e800905921fd416689dd1619053602e800905920b34171859d0b0e053402e8009059a0b8c4ee87c282af270454d414d86fe0a4207dc05d07860022017c78f00aa1f22008c45115a900260178009002203ec097c06900ed047e2f985b081f700bc0048011107e0b34171802f00120044401802f001200442cd858f01f628dc1d18b570ee503ee017800900fa0046097801102ae010c08f80fb0f82075c45f40fb829a113c07d8157829a0b0c03a8127082206c4447878d07ba2c320a6c2c3025e004416682e3029a104409382cd01c2167c509859b0b1e16742c387b302e224620a6c3f3060624a2097c2c3078e24fa040c02716710046008805180a20b24021806b01ee03d456688c080a30b240404011858605340088411024e0b244528793161a167c509859b0b1e16742c3804102e2009c0978b57052a014417f8372829b0b0c1648075016f01544a1401180220b24457401185860b240dd898a8013002405b8077058605340218157023e08c4597859b0a762a7c07a801105172b3445c4011965e166c29d8a9f01ea010c08f8011159a1e5a118c14d02ae010c08f82310fca23640ebc1d7156908c614680f50a9e2b343d34157829a0eec21680c78b82166c29d80c7153e03d456688bc829b225444d888f059a2cbc2d288ab0b3a293414583350a9e1e2456680f50f2203a411883d9023102de0048077058602dc1648793051a03d40ab40b7808205342a782c9016e22920a6c2c90a9e262a004c3af00120f341d7800900822c342cd858f07b611fc43f4009859a0f140a6834d085a2cbc2cd82f7065a00244bc434d878a05341a68075059a1f3c07087da869b2c342cd858f059a299c17bc07512420384498414d85860534164834d128505360a682c905ee265a0a6c14d0a9e26521e2c3c500ea1ef41ef842d0b2625821efc9c312ee10f42c987f687bb16742cd83df0b3d0f161648964875f0f741e2802f075e210c166800d1062038441943df8b0e163c509817087bb00bc1d7883a879b0f6c3c243c5878a00bc1d783cd07b700b403e43cd8582220a1e2c02f075e0f1401783af0ee50f162a78834875f0ebc16183c5079a0f6c01687c487b70b341f9805505161f9419a8a930f350f361e282c3075e0f3401687f6878b0b0c1d783f3024e0b341ed8b0d0b3a166c2cf8a4d0b0e163c50983dd01c20f1419983df005a05c454988d887bf015454988c487bb0b0c03a83f300aa2a4c166828b118e0cd44be43db8586153c49f43cd87e6015449f43af875e0b241618942875f153c16482f6805f00bc1ed43998a9e1dca09cc0f50731020e03a888e802304e41f682cd085a2cbc2d1839316221ba40138011010500be163802e869b00b402a42f785ee015213bc277124e09cc48b402f87ba00bc1ed425194422c9a05bc0f700d603d41284081961a166c29d80c701022a7a017c02f016e0d3416187b6869b2ad455b834d03ae22ca1cccacd1169094656688d6816f0f3405b825107320eba1e2c4c714810ebe3d980750f190e6616680e10f6909461e687c3016f0d341cc408183ae2392017c0b7161a16742c3802f00d2010c07b806b01ea153c04089e102af2b34128402f816e00bc1668b9d02ad0bde01687fe82af2c342cf8a130b36163c2ce85870362055c20887a902e30104013817116ae0144251829482af2c342ce858707c600b42a787b0816f0f7c1e2408380862cbc216859b15be14ec0418a9e805f0f84586859d0b36167c2c78a13075e00bc02180f700d603d42a78081959a1e52017c58700aa0b3414588890f16222c386870b0082009c0b8812f16ae014414a80b705e60bdc0ab8081005e016c44243e3851622343c5888b1356009c0b8812f110a0f6605b83d887c30f841efcb0d0b3a161c2a783de87c31eb44808aa712250f7e4f087f487bb0b241edc773069a207a1ecc2f3005d0f560748930879b23d41a687bc878f153c3de43bb91620eec146427784e209da1e2c54f0f590efe07480dd0f31) (ReplayFast.packedGroup 6 0x2b641ba81f7050101be164807680a300a400a802100a2112427285150a260e2c0a8841f06ce08841de8461053a0e843208afc80a30b24028844b00f9014601080510592103c0c6807c80a3101c02882c9081a01f4036c01515b20e940884051802a0ac4028844b059201e2028c02100a20b24036405180a200541d28421059206fc03c405180420144164806f00db01b42074051880e0142037c44b00f101460108051031e01b60c6807880a312ac1648015011a01e401281d103460e52014c021005206340c7807c805305c4010802908921aec2078015009e13841cb805105920b142f9806d022209f403b81a915b20d4c1ba806f040a043c0458035003d01b60108133025a170c09880ad011202945c58326809f101c1c54029859201f4010818d08960054207838b00a213cc23682c505820abc1b484ab0abe0c5c34d86a306421a72012cbb310c500560108025002a0b941d8834f096e111c50186bb0722070c01481ab09ca04dc1f28a5b090a29e415384768053111c1d88a03069e1aec1c88a6503862b7405581ed0a1a106c08b816d026e0c4c1b1401585920b0416280150016025c37b806d0eb50056012844700420e441d8834f14061aec0e1802903561394275813707ca296c00a8a7905520c4409584a6805300942238021072229d41d8834f03e2280c35d81c300521384027809105ea0bc4095c0350969013e1d88049019a0aa4178812b07ca12a42528207062611da014c3b1140613cc236845f00520ec45018049019a0aa432b82f103f204ac0274171859201f2012c2c5004905960f1811e804b0b24012404d8a320ed4289404b809a012a0aac2a302aa1b14283869482ab14142808692827f19bc32a82410cb5041e083823e827704ec15b868c827704ec12282410d0d04ee33d823d0cf9048e1e983d10c85047e0a881af0845045e28c84e109950096012807c822307440d480768137026c4fb86bf09fa1a42079c44b034e108c2738630813b0274079868504861a52079c249048e19f204ec6550cde091432f4025804a01da025cb6f00960a92012c2c1089606a42fc842304d20274012844b0352108c0b885f8813b0084126844b0d760b940d485f90b0a06340b481d104fa108c13482250206045c08484f30582157c04e40c7858624ea058c03b03f500a6048820506320bd2010c2c900520084479406d8b6624b2014c0210246008441c80b100f201b401440b180522db403e402980fa00a40108838805300843dd80210052060c496402980422564058802900c214cc509815d0d6e224a058c021035217e407a802900c214d45258199125900861628020804b043c0598344804300843d4802111ea008440f802500420234478402580fa01dc56381a90bf203d40ca4021804a00843de406d96da2eca010c06d004202c401282c1127d02c65b48b6080430084088806d0042009408f80f3018e02c409d85e9127d04ee1678029030225d2079c11f0042009403680f3065e2982079c2cf17662db40aa406d8042044403640c78582228a036c11f0042009403e806d018e0574079889503522e1c2fc81090582263c09f8b01163d03ce45681a90bf203d43198164818f2d841c185891102167c58f8961112a06a45c385f902120cc2036c06d01630b044518b6d131101b6225828f176606a45b685f9084626fc1af8344804b01dc010811f004a04ec058806d059e05d43d940b1865a03cc01480b1059e06043e640b1865a0b3c05880c70b7103ce167804907620d3c15484db061217dc1714025804200a408f8025027603cc0bd87c107620d3c27287b314da14c42ce82eb08861f1a0bdc7cb0ff205ec2f48b7f0fc103ce4c0800b089606a456c8b6d084617e41dc87f906ba04245478ac501ce1e8c10482c10a6a14c419987e313ca16740798a488277047c010813b00f906861af82a8827706a42fc80f5034103ce17581b1110204ec0e485f301e61884312862304a6085a0d0c029158a065607380fb8a6a292c51e40258042009403e80fb00522e1c1608ac50a6614c42c4859d16c62c7c3f340fb80522b1429985890b2a0b043f040258042047c03e82c10352112c21185f902ba0f0c1598341163218d41af81c70cca060c49840219076065419682cf004a047c01080490cb2166c2cb883f076203ec1a740b1889606a405885f8832b047c010802500fa112c0d48b6d084617e443d817186be0b041a240fb81f60aa205bc30906a10096010811f0ee601f4012844b035202dc2fc842305820f0c1598b1906120d7c4e4885680db0cb4167844b035217e405885bb010d008603c811f08961dcc1608021100600940ec4021900a0b4c01d806d10ae05c442c8987032600820b8c03b13b6277c21f852510b614ec19b833c80db00ec169817110b2261c0c9819500d9047e08f808d1291047e08f8b4b011a0b0449d418182f6286205bc32d059e06a422581710072196403980b70b3505c61d589de82b7152c2a485450a762bd20abc2cf14f905560b8898282770dec2884123811a251a08fc08d106d038e210842301a6139c05686ce81c30b141d3408d858a023205bc597016303d4038815506a90236004895505820fcc046800914d624f2055c50b15b902460ad8420811f02ac16b408d816202da00dc123006a006c517813b011a023c0488156813b)) (q (ReplayFast.packedGroup 6 0x25c01880751085013e06b80dd14a62072018c0a700462b1c07385330a6a14c40278a13149616745cd80ad0ed61da405f8a6308b229540188119041e00fc01e82550afd02b605382ab16320c2456385310b3a2e6c29a8a4b0a661664509802301ce013c51f80bf14c629540188a2306560464107825505f62b42018c1890061029e160896e812f025c036c00f014a0cec0d480ad00da17a42fc807501ea029c05780b1016a2e6c2d288ab017e15bc08c40b58676206416e854c816303d4084887b173602fc2d288ab07aa0462057c2cf00ea0b8c2ce8a4d164e20ca036c0a5015e01d403640af814e0292056c00b00ea2104053c1a9158e14d452585331426008c07380a6815714cc29a8a131496029e05f8459161e0462052c05b001d025e0048950811f025c15581f5011d025e22782ab06f20ec40fa83150622107c50184eb02de0e341f3408f889e0aac0bc861280af062402b404f897e013c1db405b858601da018c057056a286200fc00b1131003e3db808f00ea023c018809706760c0405382d1111e00ec45c801f066603e409a8a7b0a7a056c08d80cb023210cc0078a4d017a016c5ca834303fe0fc4240823d0911028656b8ab10289025e04b82c91285025e03a888f01da10b416882e70b3614ec54a897e80631edc0478075006205dc4474031811e01d401880a5001622940dd800b03ae2292018c08f00ea00240508097014e24ec44780c5006204e455a40318062113c1d885c50be6107a018c3f3031600c404280ed13ea17140f984b5020a08d422f846b08ce0e6c5c640a7911e03c445c4097914e075c04b40a180ea0284052800b114a02c44c940a58592265a050c075128202c416782511139025e45380f111b1024622783b103421092047c8350f6e023c048833b05950246005894480ff1694455859d0a8a293406e8b9516520464179807e811f0b44564408d82fa05fc436408380122522001c0e7059e2d1c5bb808307ee000a045c32d00ad02264c0874a800f00244a740038006001c39f4079814e2d62036c009106d015e07589e707510146161807c802b0b0400a401f85be2a6200ac2c5059200544ab80150016007c168843312620144439885701d216442ce8a4d05f214a2028c0e516ee00ac4a0401f932a21fc16a89c2802b0b14164801f002a24b4139805110ce03943f78ae5124614d2028cb4b1071007e49e8015802a110c0d884f906de13e403c401580a20b1c00a805700da13e400584dd06de13e400f405780a20054005843300ae0b1c42240578866015c03a806d8016210a02bc2c7001610cc4048101156a1e12028c01509f2002c1b6805700a201b403cc28304ee1a42036c4f900f201b2028c4f900a201e626e801e80af0054005843300ae01e4164884480f310cc036c2cf05c61674526807510ee0e3c42840578866014602882cf05c616742cd8a4d0a762d3c458838f1141014616487848043012426e82cf0b3600840ef859703260e8c2fc83570551005616284f900160db402884dd08661b0c00a846904ca13c42ee82670406080412782690d1611b423586c10cea18ac0ea823d176617e418f83c104ea03fc07e86b90d7a08cc24b81470a3d014600580510016259c015815680a30b3c4c68ac90fc9013e15a8a488043012421982db09ba168c2cd81df0726165c1d1841705520aec05b401f802a1b0c13585dd15c6055200ac6c312061a42009c1ad0701002e0058013004203840b8401385820b1400f800b088e004c00a804f0a1a0592027c013003e0a0a01ac37f036500a61e5820a804b260426c401580260084005844714ea078c0e280210016007c00a84470722004c0b282850559007e0098021001607c402b80f313d2002c010844703e214340e084228037118c3314013859201e4010800b0592111c0c6816b0221002e0b882c90042063404680150016006c01484490026143400f841f0846034c0de85fa803f00a4009808d002a002c00d850d08920e2a009c021031a023400a800b0052112435d80130a8606a4088816906a600d4071401380521124010818d009e0b040468015003e0cf41578025037e004a00fc029089200840c6804f0d76023400a800b00360b0415780250026007c14c80d3037e108c27380ab0b8600d405280af0649007e04680150016006c01484490a1206fc2114013802e02840098afb016a007c047404f80420634014844900da01da014c021011a0054005801b00520a0c225818d03c627a40e58409002d00a616482c1058a01f4027844b0d7600840c6808d002a002c01481a915b204440a5838902d20eb2014c015055e00840c6844b00520234005801b004a01444fd82990bd6118423584d280a3005c2568afa809f0b2416082c5011a0054005801b00a2254c02789fb021a2b741b482af00df1a8c34784fd0d49014604680150016006c02789fb005200840d8844b031a0abc02881a906da19c421186a10cca1a8c34f868f13fa0ae411c868880a3005402782af0052112c046800b003627ec01283690d421a8c1e8869e809f05c4010844b031a0b240884029811a005400584090035002e005875280370054010802900a2013c22484e50d76078c1c58151083e01bc20783bd023e071400d404f80420b24027807d00df112c0c6840e809f0b2403e806f002a00a4028804f09de) (ReplayFast.packedGroup 6 0x2c00287c5000200143b981b1005601ac5a1401f836201ea007c271036d001600282c9148d001e0a48352800300041638009000e0014001801f001600dc00f800b001e001c0028003006a1dcc5d980490352148c3b9800b01ca2b94298859d019202a200fc001000e001400187b5003e01a4162804b01ca00ca007c001058e001400f8007000a000c0078020806f1de406487ec806b12643ba40218002001c00280210fb600341628934804300040038005000601a4162804b004200ce57285310b3a03245aa87fe800300143de8003000a001c01a803300ea2b3407a80010f1900ce00287bd000a000c01b87750056057c0194037800a1dcc2d98002806b00143de80050f2e0014003803500ea03dc3c64035800600140038035001f002c0074035806a1f1416882e30b3a14c45728772806b0efc3ea80db0f3d008606f8796803f2ecc3b9400f8aa61dca003c7b3000b00141638006800b001448f80050006245c01380e90065001e03e8005803e01d400282c50006001c004800f006a269c0108864801f000c00f8007001e21044b480218cb21674298804115c9003e064800f00ce008416788ff107d0086064815310f5003e00680c91085001e001800f006a001a007c037003e0084002803b009a000c002801f001e0b940b18b7b130200e447589cf1636036429985311102284c2ce8a6307a60baa007c00f12dd00ee4208037803e003400180c905ca00840b18981006e210c01cc1a9049a2e641d685f9069601a4001828f017e0acc58c835b06be184431a86710d4a08b446e814300de137a01bc00d0192003c42140218012000c010894f006b002406488368043001400f800316f6008449a8307108200d44b781a9006d00d632885748043064414780c9001a210c007814f050e0a3c1598153030a199a00fc077058e00160028075006a013c00f804f004200d400180390006009c1498033087203a444f4039801222441d889ed0db600ec5b280390c4d00d60108003009e00d444d404f80060264010c003027a2252002c0030042001201dc02713910086147800b0595003e0d48049012217e2002c03b001e000c172804f000a009c5138ac4800b25944b3808300a2008402c818d00b601b41bd859d0a622b942b780e501ae18cc00280851272115428d406d95ae19644df405b804e2d740f089be80430144147820d073a016c010818d02c617ea02dc02706f613dc5ae88810bf2042416e405992c62c2447a402186960b44013802111f210c43198b7680a30b4402882d105c616742988ae501ae07c453f856e80a3009c50d82e30b3a167c298858714262b9414a80e502522412027c03b0006009c41d803500a2009c027803280a3194c574403b976600ec00180270672053201dcbb3000620ec01ac2d11691003e001800f0192009c0068877006a0ad4329804f154500d60648b4910ed003e00180c90672009c0a6800301920ce40138ae9085a0fb459785a307262c442cd853b0b3a28440138b5f06fa0e1457382890df6201c02c803b0102097401a897f160e2e4c10a840304b2028c0cb84b305d9000e0018919058601f4001c003001e1eda001c00f00060afc3de404b8eda02943c2402f81de01e2007c00f00060b0c163893e801f00bc004893b00ee016c00781a9001601b4001800f00b601dc017893f05ca012c033805105662c640058073035217e4059831905de00941874073804628ec50c8531059e16745cd899080a306a403982cf00a101ce46980d9006d019e0d48a388097003c02d8077005e06a42fc804901220acc0d485f9021201240488b9900120224172804b04122c64188827f06be0d2c034802308221a94338849304b6019c0b181e90c6a19fc0a181d313e6137c01e80b90bc617ba033c03701b222d403388d480a30d64171402f800600bc028406d808200de01180ab134500be007805b00ee06a400585f901ea00bc0208036805f003c03b800300b60afc036843905d61674298802f147501b62f4896280b7000c41a82bf1075003e001800f106a24fc4a282c505a2008c1708a1880a30afc041400f80ee000c007404d85a22dec2f88a16801f0afc007403781f6268a018c00d1085003e0078230804302fc0508962801f00344b340058b2210cc0104003800a000c48c400580a2000e018800300121ee2001c00f00b601d40078031011e022c02d8049035201cc07a85e9001610441728003000a013401b84390f460ccc02b8096806f01240d4807301ea1e5c01b8472809b17a402481a900e603d400587a50ffa00dc2ce8b1f1466200201bc5310a8a2e7c5624005806e002c208833b0ede1e0c036833301ba0bac2ce85a500fe293445582210e4a0d0c08d8787097a09ac02640038116016c0d4800b08220b943d087730006012403980f500161fec3d2826f158a00145798547010d022e02d82e5009206a403981090bd2002c208809f0676029c15d8121065a1fec0458a2c814f1f0c001c057012e000c498409f801610443bf878300da0b3c173859d149a027a052c00d0f05023e007803100b61f14006830a809b1144026406d8f0a023c0364097926a1f6c21c808f0fb1022e0c4843901161fe2036c78308721e02018c00f00b601d4007803100b6003403682c1060901b616882e30b3a14c44d182c1108100c600780a500da))) (q (q (ReplayFast.packedGroup 6 0x5400c40118096001c1b683c303620b940048411001606a4227825f00a2005c52d802100222b8430b86090c1a182c00d861a8043024425b84228037094c1228505006d005e02582e50012113c0d4825f00a2002c003836d0786003c00d807312d60cb405f8021002e0824061809e8043012c003800b00f60b9422781a904be01441e186bf0c2e030c10f868100ea079402b80868037055404d80a715ba12dc18c8b17099e12341914017809600240d4800b0822001c1b6800f036201cc4b5807b01060cb405f85d90ab6005c05084c505f60cfc2da8a3f158e01d404340178362186434986770452094c5038642800f012c0d882e509f2000c010800906d6104400581a908a2097c0288089002e293c00383c30036172c0cf84e702de011c0e88209095200ec28c831d0c7e135c30a8479004e1a4c33b86bf04a6050c0cd8082804f028435c83210d69006e02580990352002c208800f036205040b381fd0766064401c842503a219ac3038669044e0304014866c800f012c01080090352114452780170132000c04482e504be0144005836b001e00ac1148173038e072c00d81f7004e001a00dc051008e076c115809d0c7e006c26b402b8042002400b8089001602640c8804b08a206a412f800b05ca003c0e8827b04fa0d4c013c0f5005600e4013401780960264001802101120b9400484510352097c028800b06d6003c00b80490bf2093408380f50b0a172c2e18b3303a200ec015803d044204ec0f68422807b012c22881a903a208240938411001e06c428c851709c218fc11184d7052e2bec23c81eb054218540ac808d03ce159c2ad803d0102095c1298686807b19d40918672807729441d884a907ca088c28c40178096008400484510352097c0d882e5024e000c028800b08220dac27c831d002e0f0c528816b019a172c0cf84e70be6011c10484a90a3218fc26b861508f207ac01d8675014219da01dc14302c215542ab855b0ad202040f382570cf5005e025809908a206a412f841105ca011415885c30ce218d434e8497007609f432781c9064a08842588487002d00ee0a1800f03622ccc347868904a6083c0ea823b046e1574314867f0176024c3084037810617642ef855b0a4202040f781b4805701dc035801e804f001401180610a66284c05f8a6300c605740154021804200bc012c04d058a02640258b5901ea009403a8030804b003c05f80e501090066025803b00310086017804b00ea000c007804d004e02540378021141600da010c04b000601d40d882e508a206a412f8051009a025400780bf0146002c045808f012e009c20884f9009217e448480f506120c642d3846308e20bf40128021073e0e1c4f0858b0b1a292c2d4852d023a0cac5b28053041e00fc01e815d0086028433c40a38096003c037802705e6295c2d3830d12e200da04ac04d001e02fc5ac80f5014602160ee811880a3012c0fc820302060d4a023c04b0b0a0d4a022c543009500d601a802d01090066028804a802703a40118189014a0b641e98094802302fc0074003809602bc055804500920004001831b08e204240d4801901aa011c00983bd00220dc42f981148027012c05780ab008a01240008003063611b400c844f0026012c0848aca815f2dec02540ab8096148c0d4800880d7039c0354007800e081a04fc09f0d260864306409f8422084c30c4091890a133a044c075009500d64c0803480f3039407480788087010c59a408180860672004c0430011012e021804a80d703ec563403b801a00ea01cc07f03120012004c04b0003002400080750071014604f802d010100c6018808a8073000401c8041001a01fa01cc00501ce16f4058401d80d600b401c40018012014404c8aaf015e000402a82c300990006074808b0122000409283ed085e17442bb8a4313ca01bc055801d045e1ca404440af80a202bc058c2c1009902be04c800f167e22a44f640ad81ca1792055c271098e092a054c4c1098e01ca053c46317610296263818900ca28a429a82bb13ca0ea2031c0e700c5010e02182c7025d010e02180090226003a046c68307ae1a02021c04d00860232031ca0100c5028e0728098811b0b0c002401586960052032c18900c90006000808c8053000401440a18002087204fc00113710266000892c812f000437a4091800221ba047c0010df1022e000886c8113000440a4087800221c2042c0010eb9020e0008444810300044ce407f8002256a03dc001137501e6000886680ef00044d64073800226ba037c00110d101b600089b480d700044d94069800226f2033c0011175016e00088de80b300044db405180022472027c001128d0136000893c8097000444940418002257201dc001133d00e6000899a806f000442e403580021d52019c001134100ae000891080430004413401f800221aa007c0010f7500260008954800b000441c4003821206941b04001805600043db8005003e003c00480010006008421e82eb0b46169451288ab037224a2007c2bf003e00240008003004210f4161800f12f60bac2d185a5144a22ac0dc400f8002000c0108377087a0bac2d185a5144a22ac0078928801300cc004883700020024063403380ba0012010c02100570b0c00240218002250c16480058002291c0014001800206c40028302803f007c00040058592) (ReplayFast.packedGroup 4 0x22400280030132001c00780230002002c02680e500be14d4525801101ea03245c7807a8023012c04c800101ca003c011805f0a66284c0d483fc800302240048001058a006a000c00101ea003c011809901ca042c5c7400180962d640004003805e012c001800b0001000e02580890132000c003800f00fe0034008807300b201a40438057002606a41968033057a01b2008c00700060264044807f015213541398011003e10dc1b88695039e1b02008c099001e022413980790046062403285370a6a15ec52580ad023608bc07a80d0800700a4008801508a6012c0078003003a02240128018802b012c01480110042003c001801d0112005400b802584c600c2010c04b000e009c034401b8096001c00d80688023012c014801100422c6415580248043012c00182f100220084016802b00e2098406a402d80960bc452b8103068e033a010c0030052008400882e500a20c6452b8035005a00aa01ac2c5002100b62368463000e1342015c00700060dbc1a440298096000c0d4844f0022001c21189fd15190046001804b00220002010c0350095004602580890022001c1b681a9089e108c02581a9089e097c0058007065227f40c38021043602640e48039027d009e01680328043012c172866109da0ecc023401b801a01ea00bc0070066)) (q (ReplayFast.packedGroup 2 0x134001804b00020152002c07d00030004001c00b058a0022000c001009601fc001805d001a0102000c001009e012c00780bf000606a4011800701b2017c29a8a4b0bf203d408c400180fe000c000800f019201340028b23057e016a002c00f0006008c00240078002019a002c0d9150d000e04480048003) (ReplayFast.packedGroup 0 0x416180048003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16358 : (runProg 6 (evenMask 217) (s16358,get4 s16358 0) p16358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h68 h72 h74 h80 h85 h94 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6882 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1387 91),(R Z2776 u38 38),(R (R Z4563 u36 36) u48 48)⟩,⟨⟨(R u1 Z417 1),Z7031,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1655 u80 80) u94 94),(R u57 Z2952 57),(R Z5634 u48 48)⟩,⟨⟨(R u16 Z733 16),Z7506,(R u16 Z733 16),(R u16 Z733 16)⟩,(R u74 Z2150 74),Z3275,Z6085⟩,⟨⟨Z1111,(R Z7718 u94 94),Z1111,Z1111⟩,Z2554,Z3616,(R Z6727 u68 68)⟩⟩,⟨⟨⟨Z35,(R Z6948 u94 94),Z35,Z35⟩,(R u91 Z1424 91),(R (R Z2855 u103 103) u117 117),(R Z5108 u48 48)⟩,⟨⟨(R u74 Z511 74),(R Z7126 u94 94),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1799,Z3052,(R (R Z5770 u36 36) u48 48)⟩,⟨⟨(R u65 Z859 65),(R (R Z7573 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2226 44),Z3339,(R (R Z6350 u21 21) u85 85)⟩,⟨⟨Z1180,(R Z7775 u104 104),Z1180,Z1180⟩,Z2593,Z3692,(R Z6774 u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6968 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1507,Z2878,(R Z5390 u48 48)⟩,⟨⟨(R u44 Z585 44),(R (R Z7329 u21 21) u85 85),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u102 (R u101 Z1937 101) 102),Z3173,(R Z5848 u48 48)⟩,⟨⟨Z936,(R (R Z7592 u21 21) u85 85),Z936,Z936⟩,(R (R Z2351 u38 38) u48 48),Z3390,(R (R Z6438 u21 21) u85 85)⟩,⟨⟨(R u72 Z1235 72),Z7834,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2646,Z3776,(R (R (R Z6814 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z7004,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1590 91),(R u121 Z2932 121),Z5460⟩,⟨⟨Z680,(R Z7376 u104 104),Z680,Z680⟩,(R (R (R Z2032 u36 36) u38 38) u48 48),Z3239,Z6038⟩,⟨⟨Z1011,(R (R Z7618 u21 21) u85 85),Z1011,Z1011⟩,(R (R Z2430 u103 103) u109 109),Z3546,Z6658⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2684,Z3833,(R Z6843 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6899,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1394,(R u102 Z2796 102),(R Z4972 u48 48)⟩,⟨⟨(R u65 Z447 65),Z7083,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2976 121),(R (R Z5665 u36 36) u48 48)⟩,⟨⟨Z765,Z7533,Z765,Z765⟩,Z2170,Z3291,Z6106⟩,⟨⟨Z1115,Z7755,Z1115,Z1115⟩,Z2563,Z3635,(R Z6732 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6953,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1428 91),Z2860,(R (R Z5150 u36 36) u48 48)⟩,⟨⟨(R u91 Z546 91),Z7139,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1817 u97 97) u103 103),Z3096,(R Z5775 u36 36)⟩,⟨⟨Z896,(R (R (R Z7578 u21 21) u85 85) u94 94),Z896,Z896⟩,(R (R u44 (R Z2245 u36 36) 44) u48 48),Z3353,Z6382⟩,⟨⟨Z1184,Z7789,Z1184,Z1184⟩,Z2613,Z3727,(R (R (R Z6793 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6983 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1518,Z2887,Z5405⟩,⟨⟨Z640,(R Z7347 u94 94),Z640,Z640⟩,(R u102 (R u101 Z1941 101) 102),Z3180,Z5853⟩,⟨⟨(R u91 Z967 91),(R (R Z7599 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2378 u109 109),Z3469,(R Z6494 u94 94)⟩,⟨⟨(R u72 Z1241 72),Z7841,(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2651,Z3789,(R Z6819 u68 68)⟩⟩,⟨⟨⟨Z300,(R Z7011 u104 104),Z300,Z300⟩,(R u91 Z1598 91),(R u121 Z2938 121),(R Z5489 u48 48)⟩,⟨⟨(R u16 Z687 16),Z7387,(R u16 Z687 16),(R u16 Z687 16)⟩,(R (R (R Z2036 u8 8) u36 36) u48 48),Z3247,(R (R Z6050 u21 21) u85 85)⟩,⟨⟨Z1026,(R (R Z7624 u21 21) u85 85),Z1026,Z1026⟩,(R (R Z2482 u104 104) u108 108),Z3564,Z6693⟩,⟨(R u74 Z1347 74),Z2698,Z3854,(R Z6850 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6922,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1400 27),Z2806,(R (R Z5014 u36 36) u48 48)⟩,⟨⟨(R u74 Z495 74),(R (R Z7098 u21 21) u85 85),(R u74 Z495 74),(R u74 Z495 74)⟩,(R (R Z1733 u36 36) u38 38),(R u57 (R u27 Z3003 27) 57),(R Z5734 u48 48)⟩,⟨⟨(R u16 Z778 16),(R Z7540 u104 104),(R u16 Z778 16),(R u16 Z778 16)⟩,Z2207,Z3302,Z6130⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z7759,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2580,Z3644,(R (R Z6737 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6959 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1457,Z2865,Z5341⟩,⟨⟨(R u91 Z555 91),Z7161,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z3102 u108 108),(R Z5783 u36 36)⟩,⟨⟨Z924,(R (R (R Z7583 u21 21) u85 85) u94 94),Z924,Z924⟩,(R u37 Z2284 37),Z3373,(R (R Z6414 u21 21) u85 85)⟩,⟨⟨Z1201,(R Z7808 u104 104),Z1201,Z1201⟩,Z2626,Z3746,(R Z6804 u68 68)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6990 u94 94),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1554 27),Z2894,Z5431⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7356,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u37 Z1961 37),(R Z3206 u94 94),(R Z5954 u68 68)⟩,⟨⟨(R u91 Z980 91),(R (R Z7603 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2403 u48 48),Z3473,Z6550⟩,⟨Z1249,Z2658,Z3814,(R (R Z6829 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z7015 u104 104),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u16 Z1620 16),(R u121 Z2942 121),(R (R Z5544 u36 36) u48 48)⟩,⟨⟨(R u74 Z715 74),(R (R Z7492 u21 21) u85 85),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u121 Z2106 121),Z3258,Z6063⟩,⟨⟨(R Z1036 u68 68),Z7655,(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3575,(R Z6717 u68 68)⟩,⟨(R u27 Z1377 27),(R u37 Z2714 37),Z3866,(R (R Z6858 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1404 27),Z2831,(R Z5039 u48 48)⟩,⟨⟨(R u74 Z507 74),(R (R Z7104 u21 21) u85 85),(R u74 Z507 74),(R u74 Z507 74)⟩,(R Z1762 u97 97),(R u121 (R u91 Z3029 91) 121),Z5748⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R Z7568 u21 21) u85 85),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,(R Z2219 u108 108),Z3316,Z6254⟩,⟨⟨(R Z1169 u21 21),(R Z7770 u104 104),(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2586,Z3663,(R (R Z6768 u68 68) u94 94)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6963 u21 21) u85 85) u104 104),Z88,Z88⟩,Z1502,Z2871,(R Z5377 u36 36)⟩,⟨⟨(R u16 Z570 16),(R (R Z7322 u21 21) u85 85),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u37 Z1881 37),(R u121 Z3138 121),(R Z5819 u48 48)⟩,⟨⟨Z932,(R (R (R Z7587 u21 21) u85 85) u94 94),Z932,Z932⟩,(R u37 Z2296 37),Z3380,(R (R (R Z6420 u21 21) u85 85) u104 104)⟩,⟨⟨(R Z1227 u8 8),(R Z7815 u104 104),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2639,Z3752,(R (R (R Z6809 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6997,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u27 Z1570 27),(R u57 Z2914 57),Z5443⟩,⟨⟨(R u16 Z673 16),Z7360,(R u16 Z673 16),(R u16 Z673 16)⟩,(R u37 Z1971 37),(R Z3210 u94 94),(R Z5994 u68 68)⟩,⟨⟨Z999,(R (R (R Z7608 u21 21) u85 85) u104 104),Z999,Z999⟩,Z2414,Z3512,Z6582⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z2670 u36 36),Z3826,(R (R Z6835 u68 68) u94 94)⟩⟩,⟨⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z7026,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,Z1628,Z2946,Z5573⟩,⟨⟨(R u16 Z726 16),(R (R Z7497 u21 21) u85 85),(R u16 Z726 16),(R u16 Z726 16)⟩,(R u44 Z2128 44),Z3264,(R Z6071 u104 104)⟩,⟨⟨Z1106,Z7677,Z1106,Z1106⟩,(R (R Z2537 u97 97) u117 117),Z3602,(R Z6722 u68 68)⟩,⟨(R u91 Z1381 91),Z2764,Z3881,(R Z6874 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6888 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u91 Z1388 91),(R Z2777 u38 38),Z4917⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z7034,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1656 u80 80) u94 94),(R u57 Z2954 57),(R Z5635 u48 48)⟩,⟨⟨Z761,Z7507,Z761,Z761⟩,(R u74 Z2152 74),Z3277,Z6090⟩,⟨⟨Z1112,(R Z7719 u94 94),Z1112,Z1112⟩,Z2557,Z3619,(R Z6728 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6949,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z1425 91),(R (R Z2856 u103 103) u117 117),(R Z5131 u48 48)⟩,⟨⟨(R u27 Z518 27),Z7131,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1812 u97 97) u103 103),Z3074,(R (R Z5771 u36 36) u48 48)⟩,⟨⟨(R u65 Z866 65),(R (R Z7575 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 Z2227 44),Z3341,Z6362⟩,⟨⟨Z1181,Z7782,Z1181,Z1181⟩,Z2594,Z3694,(R Z6775 u68 68)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6969 u21 21) u85 85),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1511,Z2879,(R Z5400 u48 48)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z7330 u21 21) u85 85),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,(R u102 (R u101 Z1938 101) 102),Z3174,(R Z5849 u48 48)⟩,⟨⟨(R u27 Z941 27),(R (R Z7594 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2353 u38 38) u48 48),Z3441,(R (R Z6441 u21 21) u85 85)⟩,⟨⟨(R u72 Z1237 72),Z7835,(R u72 Z1237 72),(R u72 Z1237 72)⟩,Z2647,Z3784,(R (R (R Z6815 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z7005,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1591 91),(R u121 Z2933 121),Z5462⟩,⟨⟨Z681,Z7384,Z681,Z681⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z3240,Z6040⟩,⟨⟨Z1016,(R (R Z7619 u21 21) u85 85),Z1016,Z1016⟩,(R (R Z2432 u103 103) u109 109),Z3547,Z6662⟩,⟨Z1307,Z2687,Z3835,(R Z6844 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6918,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z1396 27),Z2797,(R Z4984 u48 48)⟩,⟨⟨(R u65 Z450 65),Z7092,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2977 121),(R Z5689 u48 48)⟩,⟨⟨Z768,Z7534,Z768,Z768⟩,(R u44 Z2172 44),Z3293,Z6113⟩,⟨⟨Z1133,Z7756,Z1133,Z1133⟩,Z2565,Z3637,(R Z6734 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6954,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1429 91),Z2861,(R Z5294 u48 48)⟩,⟨⟨(R u91 Z548 91),Z7142,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1847,(R Z3099 u108 108),(R Z5776 u36 36)⟩,⟨⟨Z910,(R (R (R Z7579 u21 21) u85 85) u94 94),Z910,Z910⟩,(R (R u44 (R Z2248 u36 36) 44) u48 48),Z3355,(R (R Z6402 u21 21) u85 85)⟩,⟨⟨Z1193,Z7791,Z1193,Z1193⟩,Z2616,Z3729,(R Z6796 u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6986 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1524,Z2889,Z5408⟩,⟨⟨Z642,(R Z7350 u94 94),Z642,Z642⟩,(R (R u102 Z1957 102) u104 104),Z3195,Z5854⟩,⟨⟨(R u91 Z971 91),(R (R Z7600 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2382,Z3470,Z6536⟩,⟨⟨(R u72 Z1244 72),Z7843,(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2652,Z3799,(R Z6824 u68 68)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z7012 u104 104),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1606,(R u121 Z2939 121),(R Z5490 u48 48)⟩,⟨⟨Z691,Z7395,Z691,Z691⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),Z3251,(R (R Z6052 u21 21) u85 85)⟩,⟨⟨Z1028,(R (R Z7626 u21 21) u85 85),Z1028,Z1028⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3566,Z6695⟩,⟨Z1348,Z2699,Z3859,(R Z6851 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6923,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1401 27),Z2827,(R Z5022 u48 48)⟩,⟨⟨(R u74 Z497 74),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z1734 u36 36) u38 38),(R u57 (R u27 Z3012 27) 57),(R Z5735 u48 48)⟩,⟨⟨(R u16 Z780 16),Z7554,(R u16 Z780 16),(R u16 Z780 16)⟩,Z2211,Z3312,Z6238⟩,⟨⟨Z1148,Z7760,Z1148,Z1148⟩,Z2581,Z3645,(R Z6745 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1470,Z2867,Z5352⟩,⟨⟨(R u91 Z557 91),(R (R Z7307 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R u57 Z3111 57),(R Z5789 u48 48)⟩,⟨⟨Z925,(R (R (R Z7584 u21 21) u85 85) u94 94),Z925,Z925⟩,(R u37 Z2285 37),Z3375,(R (R (R Z6417 u21 21) u85 85) u104 104)⟩,⟨⟨Z1202,(R Z7810 u104 104),Z1202,Z1202⟩,Z2627,Z3747,(R (R (R Z6806 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z6992,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u27 Z1558 27),Z2898,Z5432⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7357,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u37 Z1962 37),(R Z3207 u94 94),(R Z5966 u68 68)⟩,⟨⟨Z985,(R (R Z7604 u21 21) u85 85),Z985,Z985⟩,(R Z2404 u48 48),Z3475,(R Z6570 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2660,Z3816,(R (R Z6830 u68 68) u94 94)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z7022,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,(R u16 Z1622 16),(R u121 Z2943 121),(R Z5566 u48 48)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R (R Z7493 u21 21) u85 85) u104 104),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z2117,Z3260,Z6066⟩,⟨⟨(R Z1039 u68 68),Z7673,(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u57 Z2490 57),Z3577,(R (R (R Z6718 u21 21) u68 68) u85 85)⟩,⟨(R u91 Z1378 91),Z2753,Z3868,(R (R Z6859 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1421 91),Z2841,(R Z5040 u48 48)⟩,⟨⟨(R u74 Z508 74),(R (R Z7105 u21 21) u85 85),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1765,(R u121 (R u91 Z3038 91) 121),(R (R Z5754 u36 36) u48 48)⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R Z7569 u21 21) u85 85),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,(R Z2220 u108 108),Z3322,Z6258⟩,⟨⟨(R Z1170 u21 21),(R Z7771 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2588,Z3689,(R Z6769 u68 68)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6965 u21 21) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1503,Z2873,(R Z5378 u36 36)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u37 Z1885 37),(R u121 Z3144 121),(R Z5820 u48 48)⟩,⟨⟨Z933,(R (R Z7588 u21 21) u85 85),Z933,Z933⟩,Z2329,Z3382,(R (R Z6426 u21 21) u85 85)⟩,⟨⟨(R u72 Z1230 72),(R Z7816 u104 104),(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2642,Z3754,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7000,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u27 Z1571 27),(R u57 Z2916 57),(R Z5447 u48 48)⟩,⟨⟨(R u16 Z674 16),(R Z7362 u104 104),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u37 Z1972 37),Z3211,(R (R Z5999 u68 68) u104 104)⟩,⟨⟨Z1001,(R (R (R Z7609 u21 21) u85 85) u104 104),Z1001,Z1001⟩,Z2415,Z3536,(R Z6606 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2674,Z3828,(R (R Z6837 u68 68) u94 94)⟩⟩,⟨⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z7027,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,Z1641,(R u57 Z2948 57),(R Z5591 u48 48)⟩,⟨⟨(R u16 Z727 16),(R (R Z7498 u21 21) u85 85),(R u16 Z727 16),(R u16 Z727 16)⟩,(R u44 Z2129 44),Z3269,Z6077⟩,⟨⟨Z1107,(R Z7691 u94 94),Z1107,Z1107⟩,Z2541,Z3603,(R (R Z6723 u68 68) u104 104)⟩,⟨(R u91 Z1383 91),Z2766,Z3884,(R Z6875 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6891,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z1390 91),(R Z2778 u38 38),Z4933⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z7054,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1657 u80 80),(R u121 Z2973 121),(R Z5636 u48 48)⟩,⟨⟨Z763,(R Z7516 u94 94),Z763,Z763⟩,(R u74 Z2161 74),Z3279,Z6094⟩,⟨⟨Z1113,Z7735,Z1113,Z1113⟩,Z2558,Z3620,(R Z6729 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6950,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1426 91),(R Z2857 u103 103),(R Z5141 u48 48)⟩,⟨⟨(R u91 Z541 91),Z7134,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R Z1813 u97 97) u103 103),Z3089,(R (R Z5773 u36 36) u48 48)⟩,⟨⟨(R Z878 u85 85),(R (R Z7576 u21 21) u85 85),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u44 Z2233 44),Z3351,Z6366⟩,⟨⟨Z1182,Z7784,Z1182,Z1182⟩,Z2600,Z3696,(R Z6776 u68 68)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6980,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1513,Z2884,Z5403⟩,⟨⟨Z618,Z7333,Z618,Z618⟩,(R u102 (R u101 Z1939 101) 102),Z3175,(R Z5850 u48 48)⟩,⟨⟨(R u27 Z945 27),(R (R Z7595 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2355 u38 38) u48 48),Z3443,(R (R Z6442 u21 21) u85 85)⟩,⟨⟨Z1238,Z7837,Z1238,Z1238⟩,Z2648,Z3786,(R (R (R Z6816 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z7006,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1592 91),(R u121 Z2934 121),(R (R Z5466 u36 36) u48 48)⟩,⟨⟨(R u16 Z685 16),Z7385,(R u16 Z685 16),(R u16 Z685 16)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3245,Z6045⟩,⟨⟨Z1019,(R (R Z7620 u21 21) u85 85),Z1019,Z1019⟩,(R (R Z2434 u103 103) u109 109),Z3550,Z6666⟩,⟨(R Z1330 u10 10),Z2695,Z3839,(R Z6846 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6919 u21 21) u85 85),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z1398 27),(R u102 Z2798 102),(R Z5005 u48 48)⟩,⟨⟨(R u74 Z488 74),Z7093,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),(R Z5691 u48 48)⟩,⟨⟨Z770,Z7537,Z770,Z770⟩,(R u44 Z2175 44),Z3294,Z6115⟩,⟨⟨Z1134,Z7757,Z1134,Z1134⟩,Z2570,Z3641,(R (R (R Z6735 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6955,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1430 91),Z2862,Z5309⟩,⟨⟨(R u91 Z550 91),Z7158,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),Z3100,(R Z5779 u36 36)⟩,⟨⟨Z913,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z913,Z913⟩,(R u37 Z2278 37),Z3359,(R (R (R Z6406 u21 21) u85 85) u94 94)⟩,⟨⟨Z1194,(R Z7804 u104 104),Z1194,Z1194⟩,Z2618,Z3742,(R Z6800 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6987 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1526,Z2890,Z5409⟩,⟨⟨Z643,(R Z7351 u94 94),Z643,Z643⟩,(R u37 Z1959 37),Z3198,Z5857⟩,⟨⟨(R u91 Z973 91),(R (R Z7601 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2394,Z3471,(R Z6538 u104 104)⟩,⟨⟨(R u72 Z1246 72),Z7846,(R u72 Z1246 72),(R u72 Z1246 72)⟩,Z2654,Z3810,(R Z6825 u68 68)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z7013 u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u16 Z1609 16),(R u121 Z2940 121),(R Z5491 u48 48)⟩,⟨⟨(R u74 Z702 74),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u57 Z2070 57),Z3252,Z6061⟩,⟨⟨Z1030,(R (R Z7628 u21 21) u85 85),Z1030,Z1030⟩,(R (R Z2485 u80 80) u104 104),Z3572,(R Z6713 u68 68)⟩,⟨(R Z1355 u94 94),(R u37 Z2703 37),Z3860,(R Z6853 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6924 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1402 27),Z2829,(R Z5029 u48 48)⟩,⟨⟨(R u74 Z499 74),(R (R Z7101 u21 21) u85 85),(R u74 Z499 74),(R u74 Z499 74)⟩,(R (R Z1735 u36 36) u38 38),(R u57 (R u27 Z3014 27) 57),(R Z5736 u48 48)⟩,⟨⟨(R u16 Z783 16),Z7559,(R u16 Z783 16),(R u16 Z783 16)⟩,Z2214,Z3314,(R (R Z6242 u21 21) u85 85)⟩,⟨⟨Z1158,Z7761,Z1158,Z1158⟩,Z2583,Z3647,(R Z6765 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z6961 u21 21) u85 85),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1495 u85 85) u94 94),Z2869,(R (R Z5375 u36 36) u48 48)⟩,⟨⟨(R u91 Z558 91),Z7310,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u37 Z1879 37),(R u57 Z3112 57),(R Z5798 u48 48)⟩,⟨⟨Z930,(R (R (R Z7585 u21 21) u85 85) u94 94),Z930,Z930⟩,(R u37 Z2290 37),Z3376,(R (R (R Z6418 u21 21) u85 85) u104 104)⟩,⟨⟨Z1210,(R Z7811 u104 104),Z1210,Z1210⟩,Z2630,Z3749,(R (R (R (R Z6807 u21 21) u68 68) u85 85) u94 94)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6995,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u27 Z1559 27),Z2900,(R Z5436 u48 48)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7358,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u37 Z1969 37),(R Z3208 u94 94),(R (R (R Z5978 u21 21) u68 68) u85 85)⟩,⟨⟨Z989,(R (R (R Z7606 u21 21) u85 85) u104 104),Z989,Z989⟩,(R Z2406 u48 48),Z3508,(R Z6572 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2662,Z3823,(R (R Z6833 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u72 Z382 72),Z7023,(R u72 Z382 72),(R u72 Z382 72)⟩,(R u16 Z1625 16),(R u121 Z2944 121),(R Z5568 u48 48)⟩,⟨⟨Z724,(R (R Z7495 u21 21) u85 85),Z724,Z724⟩,(R u44 Z2119 44),Z3262,(R Z6069 u104 104)⟩,⟨⟨(R Z1040 u68 68),Z7674,(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u121 Z2516 121),Z3579,(R (R Z6720 u68 68) u94 94)⟩,⟨(R u91 Z1379 91),Z2755,Z3875,(R Z6871 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1422 91),Z2850,Z5077⟩,⟨⟨(R u74 Z509 74),(R Z7118 u94 94),(R u74 Z509 74),(R u74 Z509 74)⟩,(R Z1787 u36 36),(R u121 (R u91 Z3040 91) 121),(R (R Z5761 u36 36) u48 48)⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R (R Z7570 u21 21) u85 85) u104 104),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,(R Z2221 u108 108),Z3326,Z6270⟩,⟨⟨Z1173,(R Z7773 u104 104),Z1173,Z1173⟩,Z2590,Z3690,(R (R Z6771 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6966 u21 21) u85 85),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1504,Z2875,(R Z5379 u36 36)⟩,⟨⟨(R u16 Z582 16),(R (R Z7326 u21 21) u85 85),(R u16 Z582 16),(R u16 Z582 16)⟩,(R (R u37 Z1888 37) u38 38),Z3158,(R Z5843 u48 48)⟩,⟨⟨Z934,(R (R (R Z7589 u21 21) u85 85) u104 104),Z934,Z934⟩,Z2336,Z3384,(R (R Z6433 u21 21) u85 85)⟩,⟨⟨Z1232,(R Z7817 u104 104),Z1232,Z1232⟩,Z2644,Z3756,(R (R (R Z6812 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z247,(R Z7001 u104 104),Z247,Z247⟩,(R u91 Z1584 91),(R u57 Z2929 57),Z5452⟩,⟨⟨(R u16 Z675 16),Z7364,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u37 Z1973 37),Z3219,(R Z6006 u68 68)⟩,⟨⟨Z1005,(R (R (R Z7610 u21 21) u85 85) u104 104),Z1005,Z1005⟩,Z2418,Z3539,(R Z6624 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2677,Z3830,(R Z6839 u68 68)⟩⟩,⟨⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z7028,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,Z1650,(R u57 Z2950 57),(R Z5601 u48 48)⟩,⟨⟨(R u16 Z728 16),(R (R Z7499 u21 21) u85 85),(R u16 Z728 16),(R u16 Z728 16)⟩,(R u44 Z2131 44),Z3271,Z6078⟩,⟨⟨Z1109,(R Z7695 u94 94),Z1109,Z1109⟩,Z2547,Z3613,(R Z6725 u68 68)⟩,⟨(R u91 Z1384 91),Z2771,Z4539,(R Z6878 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6895,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1393 91),(R u102 Z2791 102),(R Z4959 u48 48)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7082 u21 21) u85 85),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1658 u80 80) u94 94),(R u121 Z2974 121),(R Z5656 u48 48)⟩,⟨⟨Z764,Z7526,Z764,Z764⟩,(R Z2164 u108 108),Z3282,Z6098⟩,⟨⟨Z1114,Z7738,Z1114,Z1114⟩,Z2560,Z3633,(R Z6730 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6951 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1427 91),Z2859,Z5144⟩,⟨⟨(R u91 Z544 91),Z7135,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R Z1814 u97 97) u103 103),Z3093,(R Z5774 u36 36)⟩,⟨⟨Z883,(R (R Z7577 u21 21) u85 85),Z883,Z883⟩,(R u44 Z2239 44),Z3352,Z6368⟩,⟨⟨Z1183,Z7788,Z1183,Z1183⟩,Z2606,Z3726,(R Z6777 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6982 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1515,Z2886,Z5404⟩,⟨⟨Z622,(R Z7343 u94 94),Z622,Z622⟩,(R u102 (R u101 Z1940 101) 102),Z3178,(R Z5851 u48 48)⟩,⟨⟨(R u27 Z954 27),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u102 Z2373 102),Z3446,(R (R Z6443 u21 21) u85 85)⟩,⟨⟨(R u72 Z1239 72),Z7840,(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2649,Z3787,(R (R (R Z6817 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z7010 u104 104),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1597 91),(R u121 Z2935 121),(R Z5467 u36 36)⟩,⟨⟨(R u16 Z686 16),Z7386,(R u16 Z686 16),(R u16 Z686 16)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3246,(R (R Z6049 u21 21) u85 85)⟩,⟨⟨Z1022,(R (R Z7621 u21 21) u85 85),Z1022,Z1022⟩,Z2464,Z3563,Z6670⟩,⟨(R Z1331 u10 10),Z2696,Z3841,(R Z6847 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6921 u94 94),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1399 27),(R Z2801 u117 117),Z5008⟩,⟨⟨(R u74 Z491 74),(R (R Z7097 u21 21) u85 85),(R u74 Z491 74),(R u74 Z491 74)⟩,Z1712,(R u121 Z2979 121),(R (R Z5710 u36 36) u48 48)⟩,⟨⟨(R Z773 u80 80),Z7538,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u44 Z2179 44),Z3297,(R (R Z6118 u21 21) u85 85)⟩,⟨⟨Z1140,Z7758,Z1140,Z1140⟩,Z2574,Z3642,(R Z6736 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6956,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1447,Z2863,Z5316⟩,⟨⟨(R u91 Z554 91),Z7160,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1867 u68 68) u104 104),(R Z3101 u108 108),(R Z5780 u36 36)⟩,⟨⟨Z921,(R (R (R Z7582 u21 21) u85 85) u94 94),Z921,Z921⟩,(R u37 Z2281 37),Z3372,(R (R Z6410 u21 21) u85 85)⟩,⟨⟨(R Z1195 u85 85),(R Z7807 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2623,Z3743,(R Z6801 u68 68)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z6988 u94 94),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1553,Z2892,Z5412⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7353,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u37 Z1960 37),Z3205,Z5863⟩,⟨⟨(R u91 Z977 91),(R (R Z7602 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2395,Z3472,Z6546⟩,⟨⟨(R u72 Z1247 72),Z7849,(R u72 Z1247 72),(R u72 Z1247 72)⟩,Z2656,Z3811,(R Z6827 u68 68)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z7014 u104 104),(R u72 Z331 72),(R u72 Z331 72)⟩,(R u16 Z1618 16),(R u121 Z2941 121),(R Z5492 u48 48)⟩,⟨⟨(R u74 Z704 74),(R (R Z7491 u21 21) u85 85),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u121 Z2093 121),Z3257,Z6062⟩,⟨⟨Z1033,(R (R Z7630 u21 21) u85 85),Z1033,Z1033⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3574,(R Z6715 u68 68)⟩,⟨(R u27 Z1364 27),(R u37 Z2708 37),Z3861,(R (R Z6857 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6926,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1403 27),Z2830,(R Z5038 u48 48)⟩,⟨⟨(R u74 Z506 74),(R (R Z7103 u21 21) u85 85),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u102 Z1749 102),(R u57 (R u27 Z3015 27) 57),(R Z5737 u48 48)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R Z7567 u21 21) u85 85) u94 94),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,(R Z2217 u108 108),Z3315,(R Z6250 u94 94)⟩,⟨⟨Z1167,Z7766,Z1167,Z1167⟩,Z2585,Z3661,(R (R (R Z6766 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6962 u21 21) u85 85),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1501,Z2870,(R Z5376 u36 36)⟩,⟨⟨Z565,Z7318,Z565,Z565⟩,(R u37 Z1880 37),(R u121 Z3132 121),(R Z5799 u48 48)⟩,⟨⟨Z931,(R (R (R Z7586 u21 21) u85 85) u94 94),Z931,Z931⟩,(R u37 Z2291 37),Z3378,(R (R (R Z6419 u21 21) u85 85) u104 104)⟩,⟨⟨(R Z1225 u8 8),(R Z7814 u104 104),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2632,Z3750,(R (R (R Z6808 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6996,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u27 Z1564 27),Z2903,Z5441⟩,⟨⟨Z671,Z7359,Z671,Z671⟩,(R u37 Z1970 37),(R Z3209 u94 94),(R Z5990 u68 68)⟩,⟨⟨Z995,(R (R (R Z7607 u21 21) u85 85) u104 104),Z995,Z995⟩,(R Z2407 u48 48),Z3509,Z6578⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2665,Z3824,(R (R Z6834 u68 68) u94 94)⟩⟩,⟨⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z7025,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,(R u16 Z1626 16),(R u121 Z2945 121),(R Z5569 u48 48)⟩,⟨⟨(R u16 Z725 16),(R (R Z7496 u21 21) u85 85),(R u16 Z725 16),(R u16 Z725 16)⟩,Z2122,Z3263,(R Z6070 u104 104)⟩,⟨⟨Z1095,Z7676,Z1095,Z1095⟩,(R u121 Z2529 121),Z3591,(R Z6721 u68 68)⟩,⟨(R u91 Z1380 91),Z2762,Z3879,(R Z6872 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6946 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1423 91),(R (R Z2853 u103 103) u117 117),(R Z5095 u48 48)⟩,⟨⟨(R u74 Z510 74),(R Z7124 u94 94),(R u74 Z510 74),(R u74 Z510 74)⟩,(R Z1788 u36 36),(R u121 (R u91 Z3041 91) 121),(R (R Z5768 u36 36) u48 48)⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R Z7572 u21 21) u85 85),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,Z2222,Z3327,Z6282⟩,⟨⟨(R Z1174 u21 21),(R Z7774 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2592,Z3691,(R Z6773 u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6967 u21 21) u85 85),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1506,Z2876,(R Z5383 u48 48)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z7328 u21 21) u85 85),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,(R u102 (R u101 Z1936 101) 102),Z3172,(R Z5847 u48 48)⟩,⟨⟨Z935,(R (R Z7591 u21 21) u85 85),Z935,Z935⟩,(R (R Z2350 u38 38) u48 48),Z3386,(R (R Z6435 u21 21) u85 85)⟩,⟨⟨(R u72 Z1233 72),Z7833,(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2645,Z3775,(R (R (R Z6813 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7003,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1586 91),(R u121 Z2931 121),(R Z5457 u48 48)⟩,⟨⟨Z679,(R Z7371 u104 104),Z679,Z679⟩,(R u37 Z1974 37),Z3236,(R Z6010 u68 68)⟩,⟨⟨Z1008,(R (R (R Z7611 u21 21) u85 85) u104 104),Z1008,Z1008⟩,Z2427,Z3540,Z6654⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2681,Z3832,(R (R Z6840 u68 68) u104 104)⟩⟩,⟨⟨⟨Z406,Z7029,Z406,Z406⟩,(R (R Z1653 u80 80) u94 94),(R u57 Z2951 57),(R (R Z5610 u36 36) u48 48)⟩,⟨⟨(R u16 Z731 16),Z7503,(R u16 Z731 16),(R u16 Z731 16)⟩,Z2134,Z3273,Z6082⟩,⟨⟨Z1110,(R Z7702 u94 94),Z1110,Z1110⟩,Z2553,Z3614,(R Z6726 u68 68)⟩,⟨(R u91 Z1385 91),(R Z2774 u38 38),(R (R Z4561 u36 36) u48 48),(R Z6881 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16358 ok16358)
