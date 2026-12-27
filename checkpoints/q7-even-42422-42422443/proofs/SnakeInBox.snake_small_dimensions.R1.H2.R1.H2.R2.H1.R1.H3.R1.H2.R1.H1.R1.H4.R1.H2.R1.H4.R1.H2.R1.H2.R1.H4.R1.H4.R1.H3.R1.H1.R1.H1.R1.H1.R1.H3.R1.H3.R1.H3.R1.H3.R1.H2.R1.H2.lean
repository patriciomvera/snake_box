import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s40289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1112467182681440268) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538449985582) (lf 8707754993589701623822) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16443154597) (lf 1117015863360159772) (lf 16443154597) (lf 16443154597)) (node (lf 1567320846287716380) (lf 14765416540) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16712114389) (lf 8191345245313766752282) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16979959965) (lf 1035951070872649768) (lf 16979959965) (lf 16979959965)) (node (lf 64328745918501) (lf 7305550241306580729868) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304224719085) (lf 120959433146436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95119098552483) (lf 1144021520621748288) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027664488512300269574) (lf 123158725656640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 999876089399083020) (lf 136904835915945) (lf 136904835915945)) (node (lf 3252619) (lf 990899676335702084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 855780697969049742) (lf 123158725328920) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804051) (lf 1112516660705427468) (lf 14832804051) (lf 14832804051)) (node (lf 9372022478413690945710) (lf 9445795893325266255886) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237139) (lf 16107724811) (lf 1237139) (lf 1237139)) (node (lf 1368215) (lf 9150422816960100646942) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 1112497972765573188) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 127554355527716) (lf 2023639) (lf 2023639))) (node (node (lf 1810589) (lf 123156846174252) (lf 1810589) (lf 1810589)) (node (lf 8523341855) (lf 1144024268058640428) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 8707556834106585333772) (lf 134706081079493) (lf 134706081079493)) (node (lf 115457138711704186634616894) (lf 15838576720) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 16107962568) (lf 876623) (lf 876623)) (node (lf 9150666052579047833768) (lf 6051225688587089690638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162395) (lf 8781713136357328388164) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 9298275989428408090648) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 882803943590625306) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586608) (lf 122056126218266) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 98966516727954) (lf 711654512359882780) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 9150548917749667250206) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 1112510067527876678) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389615723) (lf 8707745998485074772004) (lf 8389615723) (lf 8389615723))) (node (node (lf 122608365592731) (lf 1116999921649516590) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705568816) (lf 1117024660526923820) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108203214782563847118569510) (lf 108861046964236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70927023841401) (lf 8117450194722365145136) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 57728186064937) (lf 138553498624124) (lf 57728186064937) (lf 57728186064937)) (node (lf 1925259) (lf 1144052857240010876) (lf 1925259) (lf 1925259)) (node (lf 59930565189677) (lf 8707601871202370748430) (lf 59930565189677) (lf 59930565189677)) (node (lf 3522863) (lf 9445795924111591833670) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 434227) (lf 1080959578549895196) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 1112510065246175268) (lf 6376087579) (lf 6376087579)) (node (lf 1859763) (lf 8191237158922709663770) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 878294296917508126) (lf 14429642887) (lf 14429642887)) (node (lf 12953542829) (lf 8486340035802906968104) (lf 12953542829) (lf 12953542829)) (node (lf 6913040483) (lf 140749501890640) (lf 6913040483) (lf 6913040483)) (node (lf 9372081034554964132026) (lf 8781641061171104284708) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1335331) (lf 123157785698362) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1144037462735044660) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 7305793435686459179020) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224751857) (lf 8560280138883256778800) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637749925) (lf 1135043458626453624) (lf 15637749925) (lf 15637749925)) (node (lf 7449862223) (lf 1117018066946818148) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 8117360104038119899150) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359035) (lf 8707908158857985982556) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 26941189316623) (lf 9150359763266782461976) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 9395658764) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090799) (lf 1044913185855504398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480967) (lf 3539325) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123072213014) (lf 1080990364875931676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 15839158380) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549813) (lf 8560289133987883630618) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946378253) (lf 123158389915688) (lf 1946378253) (lf 1946378253)) (node (lf 1135012671697289372) (lf 1144037461929738280) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 130307766132963) (lf 8559928838321111941132) (lf 130307766132963) (lf 130307766132963)) (node (lf 17249050861) (lf 130855037943876) (lf 17249050861) (lf 17249050861))) (node (node (lf 125905692565667) (lf 125357748936804) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044231) (lf 131956429291584) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 8191345237617185357836) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 1071964470836330564) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 1080980469002698776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 1153019920293822476) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363561) (lf 7305649328194964455450) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 878300893584719896) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1008911880250982430) (lf 1515577) (lf 1515577)) (node (lf 12913288357382577635406) (lf 999906875724562483) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 8121032761) (lf 7231916400593078714404) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228112411) (lf 131952939196460) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 1080980470344876076) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 6493992581253686394892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358887647) (lf 127558113624156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745435815) (lf 131955758227542) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 1035953272043389028) (lf 1679555) (lf 1679555)) (node (lf 7315742819) (lf 7305604285601620901902) (lf 7315742819) (lf 7315742819)) (node (lf 3211553) (lf 1062958370958999622) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (node (lf 12953460911) (lf 1080950782456741916) (lf 12953460911) (lf 12953460911)) (node (lf 8120885333) (lf 990890334647713818) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 140747824168986) (lf 2023669) (lf 2023669))) (node (node (lf 116560313417880) (lf 109961632899100) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711688377) (lf 1117015863494377502) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 1071965574978715718) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833435) (lf 8117459195324550135844) (lf 8523833435) (lf 8523833435))) (node (node (lf 999886538786652302) (lf 109964250480692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526449) (lf 1008911881324724270) (lf 12953526449) (lf 12953526449)) (node (lf 131407277777095) (lf 127552744914956) (lf 131407277777095) (lf 131407277777095)) (node (lf 1729453183866994752) (lf 8781532981377116962864) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 10920940896786848227366) (lf 1035953271707844708) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13758931085) (lf 131956429455444) (lf 13758931085) (lf 13758931085)) (node (lf 1639370194860933164) (lf 107761669537806) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3326257) (lf 1071977664975962192) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1171595) (lf 3391859) (lf 1171595) (lf 1171595)) (node (lf 1482931) (lf 9150449837458353291292) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 1062947929356861476) (lf 14832853147) (lf 14832853147)) (node (lf 8389599349) (lf 9445615755937240875034) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253527) (lf 878307491057238046) (lf 1253527) (lf 1253527)) (node (lf 16980074677) (lf 123158725460008) (lf 16980074677) (lf 16980074677)) (node (lf 15369789603) (lf 1062970470351863900) (lf 15369789603) (lf 15369789603)) (node (lf 70926889492573) (lf 8781713118765142343716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1017911383462019235) (lf 1116994971498381370) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1459212463387459588) (lf 131954818629690) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621361843598311524) (lf 8560172032700990390284) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303956250849) (lf 8707863098672456384560) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8560118009301034123428) (lf 7084252369413516525592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040714439) (lf 139654084690046) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167084) (lf 8781442890692871716878) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522875) (lf 8781695136252470034526) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 11142328850567662002214) (lf 6862999526919656341528) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 1112485874379390988) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 8707854072781503954958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 1144046257217454108) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 882803945067020336) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298276040562678857908) (lf 8781713113267584204826) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537361549) (lf 1116999921246863400) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 1135039058768003112) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 6051225687487578062860) (lf 130307497681061) (lf 130307497681061)) (node (lf 16980549853) (lf 122059079008326) (lf 16980549853) (lf 16980549853))) (node (node (lf 125906229469349) (lf 136352865214584) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 123159531028564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 9445723834631716569100) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 8707854102468317904964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 1080981568514342936) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151175) (lf 891811142040076302) (lf 5839151175) (lf 5839151175)) (node (lf 132507057856689) (lf 8707601877799440515098) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295441555) (lf 109964250251288) (lf 14295441555) (lf 14295441555)) (node (lf 8120639541) (lf 1026930676807270430) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195735) (lf 1112516664463523908) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956185273) (lf 8191147092427720228900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596047) (lf 1144021519279570988) (lf 6375596047) (lf 6375596047)) (node (lf 12819226783) (lf 1080981569856520236) (lf 12819226783) (lf 12819226783)) (node (lf 9003074083391570215076) (lf 8117306059743079727116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 140204578824383) (lf 129757271130206) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15503515811) (lf 125359359549540) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1144039663100477540) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 8560280150977884684358) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3539307) (lf 1253511) (lf 1253511)) (node (lf 12953460909) (lf 8412471988117571960860) (lf 12953460909) (lf 12953460909)) (node (lf 189124053745748) (lf 16577232932) (lf 189124053745748) (lf 189124053745748)) (node (lf 2007219) (lf 8117360110635189665818) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 123155772432412) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 1135039058096914462) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 135804450734160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599019) (lf 990882084149657636) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612377) (lf 1035935128759353396) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231119024) (lf 1117015864568119342) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 7231916387398939181068) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304359002337) (lf 8560181059691454447664) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 128104447402149) (lf 1144039662764933220) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472097415308) (lf 1135039061720793172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 122055320911886) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473717) (lf 1071978764487606352) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1206988890263601156) (lf 3408249) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482805) (lf 1035937875927810076) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 13153894451) (lf 14698569883) (lf 14698569883)) (node (lf 8389566565) (lf 8707755000186771390490) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738740763) (lf 131954482855966) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953493661) (lf 1117002670025932840) (lf 12953493661) (lf 12953493661)) (node (lf 1876069) (lf 1112518865231642718) (lf 1876069) (lf 1876069)) (node (lf 14020102025499227619420) (lf 120958090969136) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840344261) (lf 1035951072080609338) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 891789697402585100) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700960) (lf 8781713125362212110384) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 59926672416781) (lf 7895918115857467949080) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 1080990369707769956) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007367613317292) (lf 8560172033800502018062) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 900822190256504856) (lf 131404458762415) (lf 131404458762415)) (node (lf 7852499029) (lf 1112510063635562508) (lf 7852499029) (lf 7852499029)) (node (lf 9372026984762366017710) (lf 8781650056275731136526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1450125) (lf 107213926793227) (lf 1450125) (lf 1450125)) (node (lf 1466519) (lf 1080959578684112926) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 1112510066051481648) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974935) (lf 108862657576996) (lf 974935) (lf 974935))) (node (node (lf 121506572230797) (lf 878300894926897196) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 1026930677746794540) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 7305604284502109274124) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023726687) (lf 140750776959046) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1026919682362613922) (lf 123159530987604) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15638012103) (lf 123159665246294) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 9445732841830971326476) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244303) (lf 8707863109667572662340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764852231) (lf 3342687) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430828) (lf 1035951069798907928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 806234503587856410) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107210014896) (lf 107762474844186) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147990681) (lf 131954482806808) (lf 12147990681) (lf 12147990681)) (node (lf 8120639529) (lf 1144024267119116318) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 1153057307447263300) (lf 140202833862863) (lf 140202833862863)) (node (lf 1121531563521933496) (lf 7305793448880598712356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87421577519247) (lf 123158389964846) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592305) (lf 1135030262943416364) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 8781388846397831544844) (lf 61029942616135) (lf 61029942616135)) (node (lf 9445881521099733975230) (lf 140753058660456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486285992611741450374) (lf 16107962435) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 136355549610104) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 738668409583337486) (lf 16846282987) (lf 16846282987)) (node (lf 3457321) (lf 8707863110767084290118) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1646745) (lf 3260781) (lf 1646745) (lf 1646745)) (node (lf 132504104607913) (lf 900814493943431196) (lf 132504104607913) (lf 132504104607913)) (node (lf 189124053729304) (lf 891802890870874148) (lf 189124053729304) (lf 189124053729304)) (node (lf 2056419) (lf 8781442897289941483546) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 131954482839580) (lf 14429659287) (lf 14429659287)) (node (lf 16845889723) (lf 9150359772062875484200) (lf 16845889723) (lf 16845889723)) (node (lf 15101313244) (lf 135805256138832) (lf 15101313244) (lf 15101313244)) (node (lf 17114816731) (lf 1071946878650286116) (lf 17114816731) (lf 17114816731))) (node (node (lf 158331687895064) (lf 1144021519816441908) (lf 158331687895064) (lf 158331687895064)) (node (lf 680003) (lf 1008908583192444980) (lf 680003) (lf 680003)) (node (lf 9076843046387410583718) (lf 8191147079233580695564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358969537) (lf 1044931877553176624) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11879653541) (lf 1144040762276560998) (lf 11879653541) (lf 11879653541)) (node (lf 5436465167) (lf 1117015867252473942) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823917) (lf 140747018862606) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424567) (lf 1071986461069115472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13758603405) (lf 3539321) (lf 13758603405) (lf 13758603405)) (node (lf 12416622757) (lf 1008923974744850460) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 13289021510) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564533) (lf 1044919782925271066) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957989897410068490) (lf 878296496611885096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16980123805) (lf 1080980470076440616) (lf 16980123805) (lf 16980123805)) (node (lf 59930430971973) (lf 6051171644292049518604) (lf 59930430971973) (lf 59930430971973)) (node (lf 17249050875) (lf 130853695766576) (lf 17249050875) (lf 17249050875))) (node (node (lf 88255274378863047984037892) (lf 1035935129564659776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404162) (lf 9150611983537613340730) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803303) (lf 8707754992490189996044) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770504547611443392) (lf 8560181070686570725444) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11879686285) (lf 7895963151853741735960) (lf 11879686285) (lf 11879686285)) (node (lf 22549241934) (lf 1135043461646352504) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324271) (lf 891790796914212878) (lf 69826438324271) (lf 69826438324271)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 15906218125) (lf 7895981166252251250712) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 693631311851765772) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538181550126) (lf 8781541969884674048014) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2007221) (lf 1144037461124431900) (lf 2007221) (lf 2007221)) (node (lf 1567320846287667228) (lf 14899634270) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16712114357) (lf 8560280126788628873242) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 109964250382376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864793395117523100) (lf 131956429094952) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930162274341) (lf 639588118269378572) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224719069) (lf 122058944790596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517145063587) (lf 116561655914580) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106338197510) (lf 131954818678848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608430249) (lf 1044912086343876620) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 999906875724660804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1071961176731410598) (lf 1144024266716463128) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 1071933684510515212) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107241) (lf 90170288537626) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 878287699444989976) (lf 1269907) (lf 1269907)) (node (lf 2023591) (lf 900825489194090526) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 107764152664132) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 123158389948460) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 8781343810401557757964) (lf 134706081079461) (lf 134706081079461)) (node (lf 115457101795695841518534718) (lf 15972810832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6912548903) (lf 123159664746582) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 136354475868280) (lf 876635) (lf 876635)) (node (lf 9150666052578913616040) (lf 84671925010446) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195163) (lf 990900775847329862) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 106114751783081) (lf 9372062965723380514840) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 1112497969947000858) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958563) (lf 127553684439066) (lf 958563) (lf 958563))) (node (node (lf 116558702772370) (lf 878288799225069596) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 1026943870946803742) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 1112511167039520838) (lf 140202699579599) (lf 140202699579599)) (node (lf 8389615707) (lf 8781532974780047196196) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218043535) (lf 1135014320159031342) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575601) (lf 1008908582789791790) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563297027211302) (lf 9395896332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 70927023841345) (lf 8191237171017337569328) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10920724719606218145828) (lf 138553499082876) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058124478226382986) (lf 1008923978502946900) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178801) (lf 999920069864292432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 122891) (lf 3309935) (lf 122891) (lf 122891)) (node (lf 483379) (lf 1080966175619760156) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 999889283538378788) (lf 14967087323) (lf 14967087323)) (node (lf 1728691) (lf 8560172040397571784730) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878296495940796446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953542813) (lf 9150422822457658785832) (lf 12953542813) (lf 12953542813)) (node (lf 106993846205060452603936802) (lf 140754065293392) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 2072701) (lf 9445723847825856102436) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 123158390063162) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1144046258828066868) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 882782498147827724) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224751841) (lf 8707854091473201627184) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12416589993) (lf 1144050657881211000) (lf 12416589993) (lf 12416589993)) (node (lf 6375989263) (lf 1135032465456332900) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 8191147080333092323342) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391803) (lf 8781713149551467921500) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 90119) (lf 90119)) (node (lf 34637904994319) (lf 7822203197156533583896) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 12013633548) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 1062927584633421838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745353871) (lf 3359103) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 9150620974244193681436) (lf 1515699) (lf 1515699)) (node (lf 123709890928845) (lf 16577822828) (lf 123709890928845) (lf 123709890928845)) (node (lf 16443547861) (lf 8707863086577828479002) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361947) (lf 1026927928699289640) (lf 6241361947) (lf 6241361947)) (node (lf 1135009372759752860) (lf 1080989266169593896) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 128108474425541) (lf 8707502790911056789516) (lf 128108474425541) (lf 128108474425541)) (node (lf 17249050845) (lf 140750642741316) (lf 17249050845) (lf 17249050845))) (node (node (lf 125906229436579) (lf 126457260564582) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 1117015865776078912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 8560280119092047478796) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195149) (lf 1153029265336959044) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950750854) (lf 3277149) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1071961176664227982) (lf 9298113859841822457880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 1153057303689166860) (lf 16443416773) (lf 16443416773)) (node (lf 132507192074417) (lf 738675006653104154) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 837753102903230488) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 1080969474288910366) (lf 4362543157) (lf 4362543157)) (node (lf 12913148743045081579550) (lf 999906881429028932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 113643749955258445950943288) (lf 7305703376888051138596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6375596059) (lf 131954482970668) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 7231862344203410636812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358887615) (lf 129757136912476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766215) (lf 1117010368419266646) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 131956697792612) (lf 1794253) (lf 1794253)) (node (lf 8255283307) (lf 8559982882616152113166) (lf 8255283307) (lf 8255283307)) (node (lf 3277089) (lf 1071965570347958342) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 9150296715071022415900) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167513) (lf 1112510064575086618) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 7231916395095520575514) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 109964250284060) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 1135030262003892254) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 1112519963132674118) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833403) (lf 8191246171619522560036) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 123157383045172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559289) (lf 123158725509166) (lf 17248559289) (lf 17248559289)) (node (lf 131407277777063) (lf 129751768203276) (lf 131407277777063) (lf 131407277777063)) (node (lf 1729453183732744256) (lf 891809488611885104) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 10920940896786848227364) (lf 131956697751652) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15906611405) (lf 1117015867118256212) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517228) (lf 108861181181966) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3375413) (lf 1153042459476590672) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 1532083) (lf 954873082634993692) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 1112518861339328548) (lf 14967070931) (lf 14967070931)) (node (lf 8121131109) (lf 891797393983979546) (lf 8121131109) (lf 8121131109))) (node (node (lf 1515673) (lf 109964250300446) (lf 1515673) (lf 1515673)) (node (lf 12550774941) (lf 1026930677478359080) (lf 12550774941) (lf 12550774941)) (node (lf 15772475619) (lf 1112518865097424988) (lf 15772475619) (lf 15772475619)) (node (lf 68727329366109) (lf 107763951239216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 1144024268998164538) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621353597059760168) (lf 8707745985290935238668) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141303956250817) (lf 8781650074967428808752) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1417261) (lf 7822122132363240767512) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 1135043460572610680) (lf 13893165199) (lf 13893165199)) (node (lf 8855504637150434525356) (lf 7305793436785970806798) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3350935) (lf 8781713150650979549278) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 91277957943850287122137102) (lf 7896017195049270280216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 882803942651101196) (lf 6241820755) (lf 6241820755)) (node (lf 140203773485231) (lf 8781641049076476379150) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171597) (lf 3473791) (lf 1171597) (lf 1171597)) (node (lf 2023609) (lf 6862945487022662680606) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 1112496871911751728) (lf 139103053717661) (lf 139103053717661)) (node (lf 991351) (lf 9445795899922336022554) (lf 991351) (lf 991351))) (node (node (lf 1286299) (lf 1135014319756378152) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1008901985585709100) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 84671790792716) (lf 125909316706469) (lf 125909316706469)) (node (lf 16980484317) (lf 127556637229126) (lf 16980484317) (lf 16980484317))) (node (node (lf 125906229502117) (lf 138551888470140) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1026937276695609428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 8560289126291302236172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326221) (lf 8781641078763290329156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3244383) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 9298122867041077215256) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054855) (lf 1112497969141694478) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347121) (lf 8781388854094412939290) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147990675) (lf 963877532842246168) (lf 12147990675) (lf 12147990675)) (node (lf 4362543145) (lf 131954818400286) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 1071964475467087940) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284712) (lf 8560081973902582349860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375858207) (lf 878307492130979886) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 9150548925446248644652) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 8191093036038052151308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140203773386943) (lf 130856782774366) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745419399) (lf 126458871177318) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 131956832010342) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 6493992582353198022670) (lf 15906726115) (lf 15906726115)) (node (lf 3309861) (lf 8707854103567829532742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342651527) (lf 3178861) (lf 11342651527) (lf 11342651527)) (node (lf 132504104607917) (lf 8486258964412544385052) (lf 132504104607917) (lf 132504104607917)) (node (lf 189121772027928) (lf 1112485875990003748) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056439) (lf 8191147086930162090010) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 123158389817372) (lf 10268893331) (lf 10268893331)) (node (lf 1414197357364863026) (lf 1008900885805629480) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9371950412022486253726) (lf 122057803939920) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599003) (lf 999889283538616356) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362330141) (lf 131954483036212) (lf 4362330141) (lf 4362330141)) (node (lf 1597507) (lf 1135030263077634094) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304359002305) (lf 8707755012281399296048) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11879653543) (lf 131956831969382) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 1144046260975550548) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639781) (lf 127552879132686) (lf 139104127639781) (lf 139104127639781)) (node (lf 3522869) (lf 1153043558988234832) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1206988891270258698) (lf 3424633) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1387139475112869924) (lf 131954818383900) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16846119067) (lf 13154803780) (lf 16846119067) (lf 16846119067)) (node (lf 8389566549) (lf 9445624763136495632410) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590831888008332066826) (lf 1116999920575774750) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980123829) (lf 1144024267790204968) (lf 16980123829) (lf 16980123829)) (node (lf 59930430972003) (lf 1112519965682810988) (lf 59930430972003) (lf 59930430972003)) (node (lf 14020088513050675347548) (lf 122057602613296) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894308389) (lf 123158188351552) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 131956429242426) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 8117459182130410602508) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171700928) (lf 891820483728162884) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 59926403915789) (lf 1008893188150378520) (lf 59926403915789) (lf 59926403915789)) (node (lf 22549241934) (lf 1117024664285020260) (lf 22549241934) (lf 22549241934)) (node (lf 1957999) (lf 8707745986390446866446) (lf 1957999) (lf 1957999)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1008908581313396760) (lf 131403519221903) (lf 131403519221903)) (node (lf 7852433477) (lf 999897532962947084) (lf 7852433477) (lf 7852433477)) (node (lf 8855513644349823500462) (lf 8707908115977032499214) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11812323468) (lf 13423370251) (lf 11812323468) (lf 11812323468)) (node (lf 1564839) (lf 1008905283181117470) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 1112516663121346608) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2040055) (lf 11006509092) (lf 2040055) (lf 2040055))) (node (node (lf 14832345243) (lf 878307491996762156) (lf 14832345243) (lf 14832345243)) (node (lf 8523341883) (lf 131954818514988) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 693631313797922828) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023595583) (lf 14764703824) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1026919682631049378) (lf 1035944475614822484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638012101) (lf 1035945575461994582) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 8707908114877520871436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260687) (lf 8781650085962545086532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430824) (lf 131956428963864) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 118211661586583) (lf 12013748250) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 108861986488346) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295474329) (lf 1116999920173121560) (lf 14295474329) (lf 14295474329)) (node (lf 8120639513) (lf 7896161313535881281566) (lf 8120639513) (lf 8120639513)) (node (lf 123710025097375) (lf 108863664291910) (lf 123710025097375) (lf 123710025097375)) (node (lf 1153058410315186360) (lf 882795692287361060) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076311) (lf 1026927929101942830) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362543153) (lf 1144037462198173740) (lf 4362543153) (lf 4362543153)) (node (lf 57731273252903) (lf 9445471633052583362572) (lf 57731273252903) (lf 57731273252903)) (node (lf 9445881518900173848766) (lf 130857722298476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1384489) (lf 16107962563) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 138554572865660) (lf 1925315) (lf 1925315)) (node (lf 1126030764565946594) (lf 8117306060842591354894) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3408175) (lf 8781650087062056714310) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3309933) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 1008900885000323100) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 1112497970618089508) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 7305793443383040573466) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 6862972514117985091624) (lf 16845856923) (lf 16845856923)) (node (lf 140752589668572) (lf 129754385449040) (lf 140752589668572) (lf 140752589668572)) (node (lf 17114816699) (lf 1153011673150914596) (lf 17114816699) (lf 17114816699))) (node (node (lf 158333969612828) (lf 878307492936286266) (lf 158333969612828) (lf 158333969612828)) (node (lf 811075) (lf 9150422829054728552500) (lf 811075) (lf 811075)) (node (lf 9076870068535266164902) (lf 8560081960708442816524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904033) (lf 1062946276331094064) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 128104984289445) (lf 136355549569144) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091597) (lf 7231916388498450808846) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473719) (lf 8560289170271767347292) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 1515701) (lf 1026943870812586012) (lf 1515701) (lf 1515701)) (node (lf 68725718556701) (lf 16577511494) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852433461) (lf 1062934181703188506) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008792731) (lf 878297596123529256) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148121757) (lf 9150539916047970631720) (lf 12148121757) (lf 12148121757)) (node (lf 59930430971941) (lf 78074720927756) (lf 59930430971941) (lf 59930430971941)) (node (lf 139105067180253) (lf 140749300564016) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414891845003001860) (lf 131954483134528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839618) (lf 9150620990736868098106) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132506789404873) (lf 8781541968785162420236) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482761497348356702400) (lf 8707755023276515573828) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15906250925) (lf 1008898685708599320) (lf 15906250925) (lf 15906250925)) (node (lf 22549241934) (lf 1144052859924365436) (lf 22549241934) (lf 22549241934)) (node (lf 69826438291503) (lf 8117459183229922230286) (lf 69826438291503) (lf 69826438291503)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 1008900884731887640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 806229005090111500) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090855) (lf 9445624756539425865742) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9961593105863866925062) (lf 3441021) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443154597) (lf 8486529180390187106332) (lf 16443154597) (lf 16443154597)) (node (lf 123709890978005) (lf 16577708126) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549861) (lf 8707854079378573721626) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539877081226) (lf 954870334661230632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671697354924) (lf 1117015864165466152) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 107598678076773038304280644) (lf 8117206980551277395980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249050869) (lf 127556503011396) (lf 17249050869) (lf 17249050869))) (node (node (lf 125905424130211) (lf 117661167542358) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 1144024269400817728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1062926485121794060) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 1044942872669454404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 1071953480082833550) (lf 7896161310237346398232) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206597) (lf 1071933685114978316) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363565) (lf 6493992588950267789338) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1728659) (lf 878294296514854936) (lf 1728659) (lf 1728659)) (node (lf 2023575) (lf 7822284265248361283614) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 135802840023108) (lf 69825364451359) (lf 69825364451359)) (node (lf 8121131113) (lf 130852890460196) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1008922876306948140) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 9445426597056309575692) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358985967) (lf 17180917840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6912598055) (lf 123159665205334) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 138553499123836) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925227) (lf 6493947546356924235790) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 999907975236288582) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 11879702697) (lf 7822131141761518780444) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553853078) (lf 98416626106394) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 129752707727386) (lf 1007715) (lf 1007715))) (node (node (lf 116560313385106) (lf 878294296783290396) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526441) (lf 1035951070201561118) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 1112516664597741638) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615675) (lf 9445615761434799013924) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592719) (lf 1144021519413788718) (lf 122608365592719) (lf 122608365592719)) (node (lf 17248559295) (lf 8486340039101441851438) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 120955675049996) (lf 131407277777123) (lf 131407277777123)) (node (lf 70927023808577) (lf 8560172052492199690288) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 89464347826477860678582308) (lf 139653010251902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14832738501) (lf 1080981572540874836) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429613) (lf 9445471634152094990350) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211569) (lf 1044956066809086032) (lf 3211569) (lf 3211569)))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 417827) (lf 7896071240443822080028) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 999897534573559844) (lf 14832853203) (lf 14832853203)) (node (lf 9224480056518695862450) (lf 8707745992987516633114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 878297595452440606) (lf 1253401) (lf 1253401)) (node (lf 12550840493) (lf 1008911880922071080) (lf 12550840493) (lf 12550840493)) (node (lf 15504023779) (lf 999920075568562268) (lf 15504023779) (lf 15504023779)) (node (lf 70926889607277) (lf 8707863092075386617892) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15235063971) (lf 1026927929907249210) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8117450174931155845132) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224751809) (lf 8781641067768174051376) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15637815465) (lf 1144052856904466556) (lf 15637815465) (lf 15637815465)) (node (lf 7449731087) (lf 136355549806712) (lf 7449731087) (lf 7449731087)) (node (lf 130307497500845) (lf 8560081961807954444302) (lf 130307497500845) (lf 130307497500845)) (node (lf 3440955) (lf 9445795936206219739228) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 61026184060943) (lf 7895990173451506008088) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569875) (lf 9396215820) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 1071934784022380558) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13892837519) (lf 3383707) (lf 13892837519) (lf 13892837519)) (node (lf 1564857) (lf 1117024659453181980) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 15972810803) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 8707908122574102265882) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 1035935127954047016) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671294636188) (lf 1080990365681238056) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 128108474425509) (lf 8781289767206029213708) (lf 128108474425509) (lf 128108474425509)) (node (lf 139104664527069) (lf 13288210502) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413531813) (lf 16107765899) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1135030264285593664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 8707854071681992327180) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 8191345268403510935620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 12013649934) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363505) (lf 8117306067439661121562) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537345171) (lf 878304192119652376) (lf 10537345171) (lf 10537345171)) (node (lf 3825639465) (lf 9150449838557864919070) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382577569822) (lf 1112511166905303108) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141303956283625) (lf 792723699739787300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080563215) (lf 1116999921515298860) (lf 2080563215) (lf 2080563215)) (node (lf 12819325087) (lf 1008923975818592300) (lf 12819325087) (lf 12819325087)) (node (lf 8707908163813707907236) (lf 7305649320498383061004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358756543) (lf 130856648556636) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 1117018065336205412) (lf 1925325) (lf 1925325)) (node (lf 7449960547) (lf 8707556835206096961550) (lf 7449960547) (lf 7449960547)) (node (lf 3326241) (lf 1153030364848586822) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 16174686383) (lf 900812294920142876) (lf 16174686383) (lf 16174686383)) (node (lf 8120885273) (lf 1062947928685772826) (lf 8120885273) (lf 8120885273)) (node (lf 2007267) (lf 7305703371390492999706) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 954870333855924252) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1144037461258649630) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 1153030368271532102) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8255266875) (lf 8707755005684329529380) (lf 8255266875) (lf 8255266875))) (node (node (lf 999903581552459918) (lf 123158390014004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559281) (lf 1144024268192858158) (lf 17248559281) (lf 17248559281)) (node (lf 128108608413863) (lf 130851279847436) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002361) (lf 8117459201921619902512) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 97318121824421) (lf 1117018065000661092) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738445) (lf 1080990368634028116) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944845590572) (lf 9530114062) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391797) (lf 1044957166320730192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 123158725361692) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 12013928496) (lf 16846151899) (lf 16846151899)) (node (lf 8121131093) (lf 8117459189826991996954) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 123155906650142) (lf 1269787) (lf 1269787)) (node (lf 16980074669) (lf 1035937876733116456) (lf 16980074669) (lf 16980074669)) (node (lf 15504007331) (lf 1153042462899437660) (lf 15504007331) (lf 15504007331)) (node (lf 114852675792889672658419804) (lf 108863462883376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29140078338083) (lf 109964250579008) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940565910645915652) (lf 1080980471284400186) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311464) (lf 8781532961585907662860) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 141303956119745) (lf 8707908134668730171440) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 26941055082509) (lf 1008892088638734360) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1144050659827368056) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368015970476) (lf 882783597659455502) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408193) (lf 8781713156148537688168) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 11142328850567594819598) (lf 9150395792063801491480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933445) (lf 1112497969007476748) (lf 5704933445) (lf 5704933445)) (node (lf 140203773452463) (lf 9445723835731228196878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879440525) (lf 3539327) (lf 11879440525) (lf 11879440525)) (node (lf 1564851) (lf 1008898686111252510) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 1112497971423395888) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 96768029491236) (lf 1040503) (lf 1040503))) (node (node (lf 14832345243) (lf 1144021519011135528) (lf 14832345243) (lf 14832345243)) (node (lf 8523358271) (lf 1008911881190506540) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 6493947545257412608012) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445872513900345131228) (lf 129755660517446) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810742502202319010) (lf 139651400097918) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128106595147973) (lf 131955624050772) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 8707863078881247084556) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162383) (lf 9445723865418042146884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605737) (lf 9371909843336049639448) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839052823) (lf 1112518859862933518) (lf 5839052823) (lf 5839052823)) (node (lf 141303419314353) (lf 9445471640749164757018) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295474323) (lf 123158389784600) (lf 14295474323) (lf 14295474323)) (node (lf 4362543129) (lf 1117002669354844190) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 1112519962998456388) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445854497302812360888) (lf 8707655926492527198244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915351) (lf 109964250431534) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 131956429127724) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106334) (lf 129757942218856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503581351) (lf 16107962379) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 1117019164847833190) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 7231862345302922264590) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 9445723866517553774662) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13490135175) (lf 3195245) (lf 13490135175) (lf 13490135175)) (node (lf 16174686381) (lf 1080956280014962716) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248285167640) (lf 882803944261713956) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023651) (lf 8560081968405024210970) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 1035935127148740636) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 8412490009113151242280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 135804584968272) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980598971) (lf 1044925280483409956) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362330137) (lf 1116999922052169780) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 1144037462332391470) (lf 565315) (lf 565315)) (node (lf 9076870068535266394310) (lf 792710505600253964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969585) (lf 990888681219424304) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637749927) (lf 1117019164512288870) (lf 15637749927) (lf 15637749927)) (node (lf 6376005711) (lf 1026943874704900182) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 1062977062656868432) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460663054386) (lf 1117002669220626460) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9224371956933029675162) (lf 13154312260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566517) (lf 990876586591518746) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897477251082) (lf 1135014319085289502) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953428125) (lf 7896161319033439420456) (lf 12953428125) (lf 12953428125)) (node (lf 59930162520133) (lf 1153057310131617900) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224768237) (lf 127555160834096) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528894341157) (lf 123158390112320) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284611965122) (lf 1117015865373425722) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608659657) (lf 8191246158425383026700) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171569856) (lf 8117459212916736180292) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11879686309) (lf 9150296712871999160344) (lf 11879686309) (lf 11879686309)) (node (lf 22549241934) (lf 1117024664419237990) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324327) (lf 8781532962685419290638) (lf 69826438324327) (lf 69826438324327)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 9150422813661565763608) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879364) (lf 1112511163147206668) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372026984762365821102) (lf 8781695092272004923406) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1204243) (lf 15033982987) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 1008908581716049950) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 1112518862144634928) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089207) (lf 120957285662756) (lf 2089207) (lf 2089207))) (node (node (lf 1286285) (lf 109964250415148) (lf 1286285) (lf 1286285)) (node (lf 4228243487) (lf 1117002670294368300) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644005) (lf 8191048000041778364428) (lf 134705812644005) (lf 134705812644005)) (node (lf 115457138711704186634747998) (lf 14898937936) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1026919682631073957) (lf 131955624009812) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127556839325892) (lf 1144031966519083094) (lf 127556839325892) (lf 127556839325892)) (node (lf 8855486620552901755048) (lf 8781695091172493295628) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326223) (lf 9445732872617296904260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381414440) (lf 1117015863091724312) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122609976533143) (lf 16577151002) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837104) (lf 10335420442) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295670937) (lf 1135014318682636312) (lf 14295670937) (lf 14295670937)) (node (lf 94300641436780481642561560) (lf 1080980469405351966) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 140202833862815) (lf 135802974240838) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056315) (lf 8117450188125295378468) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 1035935128356700206) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862534705) (lf 8486529189186280128556) (lf 70922862534705) (lf 70922862534705)) (node (lf 108203214782563847118798886) (lf 96766418878476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9408965512754617893054) (lf 7305793455477668479024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128485) (lf 136354475368568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925339) (lf 139654084493438) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 8191093037137563779086) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 9445732873716808532038) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13490266265) (lf 3342701) (lf 13490266265) (lf 13490266265)) (node (lf 16174817457) (lf 8412490002516081475612) (lf 16174817457) (lf 16174817457)) (node (lf 6376104027) (lf 135800692539428) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 882790194729222170) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 1008901985317273640) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181712606) (lf 135805524607056) (lf 17181712606) (lf 17181712606)) (node (lf 16846250171) (lf 8191345250811324891172) (lf 16846250171) (lf 16846250171))) (node (node (lf 158333969612824) (lf 109964250529850) (lf 158333969612824) (lf 158333969612824)) (node (lf 1614019) (lf 1144024268595511348) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 8707655913298387664908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304358904001) (lf 1071953475720052784) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12416524453) (lf 138554572824700) (lf 12416524453) (lf 12416524453)) (node (lf 7449731143) (lf 1117024663345496150) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091565) (lf 7305703364793423233038) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522871) (lf 8707863122861712195676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453707914) (lf 3219847) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622757) (lf 1035951070067343388) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846287716436) (lf 1466448) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980582645) (lf 1071941381092147226) (lf 16980582645) (lf 16980582645))) (node (node (lf 6862900449933387776138) (lf 878300894658461736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980025517) (lf 1008923975550156840) (lf 16980025517) (lf 16980025517)) (node (lf 57731139018789) (lf 6493893502061884063756) (lf 57731139018789) (lf 57731139018789)) (node (lf 16980599021) (lf 108864805060676) (lf 16980599021) (lf 16980599021))) (node (node (lf 88255274414894044026257412) (lf 1116999922857476160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1135039059975962682) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 9445624755439914237964) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 8781541999571487998020) (lf 3162371) (lf 3162371))) (node (node (lf 11611185293) (lf 1080956279746527256) (lf 11611185293) (lf 11611185293)) (node (lf 2752593) (lf 639588116323221516) (lf 2752593) (lf 2752593)) (node (lf 13503584176538450182222) (lf 8191246159524894654478) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1080958478769815576) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1112473779751305228) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 990869989521752078) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105864873598986) (lf 3473789) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516135) (lf 9150611967044938924060) (lf 516135) (lf 516135)) (node (lf 123709890977949) (lf 16577790056) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549845) (lf 8781641055673546145818) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 1135012671697354908) (lf 1135030262674980904) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 107598678076773038304280612) (lf 8190993956846249820172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413499043) (lf 15034024131) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 1008923977160769600) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 1152998479011381260) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 1062957271447371844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410574) (lf 1008922874964770840) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 1112519959240359948) (lf 14832804037) (lf 14832804037)) (node (lf 132507192107185) (lf 7231862351899992031258) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 878297595049787416) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 7896071241543333707806) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 1112510067393658948) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034793) (lf 140748495257636) (lf 8658034793) (lf 8658034793))) (node (node (lf 2080595983) (lf 1035935128222482476) (lf 2080595983) (lf 2080595983)) (node (lf 12953575583) (lf 8412670155297269645356) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 90169349013516) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304358985951) (lf 122060555403356) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11342766243) (lf 1035945575126450262) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 139653010751614) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 7231817309306648477710) (lf 7449976939) (lf 7449976939)) (node (lf 3178785) (lf 1044943972181082182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134610055) (lf 3457383) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849705) (lf 1008893188418813980) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 135800021450778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 130852219371546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116560313417874) (lf 878307490923020316) (lf 116560313417874) (lf 116560313417874)) (node (lf 12953526425) (lf 131956429013022) (lf 12953526425) (lf 12953526425)) (node (lf 140202699514015) (lf 1112518863621029958) (lf 140202699514015) (lf 140202699514015)) (node (lf 8523833451) (lf 891802891542118436) (lf 8523833451) (lf 8523833451))) (node (node (lf 855771350710796430) (lf 878307492533633076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744817) (lf 9150422825756193669166) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608643271) (lf 122055186694156) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926889590849) (lf 8707746005082144538672) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10920940896786378440740) (lf 139653010710654) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906480325) (lf 1026943874570682452) (lf 15906480325) (lf 15906480325)) (node (lf 1639378441399517284) (lf 96766553096206) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309873) (lf 1062970465587003472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 1008911880116764700) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 999889285216452644) (lf 16846135515) (lf 16846135515)) (node (lf 2007157) (lf 8781532969282489057306) (lf 2007157) (lf 2007157))) (node (node (lf 466969) (lf 878300893987373086) (lf 466969) (lf 466969)) (node (lf 12550840477) (lf 1080969474959999016) (lf 12550840477) (lf 12550840477)) (node (lf 15772459235) (lf 1112516666074136668) (lf 15772459235) (lf 15772459235)) (node (lf 68727732019293) (lf 8781650068370359042084) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15235080355) (lf 1035935129162006586) (lf 15235080355) (lf 15235080355)) (node (lf 1459221260487139394) (lf 1080969476167958586) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500738601) (lf 8191237151226128269324) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304224686305) (lf 8560289146082511536176) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15637881001) (lf 5829873772398985314328) (lf 15637881001) (lf 15637881001)) (node (lf 14966972615) (lf 138554573062268) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167116) (lf 8707655914397899292686) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473723) (lf 8707908159957497610334) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 11142112670088899641358) (lf 9150368770466037219352) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8043744303020015894674) (lf 16577036300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 8560280120191559106574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 1515687) (lf 1135039057962696732) (lf 1515687) (lf 1515687)) (node (lf 123709890928797) (lf 16577839214) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 8781695098869074690074) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361933) (lf 131954482937896) (lf 6241361933) (lf 6241361933)) (node (lf 4362592315) (lf 1117024660258488360) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681093) (lf 9445372553860781031436) (lf 130307497681093) (lf 130307497681093)) (node (lf 16980549869) (lf 120959567364166) (lf 16980549869) (lf 16980549869))) (node (node (lf 125905692598437) (lf 16107765955) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1144037463540351040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 8781641047976964751372) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260685) (lf 8560280149878373056580) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 1008923974476415000) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 16577052686) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 8191093043734633545754) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957907) (lf 878307490654584856) (lf 12147957907) (lf 12147957907)) (node (lf 3825639449) (lf 123158725378078) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357382309134366) (lf 1044942877702815812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141303956283577) (lf 8117360116132747804708) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4228112399) (lf 1135014320024813612) (lf 4228112399) (lf 4228112399)) (node (lf 17114325179) (lf 8412679162496524402732) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 738667310071709708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 140204578824415) (lf 127558247841886) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 1135032463845720164) (lf 1679499) (lf 1679499)) (node (lf 13355992209000642732130) (lf 9445426598155821203470) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3195173) (lf 8191345269503022563398) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 1008898685977034780) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120868889) (lf 12013830180) (lf 8120868889) (lf 8120868889)) (node (lf 2007251) (lf 792718202181648410) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 5838675991) (lf 5838675991)) (node (lf 9150449853405299277976) (lf 1080989265498505246) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161129118) (lf 1153057307581481030) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114833147) (lf 9445624768634053771300) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552427150) (lf 1026927929504596020) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197695665) (lf 131956429144110) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 140746884644876) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002353) (lf 8191246178216592326704) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11342766245) (lf 1135032463510175844) (lf 11342766245) (lf 11342766245)) (node (lf 15906480269) (lf 1117024663211278420) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399468076) (lf 120955809267726) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3424565) (lf 1062971565098647632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1206980094170578948) (lf 3375481) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466515) (lf 1026930676673052700) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 16577331248) (lf 14967070875) (lf 14967070875)) (node (lf 8121131061) (lf 8560181047596826542106) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1035935127282958366) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953493677) (lf 131954818482216) (lf 12953493677) (lf 12953493677)) (node (lf 8634112179769926238370) (lf 1112516666208354398) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14020102025499227619436) (lf 11811815472) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 1008923976758116410) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598295080) (lf 9445615748240659480588) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 141303419248833) (lf 8781695110963702595632) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 59926672416805) (lf 7822131139562495524888) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972559) (lf 1144052858850623612) (lf 14966972559) (lf 14966972559)) (node (lf 9298226494919463764140) (lf 8191237152325639897102) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 9371756720948718764056) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820741) (lf 135799081926668) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762366017742) (lf 8707863079980758712334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1450127) (lf 3309953) (lf 1450127) (lf 1450127)) (node (lf 1466535) (lf 1008900885134540830) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 135801497845808) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974951) (lf 107763145932836) (lf 974951) (lf 974951))) (node (node (lf 10537361549) (lf 878297596391964716) (lf 10537361549) (lf 10537361549)) (node (lf 4228341807) (lf 123158725492780) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132933) (lf 7231817308207136849932) (lf 130307766132933) (lf 130307766132933)) (node (lf 2089087) (lf 130855172161606) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102818) (lf 123159530528852) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512069) (lf 1144030867007455316) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 8781650055176219508748) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211535) (lf 8560289157077627813956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 1369121227842879528) (lf 1026943870544150552) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641470535) (lf 738675004706947098) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837160) (lf 96767358402586) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295670931) (lf 1035935126880305176) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 1135017067864358942) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 1153029268759904324) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153058410315284664) (lf 8781442902787499622436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 963877534318641198) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 1117015864433901612) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 8707601870102859120652) (lf 57731273482311) (lf 57731273482311)) (node (lf 9445881521099734106302) (lf 130857453863016) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503515783) (lf 16107962507) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 1144040762612105318) (lf 1695883) (lf 1695883)) (node (lf 16040943843) (lf 7305649321597894688782) (lf 16040943843) (lf 16040943843)) (node (lf 3408169) (lf 8560289158177139441734) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1384601) (lf 3244397) (lf 1384601) (lf 1384601)) (node (lf 12953460905) (lf 9150341751067296202780) (lf 12953460905) (lf 12953460905)) (node (lf 189124053745688) (lf 1112496871106445348) (lf 189124053745688) (lf 189124053745688)) (node (lf 2023635) (lf 8707655920994969059354) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 131951865454620) (lf 10268893319) (lf 10268893319)) (node (lf 12819325083) (lf 1080958479843557416) (lf 12819325083) (lf 12819325083)) (node (lf 140752589668572) (lf 127555362160720) (lf 140752589668572) (lf 140752589668572)) (node (lf 17114816747) (lf 1062939679261327396) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362313753) (lf 1135014320561684532) (lf 4362313753) (lf 4362313753)) (node (lf 581699) (lf 1080989266572247086) (lf 581699) (lf 581699)) (node (lf 9076870068535266394278) (lf 8117360102938608271372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358969569) (lf 999895880608383024) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 101716705222821) (lf 1135033563021803622) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449747535) (lf 131956429471830) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823949) (lf 130851414065166) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408183) (lf 1153049056546455632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (node (lf 11363716797751741530148) (lf 1144024266984898588) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810525) (lf 16577495108) (lf 1810525) (lf 1810525)) (node (lf 7852564565) (lf 999883785980477466) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957988797898440714) (lf 1144021518340046878) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980123821) (lf 1008922876038512680) (lf 16980123821) (lf 16980123821)) (node (lf 64328745951333) (lf 5682236762817187397644) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304224768221) (lf 129754184122416) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044227608610) (lf 1026927930309902400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026932878649893058) (lf 1135030263882940474) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659625) (lf 8560181039900245147660) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506746634698944) (lf 8191246189211708604484) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 130304007577765) (lf 7822176175558769311768) (lf 130304007577765) (lf 130304007577765)) (node (lf 22549241934) (lf 1135039062928752742) (lf 22549241934) (lf 22549241934)) (node (lf 61030076833839) (lf 9445615749340171108366) (lf 61030076833839) (lf 61030076833839)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 131404458745999) (lf 1008911879848329240) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 1044933529236733964) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762097385646) (lf 8781713106670514438158) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10109185075051814371347) (lf 125357412614155) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023615) (lf 8486340030305348829214) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 1112519961656279088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023655) (lf 122056797306916) (lf 2023655) (lf 2023655))) (node (node (lf 14832345229) (lf 123156845395979) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 1135017068803883052) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 8559982881516640485388) (lf 128108474179749) (lf 128108474179749)) (node (lf 115457138711704186634747966) (lf 15570108496) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1368103) (lf 1117009268907638868) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 126458871218278) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 8781713105571002810380) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424531) (lf 8781695121958818873412) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 11879702701) (lf 1117024659184746520) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951430) (lf 1112485875318915098) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804336) (lf 120956614574106) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295670941) (lf 1144021517937393688) (lf 14295670941) (lf 14295670941)) (node (lf 12953526453) (lf 9150539910550412492830) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 990900781685899334) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849851) (lf 8191237164420267802660) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 131954482987054) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575985) (lf 9150611975841031946284) (lf 8657575985) (lf 8657575985)) (node (lf 108203214755541699262988326) (lf 107761535320076) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 2105473) (lf 882802289357127728) (lf 2105473) (lf 2105473))) (node (node (lf 57728185999397) (lf 136354475827320) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794187) (lf 1144050658216755320) (lf 1794187) (lf 1794187)) (node (lf 68726792478821) (lf 8560027918612425900046) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457327) (lf 8707908146763358076998) (lf 3457327) (lf 3457327)))) (node (node (node (lf 109962438312070) (lf 3162479) (lf 109962438312070) (lf 109962438312070)) (node (lf 8855301943827497320616) (lf 1008901984511967260) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869851) (lf 990890335318802468) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 8117450182627737239578) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1144021518205829148) (lf 14429708439) (lf 14429708439)) (node (lf 12953542837) (lf 1008908582387138600) (lf 12953542837) (lf 12953542837)) (node (lf 17181712604) (lf 135805658841168) (lf 17181712604) (lf 17181712604)) (node (lf 16846119099) (lf 8707854084876131860516) (lf 16846119099) (lf 16846119099))) (node (node (lf 158333969596440) (lf 963877535123947578) (lf 158333969596440) (lf 158333969596440)) (node (lf 1630403) (lf 131956429193268) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8781442889593360089100) (lf 1908841) (lf 1908841)) (node (lf 141304358772929) (lf 8191345257408394657840) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128105521160357) (lf 139654084452478) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 131956697989220) (lf 5302181903) (lf 5302181903)) (node (lf 132507057627309) (lf 792711605111881742) (lf 132507057627309) (lf 132507057627309)) (node (lf 3326265) (lf 8781650099156684619868) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1482917) (lf 131956428996636) (lf 1482917) (lf 1482917)) (node (lf 1567303803656110108) (lf 2023504) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16712114405) (lf 1153006175592775706) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043492070650799079562) (lf 878304193193394216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980025501) (lf 9150548923247225389096) (lf 16980025501) (lf 16980025501)) (node (lf 64328745918533) (lf 7231763265011608305676) (lf 64328745918533) (lf 64328745918533)) (node (lf 16980599005) (lf 13153992772) (lf 16980599005) (lf 16980599005))) (node (node (lf 88255274414894044227608580) (lf 1135014321366990912) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736550504854511682) (lf 9298276008120105762874) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915977) (lf 990868890010124300) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195139) (lf 9445624786226239815748) (lf 3195139) (lf 3195139))) (node (node (lf 15906218149) (lf 9150341748868272947224) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 639588120886624268) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 8560181040999756775438) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p40289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ae41588610ff545be36c8738a2db23e448d8233122d45ae32c85b90ab218828b4c66522720d8c1e144438d420d84221516784e203128b2c28f0445458e2c381988f931fac3e4516188061992434c8690c8d457e08880a3018d457600d8196a2b7006c0ca5159889a29928abc35d073643b28aac4f10b91454e01784f90f0145461cf841707fa453e23f914da23e205242ac85510fa20528a5c02f221a01c28a1c3c52285452620b90b0a2870d748a18494a28f109420f9138a28b0d741bd5143884a107c89d50af8d4242ba8a0c1a9044544fe16682a6a27b20743d6c7eb0f5944ee89c83c2a15b1a8485651398b7216dc332511980d2446289bc199226b09f41534fa59f763eac1f08fa49f770f5c1ea8fbaa26718a47895131804e0f0a897c7290c3944b61b18664a25708b404d5129884e030a893c0eb054d1e4e3f58792a24b0cfc0ad5123873e1202890c6290e4a18723d5c8610f55447e43e8826a23b21f43d4815aa2371a842215119807e024288ac4630e52445288bc463222b1354267511386ba0f2428f8376a22301ac051904ea21f028c23780fea21b1e4c3f5881d07f9442e1fe823d22131f1c40d51078d421a74269510587560e9c881c6a10d3a1322880c1dd00bd417682e80c28f4b21843d247058c5a187237cc6f90e0a199287fc045072e0e3a87ec2210c4140d60de9034a1f70ea41d790f984de09b401550f78a920e541c750f58dc6172a3e3c8370f8d43ce3948770a1e3207441683f5073e11fa877c1e701d6017a876c3c5084e0dd2875c1a31fe1216e41b885a89a30f2403e44cd89a20ecc26650e98c1e181c1e150e781ba1102830c69d065e418239cc69d0e7126f634080c6829b05344de481190220e92872c355005e0fd41b490e38fee2052870c02f21bf01c486ec3f521b71e4c3f5881ca1b30b0c06046b78d361ada81fc69b207d1aee34d82c90b221aea86bc69b0d75433611081b50c2d42161df83b7099e4334264488ba10a222a86ac79721a721f442a501d8d364072868c0670135418e8318274a19f0b3480e50cd80d601a419380df028d432e2c990baa1930ca43ae8350a18f05bc74a5083864a420a862c10f1ca10b5613180ef05a9430e13182d4a18301ac0348291051a051a446c88d111542fe0cc8204a17b019c034809aa1771a6c16586b4a173118409b80f2a16f0a741a847f790fa1fda85ac80110a542ce3d08788a1630d54854c02f215201ba81fc597207d42be06f90ad8806110a855c35500e242a61b490a78f261fac3ff50a5900a21b43cc50a3905e21ec40947cf90ea1f3a3f0c88d0fc142861988220a13f096c04d506f8b1241ba84ec57d2131426e34480c6a13306b42ac5093864a424a84bc5090cc9425683a8274a0bf1a6c165905ea12706a41218220a1231a6c2c686b4a11f1a6c82f508d864e0d42845c69b059619f42c986b48fa70ccc30d47858f0a1f4a13ac26104e9422634e86cf0e69421e34f857120c94216446886e8f7321943dc508386a20a3c110508184d61b6c16e507f9a8a042c689507d8fde21ce43a8872a0f7161c32050798c22089283bc7b910ca21da83ac7cd10e105364e0874712e505260a4829d029941ce12a8640a0e305643c5887d0f5141be34285d50a5241b632c87148fe31e143f8506b86520d42834ce830212362a423c865108d419e34d867f20ca0a3c35a48678d361a0c16186b48f0f1e1c4338646a0cb13942ac50638fda1f3644187cca0c31b6c39c47d58f0e1f541444843911a210a2adc1b50c1a156a82fc67d0d69197632e82a6a0bb0bc4062500584d6401282dc26b0d3a1b6c332505984fe066282bce951dee07cc69e5055862e414e36282d2a00b1b6c80242278d9e1cda112c2250536089a828c1630371413e23480fea09b1a8406c84030881412e34d867f1479412632c852aa08f1a6c8234a2f8d3628ba299c69f036213b42ab452d8a5a1934299504785961a0435c484d8d1614a21a7c75f06521ce21a3c34f068e0a9a3c1c7831099215e42b87f990da1fe2822c2c90d75084e109904385121ef443a87d8871f0d7c1c750418d3640fe16586baa07b192c32d842ca077224c3dfc8650f7d290e0d6855a947b0b2c35c4a27944e28f251ac2cd0d7528be16686b8944f28bc2248a26945b290c51a8449145940e60da84e50aad40de33f86b2a06b00b40f68071046e1e2c43e87c48f0301c43c687810ff20daa819c4f90b9140c63c7902f90c220aa816c3550a0600c41b5502b8b6240ac01481690ab2149430b837b0bce1b6434384050cc940ae0d881af0c3540a62d883c28f6720dc3d9502788d61992812c70d0cc9408e01c9021841a021280fc46f07851ec601687b100e30184038501d8cfa1ada042c0630109406e01881bd09fa05e280cc2c706a1405e4418868900321ec400501585121f2c44687d4a02700e40425009866a1b3c80450118f121e5643d87948f4321ec3d0500f90b620dc3c847b182f21e3443687b0a01b13ec2e4500b861e0b4e13182d2a0131a7425e87510e7102b6056802aa00f1a7c0d682a6a00b0cbc16e500387e20242800c18500553ffe1e483769ffb1a7430a8ffb836a1572587cbf50ac62c3a7fcc1ad0aad3fde06c844097b71a5c34c8bda9feb0c3c1888b469fe70aac1a04ff189c214f27f7c1810055285615582b51429) (ReplayFast.packedGroup 6 0x132c920c72909bd489e1af9226a47f0494041523d826248d43cdc1590f561e6a858c115216148ee02f81d9013548e607482a6a46f013c153523587c604c4041523380720f7c09381092023020c808806ea4630f2c3868429093948be2d8901f80d6407a916c52523b948ae853806ea38b13c48e2481f87d2207a914c3cf040201f2913c5b1232548960f68070a40b1a0c9025223878e145c1bb5221886648625cdc4330a722e6a90fc417110148761f18137010d060e0c1802aa437030434780c2a4330f7429c837ea42f00bc0f684fd242b01c4853d0a706d5484e2da85b30cc9484631987070bd9483e1c182070a6a186a906c433070140961e583c3093616d4812520ba2f619942da83c2a41313c41b5520786ba0f1c1e151d187ba47428f5c3c723d543de2d883e90c4643da902c2c30d6d480e052840ea40300940cb51ff8706429480945d3878e143c290837322f612742e983c2a3fb11c433251fb908a20bc28351f98796179c8b8c70d0df645ec8b88664a3ef065c01280c2a3bb16c40fb91dca3eb14948a951f38e0219928f8c3cb23df1c1c2f351ed878e0e5c8f5c52506ed47a63cb878b00e5479e29291448e7b0cbc36d873ca12f145484b51e589ca155a8f1c3a7076a17aa8f0c4030881477e2d891dd8c4e17aa8edc5b10c4617aa8ecc45f01ed475e22e847e82db05b43be51d58f2601ba8e8c4fd23a1474e27e836aa3a30dac29c87f5239f20041c151cd878e14842f786872289472e2b681710ad1472639484c8a38f1e5404147a58f4a1e6c04151c58dc617328e1c6e90b9d407e1f6901ea3830dd48dfc68b0a5546f62788411228946ee37485caa37341341c651b7904a11fa873c16521cd46d639982a6a36720ec42244558d46039422a51b1885e0e128d7c3eb0096081c04851ad805e105c1b451ab82c600aa8d4c4230cc922563f48894a34f0e8c24051a58a26149c33251a38cfe15cc272852aa3430e6c1bc519f8a6a16628cdc7a108be466c079519d8f42117c07b919b802a1f5a8ccc5390705465e3f482d2a2d7028c07f5153878a109c8a25149805e0da2890c4331f4944561ca90eca1ef152430d50eb87d20e32873c50d0a8a13ba85cc3eb00960242858c0a3018542a60388001010940ae106901290d304dc4348ff3801a020a7f8c02501813eee2d3820d0c01207e2a4838e83c7012c40f41d383a6078c1534fa580720e0244bc3b32055220e329916a91030184854487d87a60fda43dc061229121d61aa915290db0184858478186aa1e02435c5b9224121a603290b890cb1a5c875485f8d2e3fc229fc6970a7d150634b85408a871a5c2a1453d8d2e14f21b4c35506d10db61aa836c86cf0d541b3436b86aa0daa355c6930d551c8634a87208e3b1a5438e47238d2a1c8a38fc6950e3d0e161ab838481f3019407c40f780ca03da07ac06501e90dfe1ab837e87070d5c1c148518ac22ee2079c06501e5021e031808684e70984139427784c209da040c0630101020e031808287030d5c1c0484f861e3fca037c06100dd01ce030807280eb018403a484b9f4a20fe1e98fba903f0fa487b47f387da44523f4c7f30fd11f063f987c08f3f21d43cf409f90ea027a3f5c875103d0af63f582bc8f3b1fac3ce44e390fa138a1d2c87d0749005e43e80168f5f21f43d7483d90ca20fa41dc88310d11f6e44187da906f220c440482f910620f23f1c8830fc5208e41b8896901f21b4425480d90da208a402c86d10091f5e43d87d68efb21ec3be480b90f6217a3efc87b105d191e43586468b5f21442d747db909e16ba271c83b09c50e9640683a48fb3203c1d247d790160e9215ec7df05790a263ed82888f3f1f64144477f8fae0a2204fc79f013d005e3bf80168efb1df400b501387be018c80950cf8d36433a268c06709a11aee3b586baa1331a7c84c509d8d3e4272848c40b21cd089e34e8226a1170b2c848455b8d3e156a833c57320cd419634f9064869f1a741a7504f80d6413a51ac69b146940de34d9036a08b1a6c8224a3d8d3628f281cc69f2071290e34f8a42820301ac08040fd80d603f2081c06b02050416035810487270d7c1c9438b86be0e2a801c0692005024603480908e6b1a7439a4a15856e285216ec26b05b91cf634e873c8e6f1a7439b40ff80d603fa207c361081d01f6033807c8d731a6c35c46b58d361ad2359c69b0d650dd61ae83748e771a7439d45598d3e15627fdc69f1ff5157634f855c8aab1a7c2aa4ff98d3e3fe22abc69f0aad0e461af8390871b0d7c1c644ef86c613ba1bcc35d06f105a613681689fef1a847fb443f8d4210fa223c6a1088d11063508440888b1a84222437b86ba0dea825c76121153ffe2c6904a97b71a4c5ed486186ba3ffa41ac861106946562a981b886f70f14212852706f5464e1f483c2a2f7119c8bd4863906e218a28dc50b0a3619928c8c7190c01463e10385fe8f0300bc0f985030f0146360208043054d462e2d38600a31314e42b4518786d6461642b85c8a1db0d7487651838d4e2e8a80bc2890c8e405c3eb518183be0a9a8bfc40508e945f609c82a6a2f71194332511d805e1e027d2cfa507b60f747e84827a23a209a8bcc1e7054d1f7614487f30fb91e8e43e87a2a2ef00940625175884219928b9c1e103391e2e43e878aa2e30d841e1437786ba0dda887c06b221d)) (q (ReplayFast.packedGroup 6 0xcfc0af53f18a1e14848bd8494a7df14642f453ed8ae240e28eac48123aa20b29f5c0ab081d42ce859806ea7d31c242f452fd88c6135497e53e7821e4d9e9b38072a7cb0e541bb52378d7e1c72026c04d246d4f8e1e48374a7c3436c43e53df827e04129eec3dd07014f6e8bb819aa7b32cdc2278b24a7af03940af53d590320fd29e9d3c900dd464e1af9192a7a3138480b53cf82124d429e6c04b07d60e329e5c0d922354f261ec90dca26344c408153c787064f1697d83f6a78703149e0c02503314efe1e29144a77b0f7c7d253bb8e261c4429453b9824203229dbc48d0d0e1c529dac4bd27670cd439d53b1a76236d46df84f91b814ec69d884fd0a06386a9d8cdf309f637c29d7c25d0136137c988c3cd26214eb612e8350a5bb446c96e8440a75702c401553a98882289a9d3c16307720efc021802aa6e307dc99a47c1a6e2354a06bc2150f822122069c0d701a600aa9d2d38106d54e8e0178070a74309a413780c6a73f1c2c24c539d8a0613ec6b448698f421e541f18868a73713e41b553998c4a4cd29cbc50922f548ae017922aa72b00e499b539381ba00aa9c8c54f07254e3e1de83b30d3e1a74310538d9a6a140c6cd538b8d7e2ea49c4c6f1106e223a510cb99144211345d1538787b2021a9c2c3d507f54e0e1ec83f6a703438c1fb537f877a0eac31285e6a54719bc951537d8f0a22229bdc565151142ae01790aa97970ef41d98bc38d3e1a7430b4b6996d229cc0778ab2944f289c5e18bd908962f2a5e1c44f089a2f0a9bcc57520c94b3e06480c304d24b3a9bbd18d00bd4dd61ba8530a6e72bbc5d5856717714dc62198d58a6df169c1eb87d68e0b1ca438244af824a10bc257536d824a132a9b5cff301e54da6086845f01e54d9e818847ea6cb11741ea83a4a6c7117c085928ea6c3436c9a8449f80720e0a24cc4990756127a9afc10903e201ca9aec78b0f2a4d5c037535b805e4c229acc0eb04f603029abc00101054d5620b935387ea438c1b45351805e01ba9a7c5bd04094d360d18563038d17c60ca81970b0a219a2f4c5e9075a17c29a5c60d036a155a9a4c58d03d14d1e25a834f0cb63fda369c02b21f206bc15346d18da21b4c1e153458116053a9a1c31f0e3d4d062b0885ea67f006c0cd481f8732011440f533d86ba0f141e150479ffe411c1bc52eb805a13ec975511d86aa4472861c6cb21852eb6339847b0de12ea635f871e844f1d3c1998611044d2bc6305873a95d72ea45788aed0ac22baa5d4cbad0ace15945d44bad976a158c5d6533b87aa0fcc85184a8a6730e8440b83f6a66f0f641fb92ff01094cd62d885eca6671b3c39c533188ba1202997c46307da0f0a996c02d03e601c2995c00100dd4ca61eb83f68f6313ec3d85325a64a4662993c783100d4c9697d887ca647043c990d2f907e94c7e2d286e30bd94c762079212a6371ee43e8529ba53645aa98ac1c5262a141a97ac46325e94c661de85eaa62f081c8095315905e1eda989c3bd092d4c4608f807ca61f4bfc1fa51a9885646a2986c46f261704448b55309821e01ba8e4c3ed23914c1e34d859aa60b145c8ed5303902a0fd2980c5b50b66109420f8664a38f471c40952ff8f3a20728b3c127010505ee40983f2802f1ebc00b817b013a459a97ec70709294936292924ca5f7201440b52f9a1b601ba97bd14d09054bd61f784caa5e7480c89c52f18b924bbe42d92ed90360fda975c5c9201e01c2974c87d21b601c2973c45f07494b963ca87c2a5c70d7c27484e500560e441c783e7212144060759100a5c3135424d52ad86be4ab296fc54d054d4b761f3838ea30f0d5427c9186a5b71e5495f52d988de053a96bc19301914b563fb8368a5a716c430e52d1827e443a967c0a1054d497e103925ea59b105c95452cb81ca03123ecc1ef0b4e1f6494552c9882e20ae947882b06d14b1e236846b25291f6642d87d8a58b06bc0b452c38062140c1b652c188be4a3a95fc03907be020a95ed28f104a20a43d087f901e600141b45175885245d295dc7f706d54ae609892b787c600e42198839895620e495ac79d24694ace27281b1031205a2911c39b24454ac68768427023e4a0a957c4ab085e0e32956c3e922754aae1068086a5534a9c1b4502187ca4082953c82b23ad4a963748482a5470ac435552a18542088a94fc49b092e1a1c3688664a53b1b6c1978736a5370cb40815299906e1bba94bc47308e24a5628785210cc94a4e8eb923525231e74416528f882e11fa946c1b109da05a2945c50322f14a261cb90eca50f116c3eb528588662cb2941c05901854a06092916aa4ff037c22251798b4e17220eac1d522f146de22f92550f4246da93ec6850a5549ee1f087d6a4f30424230812b095620c441987a3100a03cc0068380a4ef103c3325275a14e01d2939c091066a1882938c10f243d49be10e821f054d49b62109212a4d7112c0ac52698286051415352678816446a569c23315a5499608a92638146040a930c3ef0785497e0928090a4bb029492dc439081d49660c5802aa4af1fa43235255825611840795253808e0124153522d878e48b2928c3ab08e611c4927d1a5228946661ee9198a2fb04f48be524d83ee0672925d2130785492621191a48f4b117c09387a501e5487e1ab921ea48f006c0cc41c98faa1ed40e452458c3a15c4310524389a6) (q (ReplayFast.packedGroup 6 0x466c409555f8a964142aaec12b08c212aaaadc0a30222030aaacc0a302260302aabc469020154be032952ea93f11bca4f55558a0607bc2e45553a53e0f0aaa8c4f103d645e2aa7d101054d55360889498aa970cfc11e53f9a7f24e12aa4c80b10a549962349264aa8f01a401f90f8aa8b09a4136819aaa87117c0868480aa830eac1de85ecaa7f1a7c350804b072517461e585e90ba217baa9ec40308593f7e1eb83d51fbd54ee0fd95398e2617a2a9bc69f072554d60fd9456a4170f2c9055533821e475aa73c3a729cd54c61ea952f88c21f5aa96c63127dd54ae0eb94feaa53117c22e8e76aa4f52c4240552584d209ac185552384de09ac08140db81b60354060551baa361872a90c1eb2a3f105c855551d824a546e38b84aca503044c94055178146044ca8b55198146545e13f80c6a3fb11cc8fe5515827e4442a89c3692a23438c1fe550f87aa4d52a86c4110191542e1d59509877a17ba8a8d35b021e1e2c40a915107f1541e40a9384aa0b1a9c22c550380520652a80c3ef012153fe13c819ca9fb0e9c1da85eea9f7137424d54f98d42037c15340fb860a03ec18654f78e124cca983c69f260d53d6084922aa3230f848c854e3805e538c43e54f3821e48aaa78d4ab102553be1b590e32709534e1d094d2a83b0374a0e52e38caa4b8a3d2c10b0f4949e61ed9278a33b01948ce519b80ca466aa4ad089292942a61ec90a8a7fb0f7c9fe52eb83e64baa8e8c03123a146de08591b6a9bf07dca6f5075856241d207ac10b01e944861ef9120a68b0cc49a254ed8062474a04fc267013d138e1ad84e2a8df0c54a37449f87be127aa31c31b28c550262b19408a7230fa49c850c38636430a432c56310c946168c2836aa9d70fbc0a28333012150f61e6943c8ec71d8c86754e987924512873c5b721cd42463509090a11719fc84554e7876a17b2a72c27f0339515e1e59456a9c7438c1b554df879607943188519033a47740cb816302ca17a438394e30036537aa71c3990aba48142cd54dfa9be017aa70c0d5029d537e86785a2a9bb0cfc11c54db8e264292a6cc36b29af438c99454d588ba12aaa69c45d0bf253469c290a30959507606c843b2839533e3468528a99b099c13191d88fa71f4c30b4ff989ca15dc7fc54cb805e53261ec9354a98f147c1bc5111822a4442a62c39706ed4a2e0f7928aa14b11a408d849ca04700e41ef90a52045530e28c8196a36314d48d884caa9830b3435b50db87f2436ca2254bf805e4d52a5ec3e707854c0e1ec9302a9774dbc0bd54b9815e00aa89ad1ab226952de087887aa96b07c443a512d86c244b2a59c2010bdd52c61cf83f4a95f1a0435954ada23e434c23f83a30b9144ee1ae841f090a44eaa55c35708ba0f6c3eb54a98c36186419a85b9294f12f439c54a5878e45129eac47f07aa40bc9ea54a387c64aba8f3c3c723cd52861cb8374907304c41f1845d1071527e0518104a93b10448a4547d880610fa93dc45d24f5225627891528c3f0c6c36582d3112a1c7a30cc61f076a186283ad47d20ea4a8aa4dc3cf00f9526605180fca3570d7c02791aaa41b0f6c90654978a5e0f1c29554958e7641841948308a9271b1437854918cd6159ca47c2b90d5543361e083b700d24334112548d8fc2414aa45c27f033552261918350910b1bc4a398884a90f0cac110548580ae0302805c6c52015520e0d081c4a90319d413a547f8b264102a3ec66f04ed51ee3b282c9203951e60f98e9aa8ef07640cb54758cfa1acaa39c7cf04e951c6199873aa8df1d0c35f8720a8db0cac16e546b865618722b9c57f0ae60ddaa34c7950022020aa33c12109bd519637c8774a253007c89454638d961c829b8c62726e10b0e34182c2a8bb51740794035806a00dc3cf42c385861ae2907c3df241d518617e849ca8bf1e7c3de8210a8bb0e7c0414997938211ec4cb545b8c66516638485ec9183042409388c0a8af1c4c2f653cb86be0d849e554558e9a4072a29c717085e1322a28c681145d513e01c90a5a14a4662a26c29d0881512e7d28812a5cb021c9728238a8934f840395447a21208e2a22c10f00e5510e9868f98a88309e40ee8194a87f08dc1598238a87b048ca175423a846114a912c02d244950ee038878b102a4ca2388c7110cc950e624d849707861c4437f8421225950de13c81df032950d62a982a6a8674b9411b543187761882a17c1fd00f950b61fe88150f161e8c037800524a950ae0b4802a8c07012c40d860310c60e8c2fe542980724662a13d14d090150961dd802aa847203440b5421806a04b4041541f891a031aa0ed21b085a030aa0dc01b0a660e3aa0cc045071d505e272855481eb117c09380f4a82b09fc0ca541382264b42a08c1cf02c60652a07c0a101d20312a06c5230a221992301c3eb1036204c43187df095a12a4092842f01220e4c10385350c054c661d59318a817098c18c87dca813068ca03c4e10a7d50161f8804b0a9e0e3a898c06b08e60b6c8984fa587be3e92a01c8910e414e6e9c0939aa80314641e7820123b5483e01c87951002483c04253ff832e06740b282810cc94ff68908039256b4ad440453fb88be042c07953f990aa17229b6c39b06ed4abe22e87df0f2a48d40988033255d3e96400879500723e94041842f26d917461e583bd0ba212729fbc6e30b8d4fd60f88070a7e7) (ReplayFast.packedGroup 6 0x452c078539f82424e7ab14d5171c89589e1e990e0aba70284ae95625a2fa42e2859c10921665882b11c36302ca00aab10c10924a9587e0848e70ac3b09e4167560587ae5812b0dc02f2735448e0879122ac331854264561783da3b32b0ac2bf054d584e0f98e94ac2315f431d560f87aa3faab06c1ed1d45582e5e59106ac1309ec064552f87c254bab03c6110c2a166ab02c5a70bfd580e81e82dcac0310bc09294d4abff09f406455aba236134a0bdd5ab07ae05eaafed38525f64832afdc3f3102a1fdc8168e9eabf31a8434e84ccabef104424c55f58a7215aa2dfc41706aa4e1440a87f70b7e0da40019364abe7205c9c255f184de09a406055ef835207a2af6c8550b9d51cea3987e4abd7049488855e988063fdc06055e78aea0e4aaf2c11d04fe3fc4ab155e38b4e0f743eb55e18b4e0f741d255df88662612aeec433087e2612aedc3290e7543d61e6811908d201f487a849ca51f4a3c1cf9354abb304ac23084acabaf154c1c955d5882e544aae9c0a30295574619f86e90e95573e98895bd21eb07ac87a527b801649eaae6c16509dd572e31484deab9314d41c755c782ae2952ad5c0652b554b8623192e0ab8b135424a45bf87461fdc88f83670b7e11f2ae1c86b0cc9570639786e0ab7f56ec0cc55bd879a047c24e55bb804a031aadcc0c7004a066a931c11124c547ee27091fb0a7956dea488877908e21daadac4b709b954c60329530ab6720ec4228864a597027496540f18126303c04980f0a39f03ac8e740f181e2350aad8d02f258156be17d8198ab5b105c22f810b105556ae22f936eab5311344d455a7885a0312950c29d254156969c0902cab4700c428181ef2309568620b8e9ca0ef41dc0e3559f867e0572acec26904da0662acdc3d307aa3d3aaccc00527f503c604980f0ab2b00c49aa559187ee442411b558f81d20284061558781d609ec9dc558590fa55de87194ecaaa300041c0550d873a017a91cd1111a412d9e0ee81cf054d03c60788d4a9557016490d40f19a7a56141e983f7102a1fdc81680f11a4d0f4621486648657044c08140f187a20784ac283d307ee2054869958f247255441aa83d12b0a0f4c1fb88152b1e078491c81632b0e353411195950b4e0ccc195832507de527c689806529760e946a291170c7a353c19f8aab01e22d9a91cc3d307ee20543fb911f043a087c605827f2aee48e401280a103320a9c27880eb2a1a0d9a91ccc0b04fe55dc06093592471563eac2958f2b2244641f79594ab2f10ccaae559587a60fdc409880106aa35346a385a7241a54bc0008d1326aa44446a25591ab1e56141e881e12b0e564256ec23504622b72ac8c3d307ee205486995519a9a09fca0a95510331561e1e983f7102e203440a911f004a09b40b19586ab1f56141e881e1007e400caaf958f2b21564e06a82a6ab2300fc0f0955f2006439c1f883d307ee205c4068813100220543fb911f1816561c13f80a5033213c428e836b0cca44e40009245241a1cbc6a3558f87a60fdc40b880d102a447c012826d2b0f09fcabb80db26b2030406382a701ca10440a284530866351aabbc1070226048468992c11a89473e13e80c087a30f4469e4d35902600048e743d187a2561cabb8d351aee5636816958b87a64e02ac3d5871a920f441b2839d1a820f4c43e939b10260004400919907a60e04217803f181635349069101043a087c6a382a70286562607480a101c5561e6a484f907a20d941ce958507a64e6c000887d102620041e983830a6a20543fb83670702466440d8783007e302c6a6920d089244048018d470ade050c0a281bb20a20a9aac2c3d11a81560e13f940eab03048424b43d181260f446a5557fa2fa4442abec03109fa55eea88836aaaf3544481643d187a20ff440a87f7205a349aabbcd2709f200c40f7939b0742461299cd02d0062140c0f787f9267246121e8c09307a155ce2088366a5bf0e6487792df071d0f461e88d3ca31f0cac11143d187a2352a38dc4d917410f461e8881b07f90f461af954707d600fc431871b2ae60e640f0838d071e017c29a854d01b20f4487782a71a9a05141eb85a7231e42e21e8c3eb007e55cc1cc838d03c2017c06c838f0a8e1c6c1af954706ca0d540348441209a196c20485bb07860f446a38d4d07aa4e142d388132a5e44d4689557390b61c6c6a484f92ae546be09291aeaae735349949179102a07ac3fb836704fe104420b8d4502424ee40638057286b00940ca4a3180b228c238dc71b2ae613e41fe88150fee0d9c2088417007e0fac1af95472ae250d46a2957580b209fc9dc5573903e3522a1ac38d071e440421e9434aae30514ab7c21f21711c6e40f85f306be551c6a3871b0fd3204c9c2471b8fbe1e84411885b06aa351c6068c091a920f549c284f92736205400180050fee0d9c20884150836105c6a291351a2604ac92a871b08c254c425584ad01f2170c224861f067e1d2a38dc4f90fbe1e8481985cf074616a42d587870c8e21fc3f484ad01f22eb438d82d2a26b01a408a91110146031c09c813d226954fe1f5953eaadb4244015504f88be413aa30d15f02220f342349461262155ae13f8304a09f042c23f40a781aa029c8275569843e051480147d986aa1f62ab3d17d01164142a5dc06508be52eaab2d36f1025558e0fe9414a30307448c0556187f2)))) (q (q (ReplayFast.packedGroup 6 0x41cb584ff3824e3fcc9fd55b986d60da427884112b7131a643a88812d3231a47908c6bad2653b2634c8752d3200bc634806f0f1620549c18ed698d321d4b4c8107021e042476f8e311dae31a48889265065a31ac0519359231a049416d806b07b243949c184111026563c0638795029e0a9c14182e9257e44b485284991d9a00ac1d384b703620e4ab58c1d92d055a7617181048ba313c420885d0a42b003490641b38da606cc153422b851e08aa440c8812d624854b2a8f1ead1f07ecb485215ad3a5ac4440802f2d664854b5a81e50c6207ec2f4802f00e242ac3c4879510025954b479013093e081c29a825f28f6166ab5ac1e50c620e6402285a300be07ecb5590cf0bd15ace440802f242a5a74a9dc6312a7508ae146822aad6322046e996b11b9a375c870881f07a6372ab58cdcd07ae4382618cc3118661992b55c1fb27d15a9e1de849c9c330f5c70c569d91025a74b52c8752caa3c82b4ec88110ea386c43a8e0b21c20f5c1e98e1f103e3802b4bc06f0f164c0c790553982123a12440d69711025a74a9c8f1ead3f049c9fd5539805e54e40f5969f29963ca2b4fc02f2d4a5a7aa9cc10727a522060f281eb005e0d54b5586312a72041c0908881245601bc20884f10f121e2c2f487951002205438482f905fe097c103901327065acc062801900be0e64b47553986aa5a9ca9c96b12c822202b59d0cf0b46166c1cc8535093e5a3ab58c10f1e3554e631881eb2a721c4c1e595350a121454a92954129ce0f041dd849d084231fc90556a7805e4f4c01781eb2d4e18c4084810f1c7e5a4c051836b06d213c420893190bd2040cb57c2e9018d5aae43a802f06aa5aac0838121110201bc3c588152706105c7e356ab90ea3c8401796ab27a621d4b56c10f1e555aae1ec802f2d56042499056ab87b24e0c43a802f102a204c3fb879506d21044ac78e450146444493280c7024a0b5c1748083257e053c24c84bb096e3c5401996a987320e32b53d5392d4b13c4b4a5697ad2e374ab51c5192ca15a5e0f588751baa5a8c915969709e254e2b51c63103d604240878dcf185a30bc6d195390e260f2ca9a851524da4292b50c6f50cc95a7eb4884112a255a7643a8f34ad371c4c1e585ee8caf195c216569990ea3752b4bc02f00de1e2c40a878f205e13c40f58dd50c6217a43718dcf2a4e373296dc12525b554e63189538ad231c4c2e8568f882e3e8aa8cc3290c39447610b969090eb025c43a81d92a32447276ac11322d536fe34f869b0b4121d6a8c88750f023a6ca8c802f00e21e2c40a878128764e0c6e1881f2c4e36da43ac8750f0236fcb2a8ed4ad1309a41368194aa33025ca8c564ba582373aa8cd5192d1200bc27c836b0ff2205cb47964aad2b0dacb49c7f9102e4e0ab44d6892a3307640f585bd06ca5944278922b2a32041cb41551983b207aca0a802f2ca213c41b587f9102e1ffc3c9826d004a09fca08922b26b6041c08480c126b2546407493831e3631fc71e82a705ae4992b48c219054d5a260f996891d415a361ec9111024a4c3c95f568983e65a246d88e9b29963a72b44c1f302425a2408494791c4636c46288c4f24ca11a4051911107b20b5c9ac8125231a43941fa84111026563c06180c70f2a053c02c82e9257e127424c8e99074e12dc1c6568983e600bc037878b102a5a24b46968fa70651e2b46cdb91b8621f4b45c81f1b6d5a26017806f0f1620549949478ad0f0dac1b484f1082207d413f81212b71011e80e86b70d02127200dd59d0036011c89b5681820e4b42b0ac2692c2954660ed8c2f185a368c6e7965124ca5a04a8c56858f023a82b41c27f2ca250540128165109a031ab40c4210852143416d8664acff20043c4567d8c6a59d2b3dc4f129c559e60fa819d04be59de1a69204aabf0124aaf511dacba4472b3ac34d04bd59ce8888e22aa5707d4a955671ac0a218c40d9328acdf07cc752566d83ea097ab35c5310b3d59a60228390accf013421e8392accb169c2e356638d3a1862b30c45d08f9597e28184f91d415596ab29328acaf09fcb2b565d89e25942b2dc3a308f959662a58618acaf3fc4a0a565587b2438290ac4f12429594e34d869d0ef159460fa94e4ac9f0f6486f564da3560a9ab25c7811b611ff61e994be88f301843fe87f50ffe216c3eb87930b9a11e403a56498b4e172ab23d1fd020946ce36491b2ac8b1e644029120ac8707cc6d85641882e3c6a96ac81508224b52b1fc5a30b421394298563d80960e32b1dc10f2c714496084812b224958e63748480ac631a5434b85fcac5f11a408d849aaab309fcaac50a7aa7e3302759d4d729d903c68538ef701e2429cb1796312c2600bc3c08875287658e4759881f1d6d58e63c096271d5558c6b1790a701e200bc1fe88150f161fdc037914902121044b18563582124be2b18d5171c6d45d605192652a2e588c16d9174ac5f429c77756298a6a167a853d62901e200bcb1796312c6a3b5c8539224ac6f0484ac75631ac523c84b14962f0a063a6ab17c0f12c6207c4b17911cac6b07c488e563382120562b17d63101e207c48558417082213e427896291e3e0784b178f1aac6358a4790562f84fe0484adf562d82421262b15c3d521c158a60789629005e44349fa562981e258a4b06962aac5303c41fe88150f161fdc017806f229210440849628ac57) (q (ReplayFast.packedGroup 6 0x40f48c69559017a03a41538b6702c60664015868b2259192632486568ca3198c328842cae4316cc27750afa52a53123f9c463239242bc3f9571f86ba0f14997571ba0424bfc1fe570ba48e017a25cc4b909660f0ab83c3cb0e0e4e62b67c10d00dd4a3e34086b6a2470a5c65150a9805a593a831c02d03e64bac1d090de99db012c1f5838e81e71e8c0794cc98ca2198c134826f085a031a659c3ed225d320e0fb81db0a320672640c5b107964cba627c09701e130160de8236852f301411682972e3603c4b674c3980d2418a616c81510261e2c3ca90a8852f30b4602822d013630141168295051609ac1348c4f06a23204183812100d230e43c588150f1e40bc14b8c832e0d320661c878b102a1e3c81797070dc61c4c1fc91231901317e0ff8304989f317c61cd707189e30e46024c5f80d20a5cb83878f0f1640bc40a8c5f190732041fc83d707a64a3c6648cb300965b3262fc7090f1620549c28c83079604849704297852e16c467686252e365c2cb868c5eae373014616912aae3308b4b8bc07f013533b662f8c05045a0a541458cec98bf443462f570b852a0a641f895250c3a1ca40a5528f821e00bc947552780a600aaa92c03f2005317eb838c4f18be3012884d10929b944f689e815a99db0d4413582690e265c2a14bcc2d052e0a54145829918163014627820719da53743e2878b187330e43898c5f845a01cc912810718be07fca924ced98721c4c38486e3189e30b46148ced021e51143c7878b205e2054a934c3998725c1e14b8295185a5c6261ccc4f180a09ac134910d00e648940838109061607fc62f97071871527e1e99173a1ba4892627cc2d052e0a541458299189e302a415c39f1055313e602822d03d65494083826d04d207b46278c1b18e600bc9a8878d0ff25c8263cc3cb02421c4c231849c983707fc60d4c3b83fe14648b94c2d99ca31e461d8093185930ee1e98039261e09ac13792350106527c61d46618cc21944136826903fa066c0ca81e10a515c3e08e807caa4b0a54145826b04d20c0c185870906a1548e08e84d0a6bb287c0a88a669877020c0938c3a989b109c9d04c0598da5c5c6028c4c99cb019cb884c4d985a0f646728c4d024e04249c18c89902a4d744094c4d991233949e48c4d00e6041c6094c8999ca32240f581f32e3e313aa4fc125293d3136626932d187207d4b8f549f820a11bc64152d983f21342624cc4925b14b6e3ca92d990264e0a672c0992e3532ae0fc9310980b5c5c6368297052a0a2c14c970f180a302c6168109195632fe0f593c900e532ae084971f189e00b49e94c6582425492624c7950f423fca602d70f2e2e3012609c295053209ac13780fd25b2548a602c26b180a499461d4c05ae4630b46028c13189201acb888cbf27064ff440992db19c9304e1ec9383021e2054409878b0f2a01bc0398001005a07ac91a8083024a32ac6098c1b84da09a4292819a982709ac61c949f18c930161ec826b180a304c03593832d9a204c0198795246a020c60d8125293d5c8e14b829505160a646058c2d29963202b87c09918d932ae135826f024a049c0988c412e1e32aa672c26b04de3124b878ce4ae430dac278819aae3f0764b4455258e265492b8ec3cb244d5c6e14b82952e330a2c14c8c0aab6356c43c75717812e31b2b8ac21b07e216c4313861aae270464b8353a1823e4e82b88c35f008a43e2831c03f2d99213e1559063109d5c3e2378104ae1b046cb83570b82420c1ab84c20329355c1e2349522ac7b030c16080c6a857012c1f5835f00d258f41c790910a9a50aab82c5152415403e0f9932d201e45e2ab6c04b07d60d7c034963d283655b2ab0c10b2ac15c0e005801126dd1cb63d381588657028c16d832a8d631dec3bb86b10e5a0a9ab80c1f52ad55bfe3468664adcb147cb7256fd82421272b7dc02d264555ce2789572adf31fdcadc56f7a1ba01ca9cbc515272d290e52194170a66065ab7ac1091cbd5bce0fa81db04fe5baab78c42f24055bbe1e3835d02421c4c876842722a6174cb76c3b309395bae063802528295ba60ed851f2ca15a8e0ed96a2a6cb4d94a8356e7827e02421b6c36d0f195b961e28376adc71c4c2e8471187961c429fbc4f127ed5b8638385e8ab8b118cae256df8c66137ab6ec02d07ba5b6e0f990deadb304fca4f56d781460caab1cc45f021658e2b6ac6e92cc942d68cc90b50b915b4e05e819cada3205443e56cf80d200fc63996cd86ba43e2b65cd7d0d4e2f92b64d6c51a8d5b1e8cd8824ad8b5b149105211876a0e9c90856c5900a57cab61ce9703e634fab60c4fb15a95afe48c817312495af62198bd6ad77036422256b982e641d290ac3d703d613c41f9883390aa45e2407c56b101e205a418c83110661e8c402921501e5535ea6b902cad6f1fd4a764c0b981e302c15356b58caa05a21b6c7f906d92cf61eb83d51b2d2b5659e8ad50aca2cfaa9cc10f2a715ace084810f1c7d1746017878b0fee01bc1b58369020e1742b17c5b50e6d1c46389962e8dff1bfc388566b8d361a7c32486552cd5197678a81f31d31194e329865cad4b108405280c2ab7309fcadc4c5f821e317a577cbb917661594577569989761372634cc692d4a5a62b58d2d902055a5e17d80c483af50a479d41cd83ae07341534c6998d25a64440855f10ea00bcb4b81eb06ca) (ReplayFast.packedGroup 6 0x53f416f8bf32dae2bac1c78ea1149a41a40858e791cde347c3fe8e62b0070ebc1e085eeaa1336240848e80950f0ea41dd85ee950b53f4bfd9509099d295e3b7835085ab0c6416a4a539192232c0154a5194a2295c5434a51950a29442b08a52950b15942b38a84a8630ec4a18418d831a15f40f44a758b160b0a538ca7114e960062af855915d52a2e5458a6e90a321445d557ff879e179ab76c3a72dd92f8e5c8847b17492f1e5e3847b17c55ff60b2866495ef2bdc23d8b06aff70e9c1d584ceaff30c9c0a555d7809e0fa4aeb57f797e65f72bfac0971a125ca46f857f382c6065abf8c76b10cd5fbe6439614ad4f0eb4b534a4d949a29bc0b88a58afdb0e9c1c757eb91023c12bf4d669071a0fa429957e789a61372a3dc6b728f61db424c4557a356155a98ec5ed2a824c72bf2c3272fad29c6526856514e15f8e1d383b32fc3127426f57df881e1b8433257dd8d3a0ca4b0a57db864a1a7c0da9614afaf03f40a3485190a22eca587cb0f13b55ac634f8bf32c292c263a08b08951729342b38a7494af2a2c2b18a5681fb5ac407e4bf383625f5a587c567121d2c365868b0f17e55f6623d8998afaf06dca5c41ab948e29e42538a82834f06ac0d342298352022c11457d58fc61eea9a4c87d25f64ef2165c2cb26911cb609388690e594ade098845d256d5f4e3088222afa316e41e157cf805a437abe6c03129915f2ea6497c980025c82a11c41728460fd2be3c10f10554d5e093935690730f8c41c578f8d4e2fd28ccc0392f1e4662be2c7d326655f0e017810f25995f0635990370cfa179abdfc3d9024e5ef696d8082af7704c495541a7834e00aabdcc4e900555ede0909690af3f04446d2482b882e20ac9aa56a18796118c38392fd09361044bcf40758a0601d2989c81f1bb905de3178176a087410c107502980d20fc481452f7a5ee0fd294cc3ad262517e62fc861e8a1319bc951817fa53221c20bbc17724261c0428a85e882ef17ac2f685150a125a82003c17f000e05dabdac50309f63e3abd9ce8b026236b2418c46102560f6c4189596af6310aca7450498c964122bd7c4e902d1290625b927e9467197c326842c94572904515844914655eb606a97ab897a052a5f8c131024e3a22586cbf1161615845864bf18ace15945f84389a12200ac1c480e108895ea60b98ea0af4f0474b84524b86ba4b1c92557a587b23122bd1c02f27c25b3abd0d2bf25fe21f2bcfc10710d95e762d883ed240d5e6e30e8617036a1562bccc3c729415e5e94a8376af2b00049cd57938256042483893ceaf230ecc2e9578fa5f64e0a91ec0392479513ea2791a6906720cc994578da2725c7abc5c503201d01d60f98074af13087c801572788e611c428d50958ace05ccb9149c5864e053a4d1c66f212a4a8a476c9c51346129c4764a97965a2a5c2538b3aae4348d497f9384a15f0f1c85756af872e011402f4b8d8e8a2e32aafc3c52d5d07460e8955eac2707c4b094fbb87ca3eeab55c5112e41582e1649726a537028c94d55b38cf656ca92ec46b24b9562631996aaaa5b0fb4b05404180825622a1cc1f72a594d1606a9344a3c3037c8f0526781ba499a66dc29719b5225e1e38896a2770484a1c448b891644ea2e9c35d0ba5180e1f08602a7ff56749ff529f877a4a7abc3c6d707854af6093841708be4af2995c0a32536195a957c51f03c20de40ce80bd00bd20e695788390f124caabc2c13708c24ada987c3d3261e40aabc1c795234d5e0605181112eff11bc09280fea3ff00e439483ed0c3a185c103853523fd5d1e1ec9746aefb0f8c03187950fae004491a52df808a4b7aaf1c3572bc55dee08683e5024e466c3c49309000200143d2470587da1c12bbcc41121e15dde0f590e0aeeb0e5c02281e10a3e017c8dcd4c506f20e9c8dc51138736444ab9cc8152e72204aabbd57707ed5dce1009310ae0b1424b82572182ca153cb905771812a03c2bb7c65f0a555db610085eaaed707bc0bc57698fa60882bb3c10709055d960f590aaaec740dca579144a5570f9495553ed8c1a4fb2bb0c5d524f9478625b91e0aebf0f649cd8001266d585e0f89616ac1b07c4b06575da40a0302badc1f11dd95d6629c85a707ba17fababc45f026e4adabaac84d0d16197c21655afab5e065aba9c61106661cdaba7d39d1a554e3604b8c68a0db1a148368530848f091c8a04229866208a25c6c741171901d6017807486db5d3c9c6407586da01d2ba8c1f303e23aa2ba7c4f909fa34daa19d433010957be12395eeae9b109ca30574b89e25a6a949d533021e4a4c41680010f264c22195c47306555d26a628397008a4b8c8df56af884e5abc852574787ea4bec8905745a9d213442f1849cae8711bc76a574186ee0dd434584e70a555cfe1f686210c361ca432043b58b6a0ed402294a1215e100c1c654bd88de01ac1af94bcae7b07ac268573b84064c42b9cc7a30f2a3fcab9bc79520415cd609f84ceae67019c9f19147a28e5c7ab98c709273146fea6291bf29415cbe090849aae5b045ca1752fd87964bf2a80c03f2a015cae0d884ed0ab1469e09392be8b9b01cc3c8878f10b640bc8d385ccad5f048405196af24c95ca604b8880ae4f1dac2c286b4ae4b0b2433f876d0d6d5c8e3a39074838f09dc98d81c6ab670abc13b46638d2e1384ad946578146473c03586490ca2))) (q (ReplayFast.packedGroup 6 0x295e194875906a129360f88ef081fb1b648134053817a0bbc178805904fe03f4033807d0752014c02b94250b3e4a3402894b880a703f404c82f11562016417980530c732f8c53640538582014c17782f101fa01f41d5863906a21db4737966b14ae0b7cb6b8ab100b20de413f805726e63a845268a5d2cbe042c7464a5d8216398a52bc2f1156201641798a6e8c730d1426f40fd9562016413f80fd00a639bc17782f105e60b041348057163229ec26f8a7b069a0d143b6863914ae356c6cd8ea103de2c7c593847b14b92c66160827f00ae2ac402c837901fa014c73782ef05e20bcc1348b191a5635ac9ce8b9309be0d341a2876d14ad2ebe1a697e6963339bc13f80fd16320db25c9d00702e2293a58cc05700b239bca3d825d2cee168a537ca6f172611ec5d74ab1afde02bc07e805900a639bc17782f105be5fc458c8d8d00fa5dc41d597e51c225b5c742812715612c66bf7805316320d3412e84df17bd2c66177805300b25fbc58c827f15155fc602c837900a63c02bf7c05906f209fc0298e6f1e023cac2818e9cafcf415c0f78d26acd71dbc3204a8b9de207bc74e459983de3bd207ec05701f913b60878fe081fb01640578a8b284a01b402982ef05e20b7c160826909da0d0c12e859926e603f48348a5881fb025c07e44ed80b20de413f80af1516014c73782ef05e20b0452c810f09da5fbcb35828300da0bc416f8269013651ec03497e72de95fbe14180af00da0bc416f82c104d2339c834806b2fcf526457b8327301113b616082f105de39bc02c9425151609fc1bc8a59021e02bc03680530abe4dcc276828300da0b7c134809b0c8251ec03483452dea602457b46398abe4dcc3b78638a8f7313c04d4a8ba84a01b402c8e6f05e20b04a3d827f2fe22a2cbf781f32fce2cbabf8c06d04ae2cbabf7c06d05e22a2c5978269068609742cc8f34afcf0bbc134834304ba166475097f32fdd5f7e0f98e9ca8f7014c087947b03e609fc74e4a5794ae1662a3dc0531cde3caaa12d6770d06016416082c30d6e0d143b5875900ae01441e0859ca68f03c47a34bc79d3a07cc7954a7b978e29ea803ca5b167211ec5924af7a3fa5b5a527caf7149d2fce0938c8889db1a7c64c8c1919d631840f696c087830a0c05782df05e609a434f96150362060c1a786e1225a42f45f9434f878250920c1c3bf077200aa029c2f105be0bcc16082692fe202f4b5394fd0306014c1dc846508ce118c7fb834f015e0a0ca3d93470ede0d142cc805d00aa166c983802b09da600a2ccc5a3200e16629a3d7f100a62cfe23184dc80a70b7cb6b82f32fe202f4178849d075253f4b7682c1167e1354057827f03a6441c9a397df00a601740d395272fba5f9cc05928d0cbe4b729a3c03f268e0242befc2f305e25fc405e96ed167e0b0426a81d3220e481424e83a9030653f4bef83432c2a2fccb6157df85de4c4404d41d3864e074c0a356c380b2167ab06d6c31e0d4d1e19286d2967f0bccbf880bd05e2060ca7e96ed2d4e13743af876f068a1db4258869f260e01742cc44b1850602bc16f82f3058209a4c0492df2d765f7a0c1c0af0305074e04b835083070b0417982f12fe202f4a7e81830d424f2c16f926505de5bb40e984b12ff25aec26e8045068a1b4c59f44b189aa12dc1a88325167d074e16082f305e25fc405e94fd03061a849e5827f300e0b7c932828305864d1c1779311277e5bb4b538e6f04d20d341a1809709ba58548c6980909622fcc36986e10c42199431b925d161a0e74b06418385e60bc4bf880bd2dda0b7c0c1869d301e0eacc06809703a65f94269580d85825fc405e82ef26221a6c151829f0d3e4efc1a88a5709aa6032c07c2c105e65fc405e82f105de4c440c1869b05460a7c34f93bf093a118c0e98a57301b09fc0f48b0d19363a846778cd919623084bc9c1ed2c55074e1a684dc83070b7cbf8818306520bc4160875f06a2025c07e920504d2074cbee82ef262202f49df805904ba5fcc9b9960d9d4235245268881247b042473141838506060a59fd311300918e61a88641053607a49b9418385e60bc4bf880bd29fa4efcb7696a71cde0bbc16f82c101ca09a4c01836303064994988947b300e60241938325068a0d0cbf3846300a218e2597d60d20ad18e61b1802b012213b41c986210c722c346a48b2f1f2e3de47318df1021248f2597cea1165e3a34bc98fe6965f584c2818b27167e1124597580986c609a4b0a918d02ce00aac03c1a72c2a0d0c0f454fd875e601a0c1c65906c6197c9ff94fd0306601e1df849cb00745ecbef5801839e5fcabf8c2f105e602f424c54fd87520ebc0c1c053030539be17782f11cde02f4b484e6f85e20bbca4d8e6f05e60b7c177950b2dad39bebf882f305de39bcbee980304d20b04a7e950b05e2602454285e904ba015c0288059300a0c94bed961506a20e3c35086550d3618bc0d5980119dd5fc613482c105e60bbca7e950b1cde5f74c0198090bd2601cbf8906904ba015c02c8aeb2fb66012c05c27f02d252e2c04c32729f213240a55807a9fa17a416086310c5e0d441938325300b026c0288090b0070bcc17785e90ede137a834d0693006043c68f5803821641a2737c2ef05e617a412e80bd05820bcc17785e905360d44a5282f12d22526c02b97f300b20a8c134918d0c5e1daca859803150e) (q (ReplayFast.packedGroup 6 0x17a5fcd72726152fde3ac873697c71b1416a4bd3811641e2079c0f30f2d2a0e0528a8297a310e41c94a83824209fc21080c695032a043a28a82979b0ef4918926c97771354b504baf80ce0e22027c04f0aa60e3a5bed14f07e512261f8848896db0f4c21984aa89270e6cb724489891e1224249914296a316c43139534964f169c85a448b884a122a58cc45f021a01841ab83f5102a1e2c88f83a500e6170caa14b11878e42bc21194a095f31bf43324ad18b62136426f8abd87da18948974ab184c20c4c80a8a5c8e9b1d349994a9185921ad2547c2c90eda4a3a545c32922dd29d61e58c812c5e12e2531c27f2b7d27f6ae389fc94bf0cc4ac94a5d8cea09da52cc68129810386070939294ab034c02141c78cf205cc0e3483588064b7240cc27f018917d621983a30742206441a84a90bea4e1497d837e903320649c24a4f87b20f5c6864997891e10b2490c48d085920462d383e5102123b6907878891af157c44048d188ba4752135c26b08ba334a42ec5632f511f2610683e5286518e63a08b50894b17743a0897e806b0f5c2d38853101658c442e87c90f2a08347dd9021010e08e4a1f83152e06129401a86c9280513a61eb85a72c621e541068fbb2042021c11c943f0d7e0c54b8184a5006a500a25fc2b1134509be6278c39194509ae135826f08b6117c9ef8c4487830a5c63e434f898a0cd406f87390cb6111a0e9c31d019a1f520dcc5212495015625f916e808709fc02140539dd607c469f40438372010c1a6805500a61a3417782f105e602f49cf8345069e01440e9434f91a2265c5e38920868b0d741b183bb0a5e14c43178a7283a7014c057802b09d202f40dc804300aa1a3402b805917c6074c3179375273e0d1417782f105be0bcc1d596d7069e585431c8c1919d6312cbef810914b50d3e1a682ef05e20bcc0d7834f0782401c5978bae87832a2c52c8d45021238fa1a7cf2b05de0bc41799007149e2a3c82b822f14bd074e02a8a7505e61dc4bfb85a08373014c34682ef05e2019c03e8051075209fc5688b26808709fc021418383161a341349259069e060c0d5404380a61a3405e8a55008601645f1404385be0bbc02982c1008619b452a82f111ae02bc05e80570caa197c1b184e509d20f040e981b90652014417882f300aa126401588d1132e42147fb88ed2a1106e61349615231a06e252ac2c10086014c52a825d06a20a6cbd74a55858202bc021805504ba0d4419390c914aa133484293cb00a200aa52ac26905820b7c1788053015e010c17982ef00aa02f42c3825d06a20a7c1e08327219215c424c868d14aa01440c1834f0dc244b401583b700ce265c1c78bc72a125aec58c4a5584d223440288183069e00ac0d5c6e12259010e1608053015e02f402b8a750d1a0bbc179826914c60d0c02180590b4236fcb0a8a5d231a06c4015834f075e0dd42f68a9080870b7c17882c100a602bc13482f305de1a3453a805500ae02f453180972fca01641a1868d0356010c3658be309ca13a40dc41ab8d1a0bbc17882df05e65f74b0a86a10d3e57e452a81ab15de33ba531c351217a014414d829f14ba5ebc015405580ae015202ec46f2dad0156531805d017a014c34682ef05e20bcc13f8ab100aa2af426f84dd2d4e5bb4a7e8463267a14c41b18ad189d252e255ed5412fc20f2c26f4a558d3e19546df8aef164e29542954ab185de0bcc17880530d1a29d405e827f1562017426f4ab1ad4e43b4a2b8a91ac7e14b2547cab1151b043c83f4a6385820bcc17882ef017a01743368a62951318fc28c863c94e70d741d485ed0a61298e12e8351064e0144bf18a6181224eba1e0c3c129312956aa096d720d22926b53945691af1344bd3852c8d970c9412483508cdb0c9412583508963097486443c1864e4eb209ac4bd09b5017609a84b10ebe1dbc39f80bd14ea0b7c17983c100ba21bc3f0888d0cda11ec5fd8ad116f919b65e98b6d0d96430ca3182d501da1284bfc8abc87832fe423d8bce80bb04d4258876f017a0bcc1e0866d08f62be402e8b948cdb1dbc588805d17750f0617980bd0ede19b409a84b10ebe0d141a6873f291e159446b847b172a0f045e648d78ebe1dbc1a2834d0e7e02f41798bf717a119b6336866917a104d63af876f068a1cfc17882df14c6235c54888d9026a298430f85fb2d622a2209ac2f10e7e0d341a2876f05e60b7c53a875f14c62a345488a8f0d8a04d443786692fb6292452a805d14e529269bd948e826b0c6c34982630fc2223416990c328c61c7c53080ed094217ccbfc82231492067c0d4813514aa0ae43ea42d3862e0b4a568c2f30d960b54861946301da1284bfc8ad097ef0bcc336948f0aca2eec5fb83c180aa0f02258cce704fe1d7c3b78345017a014c34682ef05e20bccb5384d528ae12c432a852b22ae14c2258c2f305e253f4b7696a704fe02bc029868d058209a4c04917b096214aa673c27f015e1d7c3b78345069a02f453a80530d1a0b0402c805700a242f41e085a115de339cc048be38a5e525c1ba4a5da796297253aca750eda481253ac27f015e02f40298a750d1a582c34d82ef05e20bcc1608499240a0d341a290bd30122c9c31c8b1b178f35145c9cef103da3a72593d7a709a214c258fd6f51ac92c662508a6f152d2ac65e38d4494df0ca439c4a5d86ba0d8c1d4931d0a61) (ReplayFast.packedGroup 6 0x14fc55c418da92215845798bb7049e06b40c648498e8e19a453b8871106e21241388a229093054c4248ab884e302f45cb82e508f6524c5b541c5977e2e144b18bc10e8e0adc4d18bbf14ee258c5e08bbd170a1d1c33482b712d22ae40e28bb104ea1f343f6827115e6015c4af4271856e15945db93ed169a08cc26341c584e22efc5c28ba7038a2bcc02b8a231093113c2268849172d25a653b81531709258e5de8ba70ece258c5cb848d09bd258e5df8b85174e29dc3b3896302a62ae24b1c4492b6a2e724b0c44f0892288c5ce84b71fed257e0ab8a22915b02e451180bf089e2e5a424d1e11739183e33586aa8a7f0bec17e8a7717c62f02263c3110681072e0b79074838b2efc5ae9095178205cc2b3866b057209dc83a87d10e7e1ee45de81c520f22edc5a6860d03962c8412085dd0c79072e5df856716ba05cc15c866b04ee1f443dc82350395130e1179482898319fcb0541c5856613840d181730cf209dc3e587d1108620f43dc88650a7e141c0e290790b4e0f7411a918b2a92172a259d48d0f95110e0268392855f494c048408da02a520202ac25d06521d7480c82f505de1304033820300f618f402a860f09662a2a02ac75d04ba1304101832905de0bd404682af00f6190431e860b0be6019c1a882c9058a0aa414890190986161c02a8443098e22b44248afd13f6113458248ad97c228dc2268bd4898f2b0c54d8a94888729f451c40558c0e015487491930885130e12e875d0c7a019c1948351058a4064261805521d2007402f44c38eba097419483510592406451044c1865209743ae8351051e0abc04d84c12bb6088ca8044c18c225492157c2f505c21d74194825d06a20a4486082af09865f5c4e28027098243a403d809a89870abc194825d0eba0d4486082c50522406417a82e105de022426187390982183c03d85df098e1902307cac521d1131e02f85871fe2492c10244c38c1e181c36c872f12c2052a157c32904ba1d7480c82f505de1cdc56284c2811b131c157832904ba1d741a882c50522406417a82e105de22b436c86d712be053c0a58089011a25860819131004a01ec2ef8641040a458c02f495f855e0b8425e872f12c6130a456c739097a131450d844d16dd131e194825d0eba0abc1a882c905c2131c39c84bd16e9131e194825d0eba0abc1a882a905920bbc1708b5b05ee2dfc33a901904ea1f2c421896b058a2b8c860828f0522196436c86d72dea2dec26185f30e5e43a4432814f0bbe2de4044907b00bd130e36b86d9065209743ae83512182576c26396e0855f0bdc170825d06521d7417784c3115a257c5ad896b15422dfc4b48261055e52043e58a110cb21b6436b8a19168e25845bd96f5051e432250cc75d04ba1844aed863d0bbe49841124a11aea61cdc5a3860b16f6258634b8a1092bf097416490c8915b1d74170825d065240642618a1d0d762862455c2c9251d130e194875d04ba406426187370c165d4c39c82e105de0d4415482c5115622b4b5890bd12c211344af48ad96b219bc130869304ea1f2c4568ae115262b6c508c1a503a522b633782750f96098434988ad153e2d140d081d2915b19bc13a87cb04c21a4c54e81a303a62d0a455c8ad1156286c4b0c607097201eca92809a89870b8417784c305620aec50844c385c20974194875d098642f44b088ad09be137453a872f0c79258622684df09ba12d4397895f14ea18f2261c25d06521d7417089610dae196436c8351051e5bd41628a9d16e21b5c36c869305ee0b8412e875d05de2d6456f896314362ddc13081a3290211343e58b6f03a62d0c30895db0c7a130c2ef83c2958b009c0604a7d958a054453e56f58c162bc42ae835f07ce5b861e185df0c79502e0189352942744b428e924a9093068c34b88651092502c06680d11426219442287cd2dc12a6e43288450f9a2a6cb70c67902e609dab58c4b514dd5a862c3839c836b185c0da861cad2f0f1c29285eaacef0f1cbcb563fae5615641b1802a83930c440d082b3039158be2d886230c2d585606a97f8a2d310842149168abf33e44bda8ebcab8f18bcb7055bf83da34faac9c20d1e112cbeac98b2f1a95564e59797e6aaa74bbc8e155418b620f2c1f88bc3225a45ec8145509a63a40a2a4cc1ff0bd129263898a48a92f454c54191a4a8c7119c368849c9493515c5e68a48a87f09fcadd914ea8671bf438791e70a4a108cbfe914ea84b2f945f387471711500e33282d9060d107e1e294a1083e1094a628045072e0ecc1df846707165c449718664a7eb182c3ba53dfa06e52bc9df50dda1ba4fd23ebc7950b4e1f5c0089020a7ab107c5f7d17b2aa50e2e350869f07152fb640a81eb0ba12e3e5f68bef0e8e2e3a9cec62726694e4e8bd841f22724cf29bdc291051a053a9bac71314914c7eb4b80c2a63b11941df83b32e094bee963979c97eb0df429c941717e94b660fc970ea4970afc1628198a3ab44bc2f651c780024c928a7c1ff2915450e08e942e8e031a1c21646f58dea1c04896512f8dfa1c3c89650c38746171a85ac45d0dd211f2857c11725b14216278957aa0ff06942fd885ea0f3068411981c4a0af0f64bde5007a23e0e9498f84809cdf0f64a6483f519df00048e34ce788de03fa669c45d27a9328e03383c92e91312e2d392ea988b12b41038c198e2e18725fdc0450732))))) (q (q (q (ReplayFast.packedGroup 6 0x3c125b8c74312f92dbe480874712212dae4ea874712f12d6e4b689910e8e264a56fc63115c20f0456f4b5993ba276c3a3897a969b1b3c57ec9df0e8a276a570c35d18ed2aae4ef874313b92a862c5898e953f04c48084a7586be3c647928ae114ea00bc014829707a64d5454f8efb21c207b40f8887d102a43943c587f708224d441b5810709e22a847f2914f1dc52a8655583b907520d8c1b0849d2d222a8254fca7515c20d741af80971102157c1ce8afd13220f4c017887d102a204c87287f7100211241b5856106fd29d61ae8ae107720ec47c583d307ea2054409878b0f2a2a7c04b8df727fa4afc8d38f9d024a39a453a911109bd2a7e1ae8aab00520074013835f1df648947629415153e07841ce898728ce294a590c2c50d952bf600e8a352082017a570cafd15c234941ae8d6f1b0e21f440a88130fee1e548d38d0f189e2d346c8841716412d361ae8afd1ade30ac6148aab07760ee41d4836306c21bfc090969b2ae61272570cafd169a343c570968d1b0d2d365708afd185630a41dd83b90752008c1d8951509ba44ea570cafd06ba35bc6c8841715c2343c590caab06ba0d8462784df133210b4343868b150d2b8657e83b907624ff46cc8d8709be29d2555cb2115fa2d346c88ae1082e0d7c6be835d06c2009c26f8b591332261c692842d02262aaa5a6c12115fa2c845a68d2506c60d846158c290dfe0ea41dc849d08220d7c6be8ae116b3361c43e881510261fdc3ca8369234e00c46878d3b03fe313a5a6c36306c22bf45908c2b18521bfc1dc83a909360d7c6be82eb024a13746c38b4d2f42343a590cb2116b210441dc80272dae044c17280c696b35d945704b4587520d8c1b086ff21492c865908b4503d62b849d1878b102a21f473f4b2183d62b849d1878d0ff252745ac8b45164207ac57093a30f1620541dc83a9189e21f46718ce1225e5bf47e54b5995c22d14084921e969b04fc1754b4586be333c66681eb15c20ee41d4836306c242ac2088b451f6a1bfcb7e4b45aa422b82590c35f164238147d681eb2caa2b82590cdd903d62b849d187890f2a00bc91992bf024a3924175c3b905d52a7e1ae8afd1ade32e465b83a9021e04245908f951cd244b454f842921492c861ae8afd1ade0eec1d483b1020e04248988e6895fb3c9457e8efb07524b6257ecae106be08b4bd380f1164238147e083a915fa4ce4a178ece964308b459097a70c7a03c414b83b907520d8c1b083d3168a50f40918b4d0dfe1274208940b1d4d2d361dd83b1168f1a7c14f82a30d3a43f25a2cb212f4e08b4320863d0be60f4c1fb88131002206c3e380f107522d1c5a2970f0772009c0f5807705c2015411c8103040e50c429a857b093e232c70a810b1b5d2d1e59097a7045a19040788b4716b2240c0f0805711620554bd08b4d1c412d661e983f710261e5411680f1046608d4809891d1c4207f45a6d3391b892d1e11697a701e22c8432083d307ee204c3ca83a90b2a137c48482332026388499c91431b892d164b6907b0b2a15ec2c88977120225e44be8b43ab6e2192590d7a7131e08b457080f100b6016448788b9164201dc4958235045e25ec841893e96430ea4013807d11b205440ab88f112f60b8454997e495fb0f6409181171f6a31247394af3a41e204a361c6c30cc52b8e9f0935095c30d747854adf87760ea40fd91d495b70d7c1ae839c958726149e588b09573169cb2f9184954333d437f4a9f86c60d741b08cb719721bfa54ec6850a512a6e22588ba94bf004c00787a10f2a297a54ac3ef00d211b4be841b9878e06e20c3c18700552a4e14890b695130114b544a7d875a5d023fdc121287d0bae01380ff05d604121cfc5190a4a35a42788d83073e34243fd8d8b14ef105cb4983668ff70f649c1881510261fdc3ca836b0002459c04195eb1a3d0e7e28c8c210a22148c60f84f10a4a0e7c6c5917b00d2360c3fd803f0a3214946b4807f2fea30842888523183e13c41cf8d8b22f60f2c0348355102a204c3fb880106d60d9c000841114ee367453e8d7706be0fac89a920b0786347c92e85a52a5e364a53ec5191b3a1044292852306fa48349ee839d1b26112488092fd0d722a245dc4a77807e0f2c0348d832e3a40a46bb839d07a644041c086b9089226423fdc87d265235dcb8e8d9c873f35a46c18477082e0d9c3fd87f9205e205c9c283f51b260e7c23f810725a241a253ad44b2705297e093945c947306d48328616946f1a7c34d8aee944711aca064a1d88da503250dc29b0ab21f4a50cd2fb078e0dda508c3632f7127ee02281b70ab12716869911f0dd2596c8dd4259858a096486444c78e821afc5d64273a0fa131a0e1c2ad03864c6c13949a383fa134201ac0352c9125a633f852892c7250c3a3894092c3510401291ce92bf11bc1f79734915b1014216487f81aa0cd425e814b20c2499426d484981b20354269453f858e0c9452f82a701b2134a261c39b072e1562121c32504860d42259c67502de09dc98d84c2838b0ab40e3418d977e07145ae818d170a0c045e082eb16d60c3c2598b850cde0adc13a42718116026a0e2c18d115a2efa0c6cba7177e2e144b18bc1038a2d740c68bbc849f042ca49418d8e8e19a453b82b710921aac4af855f0cd20b040c68bb10d1a064c2ec82710a5602f443f82e50cbe2e5c3f08b6b12c2) (q (ReplayFast.packedGroup 6 0x16444b648a58d360d744528bb1118a29d41dd83a91922179a462c84103fe2ec4121818314ea0d746588caf1d4244bc550894702e625dc2ec88c516b12a865d8818306ba21041018d690772009c17282fb118e040c91e484199722ec412181bb03062b7c53a835d123608bc499897b07822a84658912f150e25fc2f8897d0e8221044c04aa1923625ec1e0822f1266188c0dd8d9d06ba089455080932b7d2a861ae8c57225e2a845434d9d8052530a6ccc319107a03441444d0f86c60d7c3068ffa99eb5afc0b78171129d32e61ae8cb8992325b4648858b16b12a866488aa097630d745d88cb995be3baa648c5870b0a2d6a5d8c33f14e92dfe00e85870bb2017c18280b906112bf64e18743138d2a865508b58920f32e44e148c587760ea41b1835d0bda179c0ff8bb09187009c06248418c2218fa121c907048619f434d83bb07520d8c1ae836100460ec4013901d240a433c14591712b4d090e12189071186060c2de83bb07520d8c1ae836106be2bf446282271ffa0ccc2f5933305fa21044dd84b513521124490899c908327344ea895509c20aac33c8840918b29d45bf824315fa231464889110b2a2642648c745122a16544ca48c587760ea42f588c513b52bf6121890714ea175457e890716fe090c56f8a7506ba0d8434e86cf212e0cfc648424384862dfc480897b189316544b649218d0e2482483c24316fe29d44838c4899c3278c3a189e09893090c5bf8a75177a243c2c889029187090c5bf8adf14ea0d7400e83b11186240447d8ce11892243c4848623276a2412670ca7515be2dfc12188c319ea1a6c6704cf591f624041ae801d07622ef448887451212245448790090c4624160488886894b25f44c084a512f523163a3874513ca17744ef48c384862dfc53a88c3126623144828b78918b29d446289450d3a33861e0912e918b1d1449f85931281230e1218b7f15be29d41ae88c3118a338434d88a499c30d8c1ae835f19c225ec4c083c10c46427489789790bf632d2670c35d19ea1d144ed83c10bba44bc670892c99eb0d744ef83c10bba44bc4988ce18462324a461c24316fe2b7c53a835d003a0ec44618905110e02446398cc913c21d144e193b513c9332653a8cb90e8e1d0c9da89e298e729d44bf897d0e8226049da8974920f24145ac859516b524161dd83a90b2616342f348879b92564c7754243804e2dfc4438905120e0b841dc82f50206080c56f835d1a7e090c71c48c387760ea41d886230c3615dc2f34243858a0d7400e83b106a2090c0848327118602440938dc8920f0eec1d485ed0b122a1a482c2f90e260d745708cc9225d221e1ae8029110e243c1e085dd0baa23e4485819705e623f40ba88ff98ae44ba462c35d0d3a2296639912e910f2dfc56f8a751226243c311888712221d0448a890906521cec25a890721920b1c22688a4910f2dfc4878913030616f41dd83a90af2161448685ef121613843388505107a221c16482f505c2231447f86c50de611ec9478904999b11244b74cb98e8e26fa65bc8bb0e8e22ba420c50510821e1413a4c2b889225c25bfcb7503072b7c2af818316fe30ac65b85dd0baa32e41b1835d00520d7c4ea89cd125a155484c860d1222065c4a08171045e3aa265ccb7f196e0f040c1855f15be33342b38cb90d3a44ba667c60b0aa932e62ea85dd078229d46708745199e32e44868cf5286218fa67ac2c500520bcc0cd95ee99c30d8c1af89d921322452667c36306be25e484c8900999b17541e089c919731a7c8974cb786be157c1b1818316fe30ac65b8cb90aaa182c53a835d073a2eda65cc35d06be27542b389c92d42262a65bcc2b16fe060c2af8adf14ea32dc4ea8b6b13ae24343a082c52192276265bc36306be15541b1835f2132182c48889130e822452615c55f06c60d7c6158559051e435a624c9130e862452615c69b078244bc2af818314ea275c61589d90e8641144bc4c2b8306157c1b0835f136628d4a5788b71336112c4d38c21896a10fa60fc3bb06c60ec41af8a1a96ff157c0c1836306be274c2ac828f16fe307a5c2cb8513b5060e0c1855f07760ea4be08c209853158c4874c218306307e4ed86a714e92f0634e86cf22592efe4be856112ed060e5df81831782016c5ce4a5d855629725f1c3bb07620964162866d0c412f06a3f8bbf8306157c1ae835f177e158c1ce8988977f157c1ae835f073a240a0c1c5d9177e157c2f88adf06c60d74013863f030614bc346868b17822dc45f0c05901892f0653a86a712212dc62b289908307176429a8bbf0abe17c45bb85d515be29d41ae818328622dc45de8b79045e3baa5b8d50315be0afc8644183977e1764a81855f0be2175453a861116e20b7c0c14b71977a15944f08b7113c5060e1ae8023003a009c63b8182977f175453a908b1782016c5df4bc194ea016c5db4bbf9322264c3a3825912d92ede4c889930e8226525d6c35d06be328429c8cb496f3258c4994adf975a2b7c5bc8bb6977b2dbc4894bb796ea0d741af8efd0a723c225d6c35f15be0d8c5bc8555175917c61b1835d005217c45d8c67f0a5d2eb61ae835f073a262a5cec9890ac226425cbc9db13a62e162b2890e96ff0eec1d4908f0d6a19fc2f34b7995be2de25bdc35d1dfd2de6313835d06be0e744c74b6b96d6275a5bbc92d124e159447c4b7586ba) (ReplayFast.packedGroup 6 0x246c17d89468f7329d4371825100521ee45ac891918923244ad7491994ea060c1ae86e304a22d6478386e912fa1d044c08f8f15be25e42b28bbd03b219023dcc35d03060d8c3dc891912d21ee4014947f2b5d246601485850b2656ba3dcc25112f516363dc858c922f3b043748ebc919f0d841af8c208f7329d40c1835d1e0e1ba4780458d808e060c53a835d0052163446782ff06021ee448b819b0d0a41bc5a68714922f060c1808a7506ba00741d8811d2c1a24b43a28923126224ac80482270122427a482c1ef01323baa3dcc8cf008e060c180802905fe163453a835d032a41b43dc960d120a00a40ca88fd1146242a482c35d046a33d404c8ea88f7324b448c88f9124a0adc3a2866f19ea159c498892b04ee089c3e889170f7241e247ac3330c22091a467c4df138522a634685308b83090462b458d8b1a170445482cd21ae264c2c889dc91530d741b088a9119b1a0421648a9804e4c7a341c36306ba1a0a2e0c58d00521704454819b032e219c2c989dc915300a48459205032917062c6892f008e060c2e046838cfe14c22e0c35d0d051636023818306ba00a433e82ff060216340cd85c1124a1a0e08e960c8b830bfc18080290cfa16340cd835d06be1a0c4a6895312321d8c783904b2c1a170445488fd022e33d47138eb91d7a3aec0aa83d32ac11a0e17f8301005219f42c6819b06ba228c495904b0d0623e2451c35d02ea3a5a2c6c36306ba14a4298858d2a05011e02384df11a5011e12888c714ea0d8c1b088dd008e236c3a288df0d3a0f0437f404791a6094446388dd0ec6228c24688cd07720ea41b0835f008e0a4488d844b119d237653a83b90752009c46e849d0e8e236c52c975c9083112c4d4450593b6277c3a089dc84a32104282818311ea094412b892b07520d744828a132e1e5832482c92b06ba00a41788905282a58325d8d3b7018d284e0ed950292670c94a8c49058752094403e48f59082009c47a82f505de2ec41dd835d003a0ec448248f590820eec1ae801d076223d41a88905864a0ca4193861d120923d6420850503060ea401494372e1e2cbc49548418a0a29d41d489331082097447a807d26220be41788a13051e0a3415482c5183e088c30884df1541307e26f855f1273248c4848939129a12cc4e14a1384ba2a4c53a83b906c20ec41af90c906a22a8419395ab09b523d612e8a93126614140c18a7507720d841d8835f05ea0bdc02a8aa10c7a23d41a883272b56137247ac2f700aa09741dd83b1051e0a3416388f50c4215ec5db48f58442022c5098c1f0e8223d445e815111b9307e46d8a5791e6054445d4a1391be22fc0a888f69083009c509866d058e0afc4208a130cda0afc16381831266097453a8c1f125a295c49787411262315e308863c94af009c65c4a1383061414499825d003a0ec40138a5701220c9c1a89019057e284c60f892d18ae24bc65cc2f90181315e53a8741124624c462ac4bd09b9284e14983c107760ee401482e105ee01543708a130409295e12e809a92670b2433685050af216441ae801d0762097452b835128620c9c0488932983f0d742524b458d0e031a587c0c1058e4322570c4bd20c12b7e1b1835f199d14160c1835d003a0ec428282f505f22b7c58782c506a21b2c3208ae0961f060c14089450c8226f256fc35d04ba095c1408f07137b24ac4e585c513b925161ae8f068a0b2dd40c180270a0a251412e825705022a1c43389bd15212a1e58789ca85030d8c1ae80290a5a14a41408194928b14145ba835d003a0ec44a28a8715be0d443658ae1864e307c482c905127d2b7e1b1835f051e0b142ac8b96950f060c320494590ce0b2484788c5a9120c2a282c18304a2009c17b82ef20e627740608a75146a40644ed83290e82277a252c0531e0d0a561ae8caf196204240878e631f1e0cac5a284292259090e15f80c08307060c1ae8f0515be0a543118243044a090c4628505052a188c2528adf14ea0d74443894312821d044a289390652576c25a893706a20b1c453c44d114d090e54384a515be009c121832311ff0b8c5d84243852a188c2528adf04860c948b2866c8487009c25288c507760ea456f82950782188c2828a8714ea090c65c8ae111fe17bc17a801d076202441938bb1a032030247fc3bb07720d8400e83b111fe0d44149828f212e088c37093b501212b863118aa106524324147822300aa24e41178922954326fc4e3874113852a1e46283c1094a2b7c17782bf150e23fc1a84933910e24d247fc3bb07720d8414f832906461b8484b48c5852a129412181bb0bba17546ce82f319ea22961ae8e968a0b0f0434d912f0a091a0e67a8e968a0b0a5425284c10d360f041dd83a9004e17bc282912d0d021a0c17a80c68a0b0a5425284c107760ea42f783b905c20154370429587760ea428285e7094a2b7c1b088a5052a23145709096852b129456f829506a123161dd83a90bda0b841dc906b0dc122961dd83a90bda129401382c7057e210617a80c08a0b090c0dd85051b3a1294179824306ba24ac4a9816f18aa23fa282c2f7094b2ec44bd8243176222944be82b90d2629d442084a5118a060c56f85bd0bba1764311897f12ee31cc33488e912ea24cc687975328e225e436d84b5034613844ad89710a0a098c6cc493386ba00741d88905126522964628bb1114a))) (q (ReplayFast.packedGroup 6 0x48144a741718ce217140b8443786ba0d84340824711ba10b20b8c903126a262c11882b3034205c42709314860f0ba4169824103d602e4173830110ce26244ca8903126a252456f82b30966158c4c542e7a11616142f842d3817229d4555893f11e2233c4d4869901a20b4c4e5867f2982055445c42d3931e40fc4879205056606844a981731561090617480b90602232c17480b9060200741d8809104822472168c5d91145091e1ae8361091e2332066c36306be262c84e8902817329d43a38337003a0ec446d8b59120e308418388f30a5202e44b586db20c20cbcba984b50e6e2de404889ab0c1603445b581a5019a24b4120c25500ee026a066c33718420cbc36d8b590e8e0b74173811712aa0aac558816f213e2ef205cc30714ea0cdc3a386c5019a32dc12082ab01722552120ca75086e241c1688337184214a45ac836306be091c7fe833305a624b41208047044a4504078863f0bb25b0a169ca7518420cdc5ac804707760ea40f588f5049a0894078863f16fe17ba123c43704c623cc189833716b20d8c1d8835f16f2091c496823105a61f943f387bf0b82067c0d2855d16d517063cf812d041d10de479831318420cdc5ac83b10be6182c3088b6b16f20694123892d04620b4cbea8210848f095403b9804819b098c19b8a750e8e241c6108529060e23cc1898b59056a033421b879f048e182c3088b6b034a2de2123c19f14ea2d641b1835f0aba2dac0d281a316f22ef419982468a5329d45ac836306be1a5c34c8b6b1356182c2ae84b505361cea21bca750e8e0c1c47983130fca414a183ca751842241c19b8b59066a332425e8af10c222dac5bc81a5066a12f453a874715c225ac1318cc90c223fd41af834f15e22f6c4d5830710fe29d43a38a9b133d0c1e05d80bf117628544aa80cf01190ba653a874705d20c1c0ab88ba860f041c53a82e9120e30846248747052a054c47942e9820e009c1748a59240a031a174c107004e5d7214ac3352f59094619a94a68307112c4c2404784a2060c0238107004e031c52c80c084a348140c1c04704a2060c53a835d0b820ba414a843716b227847838307122e27342e2907312590c1e0838306886f10dc02382e9052a25ac3808027020e0ee40818a7506ba246480488f301de31045e086d50d12284a14acb6f086e29d43a387010b8209441ae835f16b22b7c5b582950ac2273cb508b5a852b011c2e08a7504a22d643dc835d052a35a221bc701004e011c08383b905d2040c2e08251030629d41b1835d06be25f44ad869304c625a45ac897f1e0e2b7c33486e50dd22dac4ba896311d231cc19a834f097a17cc30889710e722de432581a50a5225dc5df84e110be3de47cb8845086e20ea4b4c25116de25f2380c25114ea1c044be89810e8225fc4b48b4d04a21c044b4897d14ea26043a0897f0b2e011c0838027283d25a653a82510e0225f44c08741183e25fa3dcc047020e060c1d4907300f91c0653a85c118421c043a283c10f720d8c1ae83610dfe4eec34f8cb113a215844ec47b9983e2d32380ca75184209442cb8047020e060c36a87b914251b560238107004e25a2174c047020e09440c18a75004e1c042cb86d505d2308236aca7504a21c042cb8047020e060c013897d13021d044bf82e98daa0ba45d845978b2e25d2380c25114ea0d8c1b0905b0e022d144838974968b011c083802705d22d12380c047020e312480245c1808e041c1288a750e0217044be897f0e8226044ba8c49200a011c08382510e0217044bf8a7512fa1d044c0818306ba3c1c37489751892258c62a88e892c7256c08383b907520d740778e5f060e12740a880bd115d170653a87011842011c0838907189217041d4807d200a09445ac8255030618f44b1872f09b9258e023810704a20c1c34e83c1050644b22e0c047020e29d438089071842312480285c10e02011c0838251060d1706023810714ea1c044838c2104a22d640c18c57061209fc64893b50b822d64648835d003a0ec44b1809104aa221a648c62b0409315e1b183610506416a624c3b9004e040c57080fe984333843a3874513c91c063808b6f96de307e0c18047020e094453a83a906ba0bf413f8c1f00fa58343a2891a983f09a43448bc107520d7417e827f00fa58344984b6f808e041c1288a75004e031c3438b4d091a25d42cb869d0d9e0f048964b4d808e284e0838027018e271e343835d06c210b2380c047020e094453a802712fa24643808969891a031c0238183020e1ee61d4835d0f711c061ae83610e0225a23dcc2fd04fe01f43dc49698306011c08383a906ba3c1c4b482fd00fa24b402996f32c1925a60838027018d246608380270b2e1a7436783c1225a1a1c84d491786c60d74a6748a386c60d7433f85850a511ee6b06892c8d0726644df844f089222d49e589a48b2f271c3a289be8b1b2624180c35d06be16441ce4047860204840234301808e09441ae80290b1a165c4bf82ff06021a0c0ca819b20de25ea341c2510b2e25fc0c1830112360bfc4a3835d20da228c4bb459784a2060c53a835d0f72165c29689772bf21ba4783459786ba29d40c187b9122e09444b4868312ee165c480817302e224622cbc59712d925a61ae8a7503061ee448b86e304a22d64624825114ea060c1ae86e31e0e2dbc4b48c9112ed25a62e281731233) (q (ReplayFast.packedGroup 6 0xd441628915051e0a4c0ba89e30782074c1dd83b9075200a41b0835f05e2256417a82e312620654370816f0bde425c9bc8ea10aca2762121c2230196090c12e832905e20964549821305ea5eac144c029032a238447188e505a6239a121c0cb0446009c12e82432191088e11188b9049701640e94223844603bc4ef88cf2b51090622688b8844705d44ed41d3931e05d40658a7503a609645db4213a1920a3c19497d283a703bc4ca801d019612c4163805e82eb032c07782c902ea0c04258899482eb032c16480ef07760ec44c78adb0afe1adc32589df06522fdc365861a82e333d448588fd02ea23e2065c171017225d426e80b912fa25d40658947056209840778981096a12f44b888e90426256c36281d3089a22ba109c0d1017225f43498a7516b203bc4c0836306c21b6c82d929d2ea617cc3058b7916d60c740d28289108e4d0422489770d1625ba0e9c0b901de26044be8975096a25c425e81d3017633320e9c0b911d225f40658947056219d416888c6819703bc05c8981240a25f44ba81d3118e09044b880cb097a23a40a888af017a3332065c0b906c20d8c07789810446416c4ad8263240a25f43348a7512ea074c34e8269225a1af4624869316b2011c12588e918e60cd414a81490be61844305814b115e01fc5bc8b6b01960aec18b81a50fba136c109888908ee08b437985bd01e1092e05c920512ea074c46383b90752054445780bd093a136a120c36101de02e44c0920512ea074c463835f096a0d3c7fb88e902a222ba111c0b9240a25d40e983b907521a3cbf041d3817203bc4c080bf12de25f44678c2a8357063c29640ef817229d438b8241154214140d5874112fa092c12e80ef0646009c47f40ef94ea1d044aa86bf0d2a0ee41b1802706be25ac18d825d04460bd446d810303a62444162909d17c619b41a889d512820c9c2fd88f301de391a0e9ca930cea0ab417389410342074c1a8832711e60b46a3982d483a7098414682c7117652043e581d305a21f52173c2ad04c20c94687866d13aa0b1c0d188bb29021f2c3f087d505aa0b4606788f3135612dc0a5422394ea1d044b5825d1526255418d867504c21afc34a836106be24b41738941064a343c33689d5051e0aa416282c705a2088c48888bb0f9617cc0d1888d0e461f5425080cf088e26aa173ca750e8224b44b5825d12aa0c6c33a86bf07720d8c013835f20aa1f943f187cf111e0b441a8832711e6041416f909d17c627542fd87230256391a16fc92d12aa00a4488819505a708bc86342d185520b1413b816f1221092e12080b914ea06ac3a0897d0e2e141417882bf14ea1d0446d825d06a22a4c193804314ad06ae53a82410e2e2a8405c897f13c2092c0d589a105a2113c45e42d187720ec4021884909b906ae12080b912fe29d438b850504ba1c5c1e080b912fe092c34781ab057e0d420d5c3bb07720a7c19181aa8497090453a87170a0a092c1688595176d0b4653a82410e2e0b42125c24114ea1c5c12582d195b62eda125c913048227844ab866f056202e44bf8a750e2e14142af82d1139e05cc5db857b13ae13849a687b50f6e210c417907f10ca141c4a185f30b7a092c31e42d1848229d438b85050b0e2eda128c29b051e4eb2120c171048226ec128899d240a0b4c4ab867b208a5c94168899285a709044dd8251133a19cc0b890452e4a263c168d03f0afe277434a86bf12a6272c48789d304c20ab40b984e105a24f2c4d483ff0f0e1f2c13b42d18822230a120c1710d76264c168858d02e21aec12082b3930e09444c1424182e21a541b0835f130e41142bc85931316240c0d192051292098415681730482261488d93cb1482032c45888eb2b660c8480a424182e60ab433886bf07fe09043c282768483138434a864704c2098c4a482df12b905c605c897b060225b205cca7501721c5c3a18c2115560c044c940b98172279453a8241120e0cdc4f082b70566273c5ad88cf135a2d641ae835f089a11241ce88bd134215ec2ca80bd16d62ef40b88956856729d419b824116b6090453a833716b20d741af96a0848302e412089930b162b6a120c0b904822772128c02714b24a3c12390d8848302e412085911325090605c89e50482275c4338993207e255c4e780291226066442e42418af22b7a0e3c591295d05c62b181a3038d02e653a82e9017205c41288afd13765d4c32590cb048109460b882e9017210dc12882d30602343c4ca88cf2ea6192c35e86db2982432c4818983131222c44c2895d13160acc0d18673019e1a641ff8263061e4f42169c25114ea0d8c1af8aab133a272c4678ffd0ce6263c4d489d3207e1a641ff8c2909c2243c902895304c205cc52e87cb0fa21e1c41e86e50a0d094653a867f29820b44555899d1172233c420417185d202e453a817105a610dc173825115560c044ca425187760ec41af88cf15c24ed412886bd09660c1c83382d10c3512ce1d88adb060215fca5443078be6263c4818983131226144ae860b0ce60ffc131866313150b9e81f899504a2192c865898e85a70b4c53a417185d202e453a817105a72bf44dd947f04830b4c12089b105a30b4417342d3937616444c3424189e22424014886715be06644a6885d136505c617480b905a651fc17480b905a609040f582e706020c1c2af857902e224ec48582b30966) (ReplayFast.packedGroup 6 0x1642bd85f1038a278445e844d135a233c21f84d501dd07162488a8f0306071c1ae835f073a016c0e289db0922060c1b0835f0af617c402a84d5087e071c1ae839d00b6071402c84e08af7071c0c1835d06be0e7402d81c512a6071c2488a8f03060d741af839d00b607142bd89db00aa1cfc1ae835f073a157c25f457b86ba0d7c1ce855f00b22a3c4f088bd12ae11344d688cf01de1cfc25f41c58abe09743b782510af6161c549805501de275c4e797dd1226068c0e289568b2f01640c143ff87fe3cd2183c35d2a0614b418344b593865f64469449183060164013905c87ff0d8c1af84b521322a1a17fc36306ba2a72145c58b0305071e013818305160bfc24883ff14ea165c4dd8591038e219c5f043ff89220bfc1ff965306c60d841e086f88ce319c42b3856313a90ffe0c182ff00b21d841ff449185f2060c013849100b21aec34d80c104e61bdc90246bb85fe060c02c83ff85160ffa248c18300b20bfc14586d485ff009c17f818300b21ac406142ff85fe1aec248818300b2009c4e380c48dcb0d741af839d00b6166a35dc1830d2b009c328c05901810a2e0c1835d06be1aec34a8299051642b402c94550ca212341a746bb8306016434e86cf04e6230a342cadb0305159633a8a5d26fa1bba1dac1172e110d0614f8350860f05c475042eb93c627444ac96b912290ba61dc83b1076a1322139c36306c21b920bfc669056e05fc355424d8cd20adc13986aa84534b0c42b955484271b6ca36824d05d5060e4c3898f0306240c06682e91322084c39f876f0ece1d6c4b68993132a1afc1148589044f0acc18382271269084e0c1890305d226441e08a7500aa264c109896d0e8a26545e086870de50ba63b4947e8567015439f866906c60d741b0888f106e0acc4c1868b085a213423b85bd0dd9089e18a86bf00aa1cfc1b0835f28de089c38f4229862a1afc15b80550e7e1a8c1b0835f13122e74335886f1086223483f946f0e3e24d4113c4a10be610fc1148985094e23aa109c76706c60d7c84e825b09be2f8c389863c8307060c4c882e9045a0d042b289930ece29d4113896d09be0bdc38980f10425089e3a28233132a089c49a4565830626444c4836106be015439f876f0eb652444b6899510de08cc421888d126a51bc68784a1131610fcaef940886831a144c980550cd21cfc3b7875b12da265411982350d7e0c5449a891d1a1e17644c585c50aca2524a4785092e4621bcad1888d0b4e1c7a174c18313220ae4014801d004e0ba4342899300aa1dbc3ad896d132a0d0452986f3098f0d741b0868b132d0d0618a86bf00aa1cfc334836306ba0d043f787ed10e620dc35584c70dde157c4c185bd10991a161e083a90ece1a142ea86bb14ea2f044ca874512da097417c942f28f50ba60c1899113121c0417486b113250ba615c80550e7e1dbc3ad949112da265443c831505d11c060c189910de7260c159c449089e2b0a0c1c36106be1da4159805513261d8c80e88b10522446c0c144b186c60d7c25846e584d21a2433246d5876a271c18d46bb86c60d742ea85308cd719ac2b086aa8d630d741b089208d2b1a1c5e0417392aa05cc4e6457986c60d7c2bc85548d1f277c33dc5fb13a519c64e68565139119b61ae835f0af60e72331c35d06be18bc1ce460f9222158448545f186ba0d84347842c8b8b064c29445c181e237a22cac0f11aa1164e1dd83b907520d8c1b083b1004e040c89882e10a0a19922c1c2f50b05163601792748b070eec1d485ed050115e61dd8023003a0ec4013835f036a58fc30b452986c60d74454450786c60d8413496fe8a0b1a6c34e877289c309044d444b593b6274c2b089ca89673bbc1068dcc896306b42c185588637269418d8998886f1dac3ae83ff876a0d3e45a834f13490ed61dc836107620d7c21f911b01be133a1a7c44d137d0c6e22588b4861f2e744c543078bf64d0a180c9e10c1e273a05cc0b900aa25fa077c05501de2792174c7f106810b9e1b1835d0cce19c433485311399088e14c822285c70cccbe942df8212297a16ac1fb28b509361268bd281fb1a7407e42d3879e52ca168c0452fd10aee1ed959684a31dbc12842ad805e0daa122c51f27c908a61228228852b0f1c98241d1843a0742027c3e9009d0156371805485132f2c44b4253aca61ac2044c0892acd092e1ef91fe84871194a7d4049875a0ed200dc0490035088e148966684271dbc9d741d3875a4a7a0bac39b255d05be08592bc826b0f14ba2411b89aa1fca065c3572bc1015606580551376097408d80cb14ea05d402a89bb1542096486482bf05520a3c19497d3026a182c0b789be826b29d40ba8055154226ec065832921920a3cbe982bf0552046c12c836306be157409a816f921224e42b289b28237032c53a817500aa2a844dd802704a60bd41778b0e80ab092c07780cb0236015445f822304ba074c092804702a2237c10983250cda05bc14780f10441084e00e83b114c1074e17a815111bd015611180cb00aa007408d81250762032c111825d0426298209ac2df1281046e11180cb0486074c12e8c4905e2096410982f5023604d414441d38486088c0ba80cb01de278c45f88f704ba0c9c1a8829503a64dea14ac13f09b9090e1118175019603bc12189e3117e23dc193825d1526052c0e9c4b7089a26ba0b7c0ef0196)))) (q (q (ReplayFast.packedGroup 6 0x8e43e386f390364ca477f46ef8046011c39f893105de0baa347c02306ba35b4342c093110d19ee011835d06be4ca41fb83d31ef919c601180470eba097419b85bd07760d741d8835f1ef218ec7c28f450c420f4c103944707ed183e25f89528be31b94066452980460d7474b8029019a016c82c41cb819a00a40f581cb0566114402d84a7832e008c1ae960d120a2292228c0231289089e1e0822685d314d4066867100b6183a159c023008e0eec1d4835d0bde17ac89186250c5e1bd45d68cb0839707ac0668023008e0eec1d481cb05660bfc0e542b38cc617b2113c023008e0d8c1ae836118ee1be20e5c1eb0566072c0dd80292829072e0f5830f044e0acc2948023008e1cfc4ed81cb12a50ace0f582b305d20c3e066805b0b0e0a02174c0cd00b6243a159c2b303d60334011804707760ea41ae82e90bda243c2c78caf19621bd217fc0230e12011a174c0cd0046198c02342b383d603340118047044e198c011804707760ea4a2c42278abe07ac066805b050103364c78023008e11444c7836306be0acc84e82e90abe0c3c06685d505fd0336159898f03760ba42af836306be42741878991094e26540668023008e1cfc4c986bf130e1dbc113896c8b2f008c023868d03220d12159c59705d2157c4c78023008e1cfc1af890313222dc42b3898b1312343c56f9417126a26542f98625063e0bfc4c986bf05662ea22cbc98f0046011c228c769130d0c6e0118b74862b19a401180470e7e0adc3558871106e0d4c0bf86f108ba5592174c2e90b2e17c4011835d06c20d7c21f845106360d841af843f130a263c01180470c52212c1fb8315102511464c78023008e261c3b387690eb6114218ac02306ba263c023862f1e0e226c39f8353130e1d9c3b4875b0ede264c4c8899512da19a4251831526de4e2a2f8c2e900460d741b0835f1f0657747b9459785d211dc26c898689c308cc4be44518ede008c023873f08a1129e4c78023094e011a174c98f0046011c17484a78eb6261a174c4a1131e008c023873f05d21d9c3b4876f08a326544c9899112da10de33485f0869f221cb02431babbe3de2145c023008e0d7431a862d1f3d0906011804706ba398c3148e66838f008c023835d1e8a18a47a44183821e2a7a077c68f127d02e637b912c80ab09044ed40238b2e01540e3828b0172060c3bb84e10d0a0d3c35683a9077603bc2f3850506c20d7c66d912d0e4e10fc18d81c700aa02e4342834f0d5a0d84145818307520eec28283b906ba008c1d8913b0859060e25384e10d0a071c02a80b9069e1ab435183a9077603bc14585e706ba0d841d8835f0eae19ec208842d09aa060c627857f0c2e212c21b83f5102a204c40b87f70f2a20341b484510002020c70084331c2d10de1af84368cf7165c14588b9051626742258700894f0a2c4dd86ef0d0a071c02a80b9069e1ab4145835d06c20d7c253843f09aa10b44ce44a780aa129c0c1805912e2055445944a7838e015405c834f0eae0ee41d88125085e134c270868507520eec077828b0bce0d7c0c18c4f0afe016430b86f3094e3ee47f58fcf1c2e19ec9ca46f380aa26040aa88be8ddf1bbc3798701838e015405c84e107520eec077828b0bce0d841af84170e0210fc26a8c4f1f663f1c9a48e108e030a2c4d446f3882204942708685038e015405c834f0d5a0ea41dd80ef0516179c28283b906c60d840138777092a416c082841719d23a14896872702563f72377c28b0306016422588b889c3165c14581c70d0a015405c834f0d5a14141ae836107620d7c270843f22360a6406f912d0e4e445c21686ef10ea02646a2841713391bbe077828b038e26f41b0835f0d0a015405c834f09c2446c1dd86ad0a0a0a64896843f0e4e0ec41ae80df222e10b41d485e728f601dcac746ed847e463a270c4e1051601544bd44e1851622e41a7828b1352055c22589bb09c2091c4ce46d587a64f1a1a7c28b038e015405c834f0ee51aee7df8e1b1fce5d1c7ea44e191b20a2e342828b0b22060a145c35d06be060c1ce828b038e015405c86350c5e1382145c28b0306009c94145f1856e1aac445946e8af70fdc67793528517060c02c81c700aa02e4317863506ba0d84013828b085a486c270c11d28f50a2e0c1835f00b2071c02a80b90c6a18bc078862906c20a2c3ba84d5087e138435d86d50af600e42f88faa8dab17c470646bb8be23f422bdd2b506be15ec2f8c2250966250445389368af744847d544e1838e015405c862f0c6a03c4208862906be212c1fa95131026000440084e12e420004779971b1e6513861af8dcb241a374221bcfcf1f524ff4705428b838e015405c862f0c6a0ee41d4875b0936047ca3d40ef8d0a03bc2c3818281df1a14077828b069f071c02a80b903061dec4ed8059119e1382077c685038e015405c828b0ee501561a785f100aa060c0778059086d12461dd836305de09fc539434f838e03bc0c18491004e15ec32883a90776071c248834f0d16179c077857b0be2015417a86bb04ae0924b3a46bb80520bd40cd811d165e248a1a7c1c7092203bc2f880550d761dc434e83b907520d741b0835f085a126c05d83c1225a1c9c21f834e8d7703bc24881c707720ea41ae83610d025cbc21645f181de071c4e1457b87720ea40e2c0bf093617c2077c491038e0d841af8a8f0306) (q (ReplayFast.packedGroup 6 0xa4011804706c60d7c312862f0aa9009e02a802700520334011804702e2198c3bd41718052033401180470cc605cc0668059116e275401380550046011c3b988cf089a269a02ac17300aa26cc0b9805513aa00a4011804706ba1ac4891899b0dea1a8422489a680ab00a4011804706ba1a7c89186f4804f008c02380270e1200a2013c0cd0046011c013875d033e015402d8b9680ab009c1d483bb0052008c023875d0bce01540b880cd0962160c109419f804e0ea41dd80290046011c3ae85e700aa05c43af869d019a0ee41b1835d06be32bc0cf84b10aaa1c9489681c7092a3e3c2c184b4833f05cc4ea8023008e1cfc01480270eba01544a892a310e21f3415889d70cd209d20b8c0290b7a05cc0668023008e1cfc1b183610abe14542ba905b13aa275c4a889670d8a1422013c0cd00b200a40118047004e015431781aa80ab0eec1d482ef0bd9009e0148023008e0eec1d48027118606ac31785e70ee2131c0604029819a0154336802306ba01540b9835f0052249c12a81711e7a3cfc1e983f71026200424f83831bb6000404992e91aa105c60b980550046011c0b8876f136505c60b980550052033402d890d12f208cc49e817312f2033402c88b702ae033402c88b7124e095446a807704e205544774029819a016c011835d1e0e00a40f5830f094d01560b980cd00aa12c44e94055833e05cc066824100aa05c44de845082e3067c9838023008e0d8c1b0817104d21be20b8c0550052065c011835d02e23a5a0cfc0550046011c1b1835d06be067c1408a8707fe07146588307137a15542bc872504e507160b989d281734ff475f4055838a07ac011835d06be02e403b81cb1ac20f4c9e281c5017201dc1af802306ba07ac06681cb1ac20f4c02c817300a9072e083910d00e502e6066805901722b120e2c0b9019a009c02c80c1019a0d741af839d004605cc0f581c51ac6016c05c8f73020e01cc3c48801093e37b404b81cb048315d44e941cb805242fa0e2c173038902e605c835d004605cc0e28d6300460d746528269008e0d8c1b086f905f60a0c2c988d9021239720e2c35f00460d747b98047077602640498f3f1bda127c9fe88091f061e74125902b1f11068e43e8d3525d102e62e280cd0dca1a7c02c81a300ee02e41af89db1172236422681511352290447841a383d6008c023835d06be068c6b080b9038a0f547bb84d505f63dd408788d8838b008c1ae835f21be00b413f8eb883470f4c066805902e60fd4409880100ab01541bf40b984d20ee41d48683017207120bfc35d06be008c7bd8047077602640498f471be600e49fe971b1f32092c7d04173849a0a1c12781cb019a008c023873f07760ea41b1835d048205cc496892f056617b42cb86690b0e1a3447c852f03460ae4a47816b20ed05ce1208023008e05cc317831a82e7093c1d483bb050e179c14585070d7a0904177828702e6008c023873f13b627740bf897a85170ea41dd85e70d1a008c02384910a090a1e01180470e120932127c24d05fe084c08381cb0046011c1ae835f049e01dc1268241050e18bc7c28f79289235a2143c213049e0934066802717c20ea41dd85e7098e008c02382f50ef5093e12680cd0046011c01382b300b6540c02c83450d160312126c02306ba05cc783424185d2072c29a80cd0482016c2ec8b768483033402d8b8484271a5406641c787760ea4343868b0bcd06ae1ae835f073a03320b9c0cd06ba0d7c0b996a102e616f40e58023008e1cfc4ed892b0b8a254c0d58b85097d06ae066835d0b1e06aa0cfc05b019902e6011804706ba0d8434380b9085905ce1748173033e008c02381cb0e7e276c49582fd0c1d067e01180470e160ee41b1835d06a60d841d883c10ece1be46588ca52206329c3148cad196a117444e956482e70ba429a80cd0046011c39f85290be2016c2fd824d0516071c175817306020ba414580cd00b605ac2de81cb0046011c39f82b705ce21bc43888430fc2223441b82131216244c47d885f033e0a1c1718ba91229084e01180470e7e068c432853d0a82227c4e7893b124a190c32285a90de2172442994ab246e402c4e8821312c905ce29a82e90a5217c412680cd00b6072c01180470e7e0ee401389cd12222784496850110ca05cc42282fb05ca20dc46d810312d6093c12042eb85d20bac270891085d7008c023873f05d60c064bb8b4312010bae0d28023008e1cfc11982b7121619ac43b885e849b17ec066853505d214a42f8805b0396008c023873f05d6081c180892d123624bc8b6824c860317cc0b5802306ba09543428255269d0bae18a85a705d61c5c1808600862b008c1ae835f07ae0f747b9430180460d7443186f285cf008c023873f06020b9c35542eb8bf60334174805b0396008c023873f00b20c5449882eb130222fc17d815711bd0c562fd853505d214a42f881cb086e0c540118b7a862b08b42f9816b0b7a072c33d88151026434c3ca9649062a0814011835d06be3bf4049902b1b9110de21b8023008e0d747c286351e7d10de2f9802306ba19ec40a90d32c920c5412a8eea862b1afc01180470e7e24b448d8899062a10da2fdc0cd0a6a0ba429485f100b6072c011804706ba09743ae86710c521bbc775833700460d742fd8f890cf6205440d878b0f8e4cb434782388bf70cdc011835d0bf6) (ReplayFast.packedGroup 6 0x3512342c6852f4e1aae3558d3e8d7f024c6ed46b1a7fa3c0a356c33f17111aae9118d488d17024c6e9468781263722342c3d30d1616c4342887d102a204c88f88012f4e4d5420b80010062413c9068ea11a2234cc31183ed241e1a1a34ac41717211a3e8d38e508d170f4c342887d102a204c88f88012f4e4d5420b80010062413c9068d391a523444699930f0d0f504c67c4685af4e3512341d58f054e03acb04467b9dc23abc9878dba8cef4c3c6e7467596420d4419395248ce30fb45e1866da04e0f0a335c6e325ed16761f68f268a8b0194973423f8a8a08fc0bad15d02e915161cd936d06f216741d3842308561514ae146638e26179a322c62703f61bf499a4643a7060fb4579460f8e52137c7d246018d3e1a6c2cf45fba4de125a2f8c61d01165fea0c3d7af01c1007600e81868bdb007454a45c5803a518a2d7c01d17dd06ce00e81b28b2f007452a40e1803a03822c9c01d175d164600e9526834f00740d340d3803a034a2c7c01d2971162e00e9028871300741c44587803a48ba25cc01d0971160e00e8c808aff0074b82457b803a49622bcc01d2a8d15de00e920a8aeb00749d54557803a43e22a0c01d0da114f600e932e8a5300743694515803a4092284c01d203d141e00e90e88a03007480043c3803a0f0a056c01d0159138600e8fee8057007401544c7803a0e6c0f0805f0a3e0de405d90ef275610ac21180e9017a058c0b2855d0b3a167c31e869b0ed61d84a0182a6897f1044a5244b58e521362258c1ff286617ba253c05b1639125e14b92692a49124615080432821123e237969d19cd11463898450891b11bc940448992c22314186445187a65ddc2e896d0886f07fc9f743ff84fe30ea1eec795262d0eee9a484212de10ee620b836687635cac31043a9aca255ccb79411b90fa13ecaf641018236125a07fc5a50b9102ae01c83d907ee4cdc40982070f2a200495f849f024a14d407f81010c3202ac82d43638b4a5cfa1b0d1970b5d0d7e4348812849716c4312824a86bb1034a064353803a0dec1e283f100d20ddc1ba85130912122c9ea4301803a16c41e790290c460fc40338c8106024c742a297ff23e25f14b1741f983f2548a1a2c69f2cc50c6e3948a38862b49a4157430fa622109c08f92d722a504d68768427023e454cbc88134860f4e949a9867723f503be00e83c723be4e74034821b07e25c5481492fb0da2419494a82a1051e0a6c23880ee860300742d883f100d20f2ca8491f884cf0074051802a84cb0994133877c835b06b42bb906485ff47041bb42f589a202fca7442eb8b66481c51942e9a6ba05540a989ec85cf102420592270aad0b8e34591608573047c9888469050d0ace676854728550a66374829908220acc2e583a107460fe48a6847c8567216442d902f103652c423e4299a9d213c4af683fc85173d0c0788de2850f028c93180ff2536053c06a82e501810a06247848d0619091e123828084e709cc140c0931b6109ce74d8271af424ff409281271d3e4c347114269849a5e8474d424f85fa4ee2126c125024e59ca123c0a302223a6cbd081250262339c74f424180720f7c3d28005246506c60d88d271d36026474a8c4f1b620f641fb88151026434c3ca82411c46091c20895eb0af5091e00e84692622048c75183cd00ce429487a82ed0b4a169caab83c31d4a04941f492bf1d31090609391a72556089e74c881f1d49084e8d38e9883633a6c01781b11d4a089c43a80971d4636c41e583d921c207ac8ef84f1274906c674d81b10425089e017806d1d36089c5978c4f2c9e36c2113c02f0b62089c0f590852d35089e00e83cb21be593c1ea8db11d3e118c8144213805e01b41eb932921be20540f596e3165d072e97f97ba838f4f3c711802f26123a74038806d038e07147518875165d071e017841122921ffc3c99309279e3a74711841122923a6c3fc8817270a4e0c74f95151b6107161e594da8363025c6d881b1038a3a5c01783d9270620543c58c69274a4d4427881072d1d07161e294a1038a0dd20d8c0971b620f6420881b726a606c20e2c39b1d32466475041b7805e06c62138e968357446404d419f8cea22120bfc01d036206dc0154173803a45bcbc3873882e34dcc8328aee81df052c15740cd821247a48d3405582124312023c3df28424afc809812f28bd00a69fa877a80475e849a4939501a2008a013c3972799008e18e945e803b009c0668023008e0eec1d4835d06c20d7c11380290ed20e742c585e700aa128421f801d1ef610cc4d4401d80aa008c023802700521da41dd8757076203341ae835f073a15fc30b8353003a10cc7be8f731142277c251956480ab008c023802700521da4066876d00b222e402a824712f6055c46c405580aa008c023802700521da406680591172112c4ce40558046011c01380290ed20eec3ab83b1019a0d741af839d0afe185c1d482270b16179c00e8f7b1f323e847c383dd09aa05fc1fa8f911ad62054409810f0f162004aa8806e803b008c023802700521da41dd8757076203341ae835f073a15fc30b86ad0b16089c34d83b906c200744de80551482446c14c82a1225a1b8437680ef01223df46fa93491f11015601380290046011c3b489a88053009c06681ab0b2226ea013c0cd07760ea41ae835f0052015401381710bce15d41ce4171804e))) (q (ReplayFast.packedGroup 6 0x1f7c1b484110576071467b41b1848e02ac6938135189e02ac018887d102a1fdc1b4841110261f7c1238d47038a0aec6894135826a1aac6a541359a4e21f401888150fee0da42088cfb18f2313a055c2470362093c05581350d624e0c4098795257e01fc15c915717e104d612786870126455c6e9411980ce04d2055c24f06021dac41e80ab19560f34033853d0b4a0fb423182972706205440990d30f2a3e9495f8125220e5ccc245839b277e16648aa40ab8132018c1e680670a7a16dc2d283ed08c60f4c1ab9383102a206c40990d3074a1f1c3ca88011f4a469c95f93bd093e1354092842f0862134c30385f318e23bac71c8f0b03de046419f80ab0b92172c11e86670d8520f62508ea1107a0a5c1cd8c512e6520f69c188130f2a469c95f81250de91dae0338583049e3c1c0338583052e322cb99839b1e691d8e04a8dc886030f34033853d0602093c34383d307ea205486985a5023e4c4421391532d4e07ac8e2430180ce160c127876b00ce160c8ab80931be5093e180824f0ec6563403f82b92f42049cb9d97b28ec700e4b90807f2f42049c15c8e2e849f0c0403385832b16093c75080312b1a0da420897a1024e5184746424f8602093cac68268849f562c3b1803106d613c41b484110072118c14b9311107a56f426a9587049e1b5480e805900ae58a23b1c06700725c843b14301860256342de97711b6120f61f6846322060f34033853d0b72047c8b492988fe3205486987eda2d2573a180c7ed0602024cbd38e1a86030a5c04c830105721fc2180c30101e11fc604987f1270a204c3ef97a7057636b23f9c5b123dd1fc6bd38e168fdb0264033858301e237523dac5b724f91d8e75185831d3d0c062d8862306020fc45e141b1848e1ed40d887630fe6018c3f884270fd920de0f593108fe706c43b18687262248548a9476383621d8c3f8974d22ae3a3c3f7c7ef27051fc603f938310261e548098099110d1d8e0d887630126455c70e4763812637d20d8c5bd0ec6535c0d88ea08ec71d8cac687f08ec716f4ac687628fdb169c1e983f9102a434c065845b2b9d1ed612387f30fda20dc98797a1024a049c88887b4906f00e4b908feb08c65e84092812726163a42417c7e51c491fceb9d82468fe300e4b908ee708c65e840928127261638ca3f7d2ff234d1fb6b9d80931ba91e1601893a48e47118c1f783c28d17024c6d946859a3e18ac9fe93831a3a204c1f687951002483c809849f077a081c29a8fa524821862123c68b0d0a091c378c0392f7e344c378846f2502415a378c0392e42351a307c60f09a51a2e34282471a921a141238cfb012e1e141cd87230d161a1412387ed0de20e6c1e983f9102a025cbf382050fde13646a3891f1a9a117406547ef87a60fe440d8863007e025c1f7846f027e540410392a11a9a20ccb02918b09e214d438b8379106a134a3f6c09707361fb4378d7e70de11fb61e983571a9a52ec68947cf824a546a3c2c68b0d0a091c3c28cf92b1a33fa3c2c685048e1c9e6278d3e8e471a141238d448de3081458b95cb16351a2e34282471a950a66072805e848f1c9c37887cf0d16091c39187850532026477a429980720f4c98783f903de5c8440982990f2a4afc09287e19e723cdc797811708de0fb43948ce724ce134a3c2d7a51c851c8e39386f10f9e1a2c123872307924db41cd93e30f0a0a5c8578c6f0ebd1e1620884f100fe0f4c14b930f07f207bc40a881321a652b43ca85c9020e404c2d2820709a20f243f085090f0a0a1a3f0cc8f0ebd1c8e1e4936d09e25e9404c8e372f4a00e41e9930f07f207bcb90881510260a6486987950b92404c2d282071c92391c3918e40848f5e941238e228d171f3c39387e10d151f9e6e980971de91f861e4839b26da024c9f187e1052e30bc3af47e187364f8c20883d307f2205488f904f1b451f3e37887270fc21f3a3f2d30d1d611f8601c83d307f25c844098795257e049413897cd0fc24c3478147e180725efc71c47cf8f9e1f84ac687e32b1a37223f1c0971dd51f863e88c4f013236ca3e8cdb5012e3aa23e7c7cf26721a1a3e7cdb1189e3a5a3e6cc4f1b611ede6d08c4f1c4d1db67618763989e370a378c7270ec61bc43b687b68f7302647b647b7a7fa5e943da92db257e049404c81110146339c7b447b58132395a3b6cf35052e0e6c3da930f07924db496d92bf20260494103876c8f6b4f8c2088e45234e4a44827476d8eda4c2c3c2d38f2e4d1db66798bf88de31c9c3b1876d2f9a00e49fe97a520ae0494378477d80725e84b9097a5024a3fac9868e908edb00e4bd097212f4a049437947638e4e1d743b1876b8126386a3b1c09307364f8c1e4936d052e30d420883d30846146c1fa8815223e413c1958dac8ebf108c195851a8ebb3c1c6278dd48e7337046278ec08e4f1c0479486d10e4e3a741e4936d09e21ce404c8ef08e730f2401c81ef2e423c9c4198f2d2706205440990d30f2a17248d385a50a1238fa393c6d11d3a563478047238c5232ca368c0392e423f7443e88130f2a469c36892be8e03024c6e746f59c4e4c3475f46f39c624c3477246f1a8863992377c6970d320dfa376c411209d1b4e1f68bcb22051b46bc08e848d0b1a1436886d301323522369c6d324461b9604c8d3e8da702641e995951a4d19ae08384110cd51b4634286c58132) (q (ReplayFast.packedGroup 6 0x4e5436a8125085e14d4020883d040e00e414b97212f4a38e4aa681110146339c8b591cf274e3e6c65683b3077a0a9c1978620811b211cbd382710ff6026415b83c9011a07acb87408d80724c94b9090572f4a0f4c1fa88130f2a200424f85350dea20548699013040e04940468677105e40341b18ef2811b0f4c1fa88131002127c29d869710361e0c3e388150f5e00e482b812f025a09cc27d808d02351bd609286f50222391237ace45221e3cc215bc039264a3c1c43e97a126924e5436a881510360494068831d0d32081c29a853b21a61ebc3e387832e425e9437a82b70da307bc77542b789f6173c2e485a5011a3d24b9f8f42811b06f411e80070ade0adc130808c8cf716c4313922d241e0fb4730427184e219ec6278dcf04e21ac233dc2710e0201b41be83cf012a026413880392e42561433d922902220f4c1fb88130f2a469c71f467b80fe0f4c33d8edd07ee161c40997831c5909c642382712f4e0d941e995770da21f32425c11d04fe015c0644271813200e442393252f4e1fec1e983f520ae5e94b9086d5102a204c09285350fee1e54a769013040e09c48a183ab075a4c2c720973f1c8d211e036837d01292106aff92ce877313e41dc431b87da0c6a3fdc06d06fa157c04a47e1a9e24e1235dd0d3238646f44e2466787da199a342c46d07850d0638981ff0ff65a6c090876504fe571c1868bcd03be0d022fbc3ef2dcd032e1178b48812b04d406580950bee1a146a496e9013621f428f81e107360de401f805f01ca0744208936d07560e9c87390ef0856108c05e80e9017606740f58815223e413c35d929b18151aee14b8c071a2a1aec332926f10d63492342c5f7026a032c04a86851a911d960ff94e48d0b1d949c188410c561d944098795257e0494809820707a62004b9c90e7052e127c29a86190d0a1f8428e869d0146591c82d9517080a3b523f0c1e10fc12106b8b876587a60fd440a87f710821d9404b8cff108e212627883b8908f0784b2847658eca33ea420c3ff1086342a3f0d6790b351d962de874981e234fa35dc81d0f5a206c3e394dd2b3e049410395248bef04d40658d45012b026435d80950eca17dc77a80392f7e16f42f983d31c860fe4b90881b1026208c3ca9013257e081c09287e11e5e5cb439f86e9067e0fb41d6864118321d222fbc0392f7e0f4c1fc88130f2a200480992bf040e049401c972122260a5c9de849f085e14d402085f7187a39040fe827f023a450c1f6941112c20eb48da86208ecb20f43b286ba8f73024c6e3477d81c201023b2c6870da3024c36883d307ea205488f93628da317dc6d146bb8e021ac601c972107a60fdc40987951e4e469c95f866baf0238fa1eec0971b9d0256335809507ba01fc35886bb2f425e94092930d1d191ac6335809507ba48a4bd288408cd7444c04a83dd28025e942fb8e4487bb0f747f083cf00725c847ed85870fde3a0a333c46d0b720f0a1eed4010da102561e983dd012a199c8898e1b0b6248a429291e70cd60b4a333c09507ba199c70d8df1245221f408388150222447c9608daa8ccf500443e8815223e078408e827f0bee558cadd86ed1b59025641e80952f4e03c478343dd81263844a008e0e875303c47c840cb826a1ac41ee80cb0de233ea065c3a91ba6018c01c8f292f7e199c99488151026032c3ca845b257e04949858e428ccf00e44248e8f2f425c84092910f1fd10ea688983a90cce4ca44098795257e049403188150196116c01c930f2f7e4c2c04c8e368ccf199c1d446779cb24c347b5466780725efc2fb8e4687530a5c6e78dd703c20ea22fbc1110abb450ca8b83ab26550ea61e98357297607f408e91432bca558c4b08c2f1b460eac074816325360a9a0edc1db07510f7609a86b10bee352c6a481350d6217dc1e9839f19f607846a6866703ee18c4a1c8c8328ee60040b2855d0b3648143b283f504be0f744094667a61e34f22fbc6770f7217dc35d811d245117de333877d07a60d5c43e88130f2a20046ea806300725e9482b97212026127c74581250bee4a1c98547b98cee02647968dcf00725c849878f5e8cef19dc423884b1fda386c98787b8909748a442480992452374c98797a502223952424ce1d2f4a044474748478cce1df404c8dd5261e5e84bd297811cad1df63be8e1e8ccf146404c884724520f4c1ab887d102a199c424930f022238da424d2290222368a423c51924520f4c1ab887d102a199c347c1111c8d19de7958f2d013248a443e88130f2a044433b868f1bc121162de87269087313c6b548418222390a41ec3c922851daea098d128d87313c6b646b1826a024c3588d4900d20a5c9118097007e131a358c0931a7e04d40498c4f07fe3522355c163231d199e88f9229020e151422f85a509021b8c1694663854a0a7c0a391068c0f480c28d45cb840a2cd2123c3f1079616c4311858b1786091a2cccd07057633da127c0690b06313a123d3970cc504d60558d49048e455c12380ab026a093c69f448ba8a617f2127c5bd10fa205440987f70f2a40b46278cf92f42469c0d8c125049d04d60558247036204d4055824727065e8440a8125024e1fdc127803106d2104491c81c51a250c068888d22849f444468841358156091c09a81b18d56366c8ab8d6a826b091c05581351a4e00c40d88d0b1a0e4e1440a88130fee) (ReplayFast.packedGroup 6 0x4b840968c9f2ddd075ea2b886f26e9034605c90631e560d84038836507a602e48b9802d00c20d5c43e88151036204c40b881d0f161e0c3ca8801101a01bc0eb85f30c6200e49ca9349257e127c132831d0d32034429d82110f7a1fac3cf81bf02a2054c21886a908b20af42b78679083918c6831863083af00b405c887d102a1e2c0379063102620040eb8109012e557c6d6436187a602e48b990631ded01c603880b910fa205440987f7100253b41b087cd0b62189c04b8dc92242483c1f68f028f9b21f440a87f729da3c2443e88150fee53b48cc82b086c302e443e88150fee53b41e98319a2e63baa038c0b906324e3401693e10fce01c218cc3d322e6418cac28f4681ef21f440a87a30f160f4c1ab810d08be1514b678001000a1b549b480f70a6e1b3418c83608da318949f44631812e37520e4c3352f1103ce07992be826b025c67d40b986fa04d405c97290da102e636886311d4202e41e983f510261e540e4888d2e8e4afc8d387cd024a488cba18e30911b223475041c987a60fd440988010f2a206c4118815223e1e2c368863101722224ba3942120264afc8d393bd024a1a641038ea1045a07941cd9157112e043ca2281eb1d3e5d0c61b967d09be38d457486e9254a0724224874a912f3b74ba18e2c911b025c9118dc09113025c6d840b9845a0f4c1fa87d1102602e43ca92bf234e21fe09297431c4d1f369118ee48c631b4401686310f9a222443f8f2891130f4c99180aa8f9b18c401687cd111221fc01692e903e6222e9118f2a911318c43e68f01005a21fe9e4930890b346c430d47e7811a58323e6c6310da21f3404b802d0fce0f4c99147e7805a488c3f38e108f9b18c401683d30f030fd440a878b26123c02318c02d0c621e04919938310261e5495f81252222390a3c0c6310da2025c6e94631852e00b436888590f02455c0f5808d2c1a18c49c188150f1601bc0838c7714911e06368915705611b461be81350da21f341e9802f0f0221fc22893551d5d21fe3c087cd0da23ad40788db32c2659523c0c7810f9a11443fe808d07a62f1c870487989e2467a439c4171bc11e063e687810da20d940468275165e5952432d3551b1120be9aa8d048da31b4443987cd10ca0f4c017882e90ef4d545e34873ac4e1f32438d355075121963e6886508a20f4c0178869a1ba3a8a183c3d310fa204c3ca88012026127c104830690cb0f4c3e681ed21c120be9aa808d178d1f36046882f1a7a219441787cd10d23dbc75b802d07a6488cb6d8f7090d320bc74a886910ca20bc1e9802d2dba21c491193231ec121c61e993231ec521be637930090d3219441791571de921964178eea90bf07c41e9820d185a0fe2423c08d1a7d17d62fa83d307ea204c1ab927b2bf91f363b186d1105e211c77583f100d231b442f802d0f9a455c64d88651eda16c4903846708ca4ba494a81eb2d35219601687e787a65b6a3e6c85f07a61f9c016922321be0fd40f988150f9a3d8a42fcc6d1d42314c42f8eaf084b0e6c212485f87a60fd440a878b24463ad4b099444908f20bc368876307a6376c6d98de5005a437c0f581f3052a379a417c6d107a645cc368882f108e3a5a212c3c507e201a41ba8377084a142c9c94847a93e211a42cc02d25d1211e7509157011a0f4c91183f5102a1e2c42380012bfa216476f885d965e511242cc1f126be511476e8857a82638b2423d0dd26123b7a417c08d22551fee0468cfa8fdf02346a447ed811a351a3eac08d1a4d1f363c593088f7316c455e476380fe1c06046809a8deb0f4c0f890da8da30df409a46b189e20de228dc3ab08d6146c9b6468b87a619de0f896f689df469c71c44c3abfa3bca080c4d502010ea61d48e10886b18241e140ff89e203fa1b1c45d284e4e121afc17f09850cbe2de855f2e7e1694368900c862316dc277430f9b8e0ba60788eea856f13f4a774275a68e379a134c3d307ee204c400881b0f061f1c40a87af03de09d2130d139078504be1af93848157025c707408d811a32ac046812f22220494ba680ab07a609841fa88130f2a4afc35f426184c202340979111024a02ac1e691432f425634345426184d202ac77b412f8132024c0558dc7013202ac3f78e36815702340979111024a0f4c1fb88130f2a4afcba680ab0d0d04be04683cd22860f4c1fb88131002206c3c187c7102a1ebc1be808d0156098498881eb00da04d40498dc922a613c40978db084e343b402c830e815702341e691430155098604683cd052e09a40338039261e5c84130887d102a204c8698795234e30f47238e410a7a0fb433384630b4a1fb2130c7ef1c8902ae04680ab04d25dc413040ab82d60df403683d32aee02aa134d73b011909861348db083f3160c7b3408d84c209c404681f88563025c6e441f983f21d8a130c09304c202346e74261811a09c4130883d0d0d09ceaac8e3884c302343dc809304e60474130427589f604ba130c7fb04e2023442397a70d0e13440f583d307ea204c3ef880110361e0c3e388150f5e447c14b83c9037a04bc11e84f109f60cdc43091452f6230d402c805b0822108c4fe904f0c7636b489c85091c2e136422e82e916d904be1e981bd0ad6001c2b7823d046e1a5c29d82610cde0ac413a83110f961f5401d8435070104b6b628ef2811b1ac41388847011a00e499297a12692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c67d80b92b0a011c046824d1a7e0fbc03480b9025a0f4c1fa88131002206c431881500460a5c023808d06ae09a46088d5f055614e490c8d15085e11bc09f84d3240e1c5c2d285fc84d3011c04682691a990aae1e3911f0a8a413c2d28411240e4b1c8a24269817204b41e983f5103606f440988010f06205488f8047011a14e490c856d08920996827876a849b071c05c812d07a60fd440987df1002206c3e380230b7a011c046845d086617d4ba395fd16da0dfc2548c23184a357c6868033001600f401d81250a6e0c840de87e10422081c04883b302563b5469142118d8e08ec3ed888f0efe0cf438f420f804616c40968047017202341e9845d270a561440d881319fe1f1c3ef8097007e35440de81d783ae18940688d6e83af0fc4adf8237040e1f3c80141bf973e016c580412d804604b4023808d037e35120e3c0470fd906fe0df83fd10261e548d380392bfa0f2c023808d1a8e161c68941bf808e02e404683fd10262004097d4291a9904b6011816d008e02e4046958507fa204c3ef812d00d206fc2d883f1038e481c0978d572e3e11a46ac82bb1a2904be0df8069011a011c05c958507fa204c3ef81c710361f1c14b81bd025e075c6c48bc7046e08f4103833f0f7236420ebc5b12e3e3074b77412f817206f40df85b107e201a404680472b0a0ff440987df038e481c22d880110361f1c1e984a108660aec097837f0952049429a87172a4a185c1038625046e13745e387111a25071e2d880691aca0f2c29e858b1ace11a415d8d16837f01a405c9585052e011c2af808d06fa06fc6ab8c111abe354429c96c51ab20fbc23192070b664c042aa92fd1df618fc9ef978e837f02e41fe881b0f06011c04681bf038e3514034829703ae309cb7741d7837a01a414b95f509e24efc6a383ef08c6481c6079300838f02e4023808d2d8a35320dfc0b92b0a011c423412f96da428c1fe412d808e1fea068d5bf2a95008e01180d080e30fb426983bd0c41008e03880470172023443e84fb1036204c3c18801025e06fc116812d004506fe023808d017209a469e41b7812e3432096c87d1026200440d8863102a434c1e985392852169c992811b2cca5b54bac85fd007a1b9c18f87212076083a038c047011a01c40968d8d008e023404b8d0b011a011c05c887d102a204c3fb879529da469c6b5955f1a4104b605c812d017213ec43e881b0f0604bc4098801045a011c046802382da4d2424f86990a763024011416d808e023409a412f837e1aa42b7412d90fa206c3c18863102a434c40984fb07a614e4b6285a7264a5994bac91890bfa5c0c35386a50d920c7c9c48720823721f440988011036218c1e985390b4e4c9490c85fd09465c0a038c047011a01c469e40d1808e027e0468d4a80e3011c0468d4b017206f443e84fb03de046c40a881b21a61ebc3e387830b92001c11e856f0b5619bc15586a71109011e023806107a60d5c03880d1025a027c0b68627036e071cbd1810d08be04bc75f9383078e2054803878b03d601ca0e3c1b700e2027c0b686270b6204b402393832e8e204c7178795241e4afc1d99280836f01c404f816d0c4e16c4321812c813f02e409680d12706204c400849f0a7614dc3ca9013257e0c7440a911f233201c411683d306ae08443dd809f16321514aa186c10fb5027e09680d12706204c40a911f0f16027c0db8477008e01841e98357021e51140a8845b08de0e9424085c31c61054640093bd085e1e5495f812507da183a04fc151013d06de05c812d2332034402383d31dd25d1c58c97a11dce123471940d1808e3a74096804701a105b602380b9025a46647524151ae8e04b60388047111101c605c812d0b7a01c402383d302da05442f985b1297e03dc7118e9f1d2e0f1c2844151817201c402383d31d4a0544992416d80e20f4cafe815180024c8a096c0471d2a01c402386f51d4501c60238e9d008e01c4068c87d10261e5412692be813f011c74f4071808e01c404f8e9d0796011c43e88130fbe0344034858b0b0611a474f80470576388a068c0471b61027e03880470172027c7708dbb26524c94b62881500023b743c5806f0212215a04fc04710fa20543c58db100d2314414b81c72dde3a5a038c0471d2a01c40238e9d008e3a8c05c887d102a1e2c023855f07a6586c0f890dd00e6000408395fd1b623a7c74b81b700d2454c23183c52e3e1ed424e4071808e3a54023887d102a1e2c0388ee91dc21db4aaf935f1c6501c605c804707a64c940008868808f0f4c0169323017203440238071013e16c431383dd2e8e4e0c409859d241d027e1ee91991e5901c602383d322e63bc2023c07101a202e40968b5107a645cc016806106ae075c01c9199191a48cc9749383102a204c40e878b0f2a20040379013257e508424f93bd063a05440a986970a7610c410880470f7a06fc35482bd013e05b20ebc3c7005a0f4c97483f5102a206c3c5878300de041c0eb80971bad090e38983c70c660d3416a93750a0a4c020ebc5392d8a025c8e586a71bb21c1c9708dd0825b0344038812d07a645cc85e85830b620f1c14b802d10fa437c40a81eb0f165c1c03784dd0e265a6c38881070212090c290850f093630fc1d985ae825b01c406883c701720a5c1e99173005a157c43e90df102a07ac3c5806f0e26041c85e81d70c7e) (q (ReplayFast.packedGroup 6 0x1ff4794400b807602341e9800b07521ff425290da80170df41ce800b01ce3c22005c08d013604bc775803f004600ec43e9101102620041f88297011a0f4c3c080b90002039407486d50a6a002c653926f241a015cc028f8d20a249a2005c3d3007621f440988010dde20743d6810f01ee4fcc6388e390016044c099d2d11e0504be01d802f00460f4c57194e326a6041c08dc4f1082250fa073c03b0ffa3cb205ccf01012b00ec01180f704e500ee01d808d0de100f68888d1280770254011808d026602e401d84931a1100ee04681bf017234341079329102e2034409880110361e0c43188150b4e2ff45ff8133012a0f4c29c9759264a48642fe831f001e00f401d970308621b2408d84f109e613dc9df812f01cd046e2b484e3025d02e604b8701004604cc04a84930172083c2d3808d037e16f4099809507a618ec994881b1026218c400831d1ab614e408d92190bfa3564217871708c60fbc26484d527be3bec3538bf522a50c7605c820f011a4ca440d881521a6025409991530b4e13c42e48d490f06218cbac822f2be9083e099808d1a9602548fa80228267023467d808d108a04cc04b808d1086083c0118519063a0252107c08d037e083c6a443218e265262099c08d19f604cc2de808d0e4d04ce0468cfb0266025c190433b885249b205cc1bf01710c8604a808d1086008c2af839f063b0a5c1a04133837e025404683d3063a16f419e832109aa0cec1be839d0c6e0cf404b813301e235bc353833f177241145c1433d9a12313c6b44321863a023404a8463037e0f4c43e881b1026218c4008321067733fc68691c727350c862de83d307de1b0c29c85a70916486218ec7ef06fa0e7404681bf012a008c1e9831d1a1633fc68693290a724c9440980330002200488093532432104422492fd21ae026c5da81f714850c760468095004601a442183ef2a2a0f2c068824c857b04840ed41c79506545c19583d0837f071c01c8095011a06fcbd09721024a049c8888d1c837f02340e397a1024a049c0df41c7811a071c67d42b5a82a048413f95ba838f025c0e342ab884e45ec979933c838f023467d8023012a071c1e2837b07e201a4046829722a6048454184270a261714607866484ef109c2e294968423016451f41c7811a1d2404a8023011a0f2c0e3807f04220e7c8ee809a8423157c0e38039012a0f2c14b8023011a0df4b9082110c4e48b48ee93710a46144437d8265183a45ec1dd940c84cb160c1ce898c84231d8c0e3c09507960a5c011808d07a6071c313922d23ba4dc427885230a221becaa08c0119fe50348bd83fd102a204cabd87f7100200041b3838108225bc20e3c023012a02340e3821107a60fdc40987df0b32008c04a83cb0b16119c126c713024207fc13f821586160c3419182dc84230f2c23481152222162c06ad29b029e0354aac41c78796118c2c5809a812b02346a2809500720234bd290572e4204946a381bfae86344a04fd6512a2e0cac9244095811a33ec0468d45037e0df40468095038e083c0468357013e35340bd876a838f02341be8095038e083eb648d4c838f0f4c1fa8815223e008c0468d4d264a00049aa8d3f041e479a0dfc37d012a06fc0e38097011a027c69e83d307ea17cc40988010dde206c411808d1a8e302400586a72ba1071e04b81bf07a60df404a83f5102620043778023011a0d5c69e83f5102a206c3e384a1223e352c604876b0216117c2a29639090216a42d585c31a9e0704394904f0be605ac20c84130f0e20ec3e5888f04ee1c7413f8b5d16c22d8c02c8769142e113c5b241bf87e20f4c1fa8815223e01a401185b1037e481c8f3852508b6104423e86e303fe542a0dfc08d1a7e0df404a855f073a0f4c1fa88150fee008c01f9101038e13642af839d1742189486b81ff04fe2e8ca088695082228cc1b385590ac2159c0df41c787a60fd440a911f011a071c107c41104c9071e20b8b91172a189426f41c183820cec11e416d83fe1b42099c59519f904b61e586250fe5002e1e983f7102e203440987df10361f1c22e8b6d2bfa10cc005803d00764cec3f083210d8e1c7c44888930f3e1efc0e086a9042a08ec15a845681a316d4342404782fe58fa011c023008e1f5205cc08d1a99008e1e9802307ea204c06880b90b62189c0969747241e0fb40e340b981720f4c1fa8813100204b4a14808d008e3532073c83b08221dfc0738458825f1aa43529016825b05b4068c08d2e2e04bc05c812d07a60fd440a958500460a5c023808d06ae034467e8d51182242f41f883c702660aac2c38d14826716c41be90bd240e116c1e3808d008e304405c83d307ea204c3ef880108ee0a5c2af8d5909b21f0415d837f0952345429a871708e211cc30b843f252a18945ea97630ac22f62068c12f01720f4c1fa881b0f8e56140118047011a06f409980d1041e35bc6b387b9040e56fc11b4133825a0f4c1fa812f102a008c14b8047011a0d5c0998cfb078e161c1f680691a26303c1554133808e02346a380b9025a0f4c1fa881b0f8e06f4011812f0b6217cc40987df100216f4023808d08ba10ccafe8b6d05760dfc2548033001600f401d8125026614d434b85370e2e1f841268211040e1884134c3b31da908466048210849b17cc67b8c032006081c108412f81720f4c1fa88131002011c046812f011a) (ReplayFast.packedGroup 6 0x43c08d40fd8112002c2de830e80a7008c0738089001616f4046837d00a6124c28f839b06f210ac9b683af074e07843008c6d04fe5c2c923819901d203ac05880bb098e588c0b1809b068246a4153926f092e1cc4bc4886b09b2585477d86b704e5014e005803b011a4f849a8805300e5039e3b180e7011242f401d802301fa043c084811b2abe38da08dcc6d00aa326408d8de081fb008c0738311011200ec1e983f926422054000878b00e607ac09980e901d605d407e8ef482eb008c13f9411011231b46378ef91b8e17ec261413380460224005955900760f4c7788b191c6d039e0ba80390112068c7a297a101ce04ccb908125024e041c00c8f4319ce392a0d1c089001600ec1e9961b1de905d6044800b0b7a00ec1e980952c36376c01f81338112002c1e9803b2c36324c85e8c6d0046039c08781091e8245d472540e780160f4c01d961b011a014cb7b40959e8a03c46f24089811a5c5c011808907a600ec00581f121b6025424992e90cee0004083810902e9025601d800b03e2589c1e98095020e042486e80011b9238e4afe813281130254073803b001607c4b13810901123ca412e8f048113002c01d81f110fa205486980e7012a022401c86d510361f1cbd08153047a158c2e786e30b92169429a9395040e5c8442f8109052e041c2de8023034606fc1bd84272abe2a0ca7e8e41187a5e3472341bf9e4e5cfc79641a390261e54005803b03e2589c0df83828113022401d8109052e041c0d1425daabe390a0d1c03b001607c4011887d25d2205400090d302ea0dec1e29153084e557c27885130b9e1b8c61e917b093905d671f8dcf2bfa4b44793411b807e027e051962306810226011803b001607c4b13809f0a6a042414b8107070638e413f9111014611a494d80db26b2372463b8b670111039e01d86f50015027e01d83d303450256005868b0075002e01d8023052e039c00581d9012a046c055809e82370254005809700460764073803b04ca375465f851f02e90256073803b0016025c05c400b81ce008c01d825d0016124c183810702363d1c13a802f26060254b2a411b80460974005849302350c1e011800b04ba124c073837f1e0d002e12e80230622039c005811b04ea46647b6425d81ce002c2f9829700460df412e830703c2147c9b683af098e09fc923430781ce00ec13284ed04ca041c073800b0be618ec011803b07a60df429c93250002437c0f58a431766016c02c965684cb039c00580fd1e6909760738f0701ce00ec1bf811b021e3d8a08dc0e700164c3c3ae40e7852e046c073802329be47d40fb81d900760df4228871304fe0484132830d073a32c412e8a368237008c1ff811b020e002c01180e723ea0f2c2f98297007611440ff87131e0a31dc52496c50c7e4b84781411b80460ffc00580e706fe03f401191f51e09039e18380e702350e060f0876482370e0408d803b0707043c780411b807600bc083802307a64d4c08d94e28703002c07e8f0506ff2b8c01d435780024d5207ec03b264a4ca400092f881ef18bc21b40ab83b20ad204fc10f2a7233ac04f400b852e002c0558f3b0016008c0ec80fd01ee0ad6213815183ea0ad207ec00b052e02ac79580f700160a5c055809700760f4c99183f50002204c4008383070214d42178dd52e42090414b800b0156008c0ec96510a4e144c0388e8b19e20d02038c795257e0494809820700e203f40a840f7801600ec04b8297015602e66348f068157008c0ec80ab04fe4932055c02301ee02ac1ab80b9196a09921abc0f7015600ec1ab810f1f250d5e01d802303b259ecb2840ab804607dc2d8862728ae189c011810700760df408780ab2d460df4011862700760d5cb94836183ee25840ec965104fe0d82055c10703ee0764b51965104fe258405583618a4650441ce86b902e109960fb871304fe0484186825d149103de07b803b15c63c2207bc0230076189c07b94df07964774278836115c600e41be972104ca3c0a1b0c097007648ac6e440f7807603dc57183578072189c2d8972106ae190c7c643578076090401c8627004616c49c1972120ae204c092867b04d309a490740f7812e373c04b803b0ffa3722005c0f700160c1c79d40f7801603dc0118311884e55d487640f7852e002c183802300760f4c07b851f0736078487383790c0209fc8d4819d065607aca9c96f681ef002c183803b2d5a002c183803b00460f4c43e881510261e2c400806f00020e0c29a80f70a26059418840f7852e008c07b8c8b06830cac8d4951681ef00ec79a8f2b01ee391219ed1e70856108c90983c70a4a12c218ec32b23510c1e107802284e72a04533420f8a4a04be8f5805b0ec9002e097827300160c1c18e820f1ee2008c873803b005e0a5c64e9233038e395a18ec75d060f02e4139c273025f04bc7834273807604bc07882731ec6532c6f342738016083c097803b005e0f4c438420f8abe00ec017802302d60c1a097c00b01cf0ffc011400b81ce3c1c073812f001506fe95f8125222213ba097c0231e1207fc38983cb273209fc090848881cf002c05c808d28f502e6228803a812b07acb7c400b801602e47828f0100725c84bd2938320ae2054409881d024a1e2c3ca87ad2026025472597431e85025601d9445021e08c49eb8094817300ec3fe812f1e55002e0058f050076))) (q (ReplayFast.packedGroup 6 0x22424585b107b2129c1e587130bce13c425890e11df912c66b080312d29129e1ec848b096112269119535094e122468044a78912129c6b944b1894a42a4253d7cd1ac112966b990e11ee9128e66097a51885127e27e93a485ab0b5424bd7a70135122e1df8d4088fb3d34bd28e4c85ab022404c82d516a23c3423e848b005a5acc9e98dca891736dc71497a51d9111f66808d192f4a35ca16ac0990112044c05193591e1a2d4404482d508fa12246db8ec929963ae2244c02d1b963c3ca648efc88fb11f469642d583f62d4431380890b620f1c8e6850905aa4e7435c84d90dc612242458ec91d96043c1b1448b805a3c3c788810f11a11226b658d7688fb34046bb8c6b1ac111d693594d488e7104427897b688b344349124451abae0a9a218cd311cde33e220ed0650c31103682683fbad5e07a4148844087a3022478643bf83da3bb21d4c12d2e0e13c40f5858c870b205488f966086234634054802a852b13f42c641a7834e07a2132c2070c4108e60ff94fe82671bf423a40fd879611a42c54089af4e08e407e86270b6254d4b51808881fb03f411c85b10c4e54d4044855f03f60a540058133070a1e243c6879510021fe418882390b62189ca9a808903f60a541ef8039257e404c092820715a209941f6846f10b1099601c800b077646b4132438586c23aec9ad8ed086c300b49848f1a826708e42d886272a6a02242af81fb052a002c0998311812e0ea2099c0890abe0a5411c83c10c4e002c2d8807f07be00e409983d1005a4c243c4879510024afc8098361024a081c1f6952d15a2186c29a8385085e132c1df83ab08d60c42099c00b1da204cc73a43d191023aea1ddd2351f850ea668188811bd908e6bd3823901f90e0e01895ad1a350c46333909723b50c3e0498dcc851301b404d423980da026c11c82890796162c234800b086649e471e4289879616c4034853d051109a6036824f0135099691a8f828473022491183ba82eb199c3384133805a48ca044c00b1e36002c11c808902ea04cc132922d04d20c441c1830f0f1220049de84331e390e0e71597571da50c4691686270b62002c1f6831111da0c3e01696cf1c7909a60ba83c70b0e08e4044813304ca48b4134428980163c72134d3fd0c4e00e41ef85b100163b4c016810f261240443c4812504d105d60ba830f01120a2431385b107061e5490792bf07660fb40928ed506c10e0e3c4935a82eb002c0ba97a71b050d8601c800b246a469c73b4175861e022400580991ac6189c2d883610fea53b40ba8d2e86c300e40058795241e48d41f68d8082eb002c04c8d6300720f7c1be81d906c2594408984f11a36469c3d28797000a4aea044c1750782002c1be830f03f602246e6430f847209960058eee82eb16f40ba800b0751092e27e94f28473002c78d800b1e3e5e9c11c840d07a203f41e385b100160e9474d92250f121e3c400902f22423c741f6824b0b0e483cbb18e3d04ca043422f85d9097e11fa132c00b1d363c940de82648513002c77f4239801637341be800b0b7a05d41c1840d00a60e941e383f10b620a242f387091e3600fc11c8f24851330e401f83c70b1601a428783fb05120c3a206c5bd077605d21fdc3c70b620fc42c58c39178628e436c92c7252e11d211cc10f288a1e443c787c70f560cfc11c925f02b50e0e1c1800b1e3d0e0e0058dcd07a218942de817500160e0c1d28f1b0c4a3c941f885b100d2481c22d8625078e137cbb186a7166e17641fd91448707002c1c143d18b7a05d41e0800b07a20eea1fdc41127cd0f4663f833c8777002c78d83a9a4e23bfa1d2c1ed1d350e0e0d18e9a827304e409e980122fa2d9ca7f41a383da485c91281bd1f16068c3c8437f9c0e53cc6f6431180163a6a178c2f1064a5044110430f881a00aa183c0a5014611d2158c059144d099e0358266855f1d4499942658d4e129c56c425daed2186a11ec07122dd06fe03592970785068e3e3954a80370594034801b2c4606642c780b3016e21020bac13300163c82099d7a701fb002c6a140ef87e201a43088173066a06aa046c58b0bda288a044d7150d3e03ba038c29b20ca1f4a029c5b103fe5a5a01dc06b01460f040fa827f0682588c289933e804706cc157400b8046014c03896e900e2014c1e0803b001621d401181d9011a07d4b28827f0a1a1474a088089020e043cb79965712c203a407e8a8318ee046e37f8665054e0b6418540fd820e2c7c6538af705ae195a044c02300a607640fa80712ca2143413f83c10076002c43a83d301120484541965701ca0fec40e87ad02be0cdc63b86ff06190226011807100a607640fa965109e200ec0058875012e0f4c07e8dc92706204c3ca8089202503f61fd8815223e434c780963b0dd2430a044c2072cfa3c2a038c0fd0112014c1e0802303b20df40fa9651282a0ad4289972b00e200ec0118f29190e09041a08e4280e3008c02981d92ca2144c29382b500720f0443e97a123324d24b908813024e10bc08d8071191e0d04723411b990a0d0472040fd8112008c02981d9056a594428983c1012e002c01d83d3185e373c1a08b191b45039e0fa96828113022401d800b00a621d401181d90b7a07d4b28941502ca5e8442681272a2e38e2044c03b0016014c43a82b080a70234b8b802301ce022401d805301fa124c28f936d075e) (q (ReplayFast.packedGroup 6 0xf1ca50838b021610446698d3283af0fc42d884f31d2d06fe0448e99034702040498081037e068c0eb8247103e025c0348459005a093c27e8e5502124f3c3c5882b102a3d849c281f8849f48aca7780550212160c729424783ae02040d181bf08b2091a125c38b0961091e0168297012e01a4123858307163d048869308848f0a5c2588f431c9658d49c2410d88be043496441d78346207c0df808100d2091c0eb8583049655f46c5424b8062092a0ebc2470062068c40f81bf049e075c6c58d9307aa53bc1fa84f1102a04b409087130fee1374afb8368849f00c440f8477049755f4834882a848f068c40f82970102025c0348247071635a46a883fd10361f1c0de95bf0496552c15b424783460a5c2588d3e83af53b43fc95f31a8d068e040808903ae068c1278f0f03ae00c4be381d7006202040df80891a32091c12782d51ae5091e01882971aea0f54abb8d77048e4d546b941d78102025c0df80690112350401681a308b2160c14b8f3d192a3d3402a92fb261252943c99778834702240408d41034648943c58815270a3c420dfc081012e022407e81bf0062075c1c1881f04ca0d845e393a30f1a1fe48e98f2884cb03f46a2803104c90e0e07e809709160e0ca8f8f0e870703f40188d7304cb5a0441541d7837e00c404080fd03ae207cabe826507063f6cbc98d8a870700c4be3881f0062543c6c94265903e025c6ad97c71ec1075e04080fd037e075c13281ed01120d941b08faf07aa12921b0c0312f8d099604080fd037e02240188d752a1e35ca0ebc089012e00c47a6959b26a906fe0408097011216c40df8509027e0f1ca92820703ae207c782824b9dd640d469f41d78b6214241e38efc837f020407e80ed052e00fc04b83f10b6206fc40f953f09e6075c6b484e304ca3e3a0ebc0fd0496075c912878b102a4e1478141d781fa092c0de85b11aca359c1ea845d270a206c40987c70fbe075a125cf431e8209946a841bf81fa025c1f880890b62092c0df92231ac23ddc1328f74837f0a5c7a88cc51aee3ec47db8f7903da043c22e83c7037e12fc9b3424b834611640d181bd01fa0a5c04b83f100d216c460a8d611aea35cc1e39207037e4e14a52848b102a206c208911f0f8e5984aa586e326fe35f20d1c0971aa6566c1df97ce8103068cb9d8080840738ac0848d2e834713bc040d7a7010105060839708810302040a08203103e068c1258ed11afe3f1473a84fd29e9092e0d180810282080c40f824b1d42360c73c9069006256c4984424b834602040a08361005e043c1258e2b06ff117c9644361834602040a083831a5d068e04081410406207c0d18ed11afe3f14a7687ff0f260d820d1c0810282080c40f81a3296e360a0d1c0810282068c1bf84ad10f634ba1bfc46f00d6050410183e9008a16c4083810f182e3b54051837f04cd12b604084fd2456068c237820300d605041f480450b62305c051826702263b541bfd35925364a3409d83930a52131431041a3810205040d18d2f2f863b4a0d1c08106ca050427e81a306fe340a0d1c0810282080c1f480450346043c6c0813108ba099cb5b83e30b621e543ef8087095a081c38b8475a51a18820d1c08109fa48ac040803102824b346c04081af4e0504101881f0102335c2638f848103050410185370a76358c6f68e5d1d763e04093810f103e00b498487890f1e11d43ca87a10f5640bc7c19369013a003404082072a86413c0ac815b0f722b44371841101ca0cdc7c580c503460b0c79f8627284914ee0a08c7d098d14de0a085b104060fa42798efe88eb1e3c81787ab0f121f7c087813107c611d4a9944f380d601141e396cd09e6481a286c7a90f4e1e8c3ca936a82835e9c0a044ab87b204c4255438b87d20e5c1c58a188a0b016c56b44f3a98a0e5c1c5929682830504277cb51013513b601790df274a07acba5443183da593a15bc2070f7235ba0a0c141056e10c4246d1511b9d10c615b814119f2341401895d4856f050414b84c71b91099601683d526450506101881f07b213b415b843109e6143425083d9052e0fa402285b118d631849c190e5102a204c208878b0f2a4d449e781071c5a225c13381410d064a3413295d688634544bd297cd0862123468842b789da0f64101881f09de0adc282850d9d425ca487081ed1ec11416101881f09da13bc15b83d90406207c26c938321c220540f5878b0fee4d449e782ad229253b408384f1082238b405186d126b2030c77190d709ef01648c144f39a6231ac6c542b79a62362c6c48031056d13be27694cb2f9a34cc098843089db0a5c2638f0104060a5c26384ed09de043c1ec938326465e94644802d10fd13be14b84c71a7d13b678083e909da043c1ec93832646322401681311d7d13b61ec80451ace4e0c09897a51026345c3ef94d5085e099c946839284cb04942628265270d138e7cb83d11d11131e10183e9008a0f1ca5094c5072e143c875838b05c6191404d44c3a51a099a258c81f07d201141e394a1298a0e5c28790eb009e0e2c20182e30c8a10321e8c3c7037e5312101c20307a1129e904812c85ab042c41542038112080c6e54269af9253ba101c0891d3209a416a92230112080c9888efd006253247874489a2120fe2134c0891d32022416a92230c4616c4244848b094e34046f5962b1bfa547c1348dfa894f) (ReplayFast.packedGroup 6 0x6d430e82a7087602a41c680e3094e43342c5857b080a503a071c0a9008a025c0a4805901c502860508080831709e416740fb83fe16c4b4485b323260084a0a40cfa44e1b7c1ae40a1ad56148c0eb827f03fe0654182802105ba1b7c913404d8102148c1f48045095216c41d783ab0bae178487d804d01422b4426f8729036a033c35c84b512660d3429f8565070649a485040cf809a028404083af0756175c2f0804521f6137c39481ff0b620a441468279069612d41668565070613bc07d40a1809a17842eb80810a460fa42d880a10d72033c499818b21e60d420c5c5b107d2175c02680810142033c499804521f60ebc25482490c364b4c2a9872f054e5034054857b0102076411685d702d62c0c5af8b4f0342070a067c081008a43ec2eb83ab07d212a40ff80cf0bae0f3c1d583e9010216c404d85f10e5e503421c95d724d2132a067c3e9008a12a404081d904be0dfc88e843d2c32088a050c081009a011487d85e10bae0f3c1d583e9095247b40ff85b1051e0a3415481dd288209e4a1a80a106920b24163809b00fe062c2f8872f281a0b7421c84cb0116175c5f28b35160628ec5b98bd7169e1a4c13180cf062e08bc0d09042831704fc24740a1860a0c341b081132c05013626c80810a46158435c85b107d2175c0508933066e011487d85e1079e0eac1d784f1095247b40e683510ee20134392802502c6062ca0682a70876103c20883a90082041c09282d507163e047c1882723ad07362b085b107d2175c05089330102011487d8523095247b40ff809703b209fc0e6941528220a9c1b080e9070e55640a445618bae0284040852323da07fca20827905920d2c16384db22ee54f42cc453b97ca15845f340a189b20204291853b0d72011487d85e10bae0ebc1f484a903fe16c43bd856d03b206440e78501060a418430e80a124de521a2b6c0810a4614ec35c85d70bc21dec02290fb079e0fa425481ff0b62183c2b6827f01d2504418282a720c251aa2b6c08123da07fc2d8809b09e609fcaac94150ada45da307c0810a76175c02290fb075e0fa425481ff04be0dfc88e860f01b2034c02c82d08c1f07fc02290fb0bc20fa425491ed04fe5c04aac81cd2c06031229dc4d9010217840ff8279060a0a341478291008a43ec2eb83e9095214ec040827903ba40dc167c0eb059d14ee3bb853b0db6556416e45fb8b622f0c2f485f58e1e2be22dad53f011916ce2358a1c8b5f0b1411c40fb81f6051a2cec867217606722cccbd717ca113451d4595865a55ba228c42f10710136392872b281a013401580a9081611422c6c2c30ee515be5f48be70e862e222b6d603060915a602b93da84631844118435d87d20114254971100560d74913456587d20114254805f21d606140708b66896b1dec25a877283af0fa402284a900d65c440eb40e38876038a2b0c74117d1075e03581d68aab42448754265809e099229dc7770ef61cac89f4231970208c45a5453793d2456453444f387d20efcab744ef8b621364568872901160e0a276cb530c722d52271cb0716122c12263c3e9087211ac1c9860b09a512fe4a58565138112c623695c0827b04f4bc444ad971e2e345f58743171512a635095368207028c8fe8102894f06d4110861c894b1dec39291f289173fdc875441fa19a18721d4c04507510efe19a83310c390ea6050941d01d2036c071438ba4560d9c6bf92a71b010dfe1f4837e852b06d414a4387aa7a038a1c2cbe917ca1d145c4438387d2185c1c384d284fb279c522844f1495073600c8025014207340ca827d054e44748ca437f810207dc0ec8218852b0a9ca0e80408433189c10c829486c345dca07912685ab0b541ea913d07e90b560ad87a90f5a1fdc87883671f190ade051932b018d0a56969832904bd0996a7c804d21d504666268118849f04c46e6424b8e1e1992101c385270907e6088949a83af47f491341bf87aa53420d1c42f095104361ec87950fbe31149c340fd87e21874a8e95248103020404981a3010201a408680fd0b06092c0fc81d7037e38ac1018ed3279e1e3c3d5912507523b6a0dfc08100d204342c181a31e3a092c0eb81f9244a1e3c3d5878d0ff200bc040810d01fa06fc40f81a3242e39e489284a71fad075e04081a303ad04360d181f9049600bc12782651da204347154265849602040d181bf03f2093c132881f052a485c7e2429583f2092c04081a3037e093c13292250f1e40bc40f810f052a4b0473c4295821e07b414a4265805e025c7aa8e4f00aa0dfa127c24b03f206fc0d18081049e099476883a52a3d099601f826702c2207c0f692250f221ecc80d8f1e849f07e4125802f0346020404b8f55021e105c95494131ead092e0d18d4283f306fc0d1808100d23bfcb88824a83af025c77741bf81123c340d1c0810126068c04080690b6206fc0eb81f901fa160c12782651c5e44349e7426587aa13b2127c29700d25c74232858301fa54fc01f83f11a2234cc1ea938510261f7caae842f279a4e442bb84290506091e02c93b883f3068c0df808103ae025c6939151178e452a0ebc06903ae03f4b8e8583083e34ac7138ebf07aa0424127938483af0a5c03481d704963af20ebc06903ae0a5c0fc838b1d2d07e60fc810f048e389ca168ebe849f4c8440a80050f465882123c297049507e614b8d2b1a22)))) (q (q (ReplayFast.packedGroup 6 0x44140d086110629070e04085b1031e070c0d5c1ff0bdd068626f839d03be06ac0d041c38086075c034858309be00fcab4808104c6063c1f6804d01120f1c2ef9105073a06acc00819d00be070c160831483af02042d8818f05a6075c1314295816e4f02131c0812932063e02680810a4a0e74021804d010202240c782630bae31ec04642638086063c03485830102148c2928511009a022411781df206e137ca12418f8086063c2eb826304f3161c04085230a220fb402680890b62019c2c183c30cce11ac2d98c31094632f2131c18f03af189c04d418f8102148c288804307da01342d88bc3147201c4397940d045e075c0c78185075e4cd2117c5b100ce0f3c0ba41d7813602040268525011207dc12f821702e340dc0b880ce8387156c5758f128087070c02140efa7821a44b11927681530a6c19483250839010e04080430c4a17a49cc83af0b62539c5e1804d00e20734392940d030a0f3c2789697011203bc3ac834b073a4ddc054849102e102a67d38d771f6e02a47bc418583ba06141888b6681df020402186250b620134b4b839d01de010c31285e927320f3cb83809b007e017c25a80810a4628ba077c081008618942d885e9009a4e640e696972e0e03bc1a684b481df1d5c1ce8ba080870204021977301de070e0ff80808357219c1ce9041146a5c2a077c0430796013404080890b6217bc28885230386075a021c043009a020404485b101de019c1e7922904020b4c04984db266a13c4292827904c61304b9682f1052a06ac27682a909c608bc59c8b3b0e822cda154c05b03410a567a5847d1bb909e67d68f7f1f7a09a4702426381de02042d882d30a4a136c0269037073a2e945c08747174503be04081ff01dd08669e080c081df075c01f80ef0086020410c85af0d960d4419390028433022402680ef0b6217bc1e380810432418413f8c5e8433077c26d84ad10ce16740ce86810ad104ce2d8819b21260ec2077c0810a22010c02685b1043203bc2f285d9013601a41f88a1b02e503be10c90610102148c29285110086013404485b10266075c1f8803f09b6077c0778a1b284a0d4480c81dd2a1903be2eb80ee84970e74111d37700be0afc8ad4219809a0204292839d009a02042928089206e136c0d081df9f5a3ed46be91511efd075e021809a825b102c09641cd8b620e9c2eb8a388387162c63d917a83572a2c28341a1974e2e943a08ba2832330546508cbd0152330a021c04d010202242d88627245a07dc9b894e70bd20f3c1e584f10a22148c51c9061012e076426d81330322092430d972b0ab227ec0ca82a1073a010c91d4191a84a3eb46be8f7f01523ef2099c86715220c12096c0e1088d033e6bb88811ef102a601794ee809b020402680a907820fa42a4962f0d9e188c2d887d317861464b5580cf04461ca48c0859b240a19f49238bd10cc9033e31183e90b6215243e9962f1786146487b96ab26660abc3a687532c0e12940ef91810876110a054c04d0c4610dc040404d8782013405485830102033c1f486fb0e1a007c231804509525aac332842124b5033e02680a90b0601a41e5808126e24342054c3c1015242f406740fb897e25ca067c08107d20114254804d079616c4b5591712326119c232940d025a17bc8bd80cf09c2016c2aa40cf88ce01142548465281a033c14284290d21033e233804509521194a06886721ae52bc0cc828f051a0d82054cb51009b0204b5583e90b6207fc02284a9009a05b4aa280cf09be03ec2d7876503b20d441948327126602a454284c7049503ee04080fb03ba07fcaa2980107d20114254819100b60a9c21e90ea81f71d9404040cf8b62020402680cf026616bc0b683e90d961d940ec80fb064e06aa099d22905f20b4a067c04d0266033c0c8c08103b201140ff805b00ae43ac0d084090322070c2ed92270b16019c91d41c3808a02042d885eb09e60f3c91d41a1810207fcaa283e9008a12a4b5585f5032302040ff85b105a6026c2ca956a8267013406780fb810207fcaa283e9008a12a45b381dd03b25aac2d8805b283243ac132843b0bf618340d58067079e5cb41698133244d033e040804d0ec902a62d886fd05b212c2050d3d9140901361f480450952020402680a101f6076404083e9008a12a42d880a90b6a16cc86891928143020402681ff2e620fa42d880a1019e07640ee818516420d4419483270c4255bc04d80450b26016c1c640cf8142033c1a183272ade125a0c5c18b1bde049c730418b826204ac6d340e3959a2b2c3a08ac8819f02040ff9689009a5cc429180a11522136c1f48045095247b40678a9306a251041638021244e038ca068409080a289a071c65b207a4ea2067c08103fe0134b9896890a460284b5581d707d2011425491ed0b62189c04b83490c8a4dc40a48a6f05f20a52050c08103fe013405081d90322061406780e3217a0d72071c6fd05b20c12067c08103b206141f485b1019e1bf42ea94f7083e0d72067c08103fe06140c89335060a033c0348067213d02a667285790135028604081ff009a5cc426d96ab07d2011425485b12d1240dc05080a90dfa1754a0687d3136e489c173840505620e32054c08103fe0134b989037014255ac1f4808103fe08642ca849681430204b55852303ae062c0ff968907d2011425485b101421bf42ea94f7281a) (q (ReplayFast.packedGroup 6 0x91600582631e9d00d67988f1d057e0abc122822f04b220dc40f825d04f23ccca1e83d918c600d41fb881b0496204a13cc81f04b20974a1e8dbc84bb09e499c8f9a84b320dc40f83cd22264db4278825d03de096215fc2491e390abe78e826304910aa6106960484f307bc9948833102a206c409850321a61f1c4318def195213a4b24426387321c6a12ec8331dcd09664198f32848b03c47818f1d045e09241e483eb072a012c1c78547048a50aa12bc4f103de20ca117c22f1de508c640f8f6a845f3c74117809b00163ee46ca80f11f32078c7f583d700163ee48b997751dc908be11782310135092e3e3886309d109260058f10846303c4781422f9e3a08bc118809a847300b421842318462124c11e800b047108f61e2839b26da142c249942a847320fc76591731ae908c614b81e30016330c212422f81363c74117839b2eea0aca117c00b1f5e35d4111c1f104434434a22421ba8360e22026c79d0099085e770810f1a71020639f8be70102085c3a0904517c9020639f8be92bb6422404042178e7e15bc040c0812849077e0108f3683af54fc66541cf979a0f0a0e6c0211a99071e04c8d4c83875e9c68641a387d6012c38c83d51026068c30187df040e14d485c84af072506aeb2781eb011106a604b8f4883470fac02583e10e32206c409860310c61f7c29a919107260e8c0d1419b80163cf20cbc03126aa363a0c8d4c91ec9063e26b838481031cec39a828d0c961ad2010c02107fe02020c2d53f2c4905c6236851a82db5c340e3413382121cb2044cc65011104be60d833c819f1a8417140a980c61f5a046c477151902260908a4880a70084b9f404d80c62042024c3970091010e151829f04420d12010c089009a023402187090112013404680430102033c01082f924510086044804d01020084067808d0086014c2ee91eb0a4a0bcc02d819c8043033c044804d011a010c040802100d202a40978191049504be0408089009a023402180cf004202a4097813302da0b1433a413387e216c449981de825f17542f0818e81530fc403485b10c4e07dc10d893305e6187412b933303220672010c0cf011201340468043010204bc1f68185004202a40e7819b0bba0bcc12c8132815300840b885dd0bb6065a010c5e30baa02a40c8802128820d420c8c5b10a22148c2ea85e102e9061609783ed019e0224026808d008602042d8862703ee076412482f30c365cac0ca412f8112013404680430102033c09781850322073c84f819b83fe0bcc0cd4191830a0204044804d011a010c067812f02e205b62ee816c830b0224040804d011a010c06784f10baa02a40c881a90dfa06120d4c089009a023402185d5019e02a409784f10322178c0eb808083434064111412f819e0224026808d008602040fb81d9025e05b6179819c825f02040ec81f70c4e033c044804d011a010c054933305e60654b9582490c31033ebd3816d010204bc044804d011a010c38981a107da05b4044804d011a010c04085b1019e00fcab48f130eca06a42ed85ed0b1611ac0e781dd011a070c38781aa8387328465e90a722a230520d5c3150cca156cae641a9839e077401f9569035201a41f685b117862d9c934831500b62144b95861501c2134c0ff9318832f0fb42d8819d032e1a245a3802102ca034433640cf819e026a0d4d08f20be08e2067c16d01120134040862703ee025c0ec9477033a5cac4338b0d019d068604081a904024c4404081a90356016c044804d011a010c3719229020e16c40b681a1039a0f3c8ee81c309b6080482f821704622c5a0e6cfad1f7a0d8c7da41a983520224026808d0e26010a0d4c4db039a06ac044804d011a010c78c81a901120134046804320be085e02d8ba317021d145d341cd839a026a0cdd1e30b62066cb95825c839b06ac0ec808081972b740658ae483873d2c7a783631e9906ae040816d0ec906a69998335066654920d0c3cf2ed905c60ff85b123c617ac900915d075e6004023825c82db0224026808d008602042d885110a4617542f0816d07da05d40348171035a186c0d481d904b905c62d88089009a023402185d50bc20204288852302da05d4034822f01360204044804d011a010c2f185b10baa1784288852302da05d4034822f0a4a097c10b839d02e106162ea85b1266606141db8a38830b0614a06416d8112013404680430baa05b42f08497031f16c41f8858b047a28e20b6c089009a023402185d50102178c29281d904be085c1ce85d503b2025c04c852502e1023614b8cba8087013404085b100860fb404686250e5228e40b6408d810216c40d081ab010206849b8818f0086070c01f808d2ad20a4c1a841c3810206849b8804304f2026a0d0c18f008602040e181a1039a092e01f956903bf16bc1a841cd8102070c0d083cf0135070e1e383af0102063c021804d039a179434e87330e5e50340c281c303af0d44163824a838702041d78043009a0734399869d0e5e50340c2818f0bae179428883c7079e0fb42d880970492186cb9589fb032a165c1ce923a8343189c0fb85e8831f010c1f6804d010216c40c786250e521ddc3b98a39036a185c26a82c326fe179c2ac83af0c9a0bac5178a3d2785063e04085b1031e06ac04081c3039e077402181d700d2160c26f803f2ad2098c2d8818f05a60fb40268089078e) (ReplayFast.packedGroup 6 0x169c1144317acbe04c456742e7a2d64a6cac7814e856738ac2308316833f3c34bc28e3c809b001c0268f07009a3cac01a819f07aa03c4026800705ce0acc9aa8417000a00bc66991b71a16041c2ae8dac864b0eac15b42e7833e00d41ea804d000e0accaca8738856700d4be5819e8397072c994419f9e42013600382b3009a3c02054c00b1df9013601a804d0566001c0cf8687270a204c005845d07aa02a477e8f0902625df41f482d98b4a0432169c093103e37d2159c04d006a03c415982d31b9e002c7879385103e204c79687952f750b4e6e783d51e520b06bca972085670b04026407981e23732026c0071dfe3c6c15980f1033e001c01a82d91b9a1174098804d1e460fa426c964105a62b1c5e483ad00f205241df8656809b0d5402642d99b9a117403183e305b2207c173831786aa3b64026c04d2f750b9e3ec8f2285b314b4b2f84d917bd0b3e1cc8a8928324a342c942b381e200d41598e071f4600e4b2283ba85673c3401a80f1256e373212cc00b1ac1067e1598d4504b2067c160c5bf00690ace12c819f056600d212cc0071a7e067c01a800704b23c02159c3d5047b00bc86e419f800e51ec77f41939af245cc76640fd80163eca003c279000e03f40bfc00b1e2902d602280b501760b3a04fc4d125ae53a2003c17f22ae03f401a8279013e05fc9c2881b0f8e20543d790d3001611dca1e931103d63c4c0e08e99201a13ec0de85ab0b9e067c003417f85ce09e404f80fd006a05fc26c9385102a434c005811d1d323c4c53f81ef09f6064c5ef83730e3505fe26c817e8007000c004936482ff4e1440a911f001626e44da8f0f02fe4d920c9d4e9179213c42e7847b1e1d05fe0fe89a3166a041c0c9409f81fa027c17c809b00d208f41cb82b302fd08f607e809b2eea0e5c14b953f0582091a04fc0fd006a0f540f8800b013e08f49c290db22e6437440a8ec904bb00143d196212abe38a211ec09b03e2027c16c825d078a08f4ba4425d872e33b401a80fd013e07c412c80452a0e1e2c91280730212130c716425983e20f5486d409f81fa00d412c809b270a20540f887a307aa4374002962121b6002c14b8069007e027caaf8e3a813f330404f8e6c84b3026cbba839703e203f414b8069004e54fc676825d07120d4c26c8258862306f427d976a82ff0e5c022817e861f4f34b0090b885f3002c6a042f3808a101c20182d100550bae1d394a084b32cd412c818906f103f607e8f20818f4244af480c682ff5d241d3838d21fe42440bf82eb08060b8c1bc42eb9fee0fea171c64f2edd0b6610289288327170c99840fd81fa0f2416c80350326024c651928905a71364175419381fa0b6401a8093032651f421384d905c62f5c19282f883274f8c049805b03260b4c41b809327c6016402d827105e606f456b807713fa03241778ae685e73b1c9fe8db885a7064c1e484d9061e2c0c0de845d05a60bae127972d02922b1a169cec7257236e207ec0fd25120b4a12cc397008a2cd44db809b004e096482684032122013cb5784e108190b4e07e8247872e1c6a07ec2d3084e03f404d41939f4e4ff470440fd85a60b6407e82eb078a0dd4aba8d83078a0dd469781bd040a141207ec2d3078a0dd49df82d9006a03f45e480591476113c2258be517ae19fc35c8291088903f613783c5065213740f893bf01fa32f4123837b0a2645ec0c9842f2406199437b96fc83270dec01f8069078a0dd40c993be848f557c76382f31cd503f61e28375065207c401f8069277e0f6c219927901fa0dec0c9c311062e2cc40c9824681fb557c715932d206a312c9758789040e39f41d185a50fbe03f2194cfa7086649e4aaf8e78862f5aec222829101c21ae40c48b41089e281a188cb29178a0624848802a85e700b4125801321650b4e01a82f305a50c3e7d193fd1c0d0bce26c947d05e65af46b842f3a8fa0b8c22e841103e24f9a169c4d905a62f2413f940f088a2f5c2258a3b00b22e82178c45d27cd0b6601a839b05b2444c18882f105e611dc38d42f3903e444c18783e3222a13647688fc9026207bc2d3820d158e0bcc9a28b4e86230e6c16c803501260c4418b8325a56e3c3218bd3e308ee1364a3e82f917310c468ab8f1a85f310cc6fc42e389b20b8a179c20d07362fec0dd82370f921f143e1800f00021ebc405817910f217fa178c39b05e25abc179904d151259a41d3857285e752841bc83a7234643fa178c04507363ffc2c097ed26d90b6616c839b2dca0b9e26c82e685d707c46a142e787362e82171d6bd1f450b668ab82d285ab0a840b442d385a613642e542d383de07c46974035806a3bca160c35304b909169468388806b09141608f1d006a0b4ca1e84d91742016402d95e485a73c0cabe8e9e85830b0478e42cf8a025aba160c24904f30e5c13c4035806a3cba122c2451e6109e65d0928909b109161228f1d006a002c6a381f104f252d46568f77008a0ff440a90630f163afca22935f1f1a398415fc16d055f05941334279a2963e5a122cf1d006a0914124825d813609661cb8069004e0fac10d8cec849707c40de87b0848b092404d83e9008a0e5c1c7854f09520a5c12283530e35091617f83c50e3508be8268378806b3c741178035048a3da40058f4f103e3dac1258f4329ae50f4758424b80163d3c40f8f6b079a4db427888371065))) (q (ReplayFast.packedGroup 6 0xf9c87f806710c24f8c7fc805f017615d495984d08b0f02ec1ba44158ad608dc2d284148b070f5c2d38065299a0d64094919a8b0346bc11b457f83de403213cc2791625135e63d812e84f32b4c58a418f84f21cfc26b818f26665092187c207061d13fe2df8d8a89eb0f6428c4401a9923f8a08ac3d72e3600049a94019803200cc91f8ce6806f0834baf806300160f5c1aa93292e365594b38881b000200dc43193a526a63eec27f84f5280e10048d940a788d201ac08a80a3253646acb1e90b1014e0a9a24bc497270915f6017932917da50ea2bcc00b0ae7008478b456fa6aa373a2b6c633011115a6b49902c8ac34bbc819447383d611ca2aec0f11b8d073e1e58469022a073c852427581e20d941aa82750b8205ec6d2455b87ae0f547b5455983d65b8c40a43698f161fdc9a8836906d6041c20884f12d1d15561aa93290b4e535c4098d332a6234422a9cf2b0a930084796453f87b20f5c70944a5894a20aa298cd491d66349a28dc00b1af6535c6964519a6aa3512285c2f5002109de1e28276826f04dc23083d900c64e14ab29469102514160848bf289df5e0471644ed85060322025c3eb009601a42bf84392bce4f321a3c3d72c1d094e31a84d5068e094a274c3c5084e454c9fb849c859f1a8416744e38e7a52543848308898f109cb1642f583464ca2057d54d098e099a04fd1a527fd007600e80b3015e02dc04f401d803a15ec17a44cb9abe068c6ac44c7835e463a203c3d9080d12be3ca84ae89874f24a2244c18f161e8cacc9308895f04c4257845c897f07ec38486330b1a0c32258c06107ae55940049320895f534c9c34497a146125a256ce9f23d63cc2253ce43190e00ea252c10702164b4469144a3804205fa24bc3d529a912460058f16891f368c617803a890300846ea435b9c06008470043598b4e117c1eb93292aca2054409835b06b2447c8ce848120a61bac373925688bb1174bbe40d5822e5cb41d580d488f700847844479903a1eb440a87a3223e042c82793fb02b21044965446ba836099a16bc27f03fe545c089843b0cae28cc8fe82d70e1e0c2a223d28b21aa4aaa221c27f023a212cb75443b84fe0ada012c1fd023a09fca45819d004a521206dc27f12c23b5494d941101b60a9a06ac0d51da910de088932a88631cfc3148010884b00fc09f96d904ce1aaca80441f87ce0e64a0c841d808a130a20ac2070a6a014a207c00b1ae50bae1cb804521fe59a441a82ea881b15f42c490ff074e5312205c479258510263fb83b8880f0f5c6f44405882a191a123c3d5048d100e01583fb8cbe05a21f1c00b1ee90f6e1068d4c879f486c45680c2877f1904010863e8777002c6e543b180163c3a1d4c39b03c2147ca6385a3240a2964b854395801634b21c3c3d907aa341a1bfc3d91a010d8e1068f2c85d33d14a5f8f60832306447a442d99b3e207c6cd4263801635ea123c3d91c3106fe9b09328832300bc0c88de88023001c0088ef68337104401ac11505cd0046008809304f100460088007006a066c0df9289072106fe6ef93fd25123d2a0cdc387000e00441238390802309e4049819b000e098c7a0803504f23bbc6ed82b91c9611840988063270a5c840df88151026003400887a326de0dfa131c035000e09e40cd8eef05b203c41318dc706aa04c403c82b902920ba41cc8ab285d304c40318e55270a5c842308815001a55940df87a306fd098e6f0807904c63d8216cc3911e7e3d54078836308c20ae4727419b800e0ba401a8007033611dc26c845d1dde16fc6ed8063021a3d241f4813100c611749c197211026004416c936483370e54078819b1e7d0e5622e836300163cf4be58ddc86c73d2c95c8dde84f3001c1c3836304f20e421b1c2e90135000e08783d521b64c841b185c300050e460058eec870f001c77742cf8d3e0e42160c3b709ca43fa03cc3d5058101367b0881f1ec9001e0038079009a3c1a086c9b92ac90136086804d287a0434167803500f20134003809b070e34fc1ea83f9102a1e2c1c5d35f1c710e1e0058385007e01a41994385aa7e32821c1d1cf2c9904360868093059e01e4003803507aa34fc0c5d1731d2d043604d804d059e01e40038035262207ac15c8149031604344438225153104361c183b3077a116c1ea83f9102604346e44383879a019c1ea800b07f23bf440a881f2326434c2d28e97201a3c121aec1ef03e234aa199c0a32c4605b2167c0071dfe01e616780070eba013403c943d28f50ace15c8e8c80f30d7401a804d01e201e41cc82b328f501e601a804d00f20b3c00583d501e204c40e5833307ea5c8440a8813001a0ae43d187df070639c21aec079006a0b3c1ae438388c257641bfc61f01f10d761ea8f352aee3a8a199c00b1af2585cb1542cfa8f60134a1e82cf00f251ec026803507aa03c41aa8007270a204c199833d103e4ce46e185a72a620d1615c87b6867b002c99c8db68667067cabb8db0859f0134a3d943d059d0ace15c82b2859f00d403c81cb2e4200041678317103e4ce4752431780164ce474c42cfacbe53ba159c14902622aca0cfd3391d4101e67908035000e0134792807928f650f40cf424f83c22fea0cfd47b023e51ec199819f0e160114078824f0292019c18b881f07320b3c15996ed0a0610a456792e30a610c5e2968316866751ec07882b88653) (q (ReplayFast.packedGroup 6 0x522c7fc9414821b0f5c086851f03c2093c18f81eb21b504361eb8b2f21b502f605e80fb872e01141f3838d08720a5c2c58049059e0f1cb3b809b00d2034205ec58b0102352a024c0fb017a025c0248247052e04e41ee8f2702624e141cb8045059e3224084810d1c7d04e605e813381023caa07dc6c5017b012404080bd01f6025c09997990822375c9498f328267043c02283971c3e3fac949841129420e9c228838c821b0cac58840fb817a025c024824701f65e648f68411021a043c9918cd3005a36f2086d79908224a4c8f69323005a3a7a07dc097009202046ea8097048e0fe440984af1e6102f604b8049048e02640408297072e011416780bd1b2e06dc6cf9799078e0ddc28791a9270a5ce41958d22817b012404c809701020a5c1cb8045059e02f4bcc83c708220ddc28780fb1a0e334c085831d19ed03ee1cb97992446011426c842326525e9440984af1a3a099c5d082d104b63fdc02f40bd812e365468584af0fd1012604080bd0aa6020405e8049072e01141f3838d087243fc14b82cf021e03ec1e3967706ee03447fc805f0b0e232207dc081017a012404b8e1f01f606540f584c281f7025c04080bd1c3e0f6402496fb1dd101261f38099012e0a5c1cb8045059e293c0db8d9f00920f449c197391a4502f605e86c5072e01141f3838d087210f487f809701020a5c167888b1e5601241e3967707a20ddc0688ff923ca017c14d8587028e373c4608e3e817b025c12a810d07ae043c1cb804507ce0e3421c90ff012e020414b82cf07f2436c9918815103a07ac016911f0f5a04cc7fc84e500be03940af8337038e506c81c825f2ec2099c09c97992cee06e4b6f80bd28a21af40a680fa838f145c20f81399b825e94718413387ce0e5c022837706f20f1c208904f1c62107c235410d81320f9c040829707ae0e5c02282cf07f2205488f8d4b00925e641e885928103043409c8247010216f409983f9102a447c869809b081a00440e3873f1eca3d7c6f084db0e3204c456393b317d1071e2de840d00220e5c9f18411038e42d47b541c78b7a0e5c430840d09e25b540084133838e3cb40e38099027204341cb8045059e086c91d80e51a8a3c9c6e78133007638fa10dc455038e04e42588e9d03e6086a258c397008a079402f81a309e2403c74e44558d8a071e09c8455038e000c79944558272132c22a8397008a0b3c08780030962117c01d8e40899704e422a8003044207cc74f4455821a04e412383f9102602646a384af19f5086e0228397106613c41bb83a7075e43fc10d838c834701141cb91b882730434040813903463d9412a813903460434709858b1b1e3b841acc02d03e6593a0d1c1a30b1604341ac809a8347068c09c966f0441107620e90fe834704e42c5810d0346162c09c80811abe0d66086825583ea06520d1cd0d008a0f9c87f928d2f4a099c6914139834604e408680811de209540f581f3032a3a7212ac081021a04e40d18ef110664ca42788815102e1e2c406932d1d3a0e5c1bb83af06f201141f3838d085e43fc0ec8195052a095401584550a65068e09c858b1a8904e60d1813907ae01141f390ff021a043c99190db096200b40f5845f032a0c3e94682671c45068e0868139034607ac1878195872e01141f3858b03b248ec18f851f2836065405e858f075e528218fc3972da60de2187c3d70b4e0f9c87f85350b164ca440d88630bfa17fc18f8045251a099c2d383d72652206c4319631102a1e8c0468d1300ca53341ac41a387ce43fc2c59329102a0e5c41984f106f2104488f8139008a413c0d1928d04ce344a0d1c39706ee0ebc1bc804507ce43fc0ec829500565ba429941398b16026c086c0810b7a0e5c02282cf012e024c6768535061e156c11783f90022132c0868f6b00063d92086c09707f220543c5932d00c216f4008873f09b6206c43190d3052e169c0d185ff021a3d7c758820708be5114b6a90b91ca607ac2788138861f02042ca83d7061d165604b80810b2a3bc42d3839719da14d404b8093008a4ca440d881310c617fc10395010bee04942cc8055233638da2ccd5611a291656040830e88ab0e5c0f0851f298e093c2d1841108a90c3e04b8ef8810308b4187809b045a0c3c2cd8595048e16f41cb886127c61034278841100221cfc26d83f91066166440a81ef21a65994371808122263b740e58dba8b370c3c116859b0135167639f80108b3716541878247045a16f41cb886127c613c4208840d00223cb42ccd5530dd20fe40f5881509a2447cbb3440d872e4f8c43080450c7610342b8805f209a59a2117c39719da009c022863b2c2208ba2c6d04d00bd08be2b8822f00bd0c3e0498595061e2cf41118fde861f0e5c0498595061e07c41cb8595012608b418785bd21b6163479382f522e6004474e97750c7516362ca839701260c3c8b9858d2eea55b2187cd4519da14d41fc881b1026218c3ef8d4d0b4e17fc1878d468b2b162c2ca83d71a9a088c7964597840e54040a292de8b2b162c1f390ff0a6a01142ca81f11a8a35341fc85a71036218c15485ff19f6081ca8085f7024a558468945958b1608b404d83f9102a206c3c5911f10c6165486d935f282638fa2cac58b07ce43fc29a8045072e35146a685a7106617fc278820706f217dc2c9c411209e344a2c6cd3921b63b822c5c397008a) (ReplayFast.packedGroup 6 0xf2404d40778092008403b809701b2375203bc07708ee036408b806d0782025c024802101020e5c022881f07d243ac16790ff085e04340ec923b01ca043c41c81f5063e149c517813309be05347f38439013e11b439784cf024a05643d4803b09823a320a6c09701020e5c08b806d008a043491d804921d601dc23b83c103b20b3c1f490ff03ea207c18f8527145e04cc26f80d90042043c1ec938323065ce453681131d25043603b8081072e01241f490ff0a9e008440f82ff0756045c06c810f07b24e0cb9c8c89264604940168ed51c6101de02480d90be601dc944855280ef002c0ca80d9012e0124010810d1c22002c03b8e00821b03640248021021a207c05e8f2a821b002c06c804900423ecc06c80490042045c0058ecd005a4e0c40a878b2abe587c03740d9821a036404b8049029a207c6e9414d812e04341dd41338a9e18b41a681332ce9043610d83970092057c0ec881f029a036408684a68437057c00580d92dd23c4a0afc14d022e0f6406c804902be207c1f48ea121fe4cb494687890f2a1e840228ff304ce390a0afc14d022e0124010800b0cba130a069d3772f5e034a0a6c0d9009205340af41338c2a1de409984b482bf002c06c8f13028f455c78740fb9e5202f478940d982be02041e081f5028e076404b8045022e01b41cb804921d648ec18f852701b203ec16780031ba210e489c83fd091e2054880845f223e4474b1d87051bb1057e0a380fb022e025cb218220828f03ec0408097028d03ee04b8081008a045c03683970092157c07d923b03ea076410d8477063e149c51780e507b20b3c08797a507f24c8c409881d00021e543d6808502be081c19b825f0c5a137c01d91831c91086e04b8081008a045c036839701f648ec07282cf25124e0c40e87ad007638fc0e3c1272c6503ee07d8117044203ec0248081008a0fa487f811703e6064ebd2830e81f7020402480210abe02f408b83591d39020604b83bb022e012401083d90016064c07d80808327064c005819583b20ad47874193822e0124010800b0cba42a474c414d903e4a247944147a512373a0a0c00b20c63b22086c3d908be042cbdf81270a1a0432099c6f90872136208bc099012e33ec1ec8099022e05041fc8045072e0b3c099803b028d05060998117013205040058c150075045e04c81170092053402283e921fe35149468099012e33ec1ec83f304ce0f640a3c8130f2a20543d18ff31a250506bd2800b1a3104ce04c8d45022f4a240a64077903e02f2024c1170922002c1eb804900ee045c099842723ea0a5cb9d8713024253f4b778c15192a45cc62d413380ee01242138297078a1c4c0fd8121098e12741218b3e80ef045c78a8049026609c4024813306f601dc08b82970282051c8a984270a2620cc0f581f102422a0c13f9587182a563ca08811a828f354cbad8832828322540244133822e05fc08b80490266455c98881eb2652205486981471d3104ce03b811707ae01248ab863b0266064c7a941338b4e454c2789329102a434c2e386e30242131c27484630b3a137203bc1171e2a045c02480770156012203bc0970266026403b413387ae454c278900f1b6e557c9c185051c5101de680938300ee205208bd289009102f61e294c52e920b048df404980160124787800b00923c5c0058049017a04cc08b83d7012e436cbad8f148273042c827955d025649aa099c049017a04be0498d40817b01241d88133017a012409c83d7025e002c6ee8c33032a45cc0a04195af4e3402097c3d700160fe440987952f4e0be49918001005a40847558c95025d053600580991a8105060978db68273012405e809900160be408bc11709ae3a6208bc3d72df501de3c5800b00ee3a6205ec04900163c5c00580bd00920f5c08b8f531c024ca40e59739102a204c7dc8e710f161e549559021024a0004984930d1af1045e1eb800b017a012499485a7102a206c40990d30f46218cb1881390792045c6ee81411bfe15fc6db89a32e5a041c2c18da882830f24005911326da095c6db4117a6520f241eb800b2e72045cb968e3a822f4ca440a90d307ae5ce408b800b1d32051c0f5814109a1051e2d3900d1e25045e1e4800b22264db4278883303d6134408b847d03de38a20a0c1171c7504e605e83d70016012417c975b21b502f605e813380921242086c15900660a6205ec0990092002c05e8dcb001603eebd28c7b007638ea05ec3d707f220543c5800b010201dc69640818cba436a03bcf15265a3502024c397017a03ec911956d00ee02042a980bd00ee012479381cb1b9d012602480771de103ee0998077817a0e5c03b80fb00da012405e8081068e4c8c1fc8005005a026c40a822f223e1e8c0088f312a66588417a84111d22545c77440fb817a0e5c0868077a44655b4bcc8411017a091c02483f9102a447c8278397078e0ddc04d80fb027201dc2ec84d1020e334c0fc8e4080ef05042418a7f0dc601dca734139817a1362086c0811e7602f40248081021a024c117850b1b29043605e8081068e01241cb83f9013620549f1840d223e1044008904f0e7e136c07d83b3021a041c268828702925ecc563410d99a629fc08b8e8a81f70e5c9f18861008a43fc1c68ff90b1902f604080fb1e56020407d8f3b0092162c07d80bd07ae0e5c1f390ff021a506c86d81eb165e))))) (q (q (q (ReplayFast.packedGroup 6 0xc054c12101cd012600180b5012e293c14b80a903ca012402283e707322a242549419085e10e421e85350a9a151c37f825301ae107c5fd80e50b4e4ca4a6b881b102e207467c8d3b1a22218c40687ad024e17f422b874502b902a604b8a4f0152000cba7960d1065036620880a722ce344a06bc0031a7d02d66b681b70ad234e2054c36d07ee4e94a6b8813000233e4040c7950106459c0d84077800602a202ad65f1065012628d801d84b2000e03b80490042050402a803f01b20e5c875842f280a0b3c00e8003052e125c09583411c8901de02a80d9072e02040b58003095901560a080d90092020404f401d809200840a08003052e17cc00e810d0aa50076024802102820fc4034801d0016000c14b80fb1f66331c099401d8102000c00e8077052e012401080b508ee051c02a803f07e203fc1cb881f21d60b3c87f80931b3610bc6ca849707aa4e14092881b217255bc3e382070c1a035c008873f067e122426d823b03d61ab40dd81a081af34dc0de8b2f046d015600580d700a9051e6ae80931bcd020604080d9072e011414b804921d610f4167804f032a05060248003003a1202040c14100ee0124040806d00420ff440a878b10b90206001829700920084005815f01ae00fcab48081072e013c87582cf028d057e005814100920fb40018077004201540408397103e43fc0498d9b0a6a357469b81bd07fa205440d911f0f0615ac2788379282610448278d2082830a5c024814101b20e5c022804f21d60b3c21e815f032b55a4aa7415f8006007402480212512384206cc00b0092000c06c414180ee02d40018049004203ec40f80bd1ec6116476f40fb80ee002c001804900423d4c22c8ecc816b000c14b80490042002c05a80d701f6024c0868d8c81f702d40018049004235e41388fb281af000c00e8297009200842f98d0b019e0d6a05ac0030092008402a8081103e02f40498d8c8103024c6bc40558006007402485f301020d6a001c05501ae000c0f881410092008414b80fb016a043403483e921fe01141cb90eb09b20e248488b1709c206240d196ae80ab012407d80b50282027a001c0770282035c02a80031de5027e1f490ff008a0e5c8758069048901560a080770092008414b80fb016a043406b83e921fe153c0228397059e17cc7af804d07aa418c757834100aa027a0a0c0fb00920a5c022839721d610f4167804f016a55a4153910100ee035c0a096130441053697583a122e5050614b80fb008a0e5c02490eb087a0b3c02780b52ad20a9c88080fb0092008414b80b5021a035c0a083fd102a1e2c912935f10ad050603b829701f601141cb804921d610f4167804f016a55a415380d7004204342f9804d20c6440475740d78092008414b80fb016a043406b84d9012605041f490ff0a9e01141cb90eb085e207c5d0934b2172049424b8d4681af03ec05a8049052e053406b414181f602d4049804900420a5c0868d4481af012407d80b500d20fa487f8045072e43ac122804901f6207c1f490ff0a6a02d4049814100420a5c086815f008a0e5c87582cf009e55a421e82a707fa206c3e380d71d4207bca0980eb04f6347cb5784790376160206bc04901f6207c1f490ff0a6a02d40498021052e04340a0815f07fa2054869911f10361e0c3e38045072e43ac21e82cf009e55a415380d7282603ac68896af209e06ec20886b10ad5057e6988d8b037a13ec40783fc829b01141cb90eb059e013cab48147887a553a0a0c0b5012601dc69e410d808a0e5c167881f06a602f205ac0b501f703fc08682230016051c0a6803f01fe0434111800b052e03ec0a08cc107fa20543c5935f1cda0abc1a0414181f6002c63d8049029a0fc40348297026503ee07f810d0446002c07d81411f6103ee08680ff001603ec0af83d5270a43748b9825d102903ee0a6806901fe04340f8800b052e01241fe88150f16434c9128c5b01f5057e0058ecb20c63eda0a6c0ff021a088c005801d1bf6455c00e80ff001604341118dfb18660a5c6ff83fd20c620546db878b22a64d7c28983411b5104ce090827681ff03fc17c4117aaa63814314800681af002c00e80490be607bc27d81bd0afe442c11b856b0b520ce406b40ff812600741dd40d7834a035c2a140fb878a14f48a385a522aa4efa00ec01d00ee0a5c03f80810092026c067c3e921fe153c022839721d6207c03383c910c24f8c06782f30cce4134a26856481b3008478a401d803a128c024401d80ee01fc144801c813f01dc52696f6803b012406c83e921fe153c03f8081008a0e5c8758297003a01fc04f40d981b220f417c40d980160f6403b804900420be41e480d907f2205440987af0f2a03ec1c88e991e2207bc91a86bb001e000478c8011062244ca07dc3d901b20fe44098795102a1ebc00580fb1d323c447879235001e000418891571e2503661e4800b07b2012406c810d07f25e9440a90d31d3207bc08b8e3b26da03fc28441179c763c4c28485a50afd043600580fb80ee3bb206cc00b1e1e0f641fc881521a60f24033800b00920084988853d01b207ac74c85a50736403407d40d980160a5c0248c7b2e6502d6040804907d243fc2a78045072e43ac14b809f003b019c1e4886127c6033c33380b52122413400e80c0813f01dc04d408180920fa487f854f103e0e5c03b802105fe) (q (ReplayFast.packedGroup 6 0x3622040c0490102313c00e810d1a920124627807919f504361c38d07183a364c27c9383102a204c00593a50fee1e546ba800106ce459c20880a71a390206024808101ab08b4a3d408180920db4627801d070e02049c0902d06ce105c698408180920db4627808100aa33f2040c0810093007402480d70126051c0bd819501aa04320bdd43d028f024c0a3415f8f5e0c420a3c09500064e1440a87af1e0a000c0e09721001e00041888e96812b000c781404981ae0264099401d809202540cf80f102be00740e981db07ce2a242178147049e03940d883fc828f0f9c1cc8045071e207c1aa80032672064c0a3817b083e1eda0edc1db062d00760af8049003a02540cf80f1076201141f3881f07320e3c29f85351b9e0fdc40d886305523cb20afc049003a02540cf80f106aa000c77881d30412207c203821b1bd205ec13a815f0415086e1f38a89085e086c12780e503624e0a10dc0f1103e101c1aa810302f6082ead2841f1c4908260058ddd1cde5e0423e41d3812a0124a3d819f8376067c04d8077008a0f9c40f8399071e14d40e981f580061a1a0e9c00307b20fe440d886305523c220cfc00300163cf402283e7103e0e641c78f490a6a4ca440d8863069d05ae0fe8442812b05ac04a819f03a6076e1fe88150fee105c1b384f10049074e00e809502d6067c00183fd102a447c3fb84170772413c0af8d1e833f0074024816b01e2067c79484f907fa55ec40980010f2a373c1ec808322ce19aa0b5c16b0377024c06b416b803a02540ca80d70006057c086c1fd07fa205488f8003021a369c82784110885043600180d9af4a38e205aca6b00b227aa04ac04901b2007408680f1000605ac05a8ea1267215a404a416b82d63a8499c8f6082d7597c0b593391b760ff41ec957b102600043ca808322ce13ba0b5d57d1d5d0436b2f816b2af60ff4018881508123a8206cc049003a03640018f050376024c0018dc907fa20548698133023a002c03380032f4a3bf40868e391d2e31dc02285a708de099c98680a325363c24946813b26b214a419741c1800637220ddc0031d7a3e3c7a095f903de06f41fe8833102a206c7c990d30f8e1e0c20a857e81b301240018d512e9e0d744198d6d07fa205440d90d30f8e1e0c06c41b780060f8a024c0990091068e0018e96832b000c78040498092035c00e81951a8a025c0d183e7103e2a241278a4f085e0394a1141b1902e20340d2c41708a5068e00580031a025e9468c815f88de057a0cac04903b2035c0cf8195270620543fb88492ca1067e00e8d448093035c00e819f0342025c024881f149e0fd440a87f7205a33e40b7841f1a21012600580488343002c6b98d31103e535c6c7419f81ae00741b6816b14ee065600197f5016b105c05a416baaf234c20afc1130875012602495951a5902d627c951106cd01261e9837e803b007402480b502be03c4988943d03d606542ae833d103e05ac0cf419587da0f34033853d262207aca1e800b0b4a118c33383d90ac206840ca881f033d065614b8194834350f40d0881f0ad23a820d0d43d0ad23aaa0b5c067079a14f42d2816b2065065600583cd00ce31ec3f8938282bf002c03383cd0a7a16940019311287a07ac049815f1bd6207c9d885c902d721541fe415f8016000c0998141103e3c14086c3d900060fdc74b881521a615fa07fc0030d7d02d6024801d07da0a5c06b80f101fe043417c8045095233ec40f83d907ee205440d88130fee1f1c3ca9421016a30246068d4909f25d7c2b081c106ce082c10485a90b561f7420d8404816b0f641fb88130f2a20543fb8d5b09f24e6c1b380010169043607f804901ae03c400e83ed052e118c0f582f9008a12a409080db1a2633ec1ec83f7102a204c3fb879526ae56e207fc04901ae002c07f83952672354a07fc04901ae03c400e881f06da015467c933919f90366001800b1ac2207c6b48d511a560d74ba781bd046e15ac1038535065d012604c809719f6007417c881f1a920f64024801d01ae0be402283ed09520a5c27c939b07ee000440a88130fee1e5406c83668093007406b8049103e02061b680970006015467c957d2fe901561ec93a507ee000401880811025012606b8395012e40b43fc881700164e0c680401d803a0124a1e805501fe03c41e6806708c6040c24883e7078616940a383d9106e04341cc94190a8e16ec09185c5082208a47524147a672370a086d65f25e1040e0788eb7080e569207fc0031e110156a1e83cd00ce0a5c23180032622048c0f58093028e057c086804507ce12a41e1805528320e3429a84eb087203fc37f85bb03a64b8424e864b0dba56d431e841102060ca45b487b680ab0e6402a410d812604320afd4d71d29051e0058003110e04cc0a083e71b920f5c00180ff0a6a50641cc88332b22158c782414180063bf2099c0031dd50436005810d0266535c6db413381fe1a5c005933918b200da086c00b29ae3aaa07fc3d70552218c97640fba2ce348a024c01d009102d62089167014e3452024d47b01ad007665580030092076400e8d6d036e4e0c40a87f7057a02a200ec04903ea0a5c00e804507ce12a405a83991512506421c843d0a9a151c37f80fb054e048413f8343061903ee0ec8097069254ac2b8822b2cd902d605a8048803b007405a93290242438c0ed40b583b2) (ReplayFast.packedGroup 6 0x1c448889699039d035600e80030c6631dc0d5409580061b9203cc02f003a4e0c2ac964e80c700bc1ec807f093e2202026c00308f6007201bc0991a4d009600e8021032e34e200ec079045a00dc00e806d28f5007600e8037189e3754026806301aa009404a827f2286047406383a7151100960fe943d000602541f38a8908720094221851d08590256a1e801d0016000c07e97a504fe450c08e83251ce1018e026809500c502a602283e70952019c088930d014611bc94d813b07050256001943d03fa0094baa8442809b013400e80030eb90136054804d012a207c00e80791e62072c79d4095806e313c03c822d009a0f641fc88130fbe1e5440a87a3015202541aa80d901b603b4093921d22ce54c423095d90292003407c85f90e7e01de1df84dd158d0136054801d006e039c40f804d006203fc20080a9003a01e403b93831026107c3ca8e85024e4aaa07fc0370152039c1cc80d5009a00c41f394190a8e2a2421c804509520a5c1e6846302461bfc9c192d50939039e01b801d009a31ac79a40db806e00747728c6b1fcd036601b801d01b200dc627801d01b631ac15940db857238c206cc0d918d601dc7f040d9803a01dc76f40d5806e035403c40a9803a05fa04ac079006e007469b8d9518d6072c16c4079803a3bdc01b8c4f18d201e203bc037003a5e94a648e6f00620494098807680f3026403140778de634da031c01d1a95013600e8ea2806f000c783801d803a00dc036947b003a4e3401bd10d003a00dc0248069007e000c0058385009a01dc031829703e2511403c95590666099c07480eb1f26058c937818480f3000c1c54077801607c400183fd102a1e2c9af94451cb60ccc0db4063803a00dc024804d0006002c1c2803f00d207c41eb90db265220543c5838b06663c02026c00300ee018c40f804d1e11018e00e803700c611647504063803a00dc001814d1d2d01361eb8037003a000c0c54049845a0a2201bc0030fc6070400e83d9006e08f400e803707b207c486d83d900060fe486e8815102600043c58795010604947809111071500de00e807f00da026c00e807f18d2012401b804d103e01141cc82cf0006018c784800326523c0c40984af026e3c0415f8e3880c7012401b804d049e0f04074881f008a0e64167800307ce0e3c96f8f090a6a0764994881b10c658141039651068615c4b36404d8092076400180a901ce3c0408980d8809300dc00e83d900920134b0d8063103e01e4bc5810280f3012474a4063ad0a0072026c049003a000c75497512151012600e807f18d2007402480032c9e00b474b4049803a01b4001960c806f007401b800300163cf41ec90e100165d6a01bc01d00fe31a403b401d803a01e401b8095012637440018dcf0b7e372201bc049006e036c00e807900fe0134005809501fe018c098938510261e549c3810d103e0d8c2df8146821b002c03b85bf1e1d03fe0e58249073201140e583d91e4e5e941fc8e4110365cb443183a72b920aa204ac037287a01e2031c00b1e22207c799404d87b200dc00e80db00f201242af800b00c60fe440980ff012a04341cc804d29460e9c8a1410d81b60e4207fc3d907f2204c0bd8ef280c7002c06d804900c603fc40f8ef881ff036c776409584623d3a031c0db00f202541aa806300fe0074779956508c20ae471b409581b604ca01bc079009200dc08681f5189e03fc9c2881521a606540c9801d009201e406d8037012a04340fa800b189e03fc9c2881521a606540bc850303de0f546fd81171c050656627928b1b61043601b80db0aba04ca04ac03700f201240058095021a313c6e58193903e375a0bcd68b1b850436005800305a6024c6f54095803a01e401b80950006169c0fa8355189e03fc9c288151026434ca98928b068903fe00e8079006e07d46278dd0812b012403c80db006e025408680ff189e563498985c0821b01e406d8837003a000c14585a701fe140c9fc409580061f446278db2806f036c0248037021a04c4b909385001e000440a8813103a434c3d787f70f2a1f7c3d6938702f2072c0c9819503de02520cac00b044d064e01b804901b604c49c288130f2a4e1c005807f028d05e69c28813001605e40bdc4af1de1043601b807f01b601e4024931103d6002c0989721270a003c00088151026207486987af0fee1e543ef87ad270e04340a38179012a089a0bccef9103e3bb20a3c003110e207c77e410d82624e1c03f80030be6072c41988870a063a5204ac5032aaa05e496183a3046612ac225815c806f007406d8049012a00dc00e8248806f207c1ec83f7102a1fdc8168eb118ce318c01b8ee681b7026403cc0d728f6035c627804900f2036c67d81e52cba09a206dc0d7189e33ec03c8049003a035c627806306aa04342d3956526ca5c8422d81a10002036a086c10d0a0609a2086c395103e34e206dd51303361552040c11301b501e600e8d46809300740248081028e01e4086817b0b7e3ca20bdd43d00f1043627c810d2709051e7978c4f00f2374427c83d907ee043640a87f706ce10440b5407980f23a84086965f07aa1e1203cc10d07aa313c03c95a51b61043604c8c4f0006043414593391b7904361ec95fa81030f040248c4f003a0e1c04083f3102a1fdc08684ff003a01243fb810d189e13e41b3841700f23412086cd930772))) (q (ReplayFast.packedGroup 6 0x55fc6894079803a0f2c01e806907de118c1e185a505f200241cc8ced0a6a0fbc544843d001602541eb82972652206c43185970bfd018e0ff93fe807b0f5c02a8037007a018c0048025003a02646838d05014e20bc10180310dc650e467c403d807a018e07c809a807b009401b805507ae002404c81e51a0a002c1fa8d01102e0f9c5fd880d1512039421781a4806f018c03c4009806e00240ef801c806f002406b8037007a007401091511e5900f601e80e70012007401080d7006e00bc07680fb2ada016c1fe957b2a26205427884110f164d440838a6281f700f404b8009003a035c01b80ed005e2eec1df957b09e20c82076c01d004255f475240e7801215e400e40db803a00840498d3881b315cc00e40d780120074010803d0197024c6a6404d8126357a01ec009004a00740108dd6806f0134004c3d7003a0a5c0018037045a002401e802f0016032c9919329287620543c593cf01ae429c5c982d71c7d035e01780250add032e004803d010b0074389857c807b002400e82970006002c042803d0196024c04a9329102a447c16b80d59a8a4d8c68940cb807a021400483d7004a00741fc8815223e01e491481070222592c6d140a7882e3412042c037001608b400e8297007a0214034803f0126025406583eb03fe1c4c05340cb801604bc0424095aa7e3052042c03d003a5dcc03c403d807a024c298800880df0484b53403d801200946e98eb31b6100261eb801d052e000c01e806d001601541c280cb07f220543c5911f0f46021404a806f000a00247808c7118ea0b5c71c84c1209e550c8ec85450252106420990530d9a16b492b40cb800600dc0058055070a00fc034822d003a0a5c04281ff0e263bf41f580a7824209fc541833301120c2c186824d077e1dbc32c86df0a2902160d18037007a0f5c8b9403d81ae024c02a403787ae000c01b803d019602140179323274a0ba475984f11d5e4394990810701a9021601b80cb007a0f5c012801d010a036c049922910e637840838b7d08be5e7a042c0850126029a065c03d07ae032c06c80da8197032cbb9801c81b700dc69e40cb807a0f5c06580d9014d032e0498084814f00f401b8d5b1d6634a2042c03d006e00946f28eb31b6500f60998037804a025c01b803d265220543fb848d003a025c04c802500065fd4a76808503b2341420b8367010f13c43b24085804a36ec8a88cf880ab00940e04037807a0f5c01b805480f3009467d40558132009409a403d8006025c6e4802580aa00f401283d9003a008404294cb00f24e0c87285050822545c7434079810a01e402a4085807a0132041c0cb04f1015601e8025003a008402a922904024c4404197a50d1d020e01e85490039015602a803d07b2007401080031ada0ff4409879507b602140438001024a049c9aa83011b1d015601e802507b200740108055013208049c1881510264c440fc87a30f2a3d947f98e5880ab000c00e8021007a009414b8d5f184e01546c797a505ae348a02ac083000600f400e80211ada309c01283d9052e4e0c40a88130fee1e5402a84f106ce0dac2088001014e03ea041c01d007a0084131403d80fe00f4144808281ab1044a1f801c8107020c06a80db2652204c3ca80e72556049cb8d8001003a00949148107040207e44158e3e81cf00740128201007a3bc4bd281f91c6d036e06a808307b2036cb8d80010a310356012801d2ee6035206dc03d1a79020e03f803d051200f41ec807f003a008400180832652204c3ca80d703f2221c04381271c71035601e97168107009400e8003040234fa01ec025003a5a8c01e808300fe220401e8083005e007401281f703b20f6401094d9037e4d4c2788107082251dc0ce853305862bac02c91f68107009400e803d01060f6414b80032706141463b82d71c71025600e82970006043c58f8ca705ad020e02a9383007a00941ec8505003a14440018c7702da38e201ec095013200f41ec83f5102a1fdc02a84f106ce105c6a24055804a0764b28403d812a009404c9329102a204c3fb8795007a0004b43403d87b2459c0418125007900de017801d07ea0da440a4025804a015406d803707b201fc00e8021000606440739173005e4c8c770402580aa036c1ec80d501f20092073c0db003a008400182391d85036e01b807f0512015401b83d9003a035407383f910261e5406d803101da072c955812710ca0ed49aa8e8081b703541ec805501ce0fe4409879501b6072c81083571db9036e06a83d900aa0fe440980371d5e12bc06d40e781ce03e6bd3801c81cf015406a80e7006213d2076c03107b24d5477840e78942035402a80db2b42045206dc0371d5e34a4bd28e6f1c4a04943f240d580aa035c00e80031e025e941da8e3880ab0154031d73b00390156b8b803781aa015401783d9264600dc00e802101b6018c77040db80aa01e406a40d9805e036400e4055803a02640e6803781aa00dc03180d5006e00c402a809909e900de0058055006e0f6406a802f26463b24022807f003a544c44081bf274a10442af8107021213c471682672b12028cadd8ee309be030c16184f680ab035403c805481b34384a8984732749015606a801d01320154278953b01aa026429840d5812a0f6400181a3005a4c8c7808095034600b41ec80d5003a0a5c0019321021231dc71c871300d6) (q (ReplayFast.packedGroup 6 0x452066c0ed019a062a018c25b0062094c08a94b7001500c6018825b04b20f2c2af82530be60f0408a808509fa48ac0c28107021205ec38881c503f60cec11894bd09b900c612d825d04c6094c03c810f0061097612c825b04ba098e08b803923a2045212fd69b06765eda12ec71303f6094c06880f70ba2200ca14403184a6034407b803126a1096e12c825b04ba0f1cbcc8045298a1044287825f04ce4a340b482a105d5097e1298085005a002c0bd96cf2062413a12ed28904b7096c042811704a600b412e425baabe096a12ed42910061e2c984800a84b7045ca27817a84b30964129807f18d23c1c6258e9684b3094c12c855f0be64a241cb804504ae506c13381cf0b4e312c03c977b02bd096612c955f04b6094c0eb81d3036200b4a14967f2611096e1298c4b0109096612982591896074ca27817884b303dca27815e84af0e9c1db974884ab042c09396c7209d094e04c800881df5674077424f87e217c2126c111050d02a667280a8825b008421840cf99ca033a003c22d000d007e00f812c849311c49f5424784da0d8200dc655003509161f783148487150438a423d83e2073a117c185007605ea0f9c41706aa00b42d381f30a06102a114c5210856529208ccc69022902be4408114812b42ac08a4031acfe50a2000c0090002455c018973b039d00c604c822907ca0f3408a8123106e4c4408f803108d2444415c9263024a0bb422392e525c20cfc04a4031810a111c093817a801f04c40a64001a87a03f4b9d8cab0be618ec08c852d00023a8409981db033608bc106965f088e01145ab8125024e02bc0c540018be618ec29680010062003c0de81a309fa2eac02d8b0a8063072c0e188370061000606880a703ae20dc0004119ae76046211dc127026d08e606c944f0269046608c80bd045f17cc31d810307ca08dc29c90232852072c40188070b4e13ec41b90d310c608bc2e785fd0d461a9c37187171df6004426a8770846f036400781d2823308dc0268118846f3a8405e81ef814e408c07b403180622ae2000c5a7230e40cc000973710a5003e0de81ef001e00043e4400f837a08340f7800e806b11a401a42318e260f2c1a692e109c612fa117d189264e50a2001c0032a5108ae00183a48453000c2594227800609aa111c00304dd088600194788437000c7ec42178006311a105c00319b908260018cd08407000c6c242018006346a0ffc0031b0d07e60018ce283eb000c66f41df800633520edc0031fa9075e0018ed683a7000c7d441cf80063c820e6c0031f9d072e0018f5a8387000c79f41c180063d720dfc0031ea906ee0018c96836f000c6bf41b180063f1a0d5c0031f8506a60018d80834b000c7e941a380063e1a0d0c0031ee5067e0018f80833b000c7c1419b80063e120cbc0031f1106560018fd08327000c7e4419180063d5a0c5c0031cf106160018c7e82ff000c72e417b800638f20bcc0031cf505b60018e7c82bf000c715414d800639da0a3c0031ce905060018e7e826f000c73541358006393a099c0031eb104be0018fcc8253000c66c412380063bba08bc0031e1904560018efe821b000c78e410380063c7a07fc0031e4903f60018dcc81f7000c79140f980063eaa07bc0031d8d03b60018fa681cf000c6b840db80063e8a06cc0031e95035e0018cbc81ab000c7d640d180063aea065c0031da5029e0018eac812b000c76d408580063a6a03cc0031da1018e0018d2e80ab000c76c404d80063172025c0031ac501260018d54807b000c6c140378006305a012c0031c0d00760018d02801f1f2411b800f02be1f12005c0031e3500266a180038012000c01797c7003a008401b803d1e59002601b803d00120074010802500160134024839901264f346c784170096136459e8d970d2a4d54669904d0062093c10b404b803a008401e8009004a024c005804d006e363c2af84a50062036c1cf83808093002c012803d003a008402a4025807a009400e8021038500de01b8049003a012c004839919da151c1ff942a809700240248399006e33b42a393cd07d600f400e80210016075c034829708c610e42bb812124610126005803d01b1000e001801d004200f478440378096012401e801d0042032c01b4055812635ea026c03d0012009400e8021000635b41698f7c8097012c00e803d0042013477c80090abe5ca2026c03d003a008402a80970099015601e8025003a008468680991bd1012e01e8025003a008400181a91be900f601e80550096025c004801d07fe01e201ec03d07ae018c8b98009003a000c1ff8e9680c7015404b81328097012c042803c809700f40058055012e0f5c004801d0006012c7758efd05ea45cc78581a30e0e03da025c055012e00f41eb800306320154004800b02820e649e683eb00060e1400e83cb00d20a5c7818e970096034421c81e100c5015601e806d00aa026a03cc03d005e01b41eb887721c1015602a803d11ae002201ec03d012601e401e809509b2002400e82f907322e843178d4705ea353a04ac079007a025c1eb809507f2205488f8009003a008405380d5084a107a053c3f9102a447c0058097003a00842078417209e502c68c84251a5902560dd803c80f300f4049803d07ae002403c82f907320fac5448ced085e15341fc88130fbe002c04a803f00120a5c6a3955d21de) (ReplayFast.packedGroup 6 0xecc5c091430d962a2c23a4035801e044460984d9014601ac096839d006a01f41d5916b05ce4a6c9bd8649086e53848c681a700bd00d60078111014601ac12683b3077a0f3c0288047006a55341708a6d155e054c5c04035a68a53843958620801f04440228267001e45ac173929b146610dc16a814e801f01140518471079e01642454007803201fc03b90ed084e001c1f684632abe198cb8c93a100b20202003d15722a6109c876801900fe00d400781490156047c13892b12b1e0164171909101920b0c9d4827d010e13740ab873f000e1dbc552844f155901de00c807f0156019c08f83cd00ee029c1f684630cce14f42d280cd017a198c07f817b024e033cb5295f1079a047c0339169227256f434480c8819f0cfc1e6806701ca01440ae85570f521e9c8b490d30f2a4afcae781d2817b01fcb898185017903362318100814f0f34988811f08ee0064000807f0572003c0a480a709ba02fc19f8aa905ee126424d8a8b1156038a05fc1a527fa0352053c22d0e7e04b4003839d155e1cfc3b487670ede1d6c55a818d156e029c551407781560f340338ce507d20114254807708c6199c29e91690b6e497437f95bc80ef01fc0558ce507d2011425480bd103e0064116800f029201dc05580190e7e001c08f80bf2d4a01fc67283e9008a12a405e8149001e0f349888067019a031c84880c324364ab4177848513e62aa40ab8a46819b0fa42548393272218148c9917b085213b205fc04507d20f3403380e900b250648758605088211948c940bd879a019c93282b928c211bc16d916881575c6400c40a78cd20ce49c5409ba5ba134a04cd0a1290e0412043c9f513de11244f84081884e04849dc96a522520a0cbc640198032048a02ac3c9019e207cba440198132006201dc117256e043200cc019001100e63cd92be806741c40394019803201fc63481228033073c00c8033022a048c0ec803900760ad4005403b8076045c120817a80770764b5780e502f6049c26087a9038d00e60ec803900760ad4104403983b2043c081803b2ca2044ca8b869f0d360dcc538403380320454019800b2abe02f41108039265a01cc084815e80731e243ca80390426057a01cc02d02f648cc08b4033821e00cc1108072806700c43c887890f1e1ecc3d087ab044200e402a80cd0066057c12080f68067043c27d85cd0dd21bac019817a80ab095c02290ff0a9e4a348df83af00560274b4f817a807300e408980a30f2a045c9fe92bf2efe043201cc257083900ce08787a1005a049c07a82df02b6213c0be40198782000400c821b0396082c0d1862b03ca00cc28f823f075100ce40f81d322ae06c41208179021e00e41ef820b03ae00b40c190110066073200cc07f003204540f0806d0a3e594404d40198782000400c81c10376070c053881f22ae00b406c81bf24660f7c01c810f026a060c8088191006704940404019878200040689157010e02ac8ab80e50f12002c1cd81e500be00cc3ca923522ae2fec00c862b1b7e04340b8811704824afc09280be803300cc0008055032603e4016932d07be09043c4818302da1e540ca8113003103460cb80d1103e00b499681a124661e2401c817f0f2a028c95f9235024a06740898ce6810f455c05581e507360f04043862b1b7e455c3c787ab0016043c0e38159024a04c40868171017f3b540bd40aba65a01e41109444810f455c00081f500aa064c996810f0f1e1eac0ac81c7024a04c40b68195010305c476a403181f6000608c81cf006201fc040806d287a0002040c00b006202ac0438365082e0ca4042816b228607f43308649075602040a84031806251ec05540af8146044421b91cf056e556c153918d02c6163a055c119022a02bc1e49143015e01b405f80ab001601b405580310266328c0c5811b0f3220140819429046e07ba0c5c1330be618ec1e48067041a01fc08880a309a208945a784d9261a11bc02e84bb05ca0f0c060805914f904ce1e4839b26da4f8c2088133039e05461f285a704aa05ea099c07f0222304c0c2875e823740ac11d92aa801f049c00740bf817e0466bd380ae817f02bc01881c3017e00c4036807f037e09c400040bf8792450c01881cb0b4e0f9405380bf0266328c11c823709f6044401c973d164d02fe1e481bb18da0e6c9b693e3082209543af8134815f00c4b8b40ab80fe0002043c123006300c404396e9015d021e04380ab04a602e6a5b8114815702ac05f80b9020502fe8f681ce817302ac1298087021e07642f981cf03ee493429291e714860b0c05f8a508157021c12985a72ef608ba043c087015602be2af825300fe02ba055c4930015021e129807f01565fac055800b00fe094c08c80b903ee0f040ec818b022e04540f987130ba2208404381072ca2054413f8a8312c2595c29185110822504407280e92a0a07e408d4087810e48aa0f9c04503ee484425481f70ad9062e03f8253023202e40fb81d90be60df429c942927fa0e745218aed1006201c404810d022a1e2c3fb85d110461e745dd9351055a1b8c95f80ff02a6159c3a5411984a601fc2de8118815702ac0054031831600c4129810300fe07cc0e79223015d07ce12983e50b4e0884005977b288a1e243ca845d010a05ec08681fb03e604520fdc185078205c420f811725024afa0c5c0310206094c03f888122ae)))) (q (q (ReplayFast.packedGroup 6 0x10e150806901c20fec21f4037854a0a8414e8291187201a40698378802f0dc42f691a4802b0b0ca074005ac6e0f141ba839b29424efc0128c39012e00fc002829f002e111400a80370e7e010c02a870727e1010e1e294a106ea0e6c9df829b20ca0a7c61c803f00d20fc410f81c90c420ef427384950e060aaa01bc3c506ea0e6c9ef8025002a528401f93bf000a005c22282b0802b009401f93bf078a52840028017002a137200bc29b00d20fbcab4846329d6051499e84d309ce499c88d802b0cb65ebc8f385ba802b00941e294a106ea0e6c9df80050536419461c809700d21cfc38584d5002a0cc419a801700aa0fc40378620802f0a7cb774015878a1354002873f004a0a7c1ba839b1872025c01f80692f125bbc02a4013805615ec006c163048d00161e283750736009404b8005001a004c1df8015027e07140084015800a003401283c500264efca508c3900d2052c1f784630786139c00a8a412dfa07e490186fe802b00140a58463078a5602009c70b214a57140a5400d801a0f141ba839b0d4e040a006c3c529420dd41cd80250e7e4f7c04b83bf179e009404b873f077e2f945208bdd08960842002c3c5277e5284012803f00d200141f784632a020f0c273800d24ce446c01581af150605a2006c3ef00d2118c1e192f509a6135430980610e6d00161e2837507365284222800505624e7c9ef4005878a528422283c529420dd41cd8025012e137438590a50126012403380590e7e4efc2788c3900d200dc025800500aa00441f895252cd61da43048537090e4cf2002c06523ce01ac095815b0f521e9c3d187df24aa0aec0098005001a005407b8043002d01ae0ef96ee8097085c0a681370866009404b84dd0e7e30e403481212dde29943b78010806f00941e2809709ba1c2c852873f06ea0e6c9df8c39007e01a408396ed012200dc10b85d300aa08743414037804a025c26e870b020e5bb41e294a106ea4294049804900ce1cfc9df8c3900d2042401b80e70352174c219812b0d0600441288aa68093009404b8049026a04240254067878a0dd402c84dd0e161cfc1cd93bf00ce0b0c9dc406788ee009404b807500ce0554560844f1575019e02d805900ce28ac04389f9144a19cc1898233141a01ac518407580b601640338477004a025c034807500ee021c4fb8153046602d45058a29090e023c2ec84350c7501de2268155157d01d6033844b089228ac04389ff0ce60c4c1198a0f147e01ae2ec863b0c2217cc9c58a2c80cf019c035844b089227fc11a8a0880d701ac2268b2b046a2bea035c9f7046a2802033c06700d6113c57a8235164501ae57f82351665019e4fc82351405012e0128097026a064441880d8805b00b40848135067e0502016c049067e07fa012c00101f9007604b81228007000401a8021000600940a381b7035601e40d8810900ea4cb40cf87890fbe0aec04f80da8007000401a80210006023423f8825105220b43d087df0ff21e4c016801d040608040d4806305764b0c073809f009500b69848005005a057c92a80ca80c311b436b83c280bb0c1418480b30055015631d801080a304ac9a887890f1e1f7c3d5955d24d621b201ac0fd012e00d201cc27314f2069421980d4806b002c09180fb00a200e40498223007e01a402a941309b2073c022803504ce028c0898a5b14fe0814270863b003206241cd860080ab024c04681cf008a002403987910f121e3c42d902f22f213c4030817b08be413caf18411022e0e5c1bc40398072014609197a70012015407d820f244600fc1158051288a5e643c488010206045c9108185021a5294034855707de06e49639203085e486408b4055af4e02e40044051845651143c7902f021e08a4034841108460bc49b3904f021a116c11383ef2826481c10b92128077024c004402380d2008a01cc0f1022900c61cd94c6801f28e40388172800300c40108000800f043c0194001800203ec01d800f000e02ac0338055001604741e4807d02f6049c085845f022e469c07980390f2e0274072911f0dda4c7a022c1f1001100ee03f80ab0222304c035800f00aa001c005803b0222268c19583c900fa028c02e850905ca16dc8af80c123520144151816904cd010e07681bd01ed00d608780088033028c035834104fe556428981650b220662007c00f000e002c0bd816f0229003e0038019045a01fc03580a3001e0fb423780ab02224c34609929b027600d4022804309be440c0ea807700f64d64116908d0366020a03bd30d027611bc088929b07da440c0ea9263014601ac03e935905ca0a9c8af80c10a9642b494780590b42141c26440438c521ca4986813b08de044494d80a300d64d6402182a703665962022c111182600d40888c13045a01141d6930d027611bc088929b07da028c0358b47015e01dc1339359231901161ce846f24c60444051806b045a5cb4284807d26b20b9429685a5034e457c060945100a2011c575819b03b6568c7504035814608b4022881f0152099c01a83ad00ef11bc9468053035e026201ac3ed008a12a423781112536498c98680a300fa4d64172865104c9003e0038019045a01fc26c80ab0222003c01a80bf067e01dc1d5916b05ce4a6c9bd927f211a4a3ca708b871716113450f407780fe00d408884d9014601f412683cf01d6014402c8267077a) (q (ReplayFast.packedGroup 6 0x4f45b38097077e1ca42fb895f00b249bc3b4966b2c39003e01b802500520fc400f803123ce005461c8097007e003c39f80112ad21ca40098bc3007a5e6c0da8b670035004e007801f23ce009404b873f002200cc1d69145004a00a400f8c3900b220640528185002d003e0198037004a00a41f8801f0062479c002809700d2137c009801117be149c1b890370486003ca12853b0b7229ba009c025000a137c014801f187200fc03495690da6010c1d685b9228a493c052801280870094002803309be00a4369801f1872005401f956916ce01a4021804902ca57342a89136809300940348c39003e00a40198043228a0eac00284df0da6005401f956916ce00dc1f880312f361cbc024864f2236490c025835f0116186a025c2852781012601891e70d661c545868a7b2e5656ba021c5270a260dc40ba403d8e7e0c6c008403386ea0eb41bc8037004a00a41f8801f0062005461c8097007e00f41df8033030a010c80180530c4211140e48725029609248d24043803e00a40128015030a00fc61c910124dd00ce012801f00620de42898029007e01a40d6972b008e421c9a5805f20060394051858f024a50440f5808d0066002201ec03f0092144c1f88c3900d22f0cbcd807116ce2bbc7fe804720060294ae9872f234900de012802907e2007c0188015000a30e401f8027294243fc1cb953f009e0eb41bc803709e6553a01bc54f009e009401f934b200600dc25b84d8806f0094a9f803f2a9e009404b803f00d205141939091071214040c48083024500a600080050069007e000803d003e0014012803507e200dc1ba8379075a00a404592448053000401b8375075a009404b8005006a00849f18b2f040a0de41f8803d003e30e401f80490116010c310861d013e009ca029571009e0efc25b94f924fa0284163802880870004012801f000a00d401b808b007e0de4024802105c6412404b93e306ea0eb4597820507e200f400a8a3922362c5c02584d9027e59acab482dd00850126823867f145e017a01bc005003e00540128397006e04fc02440378002009404b80050736005400f80350042024c5978205072e022c02c8037051e012402a80a11482012a02ad0d70d72193c33f911b228a0eac1d691c90ed232ca01bc00100b2009400f808b012e00141cd8015006a00840498b2f040a0e5c1f8803d187200fc03480371106012c16180c522ee029402a869b0d720a9c33e8327065a0c1202ac001006a008401280970736024c1028397187200fc0348293051a012416e82c900ba51d433e8761227232ca025c04b14062ccc2278b228097012c500844d1655012e2258449141100f6000801f002a00140128035007a0e6c1cb8049097a13143948093000200d40108025012e08145978b2d164a112c2248a05146a2cda024c001006a0084012809709b211140498205165e045c942810c807b00040128005006a008404b8093040a2cbc01e800509b22c5a01ec001004a007c00280350d3a30e40458375075a0eac0108097012608141bc8335002a00fc09f84c50e5e1ca48408027007a017c80c8607008700840128097007e01a402984e52e5614ac34680ad060500f6012809703aa06b4029401f8002001401a8015000a009404b803f00d200841f890030126081410e8b2f003e45141bc83ab07360e5c01b924309b22cd41038611152e012201bd2670806446a00fc0250126025c0108205165e00fc801821d07e2001403497af0056007c1cd839700b20dc49339049006e0efc304861107860c1c28484cd28da1d9cb35805c806f00840128097009600941f8806924860ef451c831b097240dc050401f804a00fc034802b006e400c049978907e2008400a800518720dd402f83ab0086078c00f8dbf24de0b1c1669267248600f200fc025007e0fc48019789012e18a42c2861109be4064267801f152e2cec59b8b150e8a0692021c3ab004a00fc1f89003040e024c010809705c6010c306861101363fdc02484d9152d01260c8812f035240d40654043875a0eac012803f20060fc4049978900422f0c93782c7059a00f40219242807b009404b818e806f009401f9003043a0fc4bc48021002a001461c809700ae016c1ba8379075a0b2c01b81e7058a0b8c01e80490097004439f84db166901261ba83ab004a00fc1f89003000a490c1ba8379002a0014021c02105c60eb4012803f25ba1854272824f24fa12d426f403d86ea0eac012803f20060fc400a80050c1a00f496e9242807b13640504037854e07a42c48bc2802b000400280251872025c034829105420a94ac1803507e200540a1803703d2016c0b88379030e490a01bc025002a560c0a182a100d200dcbd7877c806f00040129583000a00d401b839b00925abc02180150126008404b8143040a2cbc152829118720a741508245040e0fc401f8069228a0eac92180dd01c2011c0b0803d0096041cac7403d807a080cb608062809701cc3c887c70096072c0ed8c0503ad012e08180850496048a021c001004a001401a801502860fc4ac182a1052201a4021803707361ae4326867f02d2451407083ab2485010e7ff805b06f1005600080252b06001401a804905420a4404b809f09b2010c51380151ffe46840f440158002001401284d92b0600d404f80430092289c01b839b0029012602c8057006d) (ReplayFast.packedGroup 5 0x504c005800108224f9c22f817a800700040128021189e0454211842707e201b401f80690aae104426c8013087e001c00181130146099c195813d26b2003c008917d02ce46a2008c2a32d69003e01f8267014601a42ab80910082008c32a92c4800f00040128021189e0454213842309b2004c21f842b00da00fc0348557012e001c0f0839b21de10c428f90e703a2180402f83a90d6e00648d480e90176167c329860b2f120c9c5c0802d0071001e00080250042313c08a842708461364009843f08560fc4036803f00d2155c0089525024a003c88086b91442039407480b10aea011c0b18007041244e493982a6801f009401f80010042313c08a842b084601a42ab837300b2016caac8295008e588c00a829f2272003a00ac025012e54940008021189e04542158423084e0fc401f80690aae052c14882a50d7244e48d480150e4a1882008c001004a008462781150846109c26c8013087e10ac1f88069012e087c00b836f06e6004439f9763077e090c0b9853a8023009410f821d04fe0fc40108001082201a404b80110c120f0c22d801b03ba03ac10c810726ce002a00dc08b00820164329955922fd005e01280010042313c08a8423087e00fc03485572202022c020818524dd00561df8351031d004e0008423004a0fc4034803f21fe009c04f838908823fdc06f96af012206043068b34801354fc06b400580d21c8a000c005004a005c0008121001900060028115000200d40128c4f0036029404e8015007e01a42ab8013079601a40c2800902f600bc859810d07de118c1e192312425006e00080150036004c01280c301ca00d400e8c4f01f600240bd93cf02121e3c3d593f301fe4bf408683e100a100760028114802b00040128005006a071400a401b803a009200bc021002b313c08a401381260092006c001006900160128093003e00c40818025003e00c4014800509e20de48a283ad001e0614006400f872e0fc401f9789043e0cd402d86212e564162006c00509e2007c00a802518722d9c13f800d03310016002800b004a025c091801f23ce073c0048033008a003c012810f008a007c0148185002a30e401f80730f221e243c7885b0fbe1eac817827f0b920e840bd8139021a55a45b38059278620640528016801f007c8f38029001e0614012809700620efc019803707e200540028c39007e01a409e925116ce004c26c8445049200ac00d87550c161d3c3928ad514f60bec077401ba4a209240158b670062006c9e0920105860bf417787748057149c1b8826080370924928802b2c46058c153801b0ec21abc89c866505b61b8200dd62306965192009c025007e))) (q (ReplayFast.packedGroup 2 0x1a7c0fa953f001204a40ef839d173500160f58005037607b40264005804200341e58421085201a42ab921304be0224002800709ba1dbc0bb82810a5e02dc5084007879610a4034855704be1c4c09087110936119c8bd8a11016e0852001c0010822000c00684270129000e01280010042313c08a84270006) (q (ReplayFast.packedGroup 1 0x34010823d024500160f58025007e025c0008115189e008400681210e260f2c002827f12c230ec185830d06460d4497080c7001202243b780068013) (ReplayFast.packedGroup 0 0x100760092000c025012e00040018005084e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40289 : (runProg 6 (evenMask 217) (s40289,get4 s40289 0) p40289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,Z4957,Z1140,Z1140⟩,⟨(R u57 Z2070 57),Z6032,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2830 u56 56),Z7142,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1351 94),(R Z5175 u48 48),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6426 u21 21) u85 85),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z2975 121),Z7383,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u94 Z1546 94),(R Z5398 u48 48),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2559,Z6892,Z2559,Z2559⟩,⟨Z3195,(R (R Z7591 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z910,Z4552,Z910,Z910⟩,⟨(R Z1787 u36 36),(R (R Z5710 u36 36) u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,(R Z7011 u104 104),Z2682,Z2682⟩,⟨Z3322,(R Z7742 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1195 u85 85),(R (R Z5014 u36 36) u48 48),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2150 74),Z6088,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2858,Z7171,Z2858,Z2858⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3958 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z5255,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z6536,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7497 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z4342 u48 48),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u27 Z1572 27),(R Z5472 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,Z6929,Z2584,Z2584⟩,⟨Z3234,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2698,Z7054,Z2698,Z2698⟩,⟨Z3441,Z7766,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1231,Z5054,Z1231,Z1231⟩,⟨(R Z2219 u108 108),Z6254,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u104 104),(R (R Z7327 u21 21) u85 85),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4122,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z5289,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,Z6580,Z2424,Z2424⟩,⟨(R u57 Z3110 57),Z7528,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z766,Z4412,Z766,Z766⟩,⟨(R Z1628 u30 30),(R Z5503 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2619,(R (R Z6962 u21 21) u85 85),Z2619,Z2619⟩,⟨Z3265,Z7646,Z3265,Z3265⟩⟩,⟨⟨Z1007,(R Z4666 u48 48),Z1007,Z1007⟩,⟨(R u101 Z1903 101),(R Z5788 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2760,Z7092,Z2760,Z2760⟩,⟨Z3543,Z7795,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),Z6380,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2943 121),Z7357,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4192,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1528 94),Z5358,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u57 Z2490 57),(R Z6626 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3155,Z7555,Z3155,Z3155⟩⟩,⟨⟨Z830,(R Z4486 u48 48),Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5637 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z6992,Z2649,Z2649⟩,⟨Z3301,Z7674,Z3301,Z3301⟩⟩,⟨⟨(R u68 Z1031 68),Z4724,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1972 37),(R Z5840 u48 48),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,Z7112,Z2796,Z2796⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1154,Z4963,Z1154,Z1154⟩,⟨(R u121 Z2102 121),(R (R Z6049 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2836,(R Z7148 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u72 Z331 72),Z3879,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1377 27),(R Z5183 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R (R Z6438 u21 21) u85 85),Z2362,Z2362⟩,⟨(R u121 Z2979 121),Z7388,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4288 u48 48),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1550 94),(R Z5402 u48 48),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2568,Z6897,Z2568,Z2568⟩,⟨(R u94 Z3199 94),(R (R Z7595 u21 21) u85 85),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z916,(R Z4568 u36 36),Z916,Z916⟩,⟨Z1811,(R (R Z5734 u48 48) u56 56),Z1811,Z1811⟩,⟨Z2686,Z7022,Z2686,Z2686⟩,⟨Z3372,(R Z7746 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,(R Z5025 u56 56),Z1199,Z1199⟩,⟨(R u74 Z2162 74),Z6098,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2890,Z7311,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5261 u48 48),Z1394,Z1394⟩,⟨(R Z2403 u48 48),Z6549,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u44 Z3072 44),Z7502,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4354 u56 56),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1586 91),(R Z5477 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,Z6947,Z2588,Z2588⟩,⟨Z3245,(R (R Z7619 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z967 91),(R Z4636 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R Z5774 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2706 37),Z7059,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3470,(R Z7773 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1235 72),(R Z5069 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2226 44),Z6270,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4150 u36 36),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1427 91),(R Z5295 u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,Z6594,Z2429,Z2429⟩,⟨(R u57 Z3117 57),Z7533,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4432 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1643 94),(R Z5535 u48 48),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2626,(R (R Z6967 u21 21) u85 85),Z2626,Z2626⟩,⟨(R (R Z3288 u48 48) u56 56),Z7650,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R Z1014 u4 4),Z4676,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1938 101),(R (R Z5798 u48 48) u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7097 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3551,(R Z7806 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3835,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5145,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z6390,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2947 57),Z7361,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z4212,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u94 Z1533 94),(R (R Z5375 u36 36) u48 48),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2523 121),Z6662,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3172,Z7564,Z3172,Z3172⟩⟩,⟨⟨(R Z878 u85 85),Z4502,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5668 u36 36) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6997,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3307,Z7679,Z3307,Z3307⟩⟩,⟨⟨Z1037,Z4910,Z1037,Z1037⟩,⟨(R u101 Z1996 101),(R (R Z5849 u48 48) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2801,Z7116,Z2801,Z2801⟩,⟨Z3596,Z7844,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1170 u21 21),Z4979,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2117,Z6056,Z2117,Z2117⟩,⟨Z2841,Z7160,Z2841,Z2841⟩⟩,⟨⟨Z352,Z3883,Z352,Z352⟩,⟨(R u91 Z1381 91),(R Z5189 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,Z6454,Z2371,Z2371⟩,⟨Z2998,Z7395,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z702 74),Z4304,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1558 27),(R Z5413 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,Z6918,Z2574,Z2574⟩,⟨(R u94 Z3203 94),(R (R Z7600 u21 21) u85 85),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z924,(R Z4580 u36 36),Z924,Z924⟩,⟨Z1815,(R (R Z5754 u36 36) u48 48),Z1815,Z1815⟩,⟨Z2690,Z7026,Z2690,Z2690⟩,⟨Z3378,Z7756,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,(R Z5032 u56 56),Z1203,Z1203⟩,⟨(R u44 Z2172 44),Z6134,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2898,Z7317,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z489 74),(R Z4084 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1398 27),(R Z5271 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2409,Z6556,Z2409,Z2409⟩,⟨Z3096,Z7507,Z3096,Z3096⟩⟩,⟨⟨(R u16 Z733 16),Z4368,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1596 91),(R Z5484 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2592,Z6953,Z2592,Z2592⟩,⟨Z3252,(R (R Z7624 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z977 91),(R Z4652 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z5778 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3491,Z7783,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3809,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u72 Z1241 72),Z5082,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z6352 u21 21) u85 85),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2934 121),Z7337,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4162 u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R Z5308 u56 56),Z1447,Z1447⟩,⟨Z2433,(R Z6608 u104 104),Z2433,Z2433⟩,⟨(R u121 Z3136 121),(R Z7540 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4452,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1657 u80 80),(R Z5569 u48 48),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2633,Z6972,Z2633,Z2633⟩,⟨Z3293,Z7656,Z3293,Z3293⟩⟩,⟨⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R Z1957 u104 104),(R Z5812 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2781,(R (R Z7102 u21 21) u85 85),Z2781,Z2781⟩,⟨Z3568,(R Z7810 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3859,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1307,(R Z5152 u36 36),Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R (R Z6409 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2951 57),Z7367,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z634,(R Z4240 u56 56),Z634,Z634⟩,⟨(R u94 Z1538 94),(R Z5379 u36 36),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2541,Z6680,Z2541,Z2541⟩,⟨(R Z3181 u30 30),(R (R Z7572 u21 21) u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z896,Z4524,Z896,Z896⟩,⟨Z1750,(R Z5688 u48 48),Z1750,Z1750⟩,⟨Z2674,(R Z7001 u104 104),Z2674,Z2674⟩,⟨Z3311,Z7685,Z3311,Z3311⟩⟩,⟨⟨Z1111,Z4929,Z1111,Z1111⟩,⟨(R u101 Z2000 101),(R Z5853 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2805,Z7133,Z2805,Z2805⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,(R Z4992 u36 36),Z1183,Z1183⟩,⟨(R u44 Z2129 44),Z6080,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2854,Z7165,Z2854,Z2854⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3914,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u91 Z1385 91),(R Z5231 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7492 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z706,Z4320,Z706,Z706⟩,⟨(R u27 Z1565 27),(R Z5467 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,Z6923,Z2580,Z2580⟩,⟨Z3219,(R (R Z7604 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R Z933 u66 66),(R Z4596 u48 48),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u68 Z1854 68),(R (R Z5761 u36 36) u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z7030,Z2694,Z2694⟩,⟨Z3385,Z7760,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3757,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5037 u48 48),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,Z6238,Z2207,Z2207⟩,⟨Z2907,(R (R Z7322 u21 21) u85 85),Z2907,Z2907⟩⟩,⟨⟨(R u74 Z497 74),(R Z4108 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1403 27),(R Z5276 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,Z6568,Z2416,Z2416⟩,⟨(R Z3102 u108 108),Z7522,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z761,(R Z4396 u48 48),Z761,Z761⟩,⟨(R u16 Z1614 16),(R Z5492 u48 48),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2600,Z6957,Z2600,Z2600⟩,⟨Z3260,(R (R Z7629 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z985,(R (R Z4659 u48 48) u56 56),Z985,Z985⟩,⟨(R u101 Z1898 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R Z7087 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3512,Z7788,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3814,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1245,(R Z5092 u36 36),Z1245,Z1245⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6365,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u121 Z2939 121),Z7341,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4176 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1477 94),Z5324,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6616 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R u121 Z3143 121),(R Z7544 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4468,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5591 u48 48),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2644,Z6977,Z2644,Z2644⟩,⟨Z3297,(R Z7663 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u68 Z1027 68),Z4708,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1962 37),(R Z5820 u48 48),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2792,(R (R Z7106 u21 21) u85 85),Z2792,Z2792⟩,⟨Z3575,(R Z7815 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3864,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u94 Z1344 94),(R Z5165 u48 48),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2339,(R (R Z6414 u21 21) u85 85),Z2339,Z2339⟩,⟨(R u57 Z2955 57),(R Z7373 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z644,Z4256,Z644,Z644⟩,⟨(R u94 Z1542 94),(R Z5386 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2553,Z6887,Z2553,Z2553⟩,⟨(R u94 Z3188 94),(R (R Z7576 u21 21) u85 85),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z906,Z4536,Z906,Z906⟩,⟨(R Z1762 u66 66),Z5695,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2678,Z7006,Z2678,Z2678⟩,⟨Z3315,Z7737,Z3315,Z3315⟩⟩,⟨⟨(R u94 Z1135 94),Z4944,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z5869 u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2821,(R Z7137 u104 104),Z2821,Z2821⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1141 94),Z4958,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2093 121),Z6037,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2831 u56 56),Z7143,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R Z5177 u48 48),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6430 u21 21) u85 85),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2976 121),Z7384,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,(R Z4276 u36 36),Z669,Z669⟩,⟨(R u94 Z1547 94),(R (R Z5399 u48 48) u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2560,(R Z6893 u104 104),Z2560,Z2560⟩,⟨Z3196,(R (R Z7592 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z911,(R Z4556 u36 36),Z911,Z911⟩,⟨(R Z1788 u36 36),(R (R Z5713 u36 36) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2683,(R Z7012 u104 104),Z2683,Z2683⟩,⟨Z3326,(R Z7743 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1196 u85 85),(R Z5020 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2152 74),Z6093,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2886,(R (R Z7307 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4052,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),(R Z5258 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,(R Z6538 u104 104),Z2394,Z2394⟩,⟨Z3052,(R (R Z7498 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u94 Z717 94),(R Z4344 u48 48),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1580 91),Z5473,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z6930,Z2585,Z2585⟩,⟨Z3237,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u27 Z945 27),(R Z4622 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R Z5771 u36 36) u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2699,(R (R Z7055 u21 21) u85 85),Z2699,Z2699⟩,⟨Z3443,(R Z7770 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1232,Z5055,Z1232,Z1232⟩,⟨(R Z2220 u108 108),Z6260,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z7328 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4124,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1424 91),(R Z5292 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2425,Z6584,Z2425,Z2425⟩,⟨(R u57 Z3111 57),Z7529,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z768,Z4416,Z768,Z768⟩,⟨(R u94 Z1634 94),(R Z5525 u48 48),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2620,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2620,Z2620⟩,⟨Z3268,Z7647,Z3268,Z3268⟩⟩,⟨⟨(R Z1010 u4 4),(R Z4668 u48 48),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1904 101),(R Z5789 u48 48),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2762,Z7093,Z2762,Z2762⟩,⟨Z3545,(R Z7803 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5134 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6381,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2944 121),Z7358,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4196,Z560,Z560⟩,⟨(R u94 Z1529 94),Z5360,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2511,(R Z6628 u104 104),Z2511,Z2511⟩,⟨Z3158,Z7556,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z859 65),(R Z4488 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5649 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,(R Z6993 u104 104),Z2651,Z2651⟩,⟨Z3302,Z7675,Z3302,Z3302⟩⟩,⟨⟨(R u68 Z1032 68),Z4728,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1973 37),(R Z5841 u48 48),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,Z7113,Z2797,Z2797⟩,⟨Z3591,Z7840,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1156,Z4970,Z1156,Z1156⟩,⟨(R u121 Z2106 121),(R (R Z6050 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,(R Z7149 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z334 72),Z3880,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),Z5184,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2366,(R (R Z6440 u21 21) u85 85),Z2366,Z2366⟩,⟨(R u121 Z2980 121),Z7389,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4292,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1551 94),(R Z5404 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2570,Z6898,Z2570,Z2570⟩,⟨(R u94 Z3200 94),(R (R Z7596 u21 21) u85 85),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z918,(R Z4572 u36 36),Z918,Z918⟩,⟨Z1812,(R Z5735 u48 48),Z1812,Z1812⟩,⟨Z2687,Z7023,Z2687,Z2687⟩,⟨Z3373,(R Z7747 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3746,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1200 u85 85),Z5027,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2163 74),Z6100,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2892,(R Z7312 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),(R Z5264 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2404 u48 48),Z6550,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3074,Z7503,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z728 16),(R Z4356 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z5478,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2589,Z6949,Z2589,Z2589⟩,⟨Z3246,(R (R Z7620 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z970 91),Z4640,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2708 37),Z7064,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3472,(R Z7774 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z5070,Z1236,Z1236⟩,⟨(R u44 Z2227 44),Z6272,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),Z7333,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,(R Z4152 u36 36),Z512,Z512⟩,⟨(R u91 Z1429 91),(R Z5296 u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z6596,Z2430,Z2430⟩,⟨(R u57 Z3118 57),Z7534,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4442 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1645 94),(R (R Z5544 u36 36) u48 48),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2627,(R (R Z6968 u21 21) u85 85),Z2627,Z2627⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7652 u104 104),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R Z1015 u4 4),(R Z4680 u56 56),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1939 101),(R Z5799 u48 48),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7098 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3563,(R Z7807 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3841,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5148 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),Z6392,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2948 57),(R Z7362 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R Z4216 u36 36),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u94 Z1534 94),(R Z5376 u36 36),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2525 121),Z6664,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3175,(R (R Z7568 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5671 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6998,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3308,Z7680,Z3308,Z3308⟩⟩,⟨⟨Z1095,Z4912,Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z5850 u48 48),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2802,Z7128,Z2802,Z2802⟩,⟨Z3613,Z7846,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1173,Z4983,Z1173,Z1173⟩,⟨(R u44 Z2118 44),Z6062,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2847,Z7161,Z2847,Z2847⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3884,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u91 Z1382 91),Z5196,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,Z6456,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7396,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z4308,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u27 Z1559 27),(R Z5424 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2577,(R (R Z6919 u21 21) u85 85),Z2577,Z2577⟩,⟨(R u94 Z3204 94),(R (R Z7601 u21 21) u85 85),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z927,(R Z4584 u36 36),Z927,Z927⟩,⟨Z1817,(R Z5755 u36 36),Z1817,Z1817⟩,⟨Z2691,Z7027,Z2691,Z2691⟩,⟨Z3380,Z7757,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3753,Z88,Z88⟩,⟨Z1206,Z5034,Z1206,Z1206⟩,⟨(R u44 Z2175 44),Z6136,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2900,Z7318,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z491 74),Z4092,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1399 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,Z6562,Z2411,Z2411⟩,⟨(R Z3099 u108 108),Z7508,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z734 16),Z4380,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1597 91),Z5485,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2593,Z6954,Z2593,Z2593⟩,⟨Z3257,(R (R Z7625 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z979 91),(R Z4656 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),Z7083,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3495,Z7784,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3810,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1242,Z5083,Z1242,Z1242⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6356,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2935 121),Z7338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4164 u48 48),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5320 u48 48),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2434,(R Z6610 u104 104),Z2434,Z2434⟩,⟨(R u121 Z3137 121),(R Z7541 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4456 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1659,(R Z5570 u48 48),Z1659,Z1659⟩,⟨Z2639,Z6973,Z2639,Z2639⟩,⟨Z3294,Z7657,Z3294,Z3294⟩⟩,⟨⟨(R u68 Z1021 68),(R Z4696 u56 56),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1959 37),(R Z5813 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2784,(R (R Z7103 u21 21) u85 85),Z2784,Z2784⟩,⟨Z3570,(R Z7811 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3860,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1328 u10 10) u30 30),(R (R Z5153 u36 36) u56 56),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u101 Z2322 101),(R (R Z6410 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2952 57),Z7369,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z640,Z4244,Z640,Z640⟩,⟨(R u94 Z1539 94),(R Z5381 u36 36),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2542,Z6704,Z2542,Z2542⟩,⟨(R Z3183 u30 30),(R (R Z7573 u21 21) u85 85),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z898,(R Z4526 u48 48),Z898,Z898⟩,⟨Z1752,(R (R Z5689 u48 48) u56 56),Z1752,Z1752⟩,⟨Z2675,Z7003,Z2675,Z2675⟩,⟨Z3312,(R Z7733 u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1114,(R Z4930 u48 48),Z1114,Z1114⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z5857 u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2806,Z7134,Z2806,Z2806⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,(R Z4995 u48 48),Z1184,Z1184⟩,⟨(R u44 Z2131 44),Z6082,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2855,Z7167,Z2855,Z2855⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z3934 u36 36),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R Z5240 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,Z6480,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4328,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1566 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2581,(R Z6924 u104 104),Z2581,Z2581⟩,⟨Z3221,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R Z934 u66 66),Z4604,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u68 Z1860 68),(R Z5763 u36 36),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z7031,Z2695,Z2695⟩,⟨Z3386,Z7761,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5038 u48 48) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2211,(R (R Z6242 u21 21) u85 85),Z2211,Z2211⟩,⟨(R Z2908 u104 104),(R (R Z7323 u21 21) u85 85),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z498 74),Z4112,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1404 27),Z5277,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2417,(R Z6570 u104 104),Z2417,Z2417⟩,⟨(R Z3103 u108 108),(R Z7523 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z763,Z4400,Z763,Z763⟩,⟨(R u16 Z1623 16),(R Z5493 u48 48),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2604,Z6958,Z2604,Z2604⟩,⟨Z3262,(R (R Z7630 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z989,(R (R Z4660 u48 48) u56 56),Z989,Z989⟩,⟨(R u101 Z1899 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2748 u85 85),Z7089,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3538,Z7789,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3816,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u72 Z1246 72),(R Z5095 u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2276,Z6368,Z2276,Z2276⟩,⟨(R u121 Z2940 121),Z7353,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1483 94),Z5328,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6618 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u121 Z3144 121),(R Z7545 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4472,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5595,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2645,Z6978,Z2645,Z2645⟩,⟨Z3298,(R Z7664 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z1028,(R Z4712 u56 56),Z1028,Z1028⟩,⟨(R u37 Z1969 37),Z5829,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2793,Z7108,Z2793,Z2793⟩,⟨Z3577,Z7833,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3866,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5172 u48 48),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2348,(R (R Z6416 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u57 Z2956 57),(R Z7374 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z647,Z4260,Z647,Z647⟩,⟨(R u94 Z1543 94),Z5387,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2554,(R (R Z6888 u21 21) u85 85),Z2554,Z2554⟩,⟨Z3192,(R (R Z7577 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z907,(R Z4540 u56 56),Z907,Z907⟩,⟨(R Z1763 u66 66),Z5699,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2679,Z7007,Z2679,Z2679⟩,⟨Z3316,Z7738,Z3316,Z3316⟩⟩,⟨⟨(R u94 Z1136 94),(R Z4945 u48 48),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5871 u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2824,Z7139,Z2824,Z2824⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u85 85),(R Z4959 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2096 121),Z6038,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2833,Z7144,Z2833,Z2833⟩⟩,⟨⟨(R Z323 u8 8),Z3876,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1353 74),Z5178,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2356,(R (R Z6432 u21 21) u85 85),Z2356,Z2356⟩,⟨(R u121 Z2977 121),Z7385,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,Z4280,Z670,Z670⟩,⟨(R u94 Z1548 94),(R Z5400 u48 48),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2562,Z6895,Z2562,Z2562⟩,⟨(R u94 Z3197 94),(R (R Z7593 u21 21) u85 85),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z913,(R Z4560 u36 36),Z913,Z913⟩,⟨Z1791,(R Z5716 u36 36),Z1791,Z1791⟩,⟨Z2684,(R Z7013 u104 104),Z2684,Z2684⟩,⟨Z3339,(R Z7744 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u85 85),Z5021,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2160,Z6095,Z2160,Z2160⟩,⟨Z2887,Z7308,Z2887,Z2887⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4060,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1392 91),Z5259,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,(R Z6540 u104 104),Z2398,Z2398⟩,⟨(R u44 Z3066 44),(R (R Z7499 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨(R u91 Z1584 91),(R Z5474 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,Z6931,Z2586,Z2586⟩,⟨Z3239,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u27 Z954 27),(R Z4624 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5772 u36 36) u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2700,Z7056,Z2700,Z2700⟩,⟨Z3446,(R Z7771 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u72 Z1233 72),Z5064,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2221 u108 108),(R Z6262 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4128,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1425 91),(R Z5293 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z6588,Z2427,Z2427⟩,⟨(R u57 Z3112 57),Z7530,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z770,Z4420,Z770,Z770⟩,⟨(R u94 Z1636 94),Z5527,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2621,(R (R Z6965 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3271,Z7648,Z3271,Z3271⟩⟩,⟨⟨Z1011,(R Z4670 u48 48),Z1011,Z1011⟩,⟨(R u101 Z1936 101),(R Z5792 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2771,Z7094,Z2771,Z2771⟩,⟨Z3546,(R Z7804 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3830,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5140,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),Z6382,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2945 121),Z7359,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4200,Z565,Z565⟩,⟨(R u94 Z1531 94),(R Z5366 u48 48),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u121 Z2516 121),Z6654,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3160,Z7558,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z866 65),Z4492,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5651,Z1712,Z1712⟩,⟨Z2656,Z6995,Z2656,Z2656⟩,⟨Z3303,Z7676,Z3303,Z3303⟩⟩,⟨⟨(R u68 Z1034 68),Z4732,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1974 37),(R (R Z5847 u48 48) u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2798,Z7114,Z2798,Z2798⟩,⟨Z3593,Z7841,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,Z4971,Z1158,Z1158⟩,⟨(R u121 Z2109 121),(R (R Z6051 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2839,(R Z7150 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z335 72),Z3881,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1379 91),(R Z5187 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R (R Z6441 u21 21) u85 85),Z2367,Z2367⟩,⟨(R u121 Z2981 121),Z7392,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,Z4296,Z680,Z680⟩,⟨(R u94 Z1552 94),(R Z5408 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2571,Z6899,Z2571,Z2571⟩,⟨Z3201,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z920,(R (R Z4574 u36 36) u56 56),Z920,Z920⟩,⟨Z1813,(R Z5736 u48 48),Z1813,Z1813⟩,⟨Z2688,Z7024,Z2688,Z2688⟩,⟨Z3375,Z7754,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨(R Z2164 u108 108),(R (R Z6118 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2894,Z7314,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z486 74),Z4076,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1396 27),Z5265,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2406 u48 48),Z6552,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3089,(R Z7504 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z729 16),Z4360,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1591 91),(R Z5481 u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2590,Z6950,Z2590,Z2590⟩,⟨Z3247,(R (R Z7621 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R Z5776 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2712 37),Z7065,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3475,(R Z7775 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1237 72),(R Z5078 u36 36),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u44 Z2233 44),Z6282,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2932 121),Z7334,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4156,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),(R Z5297 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,Z6598,Z2431,Z2431⟩,⟨(R u57 Z3123 57),Z7536,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4444 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u94 Z1647 94),(R Z5550 u36 36),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2630,(R (R Z6969 u21 21) u85 85),Z2630,Z2630⟩,⟨Z3291,Z7654,Z3291,Z3291⟩⟩,⟨⟨Z1016,Z4684,Z1016,Z1016⟩,⟨(R u101 Z1940 101),(R Z5807 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3564,(R Z7808 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5150 u36 36) u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z6402 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2949 57),Z7364,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R Z4226 u48 48),Z618,Z618⟩,⟨(R u94 Z1535 94),(R Z5377 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2529 121),Z6670,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3179,(R (R Z7569 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z888,(R Z4516 u36 36),Z888,Z888⟩,⟨(R Z1737 u38 38),(R Z5676 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6999,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3309,Z7682,Z3309,Z3309⟩⟩,⟨⟨Z1107,(R Z4914 u48 48),Z1107,Z1107⟩,⟨(R u101 Z1998 101),(R Z5851 u48 48),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2803,(R Z7129 u104 104),Z2803,Z2803⟩,⟨Z3615,Z7849,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1174 u21 21),Z4988,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2119 44),Z6068,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2850,Z7162,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z382 72),Z3886,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1383 91),(R Z5201 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,Z6460,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7489 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4312,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1560 27),(R Z5457 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z6920,Z2578,Z2578⟩,⟨Z3205,(R (R Z7602 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z930 u66 66),(R Z4588 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1847,(R (R Z5757 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2692,Z7028,Z2692,Z2692⟩,⟨Z3382,Z7758,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1212,Z5035,Z1212,Z1212⟩,⟨(R u44 Z2179 44),Z6160,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2903,Z7319,Z2903,Z2903⟩⟩,⟨⟨(R u74 Z492 74),(R Z4096 u48 48),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1400 27),(R Z5274 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z6564,Z2414,Z2414⟩,⟨Z3100,Z7509,Z3100,Z3100⟩⟩,⟨⟨Z737,(R Z4384 u36 36),Z737,Z737⟩,⟨(R u91 Z1598 91),(R (R Z5490 u48 48) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6955,Z2594,Z2594⟩,⟨Z3258,(R (R Z7627 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4657 u48 48) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R Z5780 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),Z7085,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3508,Z7786,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3811,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u72 Z1243 72),(R Z5084 u56 56),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R u44 Z2246 44) u48 48),Z6362,(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨(R u121 Z2936 121),Z7339,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4172,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1470 u30 30),Z5321,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2464,(R Z6612 u104 104),Z2464,Z2464⟩,⟨(R u121 Z3138 121),(R Z7542 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4460,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5571 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2641,(R Z6974 u104 104),Z2641,Z2641⟩,⟨Z3295,(R Z7661 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u68 Z1025 68),Z4700,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1960 37),(R Z5817 u48 48),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2790,(R (R Z7104 u21 21) u85 85),Z2790,Z2790⟩,⟨Z3572,(R Z7812 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5154 u36 36),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2325,(R (R Z6411 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u57 Z2953 57),(R Z7371 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z642,Z4248,Z642,Z642⟩,⟨(R u94 Z1540 94),Z5382,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2547,Z6708,Z2547,Z2547⟩,⟨Z3186,(R (R Z7574 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z901,(R Z4528 u48 48),Z901,Z901⟩,⟨(R Z1760 u66 66),(R Z5690 u48 48),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2676,Z7004,Z2676,Z2676⟩,⟨Z3313,Z7735,Z3313,Z3313⟩⟩,⟨⟨(R u94 Z1132 94),Z4934,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5863 u56 56),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2817,Z7135,Z2817,Z2817⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z4999,Z1193,Z1193⟩,⟨(R Z2142 u10 10),Z6084,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2856,Z7168,Z2856,Z2856⟩⟩,⟨⟨Z406,(R Z3946 u48 48),Z406,Z406⟩,⟨(R u91 Z1388 91),(R Z5251 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,Z6484,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7495 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4332 u36 36),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u27 Z1570 27),(R Z5470 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2582,Z6927,Z2582,Z2582⟩,⟨Z3232,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3232,Z3232⟩⟩,⟨⟨(R Z935 u66 66),(R Z4608 u56 56),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5767 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2696,Z7032,Z2696,Z2696⟩,⟨Z3390,Z7762,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5039 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2214,(R (R Z6244 u21 21) u85 85),Z2214,Z2214⟩,⟨(R Z2909 u104 104),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z501 74),Z4116,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1420,(R Z5281 u56 56),Z1420,Z1420⟩,⟨Z2418,(R Z6572 u104 104),Z2418,Z2418⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨Z764,Z4404,Z764,Z764⟩,⟨Z1624,Z5494,Z1624,Z1624⟩,⟨Z2616,(R (R Z6959 u21 21) u85 85),Z2616,Z2616⟩,⟨Z3263,Z7643,Z3263,Z3263⟩⟩,⟨⟨Z1002,(R Z4662 u48 48),Z1002,Z1002⟩,⟨(R u101 Z1901 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z7090,Z2753,Z2753⟩,⟨Z3539,Z7790,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3817,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u72 Z1247 72),Z5096,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2278 37),(R Z6372 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),(R Z7354 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R Z5333 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6620 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨(R u121 Z3149 121),Z7552,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z4476 u36 36),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5616 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,Z6979,Z2646,Z2646⟩,⟨Z3299,(R Z7665 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u68 Z1029 68),(R Z4716 u56 56),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1970 37),(R Z5832 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2794,Z7109,Z2794,Z2794⟩,⟨Z3579,Z7834,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3868,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1347 74),(R Z5173 u48 48),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R (R Z6418 u21 21) u85 85) u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z2973 121),(R Z7375 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z665,Z4264,Z665,Z665⟩,⟨(R u94 Z1544 94),(R Z5390 u48 48),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2557,Z6889,Z2557,Z2557⟩,⟨(R u94 Z3193 94),(R (R Z7588 u21 21) u85 85),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z908,Z4544,Z908,Z908⟩,⟨Z1765,(R Z5703 u56 56),Z1765,Z1765⟩,⟨Z2680,Z7008,Z2680,Z2680⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z1138 94),(R Z4948 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z6029,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R Z2827 u56 56),Z7140,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,(R Z4962 u56 56),Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6040,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2834,(R Z7146 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z324 u8 8),Z3877,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1371 27),Z5180,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2359,(R (R Z6436 u21 21) u85 85),Z2359,Z2359⟩,⟨(R u121 Z2978 121),Z7386,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨(R u94 Z1549 94),(R Z5401 u48 48),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2563,Z6896,Z2563,Z2563⟩,⟨Z3198,(R (R Z7594 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z914,(R (R Z4564 u36 36) u48 48),Z914,Z914⟩,⟨Z1799,(R Z5725 u48 48),Z1799,Z1799⟩,⟨Z2685,(R Z7015 u104 104),Z2685,Z2685⟩,⟨Z3341,(R Z7745 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u85 85),(R Z5022 u48 48),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2161 74),Z6096,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2889,Z7310,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z5260,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6548,Z2401,Z2401⟩,⟨(R u44 Z3069 44),(R (R Z7500 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z726 16),Z4352,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1585 91),Z5475,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,(R (R Z6946 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3240,(R (R Z7618 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z964 91),Z4632,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R (R Z5773 u36 36) u48 48),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),Z7058,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3469,(R Z7772 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3789,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1234,(R Z5066 u48 48),Z1234,Z1234⟩,⟨Z2222,(R Z6264 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4148,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1426 91),(R (R Z5294 u48 48) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2428,Z6592,Z2428,Z2428⟩,⟨(R u57 Z3116 57),(R Z7531 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4428,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1641,Z5529,Z1641,Z1641⟩,⟨Z2623,(R (R Z6966 u21 21) u85 85),Z2623,Z2623⟩,⟨Z3277,Z7649,Z3277,Z3277⟩⟩,⟨⟨(R Z1013 u4 4),(R Z4672 u48 48),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1937 101),(R Z5796 u48 48),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7095 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3550,(R Z7805 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3833,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5141 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),Z6383,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4204,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u94 Z1532 94),(R Z5369 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2519 121),Z6660,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3166,Z7559,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z872 65),Z4496,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5659 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2662,Z6996,Z2662,Z2662⟩,⟨Z3304,Z7678,Z3304,Z3304⟩⟩,⟨⟨(R u68 Z1035 68),Z4904,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1995 101),(R (R Z5848 u48 48) u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2800,Z7115,Z2800,Z2800⟩,⟨Z3594,Z7843,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1169 u21 21),Z4976,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2112,(R (R Z6052 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2840,Z7159,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z336 72),Z3882,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1380 91),(R Z5188 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2368,(R (R Z6444 u21 21) u85 85),Z2368,Z2368⟩,⟨(R u121 Z2982 121),Z7393,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4300 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1554 27),(R Z5412 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2573,Z6900,Z2573,Z2573⟩,⟨(R u94 Z3202 94),(R (R Z7599 u21 21) u85 85),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z922,(R (R Z4576 u36 36) u56 56),Z922,Z922⟩,⟨Z1814,(R Z5737 u48 48),Z1814,Z1814⟩,⟨Z2689,Z7025,Z2689,Z2689⟩,⟨Z3376,Z7755,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,(R Z5029 u48 48),Z1202,Z1202⟩,⟨Z2170,(R (R Z6120 u21 21) u85 85),Z2170,Z2170⟩,⟨Z2896,Z7315,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z488 74),Z4080,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1397 27),(R (R Z5270 u36 36) u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2407 u48 48),Z6554,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3091,Z7506,Z3091,Z3091⟩⟩,⟨⟨(R u16 Z732 16),Z4364,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1592 91),Z5482,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2591,(R Z6951 u104 104),Z2591,Z2591⟩,⟨Z3251,(R (R Z7623 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),(R Z5777 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2722 u21 21),Z7067,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3489,Z7782,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,(R Z5081 u48 48),Z1240,Z1240⟩,⟨(R u44 Z2239 44),(R (R Z6350 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2933 121),(R Z7335 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4160,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1446,(R Z5299 u56 56),Z1446,Z1446⟩,⟨Z2432,Z6600,Z2432,Z2432⟩,⟨(R u121 Z3132 121),Z7538,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4448,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1650,(R (R Z5568 u48 48) u56 56),Z1650,Z1650⟩,⟨Z2632,(R (R Z6970 u21 21) u85 85),Z2632,Z2632⟩,⟨Z3292,Z7655,Z3292,Z3292⟩⟩,⟨⟨(R u68 Z1018 68),Z4688,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1941 101),(R Z5811 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7101 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3566,(R Z7809 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3858,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5151 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z6404 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2950 57),Z7366,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,Z4236,Z621,Z621⟩,⟨(R u94 Z1537 94),(R (R Z5378 u36 36) u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2537,Z6676,Z2537,Z2537⟩,⟨(R Z3180 u30 30),(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z894,Z4520,Z894,Z894⟩,⟨Z1749,(R Z5680 u48 48),Z1749,Z1749⟩,⟨(R (R Z2673 u36 36) u56 56),Z7000,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3310,Z7683,Z3310,Z3310⟩⟩,⟨⟨Z1108,Z4928,Z1108,Z1108⟩,⟨(R u101 Z1999 101),(R Z5852 u48 48),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2804,Z7132,Z2804,Z2804⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z4990,Z1181,Z1181⟩,⟨(R u44 Z2128 44),(R Z6072 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2853,Z7164,Z2853,Z2853⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3891,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u91 Z1384 91),(R Z5215 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R Z6464 u104 104),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7491 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4316,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1564 27),(R (R Z5466 u36 36) u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2579,Z6922,Z2579,Z2579⟩,⟨Z3211,(R (R Z7603 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u66 66),(R Z4594 u48 48),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1848 68),(R Z5760 u36 36),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z7029,Z2693,Z2693⟩,⟨Z3384,Z7759,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5036 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2181,Z6237,Z2181,Z2181⟩,⟨(R Z2906 u104 104),(R (R Z7320 u21 21) u85 85),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z495 74),Z4104,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),(R Z5275 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,Z6566,Z2415,Z2415⟩,⟨(R Z3101 u108 108),Z7510,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z739,Z4392,Z739,Z739⟩,⟨Z1606,(R Z5491 u48 48),Z1606,Z1606⟩,⟨Z2597,Z6956,Z2597,Z2597⟩,⟨Z3259,(R (R Z7628 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4658 u48 48) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R Z5782 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2738 101),Z7086,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3509,Z7787,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3813,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u72 Z1244 72),Z5085,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6364,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2937 121),Z7340,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4174 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1476 94),(R Z5323 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6614 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u121 Z3142 121),(R Z7543 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4464,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5573 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2642,Z6976,Z2642,Z2642⟩,⟨Z3296,(R Z7662 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z1026,Z4704,Z1026,Z1026⟩,⟨(R u37 Z1961 37),(R (R Z5819 u48 48) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2791,(R (R Z7105 u21 21) u85 85),Z2791,Z2791⟩,⟨Z3574,(R Z7814 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3862,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1331 u10 10),(R Z5156 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2329,(R (R Z6412 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u57 Z2954 57),(R Z7372 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z643,Z4252,Z643,Z643⟩,⟨(R u94 Z1541 94),(R Z5383 u48 48),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2552,Z6885,Z2552,Z2552⟩,⟨Z3187,(R (R Z7575 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z905,Z4532,Z905,Z905⟩,⟨(R Z1761 u66 66),(R Z5691 u48 48),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2677,Z7005,Z2677,Z2677⟩,⟨Z3314,Z7736,Z3314,Z3314⟩⟩,⟨⟨Z1134,Z4943,Z1134,Z1134⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5864 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2819,Z7136,Z2819,Z2819⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1194,(R Z5005 u48 48),Z1194,Z1194⟩,⟨Z2148,Z6086,Z2148,Z2148⟩,⟨Z2857,Z7170,Z2857,Z2857⟩⟩,⟨⟨(R Z429 u10 10),Z3950,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1389 91),Z5253,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,Z6488,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7496 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4341 u48 48),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1571 27),(R Z5471 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2583,Z6928,Z2583,Z2583⟩,⟨Z3233,(R (R (R Z7608 u21 21) u85 85) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z936,Z4612,Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R Z5769 u36 36) u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,Z7034,Z2697,Z2697⟩,⟨Z3405,Z7764,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u72 Z1230 72),(R Z5051 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2217 u108 108),Z6248,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2910 u104 104),(R (R Z7326 u21 21) u85 85),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z504 74),Z4120,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),Z5282,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,Z6578,Z2420,Z2420⟩,⟨(R u57 Z3106 57),Z7526,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,(R Z4408 u56 56),Z765,Z765⟩,⟨(R u16 Z1626 16),Z5496,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2618,(R (R Z6961 u21 21) u85 85),Z2618,Z2618⟩,⟨Z3264,(R Z7644 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z1004,(R Z4664 u48 48),Z1004,Z1004⟩,⟨(R u101 Z1902 101),(R Z5787 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2758,Z7091,Z2758,Z2758⟩,⟨Z3540,Z7791,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3818,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1249,(R Z5108 u48 48),Z1249,Z1249⟩,⟨(R u37 Z2285 37),Z6378,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z7356,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1527 94),(R Z5356 u48 48),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6624 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨(R u121 Z3150 121),Z7554,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4484,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5634 u48 48) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,⟨Z3300,Z7673,Z3300,Z3300⟩⟩,⟨⟨Z1030,(R Z4720 u56 56),Z1030,Z1030⟩,⟨(R u37 Z1971 37),(R (R Z5839 u48 48) u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2795,(R Z7110 u104 104),Z2795,Z2795⟩,⟨Z3587,Z7835,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u94 (R u74 Z1350 74) 94),(R (R Z5174 u48 48) u56 56),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R (R Z6420 u21 21) u85 85) u104 104),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z2974 121),(R Z7376 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4268,Z666,Z666⟩,⟨(R u94 Z1545 94),Z5394,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2558,Z6891,Z2558,Z2558⟩,⟨(R u94 Z3194 94),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z909,Z4548,Z909,Z909⟩,⟨(R Z1786 u36 36),Z5705,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,(R Z7010 u104 104),Z2681,Z2681⟩,⟨Z3319,Z7740,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z1139 94),Z4949,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u57 Z2067 57),Z6031,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2829 u56 56),Z7141,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40289 ok40289)
