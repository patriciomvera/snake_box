import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s30009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 126456924340326) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 8412724220483030745172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856897071) (lf 8707655913298387664908) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 106507) (lf 1008892087766876188) (lf 106507) (lf 106507)) (node (lf 11216124835161333678124) (lf 774704905331245084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167513) (lf 891811142040076302) (lf 5839167513) (lf 5839167513)) (node (lf 16980549845) (lf 8707745986390446866446) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 878307491996762156) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 900814494077648926) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 1112519963132674118) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114587327) (lf 127554355527716) (lf 17114587327) (lf 17114587327))) (node (node (lf 6509813789) (lf 1026927930309902400) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 7084333445201925619756) (lf 8523341871) (lf 8523341871)) (node (lf 131407143526599) (lf 882808890184990780) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473719) (lf 8707746005082144538672) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 1035951067114553440) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712428351662) (lf 8560181039900245147660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9961593105863866925062) (lf 878297595452440606) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1532083) (lf 7822257242551085383708) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 846775147242684452) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 6493992588950267789338) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539944263818) (lf 1144021519279570988) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 954849989938020382) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 846753704886894604) (lf 15504023779) (lf 15504023779)) (node (lf 139654621561024) (lf 8781532974780047196196) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 15235080355) (lf 13422911600) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 9150539918246993887276) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454227497) (lf 1071965572093034566) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293509) (lf 7305793462074738245692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 109964250251288) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 6420178592157042720796) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843401) (lf 1114163) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 8117261024846317568014) (lf 2023669) (lf 2023669))) (node (node (lf 1237139) (lf 1116979578335592478) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 8265096193911231774748) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 15839158380) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 8707655920994969059354) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861595) (lf 878304193998700596) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 7084360464600666636328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 107598678058756990325784612) (lf 792718205939744794) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244303) (lf 108864268189756) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 9298194936729743179822) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1049465172316979368) (lf 6493947545257412608012) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244381) (lf 8560280149878373056580) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355901063) (lf 711654512359882780) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410574) (lf 7822176177757792567324) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134705007206597) (lf 135805659054190) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 122055320911886) (lf 2007157) (lf 2007157))) (node (node (lf 14295474309) (lf 1008913530189774888) (lf 14295474309) (lf 14295474309)) (node (lf 4362543157) (lf 9298194926834138529820) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 891820483057057843) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980484285) (lf 8191345245313766752282) (lf 16980484285) (lf 16980484285))) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 9298113868637915480104) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705543946405) (lf 1071946880395362340) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375401) (lf 130855172161606) (lf 3375401) (lf 3375401))) (node (node (lf 6912598055) (lf 123158389456992) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 1135023667752697940) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792429613) (lf 8781388846397831544844) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539303) (lf 8560289170271767347292) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 136352529055856) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 9150621005030519259220) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 8117414146134136815628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171595) (lf 1035935127148740636) (lf 1171595) (lf 1171595)) (node (lf 11879702697) (lf 6862972507520915324956) (lf 11879702697) (lf 11879702697)) (node (lf 8120967253) (lf 1112511163281424398) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 8560181040999756775438) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893321) (lf 954870334929666092) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 7084333437505344225310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 1062970470351863900) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114833121) (lf 7231916400593078714404) (lf 17114833121) (lf 17114833121))) (node (node (lf 4362313753) (lf 1116999922857476160) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 7822257251347178405932) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 1044938476770623548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277117) (lf 8560181059691454447664) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 9150296712871999160344) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695943) (lf 1117019159479058534) (lf 1695943) (lf 1695943)) (node (lf 62129856913457) (lf 8560280119092047478796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745353871) (lf 878307491057238046) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 9150422815860589019164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 12013928496) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 107762474844186) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378253) (lf 109962840858670) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860085) (lf 9298167906335885885470) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504007331) (lf 999876092217769996) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 8781641061171104284708) (lf 3252619) (lf 3252619))) (node (node (lf 55528357437477) (lf 138551888011388) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559217) (lf 9150593961442522431532) (lf 12953559217) (lf 12953559217)) (node (lf 136904835916005) (lf 1071977666720940124) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 8117459208518689669180) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 963877532842246168) (lf 1613957) (lf 1613957)) (node (lf 1062946280693858444) (lf 7895918118056491204636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 107764153122884) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 90169483231246) (lf 2007219) (lf 2007219))) (node (node (lf 10537345171) (lf 1144021518340046878) (lf 10537345171) (lf 10537345171)) (node (lf 2023609) (lf 8265105201110486532124) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 882803945067020336) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020088513050138345532) (lf 8560136011600552755226) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121508719730843) (lf 1008913530995081268) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 8265006128515753967656) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681093) (lf 990876589544407066) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162395) (lf 129754989428796) (lf 3162395) (lf 3162395))) (node (node (lf 99517413499013) (lf 1026938375871692886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404162) (lf 954865383100809274) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 8191048000041778364428) (lf 7449976939) (lf 7449976939)) (node (lf 3162463) (lf 8707863109667572662340) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13490004103) (lf 774704902311346204) (lf 13490004103) (lf 13490004103)) (node (lf 26941189365801) (lf 756690506821730332) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364932) (lf 846775145632071692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 7231916388498450808846) (lf 8121131061) (lf 8121131061))) (node (node (lf 954862087519273106) (lf 92368305782824) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 4362543129) (lf 1144000075715706908) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 999906881429028932) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 8560289133987883630618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076303) (lf 1116999922454822970) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 1008898683024703528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003056068993060733092) (lf 13288669254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359023) (lf 130856648556636) (lf 3359023) (lf 3359023))) (node (node (lf 15503532199) (lf 1135030264486920288) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 1035951073020133472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 108861046964236) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244397) (lf 8781695135152958406748) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521225897) (lf 1144050657881211000) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 1144030862041284692) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332299202606) (lf 7305793435686459179020) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1206988890263601156) (lf 1116999920441557020) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953460905) (lf 8264925057125391384604) (lf 12953460905) (lf 12953460905)) (node (lf 1549304248956272724) (lf 1112485875318915098) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2040055) (lf 8707854072781503954958) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 1026927928967725100) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8264952079822667284510) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338141) (lf 1112516666208354398) (lf 6510338141) (lf 6510338141)) (node (lf 17114603713) (lf 8707655926492527198244) (lf 17114603713) (lf 17114603713))) (node (node (lf 1297071879068287000) (lf 116561655914580) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325179) (lf 954873083708735532) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 999906878543347780) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 8560280138883256778800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 878288798956634136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 7896161310237346398232) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972615) (lf 1135043453861691504) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171696) (lf 8707863078881247084556) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11879440521) (lf 963857191004717086) (lf 11879440521) (lf 11879440521)) (node (lf 12416622757) (lf 864776897878818844) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 13154803780) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 127553684439066) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 1026916381881040942) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 900814494748737576) (lf 35738221977645) (lf 35738221977645)) (node (lf 55531981545509) (lf 792711608869978126) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178765) (lf 107763951239216) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 1008922874092453972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 900825490267832366) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 1062977064535949416) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162443) (lf 8781641074365243818044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617368583) (lf 1026927927625547800) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 120958292656220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 8560027918612425900046) (lf 2023603) (lf 2023603))) (node (node (lf 14295474323) (lf 878297596123529256) (lf 14295474323) (lf 14295474323)) (node (lf 1564839) (lf 9150593952646429409308) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 1112511165563125808) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598973) (lf 8191237158922709663770) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730829) (lf 107214464221236) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 1035937876733116456) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 11006967844) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178785) (lf 122058944790596) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113757855906) (lf 1117010368419266646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 1135009369001164858) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943843) (lf 90169349013516) (lf 16040943843) (lf 16040943843)) (node (lf 3318163) (lf 8191345269503022563398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 837755301926486044) (lf 13490004101) (lf 13490004101)) (node (lf 62125695688745) (lf 6420241642551826022428) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 1071955127001006092) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 8560081961807954444302) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 6420223629252828135454) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 1112516664463523908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14093884496544902529118) (lf 8781695098869074690074) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771350710796430) (lf 109964048818240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592315) (lf 1026913081534218280) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 15838806124) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 129757942218856) (lf 3309873) (lf 3309873))) (node (node (lf 15503581351) (lf 125353654616164) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 125357748256868) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817700) (lf 129751768203276) (lf 138554371817700) (lf 138554371817700)) (node (lf 3285391) (lf 8781713156148537688168) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 6346382606463792283672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925259) (lf 9150593984532266614870) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983758) (lf 8707745985290935238668) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774704907278172292) (lf 756691608145297438) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 483379) (lf 9150368772665060474908) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 1062934182441615386) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 8781650056275731136526) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 1116987274916986924) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998078618) (lf 963880282023968798) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 639588122027474956) (lf 15101321437) (lf 15101321437)) (node (lf 16711950529) (lf 8707709969688055742500) (lf 16711950529) (lf 16711950529))) (node (node (lf 1297089473536032792) (lf 125357748478052) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1581121) (lf 1135017068803883052) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 990900778800218182) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 8707863098672456384560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 878300893584719896) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 9150548914451132366872) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972559) (lf 98415687041036) (lf 14966972559) (lf 14966972559)) (node (lf 958563) (lf 84671925010446) (lf 958563) (lf 958563))) (node (node (lf 1450125) (lf 1026907585788018718) (lf 1450125) (lf 1450125)) (node (lf 16443154597) (lf 1035937875927810076) (lf 16443154597) (lf 16443154597)) (node (lf 53332555767837) (lf 16577691740) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 7305703371390492999706) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241624093) (lf 107214061568046) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 900815594260381736) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745918533) (lf 990869992474640398) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 127555160834096) (lf 3293453) (lf 3293453))) (node (node (lf 125905424130211) (lf 116561319690324) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 8265096203806836424750) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 6936615359831718608908) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342667) (lf 8560181070686570725444) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 1116976279800709144) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 6420223628153316507676) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 127555362422888) (lf 7852433477) (lf 7852433477)) (node (lf 1859795) (lf 103363622961166) (lf 1859795) (lf 1859795))) (node (node (lf 14295474329) (lf 109964250382376) (lf 14295474329) (lf 14295474329)) (node (lf 2023591) (lf 9298185919634883772444) (lf 2023591) (lf 2023591)) (node (lf 1135028616763703452) (lf 882808893070671932) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549869) (lf 8117459189826991996954) (lf 16980549869) (lf 16980549869))) (node (node (lf 6375596059) (lf 878307492936286266) (lf 6375596059) (lf 6375596059)) (node (lf 106115557073053) (lf 8265096200508301541416) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474179749) (lf 891802895300214820) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 120959567364166) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113757855876) (lf 1026943869671735392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736546106338197510) (lf 109964048597056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 8117306059743079727116) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359079) (lf 8707863110767084290118) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13490135177) (lf 109964250284060) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446957) (lf 7822194192156302082076) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 12013649934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 7305793436785970806798) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 810742500255236140) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 8412471989217083588638) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 1112519962998456388) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816751) (lf 107763145932836) (lf 17114816751) (lf 17114816751))) (node (node (lf 999903581552427150) (lf 963877535526600768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 9298194933431208296488) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643271) (lf 999895883427070000) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128485) (lf 1135032459752079460) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012101) (lf 136352864600176) (lf 15638012101) (lf 15638012101)) (node (lf 138554371768492) (lf 7305703363693911605260) (lf 138554371768492) (lf 138554371768492)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 1117019164512288870) (lf 128104447402149) (lf 128104447402149)) (node (lf 745551) (lf 9150593983432754987092) (lf 745551) (lf 745551)) (node (lf 69826572574767) (lf 8781442889593360089100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122891) (lf 1008913529384468508) (lf 122891) (lf 122891)) (node (lf 11216124835161333661736) (lf 9150359765465805717532) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967255) (lf 1112497969141694478) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 8781532962685419290638) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 109962706640940) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 7895981169550786134046) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 999920075568562268) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 129753378816036) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4362330137) (lf 1035935129564659776) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 900815594528817196) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526567) (lf 891816089439748156) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359035) (lf 8781532981377116962864) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 7895918115857467949080) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 1035953266137808996) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 8707754992490189996044) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593105864873598986) (lf 810734803673841694) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466531) (lf 8264979100320919928860) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 882803944261713956) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 8707601877799440515098) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 878300895061114926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9298113863140357341214) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772459235) (lf 882782501905924108) (lf 15772459235) (lf 15772459235)) (node (lf 138555109933248) (lf 8117459195324550135844) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 1017911383462019235) (lf 13423370352) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575613) (lf 9298113870836938735660) (lf 12953575613) (lf 12953575613)) (node (lf 66527500738601) (lf 999920072682881116) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 8117450201319434911804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 954846693215076376) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 6862900449926877265948) (lf 130304812884109) (lf 130304812884109)) (node (lf 15034073288) (lf 1466504) (lf 15034073288) (lf 15034073288)) (node (lf 2056437) (lf 8559982882616152113166) (lf 2056437) (lf 2056437))) (node (node (lf 1269907) (lf 1134993976845107230) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 8412670146501176623132) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 16577822828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020088513050675347548) (lf 8781442897289941483546) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832345243) (lf 878307492533633076) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 7822257249148155150376) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132963) (lf 846761401468289050) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260687) (lf 120958896275516) (lf 3260687) (lf 3260687))) (node (node (lf 125905692598437) (lf 1008923973604081750) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 9298276001523035996206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129196200) (lf 6936669403027247153164) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277149) (lf 8707854102468317904964) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13356032135) (lf 756690508633669660) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 8264898035527627112476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804037) (lf 12013633548) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 127552879132686) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295670941) (lf 1026913083346157608) (lf 14295670941) (lf 14295670941)) (node (lf 3825639449) (lf 9371981903129110954012) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 891820490371940420) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980353213) (lf 8560280126788628873242) (lf 16980353213) (lf 16980353213))) (node (node (lf 87421577519247) (lf 1026922978950807610) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 9371900844932887904296) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229124) (lf 11812274224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424553) (lf 122060555403356) (lf 3424553) (lf 3424553))) (node (node (lf 11342766243) (lf 1117015862219309152) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 1035945575461994582) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 96766418878476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309929) (lf 8707863122861712195676) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 128104984289445) (lf 138551552344176) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794255) (lf 9298194957620464107604) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567834702) (lf 8560136003903971360780) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269899) (lf 85771236016156) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 7084333436405832597532) (lf 12953460911) (lf 12953460911)) (node (lf 6510256153) (lf 1044933529370951694) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 8707754993589701623822) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 1008900883859898412) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751532957909018) (lf 900815593589293086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918370892693662) (lf 1071977669606621276) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114833089) (lf 7305703376888051138596) (lf 17114833089) (lf 17114833089))) (node (node (lf 6509797401) (lf 1135012668542779456) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 1071960074534895676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309885) (lf 8707755012281399296048) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 6420241640352802766872) (lf 59927477755949) (lf 59927477755949)) (node (lf 1827023) (lf 1135033558256975974) (lf 1827023) (lf 1827023)) (node (lf 62129722695729) (lf 8707854071681992327180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892837519) (lf 109961767116830) (lf 13892837519) (lf 13892837519)) (node (lf 11363716799950966136882) (lf 9297996768450533867548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 16577331248) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 108861986488346) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878299) (lf 109964250431534) (lf 4093878299) (lf 4093878299)) (node (lf 33539064438813) (lf 9298194927933650157598) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772442787) (lf 1062926487001071628) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 8707863092075386617892) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 138551888470140) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953526449) (lf 9298167914032467279916) (lf 12953526449) (lf 12953526449)) (node (lf 128108608659657) (lf 1044957168468295774) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260743) (lf 8781541995173441486908) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 1008889888743620632) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025420) (lf 8264852999531353325596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 135802840481860) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 6493992582353198022670) (lf 2056439) (lf 2056439))) (node (node (lf 12147957907) (lf 774711504212951080) (lf 12147957907) (lf 12147957907)) (node (lf 1564851) (lf 9371909845535072895004) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 1112496871911751728) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020088509751603462204) (lf 8781496940485470027802) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12684861581) (lf 1026919680415924276) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187741) (lf 963880282695057448) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681061) (lf 999883788799164442) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195163) (lf 130854501072956) (lf 3195163) (lf 3195163))) (node (node (lf 125906229502117) (lf 1035945575126450262) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 9150539925943575281722) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040960235) (lf 8559982881516640485388) (lf 16040960235) (lf 16040960235)) (node (lf 3211615) (lf 8781650085962545086532) (lf 3211615) (lf 3211615)))) (node (node (node (lf 92919001325703) (lf 878296495806578716) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622125) (lf 9150341751067296202780) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 891811141905858572) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 7305703364793423233038) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250788484) (lf 92366493474856) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120705081) (lf 9298275991627431346204) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 999906877402497092) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 8707863086577828479002) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592731) (lf 1135009370007896122) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 9150593959243499175976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074083391570215076) (lf 14765064284) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 127558247841886) (lf 3522863) (lf 3522863))) (node (node (lf 11745419427) (lf 1144037463741677664) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 123158725001312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 120955675049996) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309933) (lf 8781713149551467921500) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 1144052853146370172) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 9298276022413756923988) (lf 1925315) (lf 1925315)) (node (lf 110621361574202983892762670) (lf 8117450174931155845132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1206988891270258698) (lf 1134992877333479452) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 864788446912544936) (lf 8412499009715336232988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 846775146571595802) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 8781641049076476379150) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 1035935128222482476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 900825489194090526) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 794719) (lf 1062971569863491678) (lf 794719) (lf 794719)) (node (lf 16980582625) (lf 8781442902787499622436) (lf 16980582625) (lf 16980582625))) (node (node (lf 1297089471254331416) (lf 117661167542358) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 1008916279237279788) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 1044942874817134660) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440961) (lf 8707854091473201627184) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 756688309610414104) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 8265096191712208519192) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1144052852273938544) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 8781650055176219508748) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1171593) (lf 963877533244899358) (lf 1171593) (lf 1171593)) (node (lf 12685058213) (lf 954873082634993692) (lf 12685058213) (lf 12685058213)) (node (lf 9224371956933029675162) (lf 16577495108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 129752707727386) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384569883) (lf 1026927929101942830) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 7822194198753371848744) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930430971973) (lf 846754804398522382) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195149) (lf 108863462883376) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 7822284274044454305838) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 1071984263790706792) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195211) (lf 8781695117560772362300) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764852231) (lf 1035935126880305176) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 9297870667660967264284) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 120955406835804) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8707601871202370748430) (lf 2056419) (lf 2056419))) (node (node (lf 14295670931) (lf 878300894658461736) (lf 14295670931) (lf 14295670931)) (node (lf 1564823) (lf 9371954881531346681884) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520916) (lf 1112516663121346608) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180253) (lf 8560172040397571784730) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282651873420) (lf 1116999922052169780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 109962437984296) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132901) (lf 792723703497883684) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 127556503011396) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 1135024763170685014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 6936714439023520940044) (lf 16846282987) (lf 16846282987)) (node (lf 3342687) (lf 8707854103567829532742) (lf 3342687) (lf 3342687)))) (node (node (node (lf 92919001325701) (lf 878304192388087836) (lf 92919001325701) (lf 92919001325701)) (node (lf 62126769446959) (lf 6862963500321660567580) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951430) (lf 1112519959240359948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564533) (lf 8707655914397899292686) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893331) (lf 1144021519011135528) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 6641584558137745408030) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 1062957276212330564) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093884496544902529086) (lf 8781713113267584204826) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999886538786652302) (lf 109964250579008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 9150611973642008690728) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 15973023854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326257) (lf 130857722298476) (lf 3326257) (lf 3326257))) (node (node (lf 15503515783) (lf 125357412712548) (lf 15503515783) (lf 15503515783)) (node (lf 15638012103) (lf 1117018065336205412) (lf 15638012103) (lf 15638012103)) (node (lf 130307833233580) (lf 130851279847436) (lf 130307833233580) (lf 130307833233580)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 7084252369413516525592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1053962173398139018) (lf 1035945569556414550) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1144045712696983726) (lf 8781532961585907662860) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 878294296917508126) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 9297942725255005323292) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 1071955127940530202) (lf 6241869851) (lf 6241869851)) (node (lf 13872496543863466164280) (lf 8707908115977032499214) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120409073901723) (lf 1116999921515298860) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 1008916278297755678) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 693631317556019212) (lf 1843423) (lf 1843423)) (node (lf 139654890193120) (lf 7305793448880598712356) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 1335331) (lf 125357748936804) (lf 1335331) (lf 1335331)) (node (lf 4362575929) (lf 8265096202707324796972) (lf 4362575929) (lf 4362575929)) (node (lf 62129454243881) (lf 999907978054975558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 8781650074967428808752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122437) (lf 864774700667502616) (lf 1122437) (lf 1122437)) (node (lf 130304812916909) (lf 9150593950447406153752) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040714383) (lf 98415821258766) (lf 16040714383) (lf 16040714383)) (node (lf 1007715) (lf 6493947546356924235790) (lf 1007715) (lf 1007715))) (node (node (lf 1450121) (lf 1026927928028200990) (lf 1450121) (lf 1450121)) (node (lf 9002857885867424759972) (lf 109961632677916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 14898937907) (lf 68725987057693) (lf 68725987057693)) (node (lf 9372081034554964132026) (lf 8117360110635189665818) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569869) (lf 1116999921649516590) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 7822203205952626606120) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162274341) (lf 1071934785767456782) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 129754184122416) (lf 3326221) (lf 3326221))) (node (node (lf 99517413499043) (lf 1117009268907638868) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 954858786031042606) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 8190993956846249820172) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227993) (lf 8707755023276515573828) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10134610055) (lf 1116999920173121560) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 6862945485923151052828) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785989) (lf 135805256401000) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 107761669537806) (lf 1859763) (lf 1859763))) (node (node (lf 12147957893) (lf 954870334661230632) (lf 12147957893) (lf 12147957893)) (node (lf 2023575) (lf 9371972895929856196636) (lf 2023575) (lf 2023575)) (node (lf 1135030266232471708) (lf 1112496872717058108) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980549853) (lf 8560181047596826542106) (lf 16980549853) (lf 16980549853))) (node (node (lf 2080563215) (lf 109964250529850) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472877) (lf 8486457129393218813992) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079493) (lf 990882087102545956) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195173) (lf 122059079008326) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 1026943873429831776) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 954868681635692608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 8191093036038052151308) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408231) (lf 8781650087062056714310) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13490266249) (lf 954848892238331932) (lf 13490266249) (lf 13490266249)) (node (lf 62126769446953) (lf 8264916049926136627228) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 16577052686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 8117450176030667472910) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 756691606333358110) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 990900775847247923) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816735) (lf 108862657576996) (lf 17114816735) (lf 17114816735))) (node (node (lf 8191210140077751713934) (lf 1008911878976176192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 1116985074618597416) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 1044931879700856880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 8117450194722365145136) (lf 3522869) (lf 3522869))) (node (node (lf 89464347826477860678582308) (lf 1135032463510175844) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13490495625) (lf 138551887888496) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8117360102938608271372) (lf 1957999) (lf 1957999)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 1135033563021803622) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 9298185950421209350228) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 7231970430594467725324) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 1026906486276390940) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 9297933718055750565916) (lf 11879702701) (lf 11879702701)) (node (lf 6510272537) (lf 990890333842407438) (lf 6510272537) (lf 6510272537)) (node (lf 16443547861) (lf 8117459183229922230286) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 109964250415148) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 1044956071842349148) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9408965512754617893054) (lf 130852890460196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509813785) (lf 107215269527616) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 8264925065921484406828) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 990895281242079292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 8117459201921619902512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 9150621013826612281444) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 8781541968785162420236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480967) (lf 837756401438113822) (lf 10671480967) (lf 10671480967)) (node (lf 1466515) (lf 8412553052910864777244) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 1112496871106445348) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 96767358402586) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 878304193596047406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504365) (lf 8265105202209998159902) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 891789701160681484) (lf 15369789603) (lf 15369789603)) (node (lf 3162371) (lf 8191246171619522560036) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 136352864755832) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 9371900847131911159852) (lf 12953575601) (lf 12953575601)) (node (lf 66528037642281) (lf 1044956068956667996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 8560172059089269456956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 7084261378811794538524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 2023560) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 8707556835206096961550) (lf 2007267) (lf 2007267))) (node (node (lf 1728659) (lf 1135014319085289502) (lf 1728659) (lf 1728659)) (node (lf 1515687) (lf 9150539909450900865052) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 15972810803) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020088513050675347516) (lf 7231970438291049119770) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103914386186381) (lf 109964250480692) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 9297996775047603634216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474425541) (lf 882790198487318554) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293455) (lf 122058407919676) (lf 3293455) (lf 3293455))) (node (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 9372080992216517935150) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020815994978472) (lf 7305604284502109274124) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293533) (lf 8781641078763290329156) (lf 3293533) (lf 3293533)))) (node (node (node (lf 7305658333200028598407) (lf 878294296783290396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 8412471988117571960860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 16577036300) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 129751902421006) (lf 8121131109) (lf 8121131109))) (node (node (lf 810733705035399300) (lf 1026927928699289640) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639541) (lf 1116978477548830748) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938719) (lf 1112497972765573188) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104664527069) (lf 8707854079378573721626) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218076311) (lf 1035935129162006586) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905906333) (lf 8265105207707556298792) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229092) (lf 12617580604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457321) (lf 127558113624156) (lf 3457321) (lf 3457321))) (node (node (lf 11745435815) (lf 1117015865977405536) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 117661166862422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144620) (lf 103363488743436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178861) (lf 8781650099156684619868) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 139651063988336) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 1117009263874408532) (lf 1925327) (lf 1925327)) (node (lf 110620845065368920025317422) (lf 8707709956493916209164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 107212853608476) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 7822203199355556839452) (lf 11879686313) (lf 11879686313)) (node (lf 8120868889) (lf 1112516660839645198) (lf 8120868889) (lf 8120868889)) (node (lf 1040503) (lf 8781541969884674048014) (lf 1040503) (lf 1040503))) (node (node (lf 101165338640520) (lf 1008913530458210348) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 783713204097630238) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1112519964609069148) (lf 1843297) (lf 1843297)) (node (lf 17114800353) (lf 8117360116132747804708) (lf 17114800353) (lf 17114800353))) (node (node (lf 6510092317) (lf 1135014321366990912) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 7896071249239915102252) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 891820487486259268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8781541988576371720240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 783709905562746904) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958095) (lf 9298276032309361573990) (lf 1958095) (lf 1958095)) (node (lf 1657386792662171752) (lf 8781641047976964751372) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600842271574514024582) (lf 109964250300446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716797751741530148) (lf 9371783744745506291740) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 12616958003) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 120956614574106) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361947) (lf 963877534318641198) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860077) (lf 1134993975838375966) (lf 68723570860077) (lf 68723570860077)) (node (lf 8634112179769926238370) (lf 1071933686255829004) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 8781650068370359042084) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 139651400097918) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 9372080991117006307372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608659625) (lf 1062971566977810526) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293511) (lf 8560280145480326545468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1008913529116033048) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 8412426952121298173980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 108863664750662) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 7231862345302922264590) (lf 2023651) (lf 2023651))) (node (node (lf 14295441555) (lf 878296496611885096) (lf 14295441555) (lf 14295441555)) (node (lf 1466535) (lf 8412724189696705167388) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 1112497971423395888) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599021) (lf 7305793443383040573466) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345229) (lf 1026927929504596020) (lf 14832345229) (lf 14832345229)) (node (lf 103916399665325) (lf 1008916278968844328) (lf 103916399665325) (lf 103916399665325)) (node (lf 125909316706469) (lf 1062934183582466074) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277083) (lf 108864805060676) (lf 3277083) (lf 3277083))) (node (node (lf 125906229436549) (lf 117660831318102) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 9298113878533520130106) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726115) (lf 8707556834106585333772) (lf 15906726115) (lf 15906726115)) (node (lf 3244383) (lf 8707908145663846449220) (lf 3244383) (lf 3244383)))) (node (node (node (lf 110511187370119) (lf 878297595318222876) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688749) (lf 9297915703657241051164) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376054855) (lf 1044933529236733964) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 8117360104038119899150) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519223940) (lf 107213658914856) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639529) (lf 9372062967922403770396) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 1112511166905303108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 8781650062872800903194) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218043535) (lf 1135014320964337722) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 9298167911833444024360) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041038983332) (lf 14899282014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 129757271130206) (lf 3178801) (lf 3178801))) (node (node (lf 15503515811) (lf 1035953267949748324) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1135030264822464608) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639781) (lf 122055186694156) (lf 139104127639781) (lf 139104127639781)) (node (lf 3342701) (lf 8707908159957497610334) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 1144052856904466556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 9372062998708729348180) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 8191237151226128269324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 8486285986010308657180) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 999897533902471194) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8560289127390813863950) (lf 2023655) (lf 2023655))) (node (node (lf 85232590831888008332066826) (lf 94567329038380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 8265006123018195828766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794717) (lf 1112519964743286878) (lf 794717) (lf 794717)) (node (lf 16980582593) (lf 7231970443788607258660) (lf 16980582593) (lf 16980582593))) (node (node (lf 1297089473536049180) (lf 123158725222496) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325167) (lf 1026930677746794540) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 1062957273326649412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522881) (lf 8781641067768174051376) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 878296495538143256) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 9150539907251877609496) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893165199) (lf 9372081032898448162936) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792527921200) (lf 8707908114877520871436) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1450127) (lf 1008893187278503966) (lf 1450127) (lf 1450127)) (node (lf 134702859460773) (lf 1008916278163537948) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810525) (lf 13288128563) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 130852219371546) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878285) (lf 1035935128356700206) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 8264916056523206393896) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971941) (lf 882783601417551886) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 120958090969136) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552483) (lf 1026937272601968724) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 78074720927756) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244363) (lf 8117459212916736180292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 83572212760600) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 9371657643955939688476) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5704933445) (lf 135804451094620) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 8781388847497343172622) (lf 2056403) (lf 2056403))) (node (node (lf 10537345157) (lf 878304193193394216) (lf 10537345157) (lf 10537345157)) (node (lf 2023615) (lf 1026906484464451612) (lf 2023615) (lf 2023615)) (node (lf 1008927827197329564) (lf 1112518862144634928) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067180221) (lf 8707745992987516633114) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 1117002670025932840) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705812644037) (lf 846766899026427940) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 129755526299716) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 1135024766928781398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504854511682) (lf 9372080998813587701818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764565946594) (lf 7231862344203410636812) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3424613) (lf 8781641079862801956934) (lf 3424613) (lf 3424613)))) (node (node (node (lf 110511187370117) (lf 878307490923020316) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951382) (lf 806229005224329230) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 8781442890692871716878) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 783720902490964012) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 7084306415907579953182) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1112518863486812228) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902398014) (lf 96768029491236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1035920280788975656) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 882802293115224112) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375413) (lf 7231970450385677025328) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 1117018061242564708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 126457259884646) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817644) (lf 6936768482219049484300) (lf 138554371817644) (lf 138554371817644)) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123400) (lf 8264843990133075312664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989319) (lf 9372081014206750490710) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 8117459182130410602508) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9961448981879698046982) (lf 774706006654812190) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417811) (lf 9371729701549977747484) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 11006271524) (lf 6376087579) (lf 6376087579)) (node (lf 16712114409) (lf 8781695092272004923406) (lf 16712114409) (lf 16712114409))) (node (node (lf 6862900449933387776138) (lf 1135001673426501676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 109961766895646) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843421) (lf 9396355084) (lf 1843421) (lf 1843421)) (node (lf 139654890193088) (lf 8191237164420267802660) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 11208532131) (lf 126457260105830) (lf 11208532131) (lf 11208532131)) (node (lf 4362575921) (lf 8412670155297269645356) (lf 4362575921) (lf 4362575921)) (node (lf 66527500754985) (lf 1044943974328762438) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227973) (lf 8781695110963702595632) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 6198817663272125448220) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695945) (lf 98416626565146) (lf 1695945) (lf 1695945)) (node (lf 1007667) (lf 7231817309306648477710) (lf 1007667) (lf 1007667))) (node (node (lf 96766553849992) (lf 86870747643934) (lf 96766553849992) (lf 96766553849992)) (node (lf 417831) (lf 1117002669220626460) (lf 417831) (lf 417831)) (node (lf 68725718556701) (lf 15570108467) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 8191147086930162090010) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606860) (lf 1135014320159031342) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810909) (lf 8264925063722461151272) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280644) (lf 738675010411200538) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 130853695766576) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 1135023663659057236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 9150539919346505515054) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129425608) (lf 8707502790911056789516) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178845) (lf 8781541999571487998020) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208351879) (lf 1134990678310223896) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410598) (lf 7084306414808068325404) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 129754385678444) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 108861181181966) (lf 1728691) (lf 1728691))) (node (node (lf 14295441541) (lf 963877533915988008) (lf 14295441541) (lf 14295441541)) (node (lf 9076653869361316282518) (lf 1035913683719208988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 990895284127760444) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 8707755000186771390490) (lf 16980549821) (lf 16980549821))) (node (node (lf 6375596047) (lf 954870335869190202) (lf 6375596047) (lf 6375596047)) (node (lf 139101174472861) (lf 954855487496159272) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079461) (lf 999889286357303332) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941))) (node (node (lf 3154452519) (lf 1035951072684589152) (lf 3154452519) (lf 3154452519)) (node (lf 127007486189767) (lf 1008922878186094676) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722662957) (lf 8560027917512914272268) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424615) (lf 8781695123058330501190) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110512261243017) (lf 954870333855924252) (lf 110512261243017) (lf 110512261243017)) (node (lf 11215908654132681343016) (lf 8412490002516081475612) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510272597) (lf 1112485874513608718) (lf 6510272597) (lf 6510272597)) (node (lf 16712114357) (lf 8191237152325639897102) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 837764098019508268) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 6420241643651337650206) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 990900781685899334) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114718431) (lf 120957285662756) (lf 17114718431) (lf 17114718431))) (node (node (lf 2080612377) (lf 1008913531800387648) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 1134999473396514856) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 1062946278210371632) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 8191237171017337569328) (lf 3359031) (lf 3359031))) (node (node (lf 10920940896786848227366) (lf 1144039659006836836) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595131529) (lf 8265105231896812109908) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574827) (lf 8191147079233580695564) (lf 69826572574827) (lf 69826572574827)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (node (lf 128104447402121) (lf 1144040762276560998) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519692063621130) (lf 1035944470044786772) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 61030076833839) (lf 7305757406889440149516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 1026927927893983260) (lf 1155211) (lf 1155211)) (node (lf 106114751783081) (lf 9371720694350722990108) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 999897533097164814) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 8191246159524894654478) (lf 16443547829) (lf 16443547829))) (node (node (lf 466969) (lf 954857688331354156) (lf 466969) (lf 466969)) (node (lf 11585104751533025091634) (lf 8412490003615593103390) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194654) (lf 1112516666074136668) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833145) (lf 6936768495413189017636) (lf 17114833145) (lf 17114833145))) (node (node (lf 6510092319) (lf 1116998270033264704) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 783720900679024684) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 999902480496836668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 8191246178216592326704) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 711652311524687896) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 1117018059967430756) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 8191345237617185357836) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 864777999202385950) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 837755300114546716) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 11811577904) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 103364428267546) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 878307492130979886) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1008893185466564638) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772475619) (lf 990868892963012620) (lf 15772475619) (lf 15772475619)) (node (lf 3227907) (lf 8191345250811324891172) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 136352865214584) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 8412724198492798189612) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960349040680) (lf 1062970467466182748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 8781532987974186729532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 963853892469833752) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 900806797361922076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 135802303610940) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8781343811501069385742) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1144001176099864606) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 9298113862040845713436) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 16577839214) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675216444) (lf 8117414153830718210074) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 7822284270745919422504) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425509) (lf 891797397742075930) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326223) (lf 127555966140476) (lf 3326223) (lf 3326223))) (node (node (lf 125905424130181) (lf 1026938372113596502) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907571875973) (lf 1135017069743407162) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 8117261023746805940236) (lf 1925227) (lf 1925227)) (node (lf 3342685) (lf 8560289157077627813956) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10268778631) (lf 774704907143184412) (lf 10268778631) (lf 10268778631)) (node (lf 1450033) (lf 8486258964412544385052) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 1112485874379390988) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 130851414065166) (lf 8121131093) (lf 8121131093))) (node (node (lf 954848893111255172) (lf 1035935127954047016) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543145) (lf 1134992876326748188) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 999906875724562483) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 8781641055673546145818) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014032031887) (lf 107214866874426) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 9150548923247225389096) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8707908163813707907236) (lf 13154451524) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522857) (lf 129757136912476) (lf 3522857) (lf 3522857))) (node (node (lf 11342766215) (lf 1135030260728823904) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 1117010368754810966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314407980) (lf 107761535320076) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195245) (lf 8707908158857985982556) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 128104447385737) (lf 1135043458626453624) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 1135023662652325972) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332567638062) (lf 8781496932788888633356) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1206980094170578948) (lf 1116978478823964700) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953460909) (lf 7895990175650529263644) (lf 12953460909) (lf 12953460909)) (node (lf 8120967193) (lf 10335182874) (lf 8120967193) (lf 8120967193)) (node (lf 974951) (lf 8560280120191559106574) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1026915282369413164) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9297942726354516951070) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 1044957171353976926) (lf 6510338141) (lf 6510338141)) (node (lf 17114800321) (lf 8191147092427720228900) (lf 17114800321) (lf 17114800321))) (node (node (lf 6510092313) (lf 1144021520621748288) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 8265006130714777223212) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 990899679288590404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375425) (lf 8191345257408394657840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 711652313336627224) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 8265006119719660945432) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695887) (lf 9372081023002843512934) (lf 1695887) (lf 1695887)) (node (lf 13577312605488510992432) (lf 8560289126291302236172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171597) (lf 954849991749959710) (lf 1171597) (lf 1171597)) (node (lf 12685090997) (lf 8265006121918684200988) (lf 12685090997) (lf 12685090997)) (node (lf 14698569883) (lf 12617932860) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 122056126218266) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 1008913530592428078) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 9372080983420424912926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 9530572814) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 103365904662576) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 963886881576763476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 1071978766232567902) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 8707854098070271393852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 1026904287253135384) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 711654510547943452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 120955406614579) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7305649321597894688782) (lf 2023635) (lf 2023635))) (node (node (lf 12147990675) (lf 783718703467708456) (lf 12147990675) (lf 12147990675)) (node (lf 1466519) (lf 1008892085954936860) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 1112510066051481648) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599005) (lf 8117450182627737239578) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832607389) (lf 1035935128759353396) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021045) (lf 1026930677478359080) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081112293) (lf 1071941382837223450) (lf 134706081112293) (lf 134706081112293)) (node (lf 3440925) (lf 120959433146436) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 1117010364661170262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 9298194943326812946490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846266603) (lf 8781343810401557757964) (lf 16846266603) (lf 16846266603)) (node (lf 3277151) (lf 8781713136357328388164) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10268778629) (lf 878300893853155356) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622121) (lf 9371702679952213475356) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 1112518859728715788) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 8191147080333092323342) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519273092) (lf 1116999921246863400) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120639513) (lf 9372080982320913285148) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186910) (lf 1044942877702815812) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 2089087) (lf 8707908122574102265882) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 8486529186987256873000) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 15570370664) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 130856782774366) (lf 3211569) (lf 3211569))) (node (node (lf 11745419399) (lf 1035953271707844708) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 1035953272043389028) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 127552744914956) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211631) (lf 8781713150650979549278) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794187) (lf 9372081013107238862932) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 8560172032700990390284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11611119757) (lf 1144021518205829148) (lf 11611119757) (lf 11611119757)) (node (lf 434227) (lf 783712104586002460) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 1062934181702950938) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 8707863079980758712334) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897477251082) (lf 107213927350316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 864777997390446622) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321437) (lf 1112519965414375528) (lf 15101321437) (lf 15101321437)) (node (lf 16980385985) (lf 8117414159328276348964) (lf 16980385985) (lf 16980385985))) (node (node (lf 1297089473536049176) (lf 123158725681248) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325151) (lf 109962706419756) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 1071964472581406788) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 8560289146082511536176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 878297595049787416) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 8265105198911463276568) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 2023475) (lf 16040845519) (lf 16040845519)) (node (lf 1007733) (lf 8781713105571002810380) (lf 1007733) (lf 1007733))) (node (node (lf 1155209) (lf 1008913529518686238) (lf 1155209) (lf 1155209)) (node (lf 16443220149) (lf 1026930676673052700) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057749) (lf 14764703795) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 7231916395095520575514) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361933) (lf 95666840666158) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 774711502401011752) (lf 68723839311917) (lf 68723839311917)) (node (lf 57731139018789) (lf 891790800672309262) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 122057602613296) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 1026937276360065108) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 109962840637486) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 6493893502061884063756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260747) (lf 8191246189211708604484) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 107212585173016) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 6346436651858344083484) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241820741) (lf 122057804283998) (lf 6241820741) (lf 6241820741)) (node (lf 2056371) (lf 96766553096206) (lf 2056371) (lf 2056371))) (node (node (lf 12147990681) (lf 878307491728326696) (lf 12147990681) (lf 12147990681)) (node (lf 1368215) (lf 9150611967044938924060) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520860) (lf 1112519961656279088) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067049149) (lf 8781532969282489057306) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2080595983) (lf 1144021519816441908) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472885) (lf 7896161319033439420456) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644005) (lf 882795696045457444) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326241) (lf 130855037943876) (lf 3326241) (lf 3326241))) (node (node (lf 8412526040113556504708) (lf 1144031966183538774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 1008916280579457088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 8560289158177139441734) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11342651529) (lf 109961632899100) (lf 11342651529) (lf 11342651529)) (node (lf 62125695672361) (lf 900814493943431196) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108003719927611542) (lf 9529876494) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980582645) (lf 8560136005003482988558) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 878297596391964716) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 8264898036627138740254) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 1071964475467087940) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884494345342271550) (lf 103365099356196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 999903581552459918) (lf 963875882702389312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 9150620980841263448104) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 990888684172312624) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391797) (lf 8707709976285125509168) (lf 3391797) (lf 3391797))) (node (node (lf 1384489) (lf 1117018065000661092) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1117019164847833190) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 7231916387398939181068) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 6346391613663047041048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449731143) (lf 9298185957018279116896) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 8191246158425383026700) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9961593097067773902854) (lf 783713205909569566) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482931) (lf 900822190524940316) (lf 1482931) (lf 1482931)) (node (lf 8255135771) (lf 12013830180) (lf 8255135771) (lf 8255135771)) (node (lf 16712016057) (lf 8781713106670514438158) (lf 16712016057) (lf 16712016057))) (node (node (lf 8043492070650799079562) (lf 1135014320024813612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 1117002669354844190) (lf 35738222026797) (lf 35738222026797)) (node (lf 6913040483) (lf 792710509358350348) (lf 6913040483) (lf 6913040483)) (node (lf 139654889996480) (lf 8707745998485074772004) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 15235063971) (lf 126457260564582) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779568176) (lf 8486457131592242069548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66528037642341) (lf 1062958372838277190) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 8781713125362212110384) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 109961364463640) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 6346391615862070296604) (lf 130304812884133) (lf 130304812884133)) (node (lf 1843407) (lf 98417297653796) (lf 1843407) (lf 1843407)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 107212987826206) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1135017067730141212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 16577790056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366077) (lf 8560081968405024210970) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361549) (lf 1144021519413788718) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 9297942731852075089960) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280612) (lf 10335879194) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 107764756545596) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 1008901981559586862) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020816129425576) (lf 84671790792716) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195229) (lf 8191345268403510935620) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082833550) (lf 900812294920142876) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916741) (lf 130853897306222) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 120955809267726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670937) (lf 1008898684836642856) (lf 14295670937) (lf 14295670937)) (node (lf 1515577) (lf 9150620974244193681436) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1044938479656304700) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980484317) (lf 8781541976481743814682) (lf 16980484317) (lf 16980484317))) (node (node (lf 52228882915351) (lf 963877535123947578) (lf 52228882915351) (lf 52228882915351)) (node (lf 103915996946589) (lf 9150539916047970631720) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497435301) (lf 1062939681140604964) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 129755660517446) (lf 3309861) (lf 3309861))) (node (node (lf 6912548903) (lf 123154631360608) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 116561655234644) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 8707601870102859120652) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457383) (lf 8781713137456840015942) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7379454317793297612932) (lf 963877533110681628) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124826914795126824) (lf 8486276978811053899804) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120885333) (lf 882803942785318926) (lf 8120885333) (lf 8120885333)) (node (lf 16980549861) (lf 8560172033800502018062) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 878304193461829676) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 7084324430306089467934) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 990900777659367494) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114718399) (lf 122056797306916) (lf 17114718399) (lf 17114718399))) (node (node (lf 4362330141) (lf 1026926277485690944) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 1071953477465129008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 8560172052492199690288) (lf 3408183) (lf 3408183))) (node (node (lf 97318121824421) (lf 1144039662764933220) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012041) (lf 9150548947436481200212) (lf 15638012041) (lf 15638012041)) (node (lf 69826572574823) (lf 8560081960708442816524) (lf 69826572574823) (lf 69826572574823)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p30009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc28d8842906720cc045808902e62152421c83313ce0ba442c885d030a1214461907b13a50ba6419884705d2210c4b84823a0ca208a41fc73f0fcf20543f342e9907e211c390883f05d2426c4238417011602240b9840f0a061a5c33b86a1010e103c04480bd10970ffc2214847a13a0ba6174885910750ba645382e9108e11040c188aa85d320cc04580870a3614748498dc105d2230c45288610e26054c46080d901ae0c6c45788a3073e199c3bec77d0555211e84a882e907f20cc458883f10761c2446f898a907f22c43498833010e022427e909b02f602f44b88707108e20fc4bd848f130d211e42589cf108d20fe0c7883e92e341dc4c548dfa0c62172458c85909fa20cc384851b10ab424c461484390aa26a241fc843138520ce84c8833107e21544ca4859881e2154221483f9066426435e808b011220fc0b980f502e21c041c4871e907f20fc41988ab10ab021c0448854907f42644199093146a061c0438089107e25c442ac079017920fe20782fb021a01e42214833a132021c207808920f220fc0bd883b11be1c3c22180bd07fe01ec4bb818510b22154458883292ef428c41748dfa0f2426441f817b1076021c04480bd081e1c3c22189df13c60ffc03d88df1163169479c483fa132022483c88b1107e270c425909b0d26021c05e8843890e12044ca89e316ca26c241fc08920f222c484d8693010e25dc42380bd090611f442c883f10862d961ff8b64939f120c42c4977a0f2063c2478485139e1c3c4bb48b1a132105c2078505116141e684c84170116103c04490790a0605cc458d093116222d4242882ea0f341e484c86bd082e021c20780890d2e41ec28480bd08861c6c1ff83f505fa1a843238472a147123c460507b811602241c4810102e141e684c86bd0e3d41761f98442907720ec4bd9079109520ee82e907b107541760c7905c946b00a40138015003a103c07c8a34914f42544535099a13a146c849844111553706045808721323704850c1371d750c2614c81110611427e14c8308a13b022c044851b02e5426e0458089118f0b1c161817085d3022c044851b02e6021c17382e9113220bc03b80bc914b0dc41bb88a50ef6231a84cc129025a37ea84bc8251045425628d9093811602248498ebd02ae39ba849c08b011205640ae8e3aa12312740b08114a11f4204048479b902a1e6a846c7490e61422e1d79083806a420c04750898202421e2238476a10b0ebc0489083877e420639d878d0f4541fe16b8170a0fb1ea440287408f2b1e543cb88208ef320343bc4783904a1e0a83dc187105d41e60c1818f116941de4f3818f10b941d61c9825aa0e7022c1a79032a0e307a42c5506b870e41aa837c5430cbd41b60bb82aaa0d70794143825aa0d3079412d505f872a18723bdc39120bd1cb6396877a85570a5c155435d8116021c1ae50678116021c012801501ce03ac1b18152a0cb20944035063830613f44615061a0b607f23b2c7fd0ec913f6045808909fa05ca82fc08b05421ad418c480b901a202a82ec185114d413e04582a1209d416e3b287fd101d05de3bb880882e705cc1698176a0b3064c82bc73320ab20543a9417b872e05ea829c72d0f293b8e77181291c5141462908562a09f0e14188417b81160224080817a8fbf1ff43ef47918a42162a3bec7910eef206c3bb472f8e5e1df415f4763901a1d8a3ecc8250fb11fee3fe87fa86bb0d740a9504d8cae0b72825c57d05b941261aa80ea82f714040bd504785421a4c35a865e91f323e40d481a7129523e648781ab11f1411614f82baa087021c013801503aa074c1b0824aa0830acc0ea4e49811239241298f04a07f021c81ecef51e7608cc6f1503b846a3cba183c6a704c30a64183425f84be0b441305039833a07d281bc4a7023d40d615083130c960b72819c2a10d620c5a818c69701f2111c23a502f8d2219e451c4b6b85420c42180c69106010c0e34883028adb1a540f685290b11159e2b386450ad92d9e36f872309a60c061808b658cf61a823f1c6850ac51cae17f821c8b4f1e842d3872b0fc51fa63f4879d900a1e725afc04507990fa61da83e896af190c32a8468947703e4086421f8dfa146c30f84150a05086610c82c5043d28e618086a0946b03d40798505082e00c2519ca33146a28e423e8a3a86070c0c3504a37946e2d9c5b5847d16bd28de51b8b6508fe2d6251bc48309122d5a519ca31146e11fc5194a3189061224518502d83e214842c4502b80660894048902984fe409e39988150edd409631590228e53024439a87290f3a0f02811c5330bc9408639b901f8fe21f0a80ec3af0a7600dc1e0501b83da07ac30e50198b96106a3afc7d10ebd405e254865ea02b172c2f9501380a6404612980a0a01f12b420d475d80661d74048c0810121028604180a0a01b00dc0fc853703611e9640987a4a017189c2f2500980a60282803c7310e7b204c39e474990261d22802c74b102a1cfa801c7eb0fa21ce23aec1b10e6a20143ae500186e20a6418f83069fff032406a8030838f1a540f482dc837306e40e380309ffb0bec0864c298d26185c5bdc1f10b1d2dde5bd8c290b422dda5bdc5930b2e2dea7fdc59317f13fe60f485889fef164c28f853e9feb025c127421181f211d2102c211040a0b727f9c2e1063a0e7a0e0c51f0ae506d60da81c10061) (ReplayFast.packedGroup 6 0x1c8c39086ab0e0941be2a7906ea24314842c447df881a17ca15fc7df057d447e2238474a2171254885511d8f46446e39d808ea2331e943cc51178a6e0f0288ac04101d9444e37e8502862b1ae418a511181f603fc018510f8e9a1d0c04f510d8af60f92885c50f097d403e21b900ea2130f2c883c6850ac9441602c8030a207105430c4577833e15da880c4950f7143fe22b83bea1fb067401850fb88be197a3c3c787105943e620284c08ac315342b0865ea1ef1d2424d8115001e1dfa87ac57107b11eb63f987aca1e7030c08f50c98092118c1e850b3806a0efa856c46d13c5424621983e68aef151c2bb852c8d8f1e54363508b886a017c05650838a120e4635a8391062541e61299008a0cb05844018ffb800a027a7f9c5c904a6183a518c57b07d1278e02983d68fb71f6c3db86c693870a8486445a7875e169a453c0f5021921c60409082904b08ac86c481b810242b240cc3af21652056040908a843f10dc10f4729875e1ca2409c5d313c5203601d88a6900b10dc83c4803810a4242400c68f10e11ff62478a3083831a3c0e045758d1e15d22b9c68f0ae50efe1d783be87870ebc1e143bd875e0ef21e0c3af07810c2e14c830a8d371a2c34d46f58d1a1bd237bc68d0ded1bc634686f08de71a3437943db87620f6a089c0850225045e042811687ab0ec41ea43d987620f623ebc5951ff5045604281148147020c05142a9852e0aa2156c29705590276041809c813f020c04f43d787620f5a3eac3711fe5023e040808e812702040494095810202523e8c2a120c91e5e21b89c28f0f1e5c3c3476b8f2e1daa3b3c7970ecd18fe406863e8f1b20343ea47478f1a1d1a3c0c8150f011d6e40a875a8f931ff43eb47bb903620023dbc81b10311e1640d87848ed320943b4478b8fa21e2a008c80500211ed640287ba8f5320143d4477f90261dfa392c8130e491ece40987c88c7f200c31f44078f6e101a3d8c7b5080d1e063d984068eff1ec420342bf8f020afa393c77f057d004639380108e4b1c9400850098842020c80450f1807e0f3242ec38110b941c634a90708623113418847918d2a1e4281bc08b206d28e63488a38a05b1a5481641218116048208ec08b0239048e0458122824b022c09243eb876a0faa1f2c3b507c902b604480ac86330a8418c431785420c5a382c6930e09047e045811e88a30edc2284099810e0262350c6910d41162e34a858a96f71a545bd458f8d2a163a2c3c6950b0d3fe634a8ff88b131a542c4458d8d2a16321f3c3b507cd14b61dc852c87930ecc1e443d187660f421e7c3b3079d0f361d983cc83470a8c0d142118d2e0842239c69708e511ee34b847a88eb1a5c23a44798d2e11e2877c3b321dd25de3288976914b0dd4452502f8b6e40ba5afc3b316bd1fc622984d48f9f1fc43e750ef809611842b083d0a1db10cc20d50db894a436a875c40b09a91fce3e887f2a1d315142aa865ea1cf011c0e94729806a08cc29d8728a1cb015402b82dca1c70f04870c7e90bc9228e1d988a283b31b0426041d183b200640e850df8cfe1bb217dc2f105f6039286ec4490965058e0b182dca1b7128c32f5077806a1ca2109c21305b9415638f90770e411d2e40a874a8f7f41543df4ec7849607621e5c3b30795370e7638dc3025a3822763c129026e3b1a86cc22d1bc91cce40a8732a1af070c10c50d5876e106a869c22d1e9143461d9804b0799261e04589868f871f0c3f8879ea19f128426a50cd8d82179a865d0270501432683284d6a18b0e248628178862b0a841c783149b8f04d409581391b8d431e4e98506a18b0b1c1d650c38cbe42641dc841aa1831b047b450bf873a0a023eec80d0fb91dce3c68772a17b0ac40e750bb888e197a400c8010c7d42e6020813f018603b285bc0f5072605c285ac3b307fa228a859c0350a661ca2858c515097d42be22984d8a15b115c84550ab9ffa0bec854c2d30759428e1d990a2a14f03d47fe50a58e6e1d540cc50a380920f42844c697211111de2818697020211da189c2a106251d5e3c68756a13b426420d50878d2e421a84dcb6b0d7542662e985d10cbd42561ce8194a1270bc41d650798dfa187a83bc6770dd941963588312a0c70ee432f504985f60eb2815c10b05b93ce628981949b830ecc1fd88a28f131fc43c44b65845608a4711473b8f1a1cea4f1c6f90c3d1d563f8875493bf20543df49d38d2e11da4e7d01f0981270e25086fd132926a625089958a3214224c5c08b018640da4c3c0c3095a047a4bdc6970d26140a4bbc2cd0cb616224b8c57b0c3923f6106807e8b4f169c1e048dfa092039a3a6c7f10e991b7601f807e8da31b4436e865e8c47096c31148c383f240aa458c8b10121230636082350276179c8018092916b0a9415180309163400c2f348af820a063c03f81f705051dc63e88770914f084c085807e9147012423183ca90e3077c0e047eb8fa21faa285c2ff0219141e285840b0a0d0c4607e847485770a841a682bb0622011c0dd80c300612176352868d0c061bca423c08b0542211a42ac08b011205ca3dcc7b9080d211e1c7831090670224835482f905e21c41968866905f0cbc19f88fc86bb096c0f8861885d30ba44198717011602241748833108e05cc84988b510b220bc0c5886106ba134424588ae908f1c2c421c417081e142483d85029067)) (q (ReplayFast.packedGroup 6 0x11ac91d5295845a02423f8c1270fe14a4e2a985f8a5230fb41e5511ba2361f1a947c51b088548de91b8094a51b1f043ce83bca51742340475289894214648f95287826e4a1691b80928de31a943785283825e4192940c04507a149fe146824a803300ac00c80eaa4fb025c125527b80f2043293cc1a71e3d49de1898122a1db0ed48765275825248b2939c05f086a0f9a886c433221949c607c89d2a4df0b4c161810ca4db11ac935c42113c549a611780949ca3053c07440dd81ba393472885331ca5037606e85370a763a6a06ece810a6a39fa066c0dd019a00c2933c4750ff949960ce8411082e00f402b8030a49715845aac04b07a12d469258b550b322d42931c23924314976114903b1e7503de07b8223a4ba088a07bc0f72076378a07bce0d1c0103ce07b80f30061498601a8090a22b0a7c1529114a4bf1b8c26d525d845a383292dc53b0a6a385a832c7490e7a109483252598a86436a8b6c0531a493c6601a916c9e2303f40184f07846a08cc7834e0d9c1a3ddc1178f109c1b08a41128f188447495470682231bbd37766ee853b1c6918f684b868d0702489431e872ea4af0b043505255845a089c1158dd2a4a710542f851bf8cd246fa928c66f067a0aac365872d1041493e2ce8adca49b1e0c40b524b8b4a166c5fb5085806a4212924c4150816491e34a86930c3140160978092983301841f44c03808e03925ffc41508161c3c30c4bfd8b5e1a82519c2810eda4022401d00510051ff651987fd17fa12142408c0297fb2ffc2458c188ffb12343fe848717f949162d58790a487439403f4b4f969e490c5f885a317f1490e2d085a517e52d3e5a98b550b3e2d3a920c731012148fe2168442a47b08b431385e6a477055428251d5a3aa1cda7fdcffb022948e6098849b022948de81084be87b3014c1ec5235825208b40495233806a47f28cec41d08da4672918c3bf0f8612fa157c10b055e0392917c7390e8a0244000809ea45b00d4047522b8b7628e2090c4ad024148a601888b503d60b72356c6ad0d5e106a913c0a902f148961c086f2a447004c01081d6a4430fdc02c8a30860340bc18083cea3df00cc29a91eea0ef0ebc83b521f8d52427a90ec6a50de5486e19a82aaa433172c2fa5217894210dc20d52158066484e1198090a423000404747b187621ec2907c3970e094836228914aa37346e4879520b882a17ca904c41509a9481e28c9112a40b01040a68098a407119c87d5201895a47fe09f90f2a3fb04dc0475113886e444a8fdc6910b7d452e2fc85f30d5a452a8fcc2331e9147de0088734a363442c24a91b0a3eb173c2e6846108b6197a3d8c1670b921ec28f9c6df09a547c621c8504a3df17948018090a3db05fc14051eb84fe028c3b6c73d0ed923f608588fca38f0ed48e351e98afe0b72871c3af0a6618ac87151e78e7a475a00fc01f00fd47962568178a3c7072c074498782d2261a055c40b015643ca8b1c68722c5478618986b70835477e22b91c08f4300dc3d051dd895612a48d951db806e14ec1e151d9893642c28ebc0530842027a3d8c7a90f61475680f90b0a3a742c43de87c10e921e7408a8003077d4746289815d239f1094029846d239b13b43e991cb8e8e45fa8b1c1cb20890ff61fe9162a39313b423583e6a38f10cc84e51c584a6028a8e1c12322ea047a8e0d1c1077d40462139010a3831f0c88551bf85ca1a6a8dec2d704b946ee26b84d50d021ab432f51b9871e048a8dbc7b70d8946d625884af236715242ad865ea363407c20351af8e7e1f9c80551ada21645fc8d5c7470f8d42c622b90b0a35307b429481a2a34f14ec80551a58076118c86480e701da1a1c0859044a347124c25f51a18e760252805c5c92015084e1038212a33f108c3bf519d825212740ac84ed0f961f343a587a9022a00141eb5151a2a202528aec13722b9466e22e914ca33312040c9519782da05bc16e444d889a274a59ac26f166946560a191938186048a8c8c41b02461adc189518f8942134a8c6c0c508de11428c5c1bd006143d60ac849d0229016e02d805d05b9059e20f90f482c7059c0b15189a29a106a887c49b02ae443c08a515d876245728c3d099201d459e1da9166a30b0574289917f2307064c8c0c7550e8545fe212815d013d45f6029842102ae04a48bdc09f200e023a372c6e508ca13628bcc5cb201f022c807517789b2048c8bac38f0fa145ce07380ed01ea45c617a810ca2df00d4299916da2a2023a518c433146145ae0208098a2d315ec2e051178482010c04c47a1a01a1d7c3d09116a2cf172c8765165844a02428b1c55121e145868a79008a2bf11b42b88be2a2bb115c438515b8116030c07281b700614566072868901cd455e20f857107a9455601a82250a6e454e0489151a1020f028a7c73f0e6602428a6c5cf2297173432f514981ca039c8a3c6892089451636f85f4a2870f64128856f0c39450623683d6a27f0ecc20d513d80920f324b8c5cb086625c20b0c42502c144ee0628450a27300ac0e951378abe4342077c3d920fa4022074c0ef002e03a22f6c5490ab60f1486d84d90bda106a86ac4af0cbd1b4e37286d321b6435432f5135871a1f420b0c161013d44ce2af90c8a263401c804512f8db2197a896c6df0be144ae39f8733012544a622584ff08e9449e3988094a24b012c2af83d0a247) (ReplayFast.packedGroup 6 0x21c125824906360d241a681a512fe252c1bb82e905c219bc15487750e5a425c410921d0d8a189c4f8401581ee258c83d808b010e243c088904f20664b4c4bf89f912620cdc13580151bea40ec7bb401581ee258c088904f12fe243c969893104d6022c81989f9066e211c452877b13fa00544a582e1073e27c43c7909710b9005607b89630116044418b864316d60b0c4878027002a0d8c0e990448223243c07b89630ef627f483d80890636044413383a912fe0ddc183907313f20d8c47182e7073e1e3c84b921d0bf613f41c689f104ca17fc0f889ec89fb0c1c07b896320f604441d4890f05260d8e07b896320e627e43bd89fd20f61064207828913e2187c49885df0c063dca183c0f712c61dec4fe907b02220ea44bf837704ce0c6c4a582e1073e1e4c3c78779212e0c1c14489f11262180c912863705550c1e133897f0ef627f41bb894b05c20e7c3c987790116238c47c82a90cde27e43588319071a0a4a088c90f004e005408881d7207e0c1c0138015121e04440eb903f01120d8c4bf906b09f90d8e13c89f082230224966897f05d209d413588e3126207941c6825a81ef41ec088897f0faa20cc48780f707520d8c17440f7a0f604444bf87d51066243c013801501ee0a440e989f125fe4bea07bd07b022225fc3ea8833121e021c013801501ee074c51c89f49067021c14792e08fab04444bf907b010e009c00a802501121f54147824b04920d640ea80bd00ee03923eac11112fe41ec0138015121e075c8fc83a9207e0d8e1b184fd926209b44f8436390660c1e471827713e104464cc811113b105ee33d922a822304444a58307121e061c0c788b9109e0dc4045808910aa137485b80f5126205c413583970faa4be44fe4111860e243c18f8371011602244da88e305ce09d41cf878f0f06425c08889d906c622e442a84dd25c627f40bd8397138e05c42428a35109d0d8e0c389d882230c7c1b8904309fa22e4088888506c627e4353900089fb13f442a92e713f9410e90f9043213d26d64da89d9133311044cc504393fa1a9c38489f8947301ec4cc49f5810e022405e49b593324bcc51c85bb13e90c1e4f8907b136a41a4821878f0f060dc43c9877910161d8c97a830713f14c1e33185a50d354bd6043870713ea0bac97a8361129619a48df82a90b4a0694471828d04914bd6043824d04960694133828d050a238c49885a524ff07740fd506986460c7419089f912962214384870701ae276498389f4a0870dc41828087004e0054044930904960924821927f06be252c0ea87d504e624c41ca9068a087021c9849043049149fe1cc82e906d209ec0df88e2a087021c04480bd081e410c384807b088526d61b8839920f6021c207808913fa4bd4413882d0eee1e1482989b5110a0c8490f9309022202f412488b910aa146c38f844300f6410a4dac37120f6021c4da89d924fe27e4191930904960d7c4a582e1261719bc155530984ce0a341cf82e711c549fe1b284cf261126d61cc907b010e143438f8365049a4c2493f84d101ae26d4245884ea5eb1aa41b8808925ea1bcc49885fb050a097a83dc08b083217c4370903312c61b7c83d897f2613022c0438153110a0c846e1507b883217c42f9828f0e2e276483d88b910b206144275307891e213a982c7950d894c0e0458b6b062e0b0c32186a0a60319a415452ff85e24bf63419044a3f3252c0438027002a243c0eb83251dee47e46f252fb93f2177c1968f48a5f31e3c84b92e2a16f022c04490b6a5ef425c90e52f58c061aa491252d381164b4a37ac6a50de928e697989f50cfa28e2979c489091e26d406f884ea07f021c81f8249121d4bc61c6861ea5df009c00a927f046e075a93fc087004e00540eb927f03a94bb6045835120654bae09692aca5d316bc30c52e789ba4b8a307c4270c1d484e01a92132102476a94fc49b253e4234049507b811602240b98417081e41ec38b870b0a054b9626c852f08a60f0a971c6a90de90d8e045808706c6133c0a952e186a6092a96fc52f1e314b761f98a30a5b719f417b86a0a5b30bdc33e9044a28710848a152d786c213623c4c7890e6d227642a889ca59b0d1c82749e7a59a279c25e89b0a5ab1b842fa52d3871a2daa968c12902ae2182967c6eb0be94b3696684b9097626f2966c87b096e224a965c3b5076e49c2813c283204e024a964c67b060541f60298167a0fa059a3e9c7470fa54b1e051876d05014b1609b8092a58709fc173828082a30544021499580664592374c4a10856265236bc4d709aa106c37486d708ba418a960c76d04fd010e021823d01314afe17f821491fb00f447e460f8c1e028295ec05302cd4aee0828198a573104c018415b809e056c04f52b7a2b211a4073460f8e8a1fcc3074021804215b41f452b588520fd4959c05907d14ac62908586a55f40a404952ad82ae06543a987510e961cf4051809d0806001408a52ab82724252954c2b3039d4a9e02f8a30a54b05044c352a3840206740e752a181820424075529f8262045294ed0210125152e2ae854b0cbd0ab617282aca53710a4200457583be147c2ba49e38842278a94cc553048240528a1c0530e7a1e948a180a0a39742b402991cb0f5d4a5e24d812d022948ee09c8511092a07628e4c4950f661cf4288917f02ba01348e449e38f4a1cf402989e3013e))) (q (q (ReplayFast.packedGroup 6 0x1b0409984c0a6471b8c391532183ca085a98fc3c10fd217a298ec5c910654b5e36092d6a63705544c55319888e084407253178d0a11a23c0c5c9083e1e021f5c58507d528ee14b80ed01ce0bd451d452d833e14b298ac22124094c4e054861aa623075401580eca32704fc8c9530f82aa4c361ce812b25c2122c0c842b182160ac294bc0030e924a5a8dec2d323794c261c4835907594c0e37e85190e414c0619a8176a5ff0a7c15181d4a5f70b1c10b52f9854a0a7c07552f580064a5a2f3c5c70bcd4bce14f82a30c92196c2b181d4818300ec08480c101cd0836106820105b94bb6232865e980705040914b3d88da13b2135c27504d62cf2158c2b1180542fe11590bea5cf4ac45fa52e382b24b828f4c14f09a9474e22b849b025a474a406c3f7101a47a41f4438d871a097285ec03d041a42f2970c12b2129420621a9080a19b08ac86652d389364b4a96bc1990f7e130a4a5d0b9027e129c90292d712954ade95b85ea847b08f4159814b06d54b4e09684be840f081c2be85c2a59b129c26c50398afa40e2276c159093a13b295bc2830fce1dba8e5c0c30282300a042c0852395221625688848bcb14ec11385e4a37746ec20d52a987120eb2951c13f0ef54a8609c851124761efc84a529f826a06528cac4a72329462e0e6918aa273005c89c528f853e0a8c0eb525d85620742913cb7b07e6162290fc88502a547ee24d8131098147e620a85f4a1031a5434b805f07d53d2e2238468877f025484083be9e0b3d2c78251f7893612546a54f4b845e3d2a8f7c23b0529456e375915b0365475609b910aa39b17c420a84d2a39712743bf4117893a056408b4c77853e0a841b54c41854a0a8409140fb81f603d46014011802231dc0598c408f13115c8424341812a1e241a051a78dd60524253919f8a3a135a8bbc0c30282011c15980eca2cb12c486a515b882a135a887c169131543de00d802f039d438620685f6a15f1a1c82250ad8c86194c2b4507b8d2a47ea831c67f0ad1410e09b8f1888e303f4238503b825a443a802c04722b53fe604290f686bb19ac1ae4ff382624a7a783c4212395331611991ee997b189c7f948c1810223020bbc2e502ed279e09389e6997710848564cb7846a401265ac31b24b932b61168f06994f08b481d42af80760aba64ec393244d30de295907a86c7164c1b14bfd80764a8251cc03d25450f6621083d893530df497145758b2e15d2156c66905592006215928e8ebf19ec5fe472586fa487a309c597100115de87083c089cf0d5c97f4311808a0f2a14ec0f9210d0a6e2e88576852f1a5c1884113881a17d2008cc41147200d408980bb0022088411f80910e721d7c14d8ca7197a403464e4011947232dc37585f501760ebc01a85cb198a00440298cb50b9a28e40898ca7197a32b495a8c9d0ada3fe481941b38dd608ec2fa41af85660742089ca39006a0ebc041829d05360a5c0898cb70dd606cc61b8221047e024439c87310ebe1fcc39e872500a632d491083f7198a109c6538c9d04a6028c0aa81af0be207dc20685c70b821dfc2b786130dde139c4d48cba986f044c0d98a39196e0a5637585f88023004465341b38a5e154c64e81b3194d044e0419165082a32dc51c86eb047617e4297906300a601342e5840d052a30dc65a811307ee323c1f481492085418e01a83af053a0a6c39290630f32049c85783c2a2cb28e411d92cf196d32b629b81b3806a06ca51cd165195a00d451c5165a2ca329a51cc22901221ce43c58a38a2cb02ec6205141876a106a846c0f502f1044e14e82990252055c916908d022544d636f84d6996f266465b50ff8d7a136287ec6eb13f942de313860c8367459411287390ebe06ca84ec49509d941ee35b85d4a0e74754919401181060a7414d80110e824042835d081245911c607c8471256d28e61148a38a0d31a1c2b15063853a0a6c01a91f72459417e82f8618a0870f9c01d83b50116030c2539037024600c4080838f004207b440682dca07f14842d68ff8a067011c95441b385360a5c01981b28fe342cc3f8922ca027011404c498b8286262a800c3f121e13dde1fd90f09b8f14742214a3985320a5c09a8a389b8718ac2f24a39873a0d0251ac227234d27f6253814909b1270e28b89c282cf014c2108167202527e621483e693eb10c420d49f188ae442a4f6c0cb00612766263841a938f114c84249b5892a13024ccc137103525fe116881892c70edc831494b829a030c253917723fd24c61d9845b098a42722acc3f90ab24342487c3b1092a10743bf48f987f215441e648e3884a472218ac03f07e20f2a08dc11b062922e63cd90fe914b05742128511092a4732442c0c30249213e1fc88a2908f111c2394833892a467a416c5c90c4a1792410c04907951f5611280948f270d4489a462186fa1aa413087870de5186e310840d0c3505de9808177237d1dee061811c8eeb0ed403190fc8ec710748a0472d8cd61a9c2ed86c489fb022c043840f9b8e370a1b1c1e10c0207021aec3370bc21b12183c6650b460b86176869a85531064207808906ba097a088c2b303ad03de1ac80ec802b021c83d80f712c61dec4fe801525da27e40888267051a0a3c14288e312fe24c44f8871d05ce07741bb885d105220b43b1905326120c6c1269303034a16440fd41118ef627f497689f90d4a) (ReplayFast.packedGroup 6 0x82c2a981d0a7470b3416093a3275e08e410e53a585420a7c11d93a4a75f0a8c14f855f03a94eb62a883ef07994eae3708244993f32a41128c9ea7531c1438d53a780e601ac0184c93854204dc0948cdd232a324a557c04b047e4e8a517c2c1059e0a7c152939a9437025c520417d943606140be8aae943728bc0c08a1a8edb1db485f539f88c64e7a99bc2a1054a4cda63bc14f18ed479616582cf05420a9408e91e518814e963708366a3cf479c39853a385460a7c2af81d698ef1bac63b53a1993e08bc657510585460a941da9104a73f053488a539982924e629cec06900e222d29cdc10d01c94e662538c40a72f039c17a80eca6b74d6c6c24ec5826a04a476253958ea2064a601c0c3061e300a9c1c13927051c06391871f0d3e1c0416e53938d0e197a9c8c737203e1454261538f860a487a92cc54f24b14e3620584d8a71700bc61b841aa5bf4b7c39a51f1895a05a48f851cd8dbe4732991c3a926454e2636f85f8879315441e447ab8f561f3c27553878186300a3d8c41f0f6146868d087eca70b0bb40fd53838d82130a9c0c64708e94bce453823925e513ce23684f2a4d300cc934537f8a4617543218564a6fb3fe43de53599df208cc6f3534d91f606ac488534181f211e23e6c34902450f66236815909da127409581158f961f343a587a907b20452997cc6518c60b72831c3b9082617d483185f2a5bf1e741e1529b8256382a906c5132339456e0948ee6a28303d48a443d588da0f52867c14f22b541362b486870d0a00627d7c6eb2681361e27c847499071b8c9a04bf98c9641325a9c45d018a039a5a8c137025235224fccb5117f22fd42ce8b5293c71a1423486590ad11fc635e918e8fc34794091476b86be03aa104c8710a2e1cc43cc87f083ff08240ff82dc8c9f04d409b8fae89cb01641fa89f887b300143b1437fa45207bc16e426585260b14132412f8bf247e486784d6802302ec0088d6e80a34a6c8a08400802302ec32793590c9e00d48a9864f02b64834008826723de320c0978035075e020404890850e621cd439b873d0f4a1e743aa83c10ce235a421083d924d6475c804868f0a3e07841bf887125be01443bf860703821f843b5825480a311142728d871a96120402848718856145c4f1412f990647bc01a842907e6110c28b8091210a05cc3988453025e0a342e28d6d10e2049c8328d3e90e31c4c438412f8bf22c042678a7702ba04ba96fd2df197604be6c3812f1a954b7e6c1812f1a8d09961618264a41b02ec6975139860a2212641d19513160e3c8f783130fa2173c2f84c819902320c32f48718be21eee20a84d88c9f02ec6b780bb02b608843dd8035075e34bc96f80470416154c94988a720f61f7c89c934d026a21c404784530e62193c3d2846b24d648346b452df8f7608bc6a8415b8176056a3ddc0bb0f763592906c3f308861c4c2e247bb81761eea867c12725bd1eee6b78221075e056c3dd88711e3214bc14a932e8f77049c09b8d6b04420a5437581b30a9e31dc8fc84d908ba31148a6415b82b635c2393c517219d193e905920c869f0d3c076449f8d9a197a1cdc6eb0bed095e327846882b702ec12b405182b6055c24f8191013e1eec1cd80510e4d4dee1c5861ea6f30e3c0bc537788fa49aa9a7c7a5269d4dd60a090f2a6af1a5434885c2914f0a7c15181ce8a8f08d46b242578a8e206405a82568a8f02d42a347a388a6463a12bc0350a8e14cc1e087a30e76095c9198d6a84af08d46b282210a8e16449ab85d70776053c12b820922de04a44538d3e8a8f151c6b7519fa01218041ec45478a8e467c9acd085265f115c6b5531b826a04dc6c2519f806a467c04a87310e7a34bc9b98d6922fa475c98d8d3ea59b147438f519fa6ae082c09a8129265e350c8ca898b071e1f444e392cc8a8f4d5c6b7820b0a8e35ac09b93588a8f4d5c11a8d6504424dd46218c45024e04a469f9177232a151c8cf5375a6ae082c9acd3591e314dce1f993718852371a8bac98b232a45d49665331853e4cc2453d1cb114e262a8cfc4a70416074489c8123069e467a12bc0470566095c819802b033e1f8c076454788ba11942a3830f0cbd4dbe3d28730a65f4cbc12b503980ba40e29b6c3a905254d66297823526b14dae2e485330c4a15da9b4c4b308354d9e35e9346a63f14ec98f536598b6316416e53638d26186a9b0d07726bf14ec2998f00a6bb115c6ad516987e645a29adc4951b0d278e25089e2a6b3095c6b251538a5e454a9a5c6910d261c8212bc237035d0816219857b2696306412b8204a6af1ca46a85355a2ca04929a9c7410f5232ea9a8c7d107221c7a9a7c5c10ade0f629a6c5570d0607429a5c4330af628c42e18c1900c61a7c16e825784ae1bfc30d53498a3a48fa9a3c03509a6135c9a2c453024e0efa9a1c68d0d1e182a9a0c4a70292135a8e5c2b323953f761ff83f51fb94b360a192cca31f145c8c7532ba65611d299fc5131679466623e9198a67b04a40c9533b882a114484c49b58a2226d292fc14f24bd408e2e4862520454a2e094928b21e94ce61dc819f00614cde2538124a1eb04a487a45fd8bfa13aa99ac67f0ad54cce41186f2a05340a494a533185e20b72997c52f20ed3c0e1128f02810b108c042532d818a11a230bc6170b7d4cae22380e6a65311ac0aa909ca64f08ac36085eaa64b)) (q (ReplayFast.packedGroup 6 0xe141898bf9075a035c8f08b6b0232036c3ba829f0c9607fc35b865307221f4408d903501be079c0fa840909b2187ca1282f5075a102414f81ff01be187c2c39435051e439c2d5833f02f202c4853433f8e36137427c942b285e0cfc33186f708fe264219fc9bb1422246c504893b097a180c19f8fb08def275c49688dd139a0bb437b5435875a07fc2d49433851e439aa18c2f5070a0a2c1d6542f937e275423f8a0ea85b177c7a4542b90fe21f423f8890a1f308d436090f8a3c30e148f090f316d54786205841123c12b2e1c2831294ab29545658ac909d22b4a565c4e309c22b2a52aca4b1492137c52a542988ae3602a13c643062550962c88586a8470f7c4e95421a84208a411a8f98a84337f41158e30a83f29ec54284b714f140d60ce903493db462c85741e781b627b20f1c1e703c54e560ab90652729473e0ae8511092a473a8d2d1a50f8d50762ec89b4a1db0f941f3852103e6197c89084b10ba643b2a0dc4672495502e250814d08c6146426a514f806a453c8bf4209894208228efc035026e477a8dbc15d018d1b260df86c883c7078c01851a18a4a00c2411c6650b3e1a6a37bc60307021a6c41186f6a047128436f928909ae114ca055019806a4684811443b811210ec80c51198cd246fc2a1d1b71011127e24f914d0db2153c2fc449f8be617d42a78543093d40766ad8da503f235da59eccbb223240721ecc41d07b10456289849d02b2107408a8b3ca833119c94054178a4a068a98fc6590ca612ca946c457251a130a4e7d01d263e1e7c20289cea63f00dc98f4b2f8c86194c2b54b0f965a2c3c3018b2ea6d300bc0d186590ca614ac9b454158cb219142344b738b362dca611c3b528292dbe5b78c2316e216545ba4c238b4616746114b6f8b4a16642cf8b6ea82b10a420d45b18b6241c2319c5ff0c650f8e14b803107c6040c23c54138c0618ce379863328231fec415540f8c0218cc3fc87dd101615cc31c869aa3ff06ac78042438296090a8f0cb6b0626030c2589190a01b0b4416182148eb31d648065189876647748c44145895a47fc8c9816b028a47828a5c55f224a117c233914aa81b135ca05c12710294fe602483b308560fec7bb83cb0d0a477422f9188a7cb187c30c81f10b154726212813723914de602491b3079901864c59195028601849bc53778252419439892748bdb102c2f653018f064eda83ed07d2781495628b924d8856110a84fd3770e6141b625884af21d11e56191839f0f2a1cb248ac6a70d8a493484f46cb8b4606ac98046c985e64bf231bc6c90c6e1b2a47ac38902f123a62178442919f19a483691be9197232c47a88cf04da23a247ac27704d224da465c915119609c447a4df5858a0b5c0864cad9e9249546568df487e300fc1f8805900fd4ee66c481f91aa932d665a93f8a747012c9d15063844a4ee281cc3b320c5080e1019038a44f07c49134cbd884e32f28dcc0c32371324e09a8c92a76f0df49db53a587524e928c6c4a923194c1e1769306993b03d464e444d82024f9207ec0fd08991b5e0a786d6a8130ffc6e349c38942270a8c8c08b232117b61d985ec96cf4d2c5b354078e7e1ccc4ca54058a2a4a1294bc1570a2a115c24d90b124624a5c3de5403818646e493b521188be43a28e4d1c9114a1cc490854018df218629bbc7a526ed4ffe0aa811e81df014c37e84370c3e1864128856f01dd4ff621280830e7a1dfc004917ea7f7146c7a2480d80b220327fcc131084e055c7fc873123fa0004001903aa7f3329c7a453f784824812102c3ef04094fd632c8564a7e709042f941b1844e06c29f8d05f04b54fbe02288f8a75b01249d6523d8b9248f2461c62904a6230a898c25322614fb620685f0a723115c09b939124654fae23191c580924a4281bc3f3247d031e21391c480c3018406383e7020240da9f4c3e527cf306488f505d885241729f2c4f9223d3c0e1168f02a7c708b47994e0d8dde13aa3d6d2bd0f5a18942b885c9083e1832656ccad1c191f0e3e191daa7c319744e953dd859e197423a52df806a4b7a6eed3dd1bb94b7e96f8094a23b00d488e83c2a7bf3d5429a8dd4a7bb14cc29b8ddea5834b04050494b88c6252a9edc4a7028613528d6d1d5026e46b43e38001234b1cec8fe4c038962300a4fec03f0186050c23191a5069f0d3c4fe53d9a502404c2f784d8a7af12b49ba53d58b02441a8b5c03f21e20f2c34285230ac9048690f812093eb12b404583b513e9090e121916aa7a71cf480851e98a2e47a29e8c65f08be11429e7c01300c644841e650cd8b92189c86653cd8cf61a829e5c1690a114f2612186e124314f1e28d923e862b40048838314a78b145c25086eb2787053c26b4145828a010a294c1ed0a52162a9e0c15723ad43e604987390e6e1fac80f90f90bd10d3e0a780c3069e46529dfc5a5237d01d607c83df021a11342c5806d00ea07b40184f759eea08a41128f149eeb3dd41178f08a4ef030c158808b04ae4ef45ab803d21ca49dc06f810905ba08340ce81d500621a144b1527781862d5c8ac91cb08d2112493b42578c82095a9dec65d0c9211a29ddc55f1eed4ee61178f2e8223011c08850898942444c8448796a76f1aa413053b58dbe48629d9c131011d4ebe2e58f56886b017c21a83e8a7470a7c9d793a2a763192432e829f054a11a407653af8472) (ReplayFast.packedGroup 6 0xba2414c41925711f5e20b8411006111462e281c70b790f769ac8f5486f701cc15b80cb01b60d1c1ab82f5053e0cac406934108a10c2628e830886df3c0c81e432b87720a7c99890e5034200c2185c41709b108061008892861301cc1aa835701be136a0f3c2b30346079a15ccee3057204dc6e542b9825a3b8a0e6c07306a60d5c2fc41bd95b22b0c25b8acc80e7413c17a807305a20eb20dbc37b061101d6301860115c501ce185859125b60c2c06b80cb17da413c03a859105ea085c395807300d601f40db80b0802b221c00a8030816321dc43c803080eb0cac185859101ae2fb405880df05ea20bc03a8687215e06f48b181cd0a424484433921917e6158c5fc83ca80eb2fb406b830b105e164417a8b4f057201d4822864517f2162c1da933a80eb2fb406b830b05722d3c417832b06161644065942705aa50945fb80b101be0bd45fc80748573273c00a40758572036c17a829f28624ce401785290ada01d41ee8c248657037c8278bed01ae0c2c17a92fd0e2e5094341832b06de036c2c881b70e5601ac03e87d710f62fca1b7c0df284a2fb406b830b0d060bd497e871706561adc5a7432b81b616440de81c5105e1e44290858912d641441da887b17e62ddc1e5430b86161c54827830b0e2e036c17a92fd0d0650bc06b80cb17da509c1c4836f284a2fdc05880df065621ac26e8a55021a01e4033807710f620a410892cb267219540f389ed0b8a10a495a8a6700424d24376486b85ea4bf408680db01be0bd403c806700ee21ec53583cb249a3d1454485c5206a458c8c5942110d52a267178fc709122052535caa315222b4a195cbed284e035c5fb8aed01622aa4354942515320c2c1b7832b28262b92195caa915320cac541826d15c90cae57686a90d9229aa185c32b17ee0c2c38d482989ba4d0452a432b86160bd4195942705aa2fdc82780b101be4b640dd810d00ce2164a18430b85ea0cac8b180d717da509c1c4836f284a2fdc82780b101be1c64414830b151a290454e8a9915262a5c3388abf14b20b8440390970dea487426e84e90bf617fc5478a9504224d0432c83df0b8a1622185c2f501be0dbc8b1882915122a945268adb15862b5c560830b14ca06fc806807d156d2a2617a80df06de458c414866b15122b945538a4f15d20c2c55f8a6886171a9c14c868b03ba0bb417088070f06425c39786f502be0c2a544c2f501be0dbc8b188290cd62a245768abf14de077417682e104e2418255fc1bf00ee4032544c5db0c062174415c82b0ff618b2414caab15de2a6c5638ad915ce2bac35486710c061bcc414880b05c21bde536810d00fa2afa195d42f01ae2fb4a128bf7209e02c4195852f0dee2a2456785f9180a2a1457385dd1e75301660285e1196a3802602ca871502180c42e8ad18bb650443174acf816250945f6942f01ae413c5fb832b0dee2a24567826d15ce0cb45534acf865602c45f6942f01ae413c5fb94250dee2a2417a8a8104e2295e52b8a7980ee043237bc52f0dee2a145438a732602205c3968a808def17e479790d91e910caea1780d717da50945fb904f01620cac79786f725b22b3c0e28a7914e2295c1388a808def3cbc06f82f50dee2b3e5498a7d04da2b5237bd0af038a1bdc53cd0d91e92154c7a346f7950a29e45438a731506295c3369301100e0b82195c0d717da02c437b82f5215e06f41954ab98b6a4b6a195c0df01622fb406b832b284e0b545fb82f5021a50c40368ab895132a2454d832d14e12b06333866d15d52a463548ad315222b045688acf14c6199c301933316d716941704a6b95da2a645728a6b04e2504a55ec7190b89297e52f8abc8fc32dac55b47d78fae1f825f6c127284e0e24058877b285e2fb409581351b7d2fb66f281291d4d2f86a1b81391e912f765ee84b9097a2fb25eecbdd09762f82600cc01097212ec6024c01980212f460f54379e9204ac7725435833e197aa18c2b90196036c14f81e72672104420992cb08a150be17a80b7021950b679f81391e9d50ae5ac84bd16d9509e17a904f0759509682782f5070e0eb299dc2f5208a079c32281a2a5370e240ba488f870e07bc998487b90f6223a1f5c06308660faa440c11b17ed21ee43d84891101224e0ce81d290cf222c4338419065617d4a168892997f32fc998524f9bba385a8f0c0111ea53b26764929b1b953b2609481351d9145c634886930e35413e05d9170a06b154c2e24c27846a3d52612d33b0c3d2ace5598abf096e2ad227ec4fd10ed2ae655f8a9f065a29da533c96b0eea16224b5c5850b9610cc5fb861e905f20bc48e8a670b3229a248ec5a5249d20be5358ae50b362b7a195c82f123a25ac195889294bf297c2ce8ab897f301b4086445188a21aec32f4bf78d260e2c9984bf381964ce40f383b50b152fc61c3869503e24cc25f7c11d02e12dde290811b07c2162a5b9cb5508011f5e3eb8bf70b3e2fd235bc0791ff9168629786b70b412dbe34a811b26612dae52f85a31579273e44785a310c51f865f98bef0b322fc208ec7e102391bde56c8aa5065a29f208dc1ed02351ade2d1859f11d916864778a090b4227da058c2f5070a02c4a139044867f2dbc5bb8c2716e630920ffc4bd097626ca08dc1f303cd046609c82310d82273a058c38505ea0a7c06b91e10626192c05890e5214d02c6a18904f05ea)))) (q (q (q (ReplayFast.packedGroup 6 0x418208dc1e70cc6305408d872518121e145f8882710ba2ef20f3c6a70d8a245440e837d101630549838b62838f09dc1368b6316862cec5f886210bfe2d6a0dbcb33174a2e845c4930705da1694352866306fa201c4078809212e1d943db86f303fa189c362411b86fa17fc3928787243901f603983a30752037c0de835705ea01f44de89bf02362d840e280db0196078c99882150c9a01ac0f3411b80e60c6c1ab80df02be01f41a38bcd0e22305c185876100ea304c1a98ba300da0e8c13b82ed0b4a07f40ed81df26621a54605407d80da1c4403983a3075201d41a9834706ae046c5c58bd317aa01f412a8b4480fb01cc1ab834702360bd403e8bc6823701b4388807307460ea403a8357036e30d408d93310d2e11fc60e411b85b201cc1ab8a13142a0d4c5d682f501b6032c08d81e3079e30bc5bf861b178a180413b8f3c836f01b40af82a90e2201cc1d183a906360df435481b7100e071c37988270f0a04b439241c780ea01cc1ab86030bfe071c0fb832b17862fc461641c7837a01cc1ab82f5038e2f045bc81c503ca01dc10a41c7853e2fc40e38b3e836f1e0c84b837a80db057c154871101be01d4039834706ae0c6c12e806d100e1e0c84b81b7097a30cc1bd8bd0836f30445e486a90e4a26a40db810f09ba4a6c590425d986212f4606406d82be0aa403980df06ae0bd4036825d097a2d7403e8bde84bb2df403e8bfa80db01cc1ab80df04ba057c154871107460ea417a81f7021a0b842ce8261097a2f7c0368c0684c307dc388807307460ea406f83570656303a12ec6670cc6303a0afc71100e60e8c06f807506a60d541a3835706360bd425d837911162ba4446815f152e18843048b6f15b9057e039831b06aa0ea41d182f506ae0d1c1a9807501be1c4425d837915ca2ba457386a702be201c3318bf104ba29a403e8aba84bb2474170415f86fa1a2c14c8783212e098439289a90de62a5c08784dd0bf64a6c12e8a4f03b607940af8a6905da1cba1bcc2f500e60c6c1ab834706aa0d4c03a80df0e2212ec1bc8a83150a2a1c33186a706fa1bdc40390970de621742ff8a7117e229fa37bca8316d6295a1bcc37905ea01cc18d8357068e0d541a9807501be1c4425d87d715de205c403896b0ded205e354837d0f06425c13086f3153617fc5f88ae08faf1a9c2ef86c51582198c562437985ea01cc18d8357068e0d541a9807501be1c4425d881d102e207c40587830ff60de40fb87d712d61a9c983826115322fc4417889292d707dc388807307460ea406f807506aa0d5c575832b158d224e13b93070bbe2b7c57685ff0c5d1f5e541930715090de640b878305ea01cc18d8357068e0d541a9807501be1c4425d83790ed30bd453c44bb94e62a9c5558aad15422aa42ef86a515821b1440e880b260e296c03e8a9e86f34edc537426186f2098212ac2770b4a0bb41958807101e1da43b28255175e2fc45e781df03f9095613b860303ba0e0412a437b80e60d5c18d837d0d5206dc39289a90de6043c26e929b161e2cb45f885ff16550cae039835705ea199c5b582e10b3a2fec615810d00db01b43eb430b8d521e0c84b81b70e4a26a41858b2280fb01f4086430b821e137494d42a9855201cc15987110746037c0de868706a60d541ab82f50f76146408692cf061619342b290b50ad50c2e039835706aa0c2c9c687bb0566032c06d81bd0d0e0bd414f832b21b60dec2b242a980e60acc06580db0e220e8c1d480df00ea06f4343835305ea043403c807700ce0aa43eb85c313f2341c19581cd879615a203ac71900e60acc06580df01b606f455c86870d220d4c1aa834706ae0bd414f84db1ffa4b6c81785a907520e8c38782a9065625ac25d81cd111e37ac5cb889304a2186c59882711d763e540948074912724141e78b82911f37ac435cf35044a3bf225dc243202615aa1e7c387111e48a21d0c09901790c261168f34837b037c0de4201807a08020dec07306a60d5406d8099037907365ee8ab2837b0c2435b807305660e840e6835306aa0d5c17a829f14f20f3c0de83a907461c645a784511bfe38d4780822717322e7425e8a7c879f0bd406d8073056629e418486b7079e0e840e6835306aa0d5c25d8dd51c3221ac92d44bb839a0e8403982b30d6e0bd453c83091bba224c55e835306aa0d5c25d83a90fc1224e0e6807305660e846ee86b705ea29e4184835306aa0d5c6ef886b957a12ec0d4886a86130e841848deb00e6036c1a9835501311f8681e82271ba10e8617a8a790d6e01cc1d089cf06120d4c1aa8a77026e1f842e28073056e032c06d808d06aa0d1c17a829f1a0e0ae4045877b12d636941c4832a8fc31adc4e78b4e8743273c04686b7039a01cc1aa82f514aa036c1598a610fc20e84119889306dd2986046829106dd0e8604683550fc20dbc14f83a108a23dc2449c353053e0e842288f01112632fa52ac30900e604dc52a823305663bf252ac309039a3d9a4e7cffd139e0ea403949cf8d6e01cc96d83a30e1e01dc03387d70b81219e6ee93df249d06f660081bc8977507c25d8867175512ee25e84bb173521ae4e7886b097612dc53049cf96c22db425c8a6c92d74e1c60190d490d750ac531486789722e8a154c2e90552232a3ebc073056e032c06d8353068e0d5c14f869517e24cc40f687d710521aec4b1811b1196) (ReplayFast.packedGroup 6 0x2a3613d839e951304046c34a878bde437a541c3610d9129fe1b9839e94fb169453cc1a702ed29ce1788353075929be134927e94db128426b405b80b602b2171c2e32615221e432886f0356221a535c8c72551299e30c81f10c3d298e2af85f28a5314a42c583b9006129862e5861894b7231c3504a5788ba11948614a55873a04d48134a3184a63d5a3f0c0b706df1f841b78df08fc30dbc3f04a13807e0f2a4f3c035252901f6375807c939f28c488680131475207e25286ad09b101f6967881f00f926f636a86e7224a157c22f94351231038622980e080131cf42e4877f001240424d4d2b117c5169e29b85a6934b436c8dd49a18d2e1a541f2499da36617c24b5d007202114b62c0852c92630b1c16181788ed71dac073434f8092118c1a7491d8942146484484d2923308fc08840438296010a48ac41307720edc20485570b56500432f490b8d9a1b644b14907806a1bac96785f10442454a0eec1dd04e24e120f0c1e10c120702467c4ad023d1da62e48768912708b480587e50fda1cf439d901100024a52445c143094e262c8dc8178910301641fb807e90f70be40f28214905f0314023814f056611740764827885612a420d481f882a1b948cd48178a32408a3ebc3ed226d1eee01a87ba80c7018c2c283e88f77450c9204787809223e23c2c57b27d11e0e1d4871c88c3118449843159eee148418a47698c4a3312397c3f907991c9601a8131093648c237bc04907a2463403946dd8566011c98846a9a1ce4b62345c03f03c61b72081c1031e2119762dd92da898b039c07582b302a512ee21483f508850a9626280d5995202e46318ca902b6035419581d10c920b0432e82cf053e043407484690a3a0a9402380d506560a7c16782c1021a03a432e81d10c9211a42298ca9219e4e8484240e18a5e076a06ac2a5008e038406a84bb024e206c28e832b18a112ee0938ca9016a1aa425d906b0d1512ee65480b503a2196c32484430fbe12ec2b446a9995202d40938035011a0b2c16782a1044208ec04a87350f3a1a2c221840b085605e48f9921e8d1700d41958ca90c920b34160865d059e00441e085910a5e1a8410d87fd28460cfa152c32b05820b3c15282210d161aa401a93448d170cac51742a586560b04167829f054a4e6c19582c1059e1a2c354c10d25f11a2e0e886490cba11a426684d1025d195e26684688997132c23445c3851e1c8a27bc5c9084e1ee2262c1d1196112f60aa91e689771644008437b8d824a32195c0bb1951074665480bb03a232a41bd80b506560fe461d804911460f2c6288453235a200462b43cf879e05740ac8c85266e31d21e7cc871a06055c99b8c94874708cc942436787f22002195c2cd05960b04167936486171bf482a41d199520e8c2c8865b059a0cac2c5842907da110c0e8801d07ce146c9ee41d18cb61644166832b0b1610a41f6844312ee192416086a1076607441f388b527ba13d40259167043615945a741d18cb61644166832b0b1610a41f6844312ee0b3c160810d06f6192414f82a500264a441e6845303a215948b38493098a0394093850d274a4e849428c5083a3196c2c882cd0656162c009929108520fb4221897706f64e8c18581d1044208dc9a4850d059e0b04086808d053e0a94072812701261cdc80f851b024e114c16582cf054205e490f91a318a10c2e9d1865b0b220b34195858b00264a44229842907da110c2868977059e0b04086837b011a0a8414f82a505120a44146851b079e1854384851d18460d9c24980e5024e3144942830b18b90f3e16782cb02f2110c32482c10b221a8415082a50c3e171c20a81252692114c28682cf0582043414f82a501ca1c7409386bd18a2130c3de8c3b18ae47dc9fe432b8c920b042c886a10766196c32b82cd065610a41f689f907ca0fa4221828904364f7400e84f5274613dc20d861b0ba90cae32482c10b221a8419582cf021a0ecc166865d053e274c03288b50976086c9d192ef079e26844d28599133912ee32482c10b221a84167810d067e27e41e7c3c508821ff2195c591059a0b04025832b043627e21d1c0b519510cae1fd83f9059a0b0402583c704360caa1bdc0b9017630e21bcc7b70fed0d5e32492568657164432d8649059a0b041f686a10b160cfa185cc63046a32ba0e8c65b0c920a8c14f81cf03a2012c2b142a9806a4daa136c511213909861f6843484bb094c21392c084ab014c9e941fd82ae2c2a0f3c1a5048d06f617288ce81970fb45af4075859a0b2c16082cf26ca07e461f40738ab6462201ccffd00e60acc01c406d9e6208b46f34039807201cc1d4806d00ea06f4343835306aa0d5c06f925f01b6079c03380ca83cf21ec4f3888f120e242c244891881b70ee4209811a819706f417a80cb01b600c429280df0d0e29e403c81cd00da01d403983570e3622042e1403980e60d4c1aa80390131076e01a908f0785071e35d8962836f12b49c3415f87fe0fec2b3411b876617d42b5407d8f764b3a036c0df00ea01cc1a9834707521c44154815f00da01f425e876902361a540db8b33174a2e845c48b9f260e0df42ff92f7100d06de25e8353068e0d5c18d85df038e335409691f9270e324208dc7690552057c03e84bd00da1c4403983a301be01d41a9834706364cc40ed81b70bbe071c096811b16862f2c98382ed0b4a)) (q (ReplayFast.packedGroup 6 0x2f3c1588905063e256a606c9a30826102434a924726ae345c2ff899e98170c6c33f831d0662256c48285ef05611ad634d86670996264233ac39905da1a644d183b9076e1af49838ad30e3a2024408877720a62dec4ad86b5208e2404342894513220cd433a465787660edc3428656957b11fc2468abc90b70ee41da885a98130a7c341865e91ff0cc447f4b0f961e26ea603cbc116ba2112602c97908fa25d2600c79312cd122642489bb25961222587c9e508fa2742244c489161d2fce1dc83b70da22fcc32f4bfb92f2137c4c74bf988f623ca17dc01b005a0bea5fbc2c905aa0eb25f9c411005a1ac43678123081d132e1d983b709952fc6340888297df25440d3891697330ee41da8b8b0b0d18263048b9914191826301860914012fb67828df297c70e2407a8bee88f711ec271889a97bf0b64166890a97bb277424189ca97ab4b2c2418abb1392037c0d5894688f7137426f847b11b9231626e84e309be231423d89d497a736c46c486c11b490dc61b8839e8c271f642ff86128d130ecc1db868908d12f464df85db13712f3e0e58b42979b005444a4bcb882617c48b185f49793077c9c241cf86b2073a5e3c03522a1073e20985f5039d2f165058951066a26125bfcb7f11e12eb62ce88e7140216945014abf958a2afa5d2cba5035625442ed8954974b23c42ed88ec9717104c00d80290046102401683b514ce14a430c49b38b6a2b8a2cac3b9076a16542ed89f7129a05dc2c89071136516561dc83b512a228240bb859120e2165200ac02f0036008c01680150bb622325a1c3b907662d0a480c3b9076e0a7c9c948fb92020cd447d4ac597162b12569c6910d261c72567c9b3141216564d98a010b2a27ca4d9cad30b2616644fb45b78b6e2e924d7c3b9076a2b3a42dc1e90b66162a424c9bb1092123424589e49093213455d885a908b26bc4248bad108926be4d78bad090a26ca4d7c9c5091626ba5e1cbc1175f2f0c5d789c5091e27425e1c84d10b6120c4244bc188220edc20483b508e6274c080850888f70edc1da810108f52ef6337866312a52ebe243848513c92eb6240847d10992eae3049224929327940de8948974b104c1dc83b315c619e40e185f50ac52446561891f1222245a561cac31747177c2ee89fa9743282c20983b30bea245c2b38b5b034a254419d817690470bac4114b9f86e21e525cec9a712b6251419481bc973713844eb4b998c02281a5cbc5ff12692e2e19a832312812dee173837106462a32568c59107720ed45bd85a90bf6266c56886f297130dc4191839e96ff234c19a88d695c70ee41d98ae287030e04a0941c78716071a55dc489157519d633a82aa904f0edc41341dd8b4a07721e7c155079d2df611d92d496f3107499f4b77894247a212cc0350781080e12c820294270fec50940638866018a5b7c0d519911c069a5870081df10840774b6d825a4a5a5b1c51921111496292904c8f030ec43c045b187720ed42d841a98352239446981ad11992cfe0e18566838f104c20882d5070a071a266c3b3076e133459f4b6193d206044624b5d8d020ecc1db846896b70ee41d99068968b089c05c8f3096871a1c2b54b3f8cf611a259dc6790ad52b1e017801b0cfe2b1a599c38726f50f661d983b51f7a3f2c7d383d91dad24462ed89109663379c6138f3e958727cc2f08a0a8b430ecc7aa42b58b422b0a0e7c3b9076600bc00d85670ac60ad40e74b2d80da3d52595c3b31df12bb61d9802308122bb449341a9a69a069c0d4894c9647104c1dc83b30bea17c411f8ae29643006c01680ea961f11fc4e24aef805e006c2a981d489971a042654aed815a28c672d8a311e612bae20985f495a7280c2cf89ee8b3b2b4c2ce8a0891071a4c3558962896f12dc4414ae987660ed4672857119f12b9e507833713112b961d983b51f4215c47d34ae38cf215a22cec59d11d92b869238cf895bf23b40d5895095bb0a342df4adb82ba45ea560c883088221e2454cac1116e063c4544ad98e7a1e948cf4ad780a6453a569c5990b3623ba567c1e90b1d2b1e34181d48d93154c122432784f209d44d185b911d907264ac887503920c9c3648942930326042ed8984958b250c1948958958727cc47285a513ed0c965618901064a250a561c31f063a23ea560c185030625f24b6c96d11f62554196894092db2b0447f833b12d92b061928329123d188e34a82d505b21a4c3114abf931a255418e896c932f265c23e848b157b264c96588408aef17249af8576937726cc4dd8abb876e0ed42478483108a49c44d74ab78cfe158a392c46d0a1e2712197c4570e49072643a8959065e26320ddc1bb039200c2559c0311526462c0d14aad9e0e3872555c5cb085a187a554d18121292a9e11c85f4954b134c07184d681d303a499680e49547154c6f74aa188ae4b7a4fac47513ea274a54fc587153b10b454dca670f22186254cc4ab0a952a5673880111cfd2a4e1dc91a0952303ac3b592d88fbb15a411c85628de303e4a1146c78c4e08b412e8253000240a2285c3ef22190af603b850a8383147c3ee863f057a07022d1c2e70d8e2a3229fc2c3058a02a4498826309ba17ec378435d8352178433585a3060e203c40487c90f6e14fc31d835c8ddb0e1c145904885631ac4376402ba17a00ac1584a8f895a10e49e5487b889211a2143c28710f5) (ReplayFast.packedGroup 6 0xbfc16086a10b764bfc43286f503520c9465048658cee01d438984090886158c367877d00360b0435085bb25fe0ffc167802d10bb04348a448418b6a03e2319c02f0036075412581a9064a374a274c07504ce03543be884109d21a8c05c80bb0e0e1fa433b841108121c4c221815b0d422f042c885af0a06217443289e112c227741bec37d0c6521962898d2890bb2f044f589c108fa275a420c0bb082610441d9802908121c4c34f8051088501d603a8669888203e203ac6690d561a4c17f83b9076e102438587070dbe1b643708bdf1216110c82380d500ea2d74420832510ba0b3c00d82bd25f1217606a826715de091404b911490831b7c33486930e0e1b844858b5d19ba115c4dd4075803601d403c8b5d25f101d600d802d004600a41da852904ce0b0410e8bad19be0c942f792ff00ea235446b831d11a519a636686d90cd21df416086a10d9a19a43be840908861b7c3e8c3ff05820b3c0868c068cd3102422186e10cd21b7c20883b70e421f441ff8bc116ba140c3c9890b05b63ff493347d18e422f7c37086690fa22e6439084090886104434b82db059225ec41b8bad1a22138c5fb80b511e920de03d82910439158e1dc83b30b6a158a415c32503523bda3f4c2a10d621df23e8c79312151f36446886504e221b23c9c2c101aa099c1d6478f856a21bc446889110ca221c43691bf20b607723bec6910cee258a192c32512b223fc4a0472b87720ecc99a46f586ca49f2199c33310de0c844a0433386660c7443946f3958e091a365cadf13e50dce1ba837311410cde20884090df6140a198c8e111ba138444d42b186622634158894286630cdc4aa8331123d0cde19b88fa8d6b159c5ad90f68d33219443a827b111919a616a82cb121518be16581c68c2709c413d892685c70b8c50745bd87720edc16782db0da116de129803522c1150e0d48f0089d31b3c5ae44e389c627ac5cd88c889c7138c45b84df1165138e27184e9138914fe497893b091e20da1cfc8ef037a234a1b1c41108122f04281435d93b6060445d42ff87720edc60442f380ee4afa177c3b3076e4c5a171ca090bbe246a158c2a7067623ea13cc66305d6150c34d41e5a3b61fa42f241e186be49f20e5c67f110503e607c8409088503e60e582b1134e07940f082eb05de0b944b98841128a037c01c899101f211fc4c941e1934e268c4d6835d03c225cc148871705f226ac33186a50d36201c40490970f6e21744958387075a0c6c36285df120a29cc1a48b9c83c3269c4d189ad06ba0ee41db83990e3a1ad4403880910221f643bb905304f20c6c171895b05421ac40f089450d06197c16a87d083c30b8c4ad86b1063626b4209802f0036008c204802d06660cc40588905099e1e4c543861f1256266c4d781e1133d0b8e18e831f128a2a0c482427986ee0e7c13c89051506251433482aa83cb268c0e582b1134e0d743848711135625cc33182eb0d362024408877720a60d8c0f282f305fe2514420833505c50d8e133828d05122414495833714fd0d761dc83b50b221664838899e83cb268c0e582b1134e1c444b98413077210241da836300ee0d74838872b133e07942cc861d125609cc3008f9c86bb072c1b180770562269c4d1871112e60bac38489ab0cc60ee41db85910d362044829835d0a7e154c2a78215208e07944ad892b04e62e2229fc9a303960ac44d3870913561c444b9866305d6164434d88090eee0d742db880f0ff614fc48282790c6916de2eb85df120a14fe5e7921b12890d764d3866305d6164434d880f0ff60d744d143638562269c4d181cb0e2225cc17587091356198c29f899106c6164434d880f0ff616dc1aec99b0bb60d722dbc2b1134e1c244d586630e2225cc17585910d36204482988090f6e0ee41db8685208e256c353832317121b1419385d7120a2f3c5ce43639356198c4d1841307720ecc1da9071133e166434d8807101e1f643e4836313361a143f18569038617d21b1c3b5077241c44cf85db06c63fdc49581a5264114fe420848d134d0d764d183b9076a16442de8c29135e24ac2fd82730c5d0ac6158870d13590ac6158871313550ac60e585b11346267c2ff86bd0b6e1c644cd89730bb6164c1bb882b2439072e4d188d90562269c1ae89ab0e321c344b989ad04f61a941bb81cb17320e064cf859b0c65072e15889a706ba26ac38c89730e1a26b41bb86a511b2268c13d82e703962a343c7909710ba1bcc49585ff15a2267a0e5c9a311b20d744d582b1134e1c644b9870d135a1a941bb853f128a164413d831b066e4b6448281cb0b822b441c0892a8a7f0b9c33783350efa2a321aec2b10e26269a158c8d90d320ac42e2899b06ba14fc4d545a583aa47fa29fc9a30e120c1c4d68b99100e184c4cf435d9336268c2d284130d7a4c1c2ed85f11022414c29f871112e61b2c1ae8b7b128a24144ad834d072114fe4d189ad17322e2c4cf85ff1fe10ac646c89a3056214fc4b987f90e2e202c98389aa8a7f268c46c85a508220edc01683b5056225cc38b8711135626b49838807212e2174495828b070e146c23989930cea241437a88ad015214fc0b983ad26121f3237ac38309d21bd233ac5df04ee18d2158c8d905da268c2d283b9076e09ec06a8675135619fc38489ad06ee1ad44089053073e3034485865f0d9e0c6c33f8c0b128a))) (q (q (ReplayFast.packedGroup 6 0xb3c4b141c1908221940eb870d076e0ed40e0851b08e5070622c845508ae0ce40eb86330b2206b403a89cd13aa27244eb868d0d4a03e436185af103a272c2ff81c090cb114c0aa83390c6601d400a81d70d3a104c0d685f115a610441dc83b7005a1c7c2699047024a115c6848ee512c61bec0ac8fe29083115c22981550cd211ac19c8075082606b42f8841108120ed426985051fa611b47f144cd88fa278219cc63303ae1a7c26680f924f613343c783b5076e49c419c8669035a26dc4e4847d13b51e3e319807503ae1a7420883b3076e11a406c866909ad0ce6420853b00ea133407a8bd101f2110403a841109a613340d6802f00364d740ea82b301ae1e3c0ff8b611b0a0ce44324841899a01e407c44cd80ea18cc00a81d70d3a2b4c1db83b5099a11cc4e982cf12c61bec28d871e899b21042668865835a00544c044cd835a210441c81ad099a272424280f90882276a266c1d700ea176c4e6818f031212044f0878f099a2f42420c075002a075c4c6885f13aa121424089e9137e062426688948f2709bc49c478f835a01d45e6463381f2104c0d680750be2005420883b9076600bc00d83b7005201440eb8441016e02ec96d871f03aa185c229867b208e11a411e84d7029e32b484286328c2f075c96d8029082610441d980f900a201e459041ad835a21040eb42fb937209ec4ba41d780ea00540eb429d91da2f24500423d802a01d455f41ad80ea00540d68ae303af03e40e3c4410e4506b607c81ad00ea0054209841107660edc01483b50882014439180790cf21a8416389d3108906b61db8685076611a41dc87e308a601d400a8413082200a420483b50a3a110c55385f509ae2a9456987230e3e2c8c5b380510442025c35090470166421455182c1058a258c3c886f9035a2b145e28b7f0b3628120d6c3b51e5e36e470381671c1d060600d802d10ae039200ac07510ca19a407c886d0e360e2c0e3845308220ecc00d8409005a0ed442b87930c861a140d684d701ca0bec14e80791bea429c20085050e0a075c110828f210a41241a4823d002a0d742ed89e1030222fa11ec31b0b22104426b84130be2185c10a823d1c5638c428889488c2f17ec2c88bbd005e006c0ea839f1abe1b2c31687f90fee202c3db93070d8a1a9c4b441d7882200b408f84130be200bc00d80230812075c488878f05e60e8430b80ac8f1f0a44145936d17c21e3a0d6c41300ea071c3c986850be219a442b80f910da1c6c1c58453024e20544398911035a0a44145936d1e920e444b641ad803600bc43981d710fa0e9c0a58ddf06de06a448d890d00f608542478df5035921f61da90490d5221d68438bae90e70a3c1ac927c8f2701d40e3866910da1c6c1c5869308220ecc1db83b508d2135c0a780d90f26258c37d8473175d21b633481c700ea104c20883b3076e1a4433d870f0c5e11a426b814f02861e4c84d896290cb19a40e3807508261044017801b081227a44328a0f0cf60bf450580f90ebe05ec38786a110ae28144788bc1142a140c30c85b512aa075446285ff13f606ac796486580ea19a44f483b7076a21b44ea927110c921b63348075090627a2432c48f10bd14061db83b50a0211ca42bc41110a3038c26b868881ef006c0168a7301ed20e642b85db10a1071e0e380f90d6b110427441c78e1e071a2a1c3211ee112e61d986b4896f0ecc87b85670a8507fe0ff89bf112a12e44f441ff83fe12dc43e482b90563f9c7c986291fd520ae4158f910c4a3e52415c6270c563fa23e8c413051e17d20e3c669038d16f600d802d01d616f484941c7838e03e2354c2c7215119f62098b23069716d42f841c7838e01d438d834b178221122dec01b005a237a1a5c691082610441d9801b005a0ed403c86b708020b3c34e89630d760d1c1a580ec838f01d4208871b08260ecc1db802308120ed40e3807924e249bc37690a70802140c2719049015a16442da828f017200442fb89111c61071e03a871b05fa00bc00d802d25f203ac33e8bcb25b2158c0e383ad052250ca190c3b9076a2b3c83882b480eb01d407c844106421a0427441ad907220d40d6885089d30edc1da8489137621244f2847d24e22742190c07501f211041db83b506421c8444182cf0582274c27483ff021a2eba274c3b7076a0b3c4e9841308220ecc01484e8864301d407c8441082610441d980290e162f0419084e980a201e45d7432180ea03e4220870b17820c8423dcbaf01b21224587432180ea03e41ff84410e162f041908baf0d6e49bc16782db0b7a2fcc05c904886432f045608891090621fa0f0c3b907662ada03ac7150e0e01d433b869107720edc20487130dc61b4422182c10fa21a8203ac7130812110c27480750e0e19dc2088bc10a06219482a86a3245607841908f2f1e8a1a645fd8bf908f609ec506469993c225f413d88e088f711ec5fd84df04f62732190c411005a1fa409186770812110c9158b5d1782104c60383030b2216bc30c837d0d5220ac43685ff0d3221bc190827b11a921be602897c90db263c190896e9057261419089668d53260c19089648d333e540998ec286fb225c34c8873111a0df444441e18cee1c4c2048443245601d42b184e90fd200bc41581e10d5120ae03a802f0036075437a882a90cb19dc03a87130812110c2b184e90fd21a4400d86cf0efa) (ReplayFast.packedGroup 6 0x364a0fdc02f0036410206dc22101b605ec0fd8ac3041508c600a83b307ba2d1459541fb81b60784110817b0ade00541d981a70b7e07ec7aa420b802a16820fdc23104160a9400a83b303f602e41ee420b846200541d9820b1e6108c611080150766006c115822704624a3c13c8f3e846300541dc83b3076e328c78a8ca50da107ee00a83b907660edc6658f090da208c479741e18ade2b3a0d3c01507720ecc1db8cf119de3f343688fa5045608d47bf80b91c2d05ee20985f281b70884209817b0bea05ec06d81f7044200541d9801b076e1b340d3859d114e154c678854a834f005437086cd0442104c1d983b7081240e4222906f03960b249238cf9194a4bf40d38bef0bfe255a0bdc0db03ee0884017817b03f640cc0f04279802a0ee41d983b719661b420fdc1fb0442036c0fb817b023615bc00a841307720ecc1db8409141209e40e58619142217fc67c86d11f4d09e60fb802f05c640cc7a441fb82f6088406d81f7023612e407c801507660c6c0f08a0904ee07ec57382e319ea3e0448a828b1f9e180449d41fb84420c6c0f08a0901b607dc08d856f002a104c1d984090396186422c8a1083c3088406d81f702f643dc0d2811b06ea077c17681e10ec21d9c3ec88110d3618e433386630ae607ec0e58279137217fc4e0427981be132c5e141fb844200541d989bf0d12481459841e1844207dc25c81fb14de099c1938277127226141c3909282f708841ba80db07720ecc3958b2f0ad62d0c330817b06360ac4565896c82f709e40f0817a84f3088400a83b305c649e44a941e194fa0b844aa880f0ff619d20bdca0914f2254208dc3b90766006c32488a70ad5036e11080f9002a104c1dc83b300360ddc0bd81e101b61924677811b0b72229a06dc17b03c20ddc11080f9002a0ecc13c85b901b63f342b3844105c606943918ba10522177c7bf8955045605da13cc17b06ee23bc14c827916860e7a13cc8ed03c223c42ef82991e9200541d98cf5044212e407c801b21ee24544808fcf0d46180413c88d111ae0a2c1aa809916590a6600a83b311da078447885df19ea088425c80f907720edc19d832d11a623543438b43208e245414c88f283c308842b780f9002a104c1d9801b0812078439585b9114e23b40e5861911e611662ff8f5682f70ddc11080f9002a104c1d985f502f616e46778cf1121505ee20982210bea1114476856f002a104c1d984090396242c30c817b11e5111600a83b319610e0600a86e10766336466d890a86ef08841ba81c58b22005420983b907660edc204859d0bea40e433f86e1038a0ddc9238b8b12161c2c823832519b10dde00a86e117be164407c8ae915ca242c15082c1106e0c921bac591044203e42098411076600a425c833980f6014206dc687038a036a19ac3b7076a140493888a9106221340c3883c8663184c3c9898485f710441928097243d0b9e09b8ada84eb0e74852423d8c1224e43048b97127d03e607c8991047a03e44c8899713461c64386871312e626b44d583770d4a09d481788d904f60e042d48b9884eb005438989ab0e1a26b4352871912e60ddc4d18413076610242f8899b0bb609d47e682e70b62236413d8ad11256187c3018fce85cf26b44d1801508260ecc204899f0c320a662ff8fce84eb268c2c885931732267a11ecabd134d075e3678962838320e442f41ad9f7611b47e4417b8bfe33e207cc0f90812371a07cc41307660edc5ae82ef08d21a242f8867b1356269c4cd89a3128a167c0de833d066a0cec43c897310e6241203aca050c0224f200ac669035a01d400a80f90e4605ec2dd8616835b06b403a801507720edc1da863303ae1a740e086690e3e411c11e92710f1e21bc1738275053227344ea89c9173e257a14cc27500ea005431981d70d3a2b4c0d684130be20ce40e0866901f208f403c8c5d12c61a8c1da83b724e21e3c43783b90e3e411c2c882990c6a1fdc3ff87b720a60bec23e845708b21b0c4f442fb937e2dec4ae4299899a26e213ac0150cd20ed41db823d24e21e3c43781c10d3209ec17d847d139908f600a80750cd21c7c07c83390c66075c34e8413035a17c456983b7076a0ffc62e89630df611cc42283b900ea005431981d70d3a0edc334871f208e0ce420981ad0be22b4c20883b3005210242348aa50dae08f47a441c18cd201d447881ad11ca19ac0e0889b002a235c47683390c66075c34e84130be210441dc83b3076e03e438f85af208e140447388d511ba1a3c28f82990d4e0c8c7a4872d103a18fc22288db278611a20e0c3390c6601d400a81d70d3a104c0d685f115a610441dc83b3076e00a420483b502aa0704334871f208e2104239837504ea23c446a833111b60c8c68984690dae3d221bac3750cd2070400a897512fa1e3c242883c84eb0dd4420866903820ce43198075002a075c34e8413035a17c420883b3076e1e5413a82fb0d32421423484e109ae0534718479585ce0ee403a80150c66075c34e83b70cd21c7c823833915a603544b186a30f2a2194191886d171219ac982486d835a061c4ed486580ea061c4f44795830e25821bac63300ea00540eb83b7076a210423983b90d3a19a438f9047035a27344bc89d511ba27244af827b06ea0b9c3ca4841802a01d4334871f02aa18cc0eb869d15a610441db8409076a141422ac6fb13a6)) (q (ReplayFast.packedGroup 6 0x1a541dc83b70da21bca056c0f90882099c10580ef03ea0714057885b037a02b43e681bf038e1a64198818d11ad071e1ad83ac837f03e42d580150812216c2208411076600bc00d83b70e4629cc0ea81bf03021bc4853850506ba2e947268f071e39071600a83b31a4502b607c840904ce11040118097017a02b498486f50e4506f600a83b3076a3632077c01507660ed46c680db041603e4220801507720ecc1db83b501de365c3138a0110b6489c2c788ed05ae0cc435b89d3175d03be11080db076600540778d91037a03e422081c501261cc43d283d4838b0ecc00a8c4b1892104c2088029081204dc09a8d8f0dae3602077c0f90882005420984110766102407786fd0a1220140548d34837b03e42208015082610441d98409083e108420e8d971a6a364437e8509015220120bdc29f050e1c8a0bbc29f082213a40eb885081b7036c0bb84130bea03e40bb81bd02f62f2c17881c680eb15bc3008075124a0c8c493417b837a0a440bbc1bd053e15bc00a83b301b605dc370890b059233c497e855302f62a0c2df41bd81b606f4158856f002a104c1d984090dbe1b6437081dd1216220c9238cf92696071411e41dd87660be20e2c28b17ed06f60de81c501b605dc00a83b303ba3d4a0fac3b3076a078620080f883bb104c2f880f9003600b42a781dd01d6110439187d106b218bc82441dd882617c432b84130be2154c04b87230fa20d6412241c595d6036e00a83b301b63d520dec0db01ed05de0f0859101f207142ce828d024701ec86b40f781f2005420883b3003600b407680e5088201e407b8cf319ea075c26b87231f86429c08f85151daa04b456040f788220ecc1db80f1226a11a2078c4130d021a142f840db8246175c06d80f11412245c5e7895101ee16740bb872b037a282c4a8831b178a0cf41478ff5111905de2b785d7024603c450480db122e2f3c07b859d11da077c0ee8951237e203c3b28807212e1f6429781a50aae05dc14e81f50d7a17ac3f6877303f62614198831d180107ee2b783990e160a045068609175618ec2b941f592a203e41dc83b714160ca44b3904703cf110438d41dd92a246fc40487770766159c0d282ac81ef03e41d985b9167d03c609180f907660ed407885b900f61002078c1230ade03e400a84130766102407b80f103ba07d430c81e7047a11041718cf703f507d600a83b3076e0ed40e5870b059e338c5b7862713a633dc37e8ce908da237413d897883cf03e4220872117820d6c1c39049175d077609185d701ee036c07c891b0236072c49085ff08820b8c48681d7157503c609185d701ee03e4078828b050a072608d81cb08821c82078c2670246175c07b872b034a19fc2ce856f002a104c1d984090c3a03c45e7828f046e07740e488d10c023d5a0eec4130ade102430e8015076626244a9893b0c020b8c7d38cf712c60c7435889688393077c9c287610ece1f6440893bf16d6248c31c86010ae503c601780230ade07d409185d701ee1cac0d280db1236233408d88f705260bb40ef81cb0c0207741d283ab12420b8c3b082dd01e218f207bc59d01b603e407b826708821c8c145828f1236233447b82ed03be503a07bc1230bae03e41dc83b301ee15ac34286b4837f1ad407c40f78246036c07c80f7123643dc220890d10ae2aea07bc0f90822110438d8723071606fc1ac84d705de03da0dfc0f908821c6c391838b076a412435488750b79048e06d856f005e006c0f08123039224440df85bf05620af438d872304ce0e2c0f38a7303a9079e13383b3002a3e942eb8411049e025c26b81e71f8106fe48885d7051a091c48881bf12220a342eb80f9003600b4220871b0e460e2c439904901c90af6488801507663dfc15885c283cf1b0448f8097027222520e4c3b303c200540e481e7057a33bc06d8a09122e0ac4147872117e2122215ec0db0ade2b7448b41e78392048c0f085d701b615bc00a83b3141227cc48b851f0cca079c2df88ed19de0ac4183880f0f9215040d286cb09ce0a1e34188830e41079e3328015150625448df880f0f92079c2a041c98bae03e400a83b30392189c2ff8601057a332c5b78286857b07842b7802f00360c9c142828f051a24cc49f82bd0b7e234435582ff0b4a248a193c1e101b615bc49088f70d261aac14482ff0b7e12da170c0f9082610441d98029067107262b781e10246072407c82e3050f11040fdc4e903af0ecc1db868103ae11a20e4c0f9002a104c1d9801b076e10241da829f05420b3c16082cd19de33dc1708cd90b7e11041ff8619042a274c385928f08f60ccc0e4412383c203e41dc83b3076e048c37181fb050e0b8c368844105f34ef427442e3802a104c1d9840915c10b8600a8413076610246778cf70b7e0a2430e428787720edc313828707520af415286d0857b03e4220934a850f00541dc83b3076e332c5b786d083f70c6c06d8a09122e0d8417041238ade07840fd81a5002a10441d9802d12220a1c15e82b10e460d6409184d71da63f040968bcc857b03e41a481c6850f24442df828d01f201ec2eb801508260ecc204829905f20a1c10a861d05ae092415880af057a28c429f42e1837a2542158c44101f10a660e380f8852303e41a981c683f700541d98ef912220c6c0f0856f03f616fc0df8595141e05dc4aa41fb81f200541d981fb00f6) (ReplayFast.packedGroup 6 0xa2016c66b136d00a601180d70036198405680f9002a104c1d9871f06c60bf47e4834b0d41008e05680f90826102401480230e0e4ba45c540238052104c011801b0cc202b434880f9082610241da85b515361be492b89628053035c0148413004717c41d983b5002a3eec26e801b076e11cc236802313a900a607c844109ba006c33080ad002a104c20883b3076e00a41da85b51366158c0168aa708e6014435080b31262097c51888a1125e1384496402d815a1c5407840238cd6272200dc0f9088201ec06b80ad01f2005420983b3004616d434e85f1005a01d400d802f01b63f2409980d701de121423e81c101be2f4409240db882602b407c802301ae16d42f8801507660ed406d846d1f76144c07740db802a02b4011869d0d2203e42da802d00ea006c4b186a30b5e164406b89cd13aa27144e489cb0a1e176c28f86c30a7a1e3440e401b80f600541d9801b076a0a7c67192ff19d2328c236817680eb00b40568691002a10441d99113066e258c08d8cf6805b02b434883b7076a11cc22a8bc0804702b40118bc10e1e0cd2011c0f907660ed401484130822014405980ad25b603dc03d8691002a006c1db8023081200b442280750cf611a435080e502860b04162814f118e258c294850501b63f2c28983d880f702b407c83b3076a01ec2dd840080eb046c2fd80d7015a1a4407c8015082610441dc83b3076e00a41da802f01ee01442c38845016602ec33d846912c61a8425a86a3066e0b1416182fd1262098c38f904715da28c41b98935127224f446880750b4500be06b80ad0d2203e400a8413076600bc00d83b50b6a1a742f881d512c60cdc0918f1f1e363c742368133939a27542ed89c8824702b4348869d12c60cdc017801b01f216d40ea841301ae17c420883b3076e00a4204802d035205dc0998469024603940a686d7049905de4a389c903562372099c41301ae17c400a83b3076a04945d281ac824b276c23e89b68247035c20883b3076e11a406c84d68237035c05680f9002a104c1d9802f00360a7c16086490d4248ac2da81d50be2328c67986cb0c4e0a9206bc0ad01f2005420983b30036102438387150e2619dc0788363178248ac08d85af0c32035c14f82cb059a33dc97f8ce9047a328c27181a901520a1413140d7815a03e408d85af0b2219dc91580150e261c1c5e083630fd21c54348841107720ecc1db802d0efa1b440eb86a30d9e2114091823d193a138c0928fbf1da23d14099837d01ae0bea091c015015a104c383840901f2046c2d786190e262f041b183b3076a3f147de87251f95046e05687130e0e2f0433b869101ee1a8442282c103ad03de07c841308220ecc014807900a103c605686770fd21a4407c85630d9a0e042f782ff064903be4f089e90bb6276a06dc41308125002056c0ad01de0a62056c0ef015a036c1c080f1130603dc14f82a1129e0c744b240f781b603c415889dd015a005436c84110766102448588830d2e25ec50389cb09be33b2078c0ad0dbe03e434a890b08820772077c0ad01de1c5c36f80f70d2a03c207bc0ef0e1602b436f871701ee0a2c11e81dd05c6242a07bc0ef015a1b8436f871717ee03c60ee890a81df02b407c84130fa203bc2fa85f1023605dc0bd80f102462eb2078c0ef082602b42f8811b02ee0e2c34987d10bae03e41dc801b0052008c01683b510b6161c29486f9059a258c078818101ed05ee0778413015a00542f8811b02ee0e2c38886930fa203e420883b907660ed4677817b10b6161c37c896301e2134c7e081ff0303073c82485bc82f702b4077811b07161f4406d83b9076e28144a7817b06360ca48248965208e03c42de417b81b6280c056811b129e46fc404877705ca281433182aa82ef02b42eb80db01f20ee41db85910a9e16ac8238a03140a253c4b286a70652446208dc2f1082617d41a98bca81df079c07c40ad81b603e405680ef023616e442d8a01122627bc2ee820a823703bc05680db01f200541d981770b56046c50088e7122609dc10585df140a072c13c817b03020e1c376828b0b7a332c0eb4181815a05dc06d80ef01f216ac4898a010416177c0e48a0482f7104c2048619002a0ecc11e8f5682ef02b40bb8911041505de00a83b31eaa02b4077907b003600bc0e983b9076e05dc14f868309ce1b44822817b05ea132c11888351212123448d4177815a006c01781d3002a0ecc0d48ef881df02b400a83b907660ed417084b9056a150c0778cf1096e24442c38b990df20bfa077c0db015a244c50083210a86069c5d140ad81f20ee41d98441015a0ffc03c80ef0fc62122077c0ad01f20ffc03d801507660ad47a940ad876a02b41d981e0815b03e4077885b0d2a02b42208015076600bc00d85ab031a3e045b7817709d207540eb8f090e462e9443989f711ca276c5ea8180831b03bc07c85ab10b61a54220802f003600b4147817b0e46075427481d716ba0b3c160932309a22172077c0f90882036c0778a02815b036c0568a0301f21104077c9dd076e0ed45ee848f24e2214a056c0f908820ee41da80ad18521c8438d8bc106b61bb45d740ad81f2102442d80ef04ce104c1dc83b5038a025c3e6818d015a0b442c786ff0c3d063604b869501f2110400a841107720ecc20483b505820b142c7881312c6063439184d7074e50b20c6c0f910b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150e12f8bbe89c71d1c27145419e5204dc6f0453f8abe42ba29ec9a11a0102ae0a39117015514a601a9261245a088409385f923f24b9228fc23b00f9146609b8f688a0308a4865926089fb105425284a30a9617c2196d399065901462c8805089f704a49ca407d98ee01f20e2caaf038903e634b80f889ef022c876400981060022262c047098913a62908a9e80fb053c03e44e784522952123c057048d138e04184f6862b0c5495a414581160512270c2d905aa096c0c6426b80ee03a2134c26b04d22d220eec5cb010e0772266cb330999137e26c8e7d02ae3b4226cc15d02b238f2254c4a91531134612d82c385861a82139c273156229a41378a9684e71344139827114b9134652c827b15150efe01a83be85f70bec897871c899b299c12d861e872f08448484393872e0e4c30f401980322ff481544cb8186011ca0180ec83034e7c0c043138d720c4a25cc39125e20c4a25bc041027e0262247c2d708ea0faa244c49b077109b639b901f0eaa1cc43d9813702ba109413691d488fb1d4c3a8874b0e7a3fea23dc03b070d116601d8458804f009c9b44459a3520e1a22ac2f904f911160ae909488770e7494f426da33209b220dd0651fa1104e33c86a0842f018c81883f1042e0b1c23a4411827649a4810910a8813211c23984a309b1078e0f1821687cf34640088d3487c7126c0989236835b129c0ff4003835a4194001912687bb16b430c416180a60582070c5f101c2134a0eec2bd03b905869a9816087b300cc8be43d5883a0f521dcc13728090ed685683b4876f112c0e443b5a63e12cc32385688767026c05e43ab859a1e441bf43a9842e01421d2c0c5018612ca1cfc0790ff90e56045815309f90e1e04580c300610e062c5837fa7e218721b6c24106d90df604591b503910dde9dc8f2e86eb1bf428d8508843b0b04166821d114d0dce168879120bd0db62af901485030a0492543638b9608fc531435d99560ce211bc08b0186099c0e8804b046e0acc19c93390a9a488a1aac1311a7d0d3e1168d628697358c1148d64867b118c8ba433b8442271a19ccc03240645da0e2d12508ce117c8a6855f03890cde09b81351f610cd61148f42866711948cd43319e0e38ba196c82f22ee300c976432988c60d3c8ba43278dd6053c11f82b306d60db41c28318864b470c870432389364c92165c5cf05950c8603d8528863b112c23943178442024a185c52f04b10c1e87c8f44849b09340bc42ffa472055428342fb8d9a1c7217cc1f704f64aec03f42f78b96201217ac9951df106ae28c81aa85e342640e442ef857a0c2a176cd570a6a36520d6c05303590b96451807903050b8e45c873e85c3117c0e941bf8a6606fa15ec43705790b2e25581c884d309a45da428b85161c820d7c23f035d0af625585d303910aee7178e3107fa34a20c0c08703010ad637e93130f2d076621b84a112f6021c0ec85d3029a295c90442b18b9644b2156c4a108720722152cf071bd90a8622f829f980643a214ec45327050a6609f8293818646e40eb4291a0f2094c3b6428da502506487d401f9aba480469e4017802e007a0eec437248e405c0e441bb83ba12ca00ac01503750a1e00a8ab28503005440f4279802a2692131c01513b1093600a9110848f0054345423d802a0dfa081c015020508c600a93a6828b00540a241e3802a078a079c01501e5082e00a89ec83ff005421d41fb802a0f8a0fac01522f107ce00a939c83cf00548c540cd802a03320f0c0151169077600a86ac83b3005490b41d7802a46420e9c015230d073e00a900e8397005480241b9802a06e20e4c0150835071e00a8ffe836b00540da4031802a00c20e2c23f137a17da0e0c23f252506fe22b83bc837b01ec2c541ad900605820d5cb6309a906a61c9907f04c5069e35c8316831b1a549b1405ba32e016a0c3c4a1240d060e9028463029a478c86441819146118c0a690c90bda4f620becad90f3105ee09d81d88073042401c4177a21243c2099c5cd227e5052092c12515ea2c241388b16824b0494578827315f50496137827b1619048e0be8187030605fc50e411b811612c48e340f98d0a42ea07bc4e5256a3ddc509903f20620fc207ac14d240a021c25380ee81e34e0c79740ef802a030c0209193023e46e40bc893101ea03fc8ac82bb01c9038e28d870081bf014c210903b000645f206dc46b09c902ae00a8143094e030c8e191b9131601048c884d7015613ec06bc931228205e2056d0fd22e901ee00a81ed03e600c203ac015072a0dfa028cb4f0f2227e2017c46d083a13aa016c12922564f02014c1292141008e21483ed07ce4f3c1f2401b8112097a00ac0d70036198407c80ad0046175c2b1841107660edc0168469002a00a406f80e3154a070444a87190312263200ac01b0cc203e405680230bae158c0168911005e1a4400a841308220ecc204866b0cde1afc4f989ff129a0a7c17b89630ebe1aec30c89ef069a17fc7d3402f8036198407c80ad0046175c2b1841107660edc3868707005a11a455280290cd619bc4a6402d803600b44fd8671137d00b600d866d005900a600d89fb0ce62552011c015015a00a4386870f0046035c00d86610d2203e420983b9076600bc6748fc912c617c433e85f50df216d455c8f450fba3f2c7e38bc50c523df2017c01b0cc201d2014c0f90882) (ReplayFast.packedGroup 6 0x388c7088e1f0c4e46dc2718745093a1dc46e290bf0292381a0fec2530bf6116c71882911e8a05240b98dc904be07f22b6c0bb1bc509fe6da80bb007a17ec13f84e5256a15b412f83c903f6022c174885504a6150e44f825d82ba09721e4c3f524a909fe05d85fb04fe169c6fc8e211c3e094c31485130a3a150a13fc27f017617ec250842b0a2e25ec12f844300f21b3c6fc8c6b1c42094c3148937145a2efc0e4848b06662eea13fc0bb007a17ec13f84e5256a0fd41e485e38ada1b421e4c5fb05d2006c129892884ff02ec6e0827f0b4e178a13fc4a10856145c13f8de90792059c3128e008bc737e47118e211c22387c27184f3093a199c0a48dc48b4f1b2c6ff845b1c5d13ce2e490e3204a00049e987e484ff37fc71a827f1c410f260b386c3257a380429987a70b921f9c3cd85e3077a1af43d1417d82fa34721e1c3f9079109760ab8dc882fb02ec6da825d07fe4dc412e85a71bc60ffc1fe8dc724aa1b5c205840d09e6495428e86df225a134c26b852f08a6049c0be815d236e144c3a18755032a0e6413d8723205e2d320bece1f02fa0f0a279c6d704a6109c2fd840d0816147436f9145225a134c110852f08a613cc70f815d0a262c9c9638bbf03520e747d78e0689e74024519873f0e860e643cd87cf0e3e1bbc1e1815d0a2613ca1e1ce15006e0f0a307cf071bf1169e12e85a70bcb0ffc9b845a79bc609741ff85a724aa1b5c2f28e2308b638c22f2c2270bca387c708853b0da9179631382270b92094c0299009052228cc307873f07321bbc3f385e51c0a1b8c96646d79bae116c6ed46d5a35e46da2d3c84f04bb169c6da400783f218a41138007000209722d3cdef0bf61b3c6e086d50c521b5c95a856f1ba207e42d346d78d9e37a236ac03b05d237e421484e5256a0fd401086d1a4aa07ea2d3cde7006e169a003c1f904a618a411380068d9f37bc365c1671bc51b0e6fb81671c2d1afe25386128bbf145c53645038c4e177a22dd35320f109fe31385c904a6014c83c860f0e821bbc3d4926d0a0506c62148087008a008c1f692910042116c081925508e9001e12e827f000e06c43b746bb94260fec7bb884713511a6e4cc8f9484d309a434d46b9804211ea35bc15522711ad650d8afc83bf077c7c3402b828200aa0d8c75b036106fe3ce81be81f7050407d46b1857a480a356c15726791aae0ab91ea8d4f4f8c7af4111822240fc81946a39b1214d46aa4281a8160a0234dc69b17091a7625681c88d372cd45c7468f8dfa201430d841507be444a219c57b0866443460c84748d1342fc6c24437886e1a22280c39d0a0119b693a81570cd91a360948d3e8c231a3434786108bfb1ecc2fe4293894e050c14945fd892a17f441946898dfa186203ac69300e9182e15e8689080d14b62299124880f492c2b084670a5a480a14cc4ad086e0a6217fc3b1093602042e484070e9a1e043f787a70ae21ec48ab860b000a11ac37782fe8d331ccc3a592f523f91a5e2ed84c28d17507433f453f8092428c9cb853f01d9142e2ad850a82670b2c37b813324051a2622f918c8ceb3bfc89b8f6c8a1745341be43ef846a19d2102c43307de2684102413b846a04ea07cc3ef16be151418880870a160afc15e80f88d0712b414c467f892a4ff21b5c2b3047e45dc0a080fb24ee50548b2830d0dce0daa265ca35107e031a07dc2b3099500ae159802b26ea46e451c80fb05b917be2f7937488b32e0404b8a8a8863189c86682530fda1dcc85f43f788620fdc959805908b119de09c85110ced0a463138290870b0e141c48884824312b4090467d83f214d495b467782ba2aa48db404f809e3a1233ac8c1080a04ea339c233103119c611490d2809f3f4c94a87310e7a1ce43f9877119f6013c7e9466f845a1824048466da00e031a334c2531be5199e5b28f49045a381a332c825196a37c2331d15910f6039a1f5c3eb052e1dd2304c7390c121cc232bc2292196024a31ec6d50be918ee1298f6085c70b8c83c463984a63da231ad2e721e1013e67f804f1fa918ce082862f807a17aa30fc3df0c31170e1d885c28c2f00cc3ea45298e661e6c294438b87164ea230ad1e70125184e0a185dc801b08cc0068ff28c1b3e449108f948c131dc43f9873d009d0936126898a8c074a0c3988cb68bff053c36e45f78a2611f20a4c4a7029217bc4c545f3806a0574114839d026a024439b87551e7117be8dc908d23950936253808b008e050c8dc824c8bdb144c971447d884a1274095847c8bd7083c440447d88fa4b822efc5c903c9177687991b9018205e2167c2cf059a01940f045d388ae46b21c1c3e518320e0a271c3af09c646da1c5c72307161c6a2e1c4e320f1153e02c80d101b2153a140c463050106c60fc8535036116fe9399329211516f60fc8d9c8b770194018417b852e4c64076413b82764a740bd45b98c8e4fd2140d0ef2502153486d8045010e053451d913b050116c60ae92a08b4b144c5f545a3892a0ee22d0c7d32139167630e83932095165630a81c8801b00343ae459385ae068a296d0990a59163e7e385351e3915ce8d481fa8ad7055c97045638a6a14cc78e454f83720fc213cc46508ba09e21c1c29726550afe1f7857b08664f9c28541dfa4423e6a027c22d0c4e1724129842711261b1c8088cbd20f2031c961860d03be15d40278383057d)) (q (ReplayFast.packedGroup 6 0x10c444986d70c1e36fc6328c63053d183e4498de481430f6c05042e5811a026c07a884f05c90f6e05b835c8143023c05083db1e620d7404782e9195217ec6e08ccf27f23e3c07b85059e0e3e121edc0a1011e0ba465485fb07b6319c6fb8d1f27f237f407b860e87b7028404783db1e610fbe215869c87b7023c1748ca906ba284c22991ad1e6e32ac9fc435d811e358a11bc7330df502860508237011e3cd46e08d628143023c6f1808f05d232a42fd80a106ba0fbc07983db1afa33547608f771426037c7fc854d08be3e2c2e3865f01ee12ac61143db8b923fe4752435d814208dc09b8515011e3cec1ae8f771ac50d762a6852f195243e41ae8f2e8143145404783db0a0a02841f7450587f60fe46be8d530ed235ea1edc08f07b60fbc02483cb06de114c1dc849b1d490fbe7c08eb70b923fe21edc1370a2a023c17485fb014201241e683cb06de114c8d683b90d96124c21581c906ce4dfa050cd751f023c242e48769242a3dfc39880a10cfe014c7be83f71ef1028678492150e621e9439e87691efe00cc09b842705ce45ec33e8155085612b41fb851b26ea3de405085051e5e11ac1ed83ee8e1f43e479746cb8a5e32a47878f9919a21da487c86cb1f2d0c4e02288f9010e032c21483ed2522008c010845f020601cc23a411f827e030c08f831325451c2e04783b28e03023c6f146f7813612d407a44f581360c9e04680bc846f3cc4047c237017613d404786dd1ace056c11c881701361bdc03e8149064d1bde37b84a70286030c14991c302251bde6b686f1a6ee34fa28fc149052513d605d8237188a147c13381d1011e118c86493eb0a9a13d419c9174846f02ec6b580bb046e1b74373c9991acd18f60088d80846f023c05d823704ce074462286e71ae108de28f808f01761b742e48625188a35ac4608ff91aca08dc69f451f811e02ec2ac8d6e87d30fb423786f0828f024c801882c811f1b7404d808f01760fa436e808f028e02ec6b58d6f1aa2147c3c38d708a3f00cc8fe87310b9219fc1b38d6c828f051c05d808f0dba026c42783e98022359a0a3c08f1ade370436e809b23c1023e36e808f028e02ec1cacd67133235aa0a3c08f07d21b7405d8d671aa214dc78c8c45026a147c6b2408f87d2164436e808d04ce17ec0e8808f08520fb401189a1028e01242ad9291079a117c8a69379047604cc2ae847505ae4482099c049079a26848ee8395026508ee11d863c828f4fac047c6dd0176051c6b58d51026e023a0a3c3e90176118c05684f4811f00cc04781471ad11bd66ac8f071ab913d66b4907d1a7d0fa61f486dd02b63d543b48ef887d316442fd80490dea10a41f6802325220f3422f91070a42148c1f48c19003a11d461184f508851bd636e80bb0de641f495e87a70f5e1ccc3a391d702aa1bd44c586f71abe369c37dc03323f91bde36e87691aa11bd669e87691a991bce6cf87691ab1152e25784b10a96482a378c56121a1043611b91cb05b60b240864065811601941c346ed895a420c442437ba6be0dea373c23922951b7605c80bb1a391b5e096815726fa4b4a36ac51b1b211b460b38f528c97446c88543278c960c9a33ecceb19ce19bc7be46658b9242da2cecf3504123cca0c6c18d0b390dae0e2836a8bdf05042f74227844e19f2077c13f01dd046e32a811a8abb0fb42ae422384ce088a324c2670cc903ce32480f28157090c0554643885a298227bc0890116137a21cc9a109ed03be04580ee80330a8c00c411b8c96046a02dc43900b50026213800885ff189417f46419fce059c7e945eb8bd635ba079c6410c8e190ca0d406581e601922b6c56d1b491b3e024872f05424a4235cc42907ea016435c46cb85423cba12ac73104aa3ee2361c6c3132a230c39882551fad1b0e78081671e491ad66ad80331aee369c6298c4f0cdd156e2ad8467214518067918f2722be3c022b6cd990f5a369a1edc60107b5051e9b792bc81eb00f40d8884f0ada051c253920501ea464c8dc851714da0d444e1456d816e35442b686b504861b0c0ab8d3e8d87359c2658d708d6b34fc1299205017217ec6b28221073a097c22c456d8172358a22cc31b02ae04ac35a8a6b08b106c60d882e58ada060e05b8d6f016e060c17244f381ea10ac14942e5a7ee02e490282211ace358c2798d7083070b942fd80b921de05440a681831146118c937830308821c9c82491228d57144c9ca41b1836215b605b8d2e836302e405b8d6f0362109c2b68d511ac6094c314824303f2481405582210d5634fa2b6c2190ace35442b680070c5207e46ca853716e115b66a88d75262a15b479d41b18bf602dc0d88d6f1ac617ae0b38d688b4f059c6cf45779e163c1c787456d8c4a00dc2bb403d807a37aa2aec42907d24fa4009929082fb2ab4713403d807a05f2132c2390a3a1b7c9c485f50aba173c1c5902f0d420bf413245438116129c126938b2329111e21483ed21a2012c01192910a9a111c23a833185ae162460c42a5854a37a213fc3311c4107f6079810c807b34746da80bb04fe0ffc01e8553041e40d40fe8de30bf6097c1298bb7167209ec5d841fd8e2a4fb46e3403d84fe07f495a8579007a17ac272842907fe02ec2fd856d04a6495410886550946097c2ea81c9011621542a141fd84fe0ffc05d81fd0ad9127628e8c8283fb094c2ac925503fa) (ReplayFast.packedGroup 6 0x189c2e48253084e026c00484b5007a00d4449822d0d8e140445885b70ada14e43328cbd0aea1a943ed4009800e020c3138253084e17ec04d870b001200f401a822d0b6e15b402786650ade4ad2004c00701061724213851508ae1b5c0048dbf0c4e17241298427006a08b42b69343191e19ba004c007010606c4385803b0776023c12a814105ca03ec1598493095a05ec00485c309ca1cc49198e1e85cb189c12985fb0136097c3f08249170d0956041862704a6023c2fd809b04be092c3248b8683631254271408387b6020a0d7d4150ba9020e0478f3b013606bc25a803d06ba023c1748ca9010610ac28b84a1039225ec0d88127025204d43938f2f1d4a09e406191b90a560abc872847a8363023c0d780830856145c1ae809b096a00f4003916f245a1cc4a0484bb10e23e22041c09b035e12d401e80070b920ebc0478427010606c40938129026a3cbc12a8ef50a7608cc90a92130e721cc422987eb0efe17a424990fe84ab023c04d81491d4906c604d81af096a00f400385c906ba0ebc0478427010645bc91687310e6e1e943bf875509261ca477a81b108a6184c79b851302ba4ddc65d81931d7e18cc75c41b1800e06bc04d84b5102a00f20d7c08f1bc6023c79a81119332001a050c65b220d006e8f39214800f026c0508007003606bc12a8111036202dc6c74111800e006c088842b053e02840d782550486094c25a8515285a02dc6c08d45073a4ab214fc2430d0504460508007003606bc12a8111053d09562fd84470626095417280b705e9111e05b85eb07da200212ac2430bf60c4c05b851504aa19dc2cb846d1b050c4e21483ed004626849ee8312835f006c046800701364fbc0d780b70306363a14fc0b7048636046c88d8f0a26057423e80ab1a8906be003801b27de090c05082530a2a044421580b71b020e7497586831a89044612180b71b0219dc6c8401b800e028408881af053e1b440508111035e001c14f8f4d000e028408881af053e3d3c223803b0142001c08881af053e094c04785fb256a0fd427285e300360f2427b8855113d111e0508007022206bc6b3829f853e4eec89b913307da0bd66cc81671b490a7e04d803d04a617ec3858dc11eee284c1fd8291256220043618847236e501c30042559b56059c6cd41af8136044401e800701421e1c14f855304aa083c1ff81af05ea3d4492a8f4e85eb144c0ae91b70e861d5421d8f3e853f001c3c3829f07fe111c04d8111007a02848db873f0e660bd214fc00704ab1e1c6b34111800e028428a829f04aa11546f385fb000e011c28a80a10c123d446b38f530856059c7a692b507ea00843088f3f047e044222ac55308aa348c10783ff035e381433b85a088ab154c0238d67041e0ffc0d786111e7d09560508007053e1c2c22a8de7014204dc30485a70c82095478081671e35095646182550c2d19061fa88008b4f3f1c4618f1c88ab0284003829f1bce02840038515053e1c2c22a81371e9a169c77c461184a608a415d92c5009a25aa304c1370a2a05748db91ad0b2e1d0c3aa91988b4f44c430b445587fe139423584550b2e16864008e148b2f109c0ae85a1236d1156272846b08520ffc8e4844790023d4215dc137073a08a432b92c50e721cdc3b8875508a90a7e047809b053e4eec05e429f84a617ec3858291053e059c6f4816711863bea14fc5fb04a61c2c148804911f237bc7808225258a1cc439e90791eb90a46509845f07f63ddc02488f908524ad407b89a112ee40b4494807283074fdc07a4007800e0a7c05b8d66800f0a7c0508253000e010c2ac8183016e0a446d38f490a2a0e7433b8139255a36b46a6814588560512148c0b70ab2060c0218253084e17ec31382bb1b0a0e74148822b258e36640aa8157088e48046a442bb886214542e485590086010421385fb1b12059c6c184292522111c22981450dae34fa003c29f016e028414f8007011a1bdc6b54007816e14546b880b70862172421382bb1ade001c6a842bb80820fe4397831108a61b5c6b28c4518860a8469f429f81420a7c15d8f55013600f412984270c4e08b444986c70ada14bc0fb86650ade165c6b38f5307fe17022b6c7ef0fea1fcc3998773245e47b404942bb81420a7c6f380a1053e359c7aa822d0c4e094c21392c50e721cc43f9873d0c22199483c86090ade4ad4670429f84a6026c14f803d057615642b6852f1126169c6e08f668b4f369c6d893eb0b4d15b62ac90d121923ddc1f6856c8577026c14f803d011e0aec33e852f112619fc6e083150c8119fe047867d0a5e224c6d38db127d6059c379467da1923ddc35a42bb80921cbc427852f11263d9a14fc515053e15643858f77142614bc2a68453057619f46f88a1308a63ddc2a683fb0ab217ec8d68f6d1ee23304661842b02ce0ce47af867f256a008411081108cfb109c2e488930dae319463183391b7d0aee129808f0bf6026c12f824b0c920aea14fc253011e17ec04d829f04be0dbc12482bb970e189c3148f70853f1c2c509845f08a63ddc28a8253011e17ec04d829f0576097c1b782490cfa37c433fc3b909363aca33ec1411806479453890e9026e31ba307c15725a646ac063411d85b60b5408e42bb853e17ec1118f490cee0aec1b380f71fb10aee2c890790e7e1ccc962836705750a7e7bb8a1308be114c29784270b92))) (q (q (ReplayFast.packedGroup 6 0x1c0868f5706563ddc6e0852f0a9a02ec66b8f950672145409b870e821b023c003810d01763e0a086c32b0116001c7bb8a131b8214bc22980bb19ae3e5428a813721f246b47978f9b05424dfc1f7410382063dea047c08f09e9040e2538293065a17440e4408f811e040c6b3842d03a204341498d6b022210b414980f30ab2011c28a81370a8e4b1439b901f0236047c5b9852f21f2359208fd2c50e6e407c28a845308be0ee49c1935b188e074a08dc3cb0886114c8d6938327f50446079842d07da471408d89a108be101a081c0071eae001c0868103067a36a2081c0070a2a04dc6c5823521f24b14297873716aa407c14e408f811e040c08f8d6701360744088832918aa36640a28f071b4505160458183039e0af42e89202823f040c0478515026e047c2b38d931aae0bb490a90f90e621cdc6c0901f02822b54566868b0da9047e0e88145023e044409b8515085a022c04d87310e6e407c0a890a30a5e43e40c1826d02cd060e85180490186073c2e885650d0e03ac6fa941700c9059e39e80c31b363d148a191d7028210549ff415188a6119c22f83c5097e124c0e490990d2a0b2416c869118b6086c19f414582220124216844307960f34229846708be441c8d6864d0ba214840e98a9b0c3a36ac386828913f10446024842d07da47144d083cd08ce117c0e993d50ab9040e0478103022205146c78d571b1a262c25e9214828b10b40458049109e07441fc872f0796155422f8c5520da0bc2088c591085a030c04d84b5026e04446ab8d8d006608cc90a842100a6185439c873105ce05543c5873d1b22233c442900902820c14128863d0d820d0c1cc851b0dfa204c82a4111826e145402481d107f21cbc1e5923f0a5e114c87c91ad02221f1c39d811fa42a3542088c3f900920f2c229872f09864fec35e82a10d221a4c3c141039ace0744102408f800e040c6cb808f02220ca46d44111800e145409b8d611b66368411985351e0e185487c8daf02aa4f5c6c5408f800e365c427811f0e6e407c6d483f9000e1454045804903a21cbc1e5854508a646b40478c03054217541f78d148207001c08884290116365c011804907da47141e6802108be4dfc08189f48223001c04d83f3018e047c3988737203e36a41f98429000e14544718d9718be47140888453011d047e90a8d60822310a41f989a10d9d031e214925500c1023e9c18f4506ce3e9a015c2210056329a00fc1570d321d4c3564009a0424b12003c009003e001c04780b71ad5023e046809b0305001e00f80b7000e115c28a808f0c1e031c69f408f818e001c0478b6d1d49031e004801f000e0eec055c09b010712dc0558243016e00dc02ac42b053d00de061813f008203bc331926f211a047a00fc009000e026c00f8037007a19b402a8ead01063a9c375814f0bbe3abc8db85290e7d020e33682530a0208a431485b71d624dcc7554055800e007c04d8037007a0024047808b0186020c0a080bd0076031c253919513163ebc8dc8517211a05e407282d700aa0a1c1a68294818f026c0478009003e00dc003803d010602f40a091e519720dac06340838186026c05e803b0106129c0a18293238610fc26b408384a60cd47a185b724c20e7409a85011eb21ce439b83f500b21dc43aa84bb010609f2063c03b0116023c4358efd0b6e45547b28f5907ee4ad42b984e48107143417c4037803e001c28a84570c1e04446df81110106001c25a801f0776022c0618141018e00ec15781451bda12b446791b901f605949978dd100f600dc95a82e31bd1051628a845b0b2e11ac2728de8818f044468e4083803e04443858083018e19046f481671bde036e1ff88008107145404140c7822237b2041c45b0cee165c06d8e06803f0024003808f0136007c01e8083018e3cd4375814f0bbe3a949bb8f36818f469c79a40838136007c01e8007006a0d7404780831e6a3a949bb917d1e6e0f2479940838136007c01e8007011e3cbc09a922d0e621cf479a8293131610a40aa91d71e65007e08887008013007c05b80070106026c0a284b5007a19b400481511d66129c4c5814318820554063873f0e66498411086711ae2330c0154151800e020c04d8145096a00f4336800902a235347519155044a3bbc2db85e51db905464c58155018e1cfc3998f0324c105160048f670012020c003851508ae183c7598145003e002400383bb0136030c0a88f49056603ec0a091771806472c15784ad095e49948f28257282a197c084868105ba0c343bd88f506d1054628a808304a6023c2fd809b0636097c125864901e905160418515000e115c3078009028a05446e68c9719323a8c9c88137223a0894942866b0a62126424b863f103a1b120a8c08f0bf6026c12f808f0106094c00f8009028a3d240a087e1049229c409b8df0828b14540418253011e17ec04d831b049e088c12f80f5970a11045c1401f9ae2002604180090136007c25a808f011a03d40a880b7240a088404d84f31aca17ec04d825f04a60e7422c8d3e803f007c0048007010602dc3138253009e132c0638d5b0e8a010c3b88688809f05540ab815d1a9248046d1401f8012001c04185c90776109c28a84570dae06c428184310bf602dc00f80431a8605147a2401f8082021c69e8d5d003e355409f80c3180610ac2569173035e0722004c0070106) (ReplayFast.packedGroup 6 0x4ad427286950b0a11c423a82dd095e46e2102c09b029e03540788205035609fe286809f0a26003404d8173041a0bd40ab827e85eb08b40168fd710323eda106c20d1da109fe286809f04fe4d243158079149e062c513420581e2053c0d5800d01e2026c06a842d02e60814116825d28120cb2102c42d28120034078809b01aa05cc17a820502ae04a4196c27f0c562c74195c441164d081604d80d5001a03c40b98313040a4d240a7844100f20cac582835305390cae2208079164e39443158453210a3b4a0bbc09b02ed0c8e239934116a50bd6078814f0356026c06a814f02ef05cc17a83ff02ee0c560ab8a4682ef026c0b98177148d0c4e6e48f071b890bd604d8173001a0bd4187ca4b0882291a184c00d1b7e0be4106916f1e0e3b6a17cc09b09be185476642f582ae08160ae820d09bd035621684a7273201ac10280d4844f18ac1134231827e030c1a9834901ca2f8c951419f8186022c02483390566472c2a6819f04620752178c6c127210b9e53a8a6b147d0b9619187bf0ad5030601d8109018245647a542e3956a2c6c0bf8bd685c30164061803b095e198c03c8396853f03b49cb92fc835712840d5429d944a2c540c48a4a852b144c27d427d84da4b1212bc517094211dc374425582ba11b458142539ada3c1c6b44235873a4b5a119c517013d086e094916e841b3724775897f1dd1081628b897a83bf145c0ec41af885a11040d7831083af3c1c71241b187e606c44e7406b885a129c0a180c3131646548dc81d702f20c3c16d851d00d506c621683f30f09060e5148a2108fe288a0bbc15d1d5d035628b842d011603520b0cd291a4a058468d400d801a05dc6f180b71ac605de00686dc82a310b402280cb07da268494885b90d0a441c8e3931f0a4204fc21c821107050526270806c828b060c0b3410187f64f1a063d18323ad01b602483f90e5e48441e54061a2da349423688a48057001c6f94029800e34b2006c00d005601b47c980c71f0200a47c58f0704123e62014c00d0056031c7c0806d1f2600a40038f9f085a0fd492a809b1f3201849bb8ec081ab0af403540c7805600340368f931b8200a2036c00d005601b44cc8f8080db003401580071f3e33541748ca900523ddc509868508a646b47cc82bd00da031c7c580df05c23b02063c4e507d20c52036c0071f3e0ba45098453235a3e6415e8f7719aa32a4908406b894e022c52b93da805702ec014cd71001b003401a806d00d600a4015812926ee45f48b780c71f2e0f247c440c7800e0ffc92a81de80570034036806b0052026c01580d5018e040440c8ca71d4a12d404d859d029104067c48f0704123e5a063c3f5018e3a9206ac029000e035407887290aee082478540f187ea4d2206acf130ce63e72015c00d00da01ac01483ff269200ac006806d00d600a40038ec301aa3e3478382091f350356006806d00d600a41ff842924aa0034036806b0052026c2a1402b80da0ffc006806b0052001c015922124aa1ca42bb402b8e523c4a014c035000e00a4094927522fa45bc39b901f23b218347c24029805226647c88309103100a608080d507fe4884014820f26ae03c4783915d1f1e3aec256802b24c241dc398852f269d03c6080922100520eec0038eb91f0a1454919845704da1cdc0ef901f095a03ec078402980521ca48ae8f0c80533e140148f0a8203001c34d406d801a056c6b1406b82b60032014c45724250036046802902a205dc05d800d00da04a401680931ef21cc41fa906524aa3df2006c02900d605140a881770176055c094808d1ef6145406f849b003e3de408283f500b2488401d807f1efe07dc0068f09165a0402006c535001905de014806b1d5105466b38029828a01ac0a88177005106be270846082ef02ec1748a131eee07446e081770a9a060c0d78ccf1f0a480c78382bd1f1d06be174845303a2037c8d68f87199a1ac20c1ca1308be0fec7bb803f085a139402c89a10c16084414b81b900fd05de50984530176059c0c1851502ed060e78683d91f0905de09480df09360e8c7854167a4420c52014c0bb19220ba450984531eee1a140e8842d1b82117c75d8029213214548d681c91d7a124c25592850ac208cc750415180d6054469f93eb08c635a40168f070a8e2ddc6b64151828a05446b580df02ce0fb46b441019fe60404942416780920f2c22991ad278e35b20a8c06b1a7d0516081800701763cf2086cfe501be3f6a081c0071ae5040605f84530989027e1ff923e811f4164049406b8116023c086842d028a01ac05d8ccb020601ac05d8ccb085a00ec1958515026e03cc7978ca702764b142018493092a1cc439b8f7d0e7a1d5428d86fd22261424080815502d6475c0c9809f041a3de4082804d07ea01fa079c4b5011a45dc07d8b2d08a6124c1dc406b865602ec7bb8a1307f63704088855901e6117c0358ccf1f0a074c7838f8e80d71534297832b0186022c28a813721f23cbc8e5814106720c0c34a8cd314be01ac0dc4145821a023c0a280bb1e610516216803b0656030c04580bb1eee284c6e0846708be05147868ccf242a074c84c87311f1e072439e916522fe013454941459426119c2298f770a5e0fec05d803b0656030c045809b0a2a04dc87c91ad1e5e0504157811f02ee45ac0f186a10a420fbc52f8f96823f1384150410d811e)) (q (ReplayFast.packedGroup 6 0x49c216809b00d650240a4c043001a047c1528309005a0bd43018f4081f7010c006922107ea19249a48deb061a3d3a027c0470086026c02793dd23ca4ec4272827f02ee324c189812b18d1013e021800d009e047c07d813d86723d8a08fc22b0cce043e7838f4481f7026c035827f008610b400681772812026c0b98ec901f6097419640fb90323b12027c043001a099c02c83f511fa19241259349009d03ce1ce86c1027229d4542871714f5013e1fa8335081e29da021c0f3016e35c4079814b016e0034133804301360104517804f01f6021c15e81490432077c6b58d511ade145431581f90a362da207dc04f01e6052c02080b7145e010c07c80b704a503e604393eb01f20542071cd5b27d61bd2027c00d01e6013c08780fb016e010c0718d670a2a115c69f8d510f864b4a071c14b0082026405b8a2f0086026c06181b7119e073c1188351069a05942e390b901ca114c6fa8d5101c607946b340e38c56038c6b7410f823e013c25a80f3016e00340878d6716da34fa087c14b0082026405b804304ce026c06180ef0cc612bc9378df505e642343bd834d2172505423481a30d0a01948b4813d26be043a09ecd6d1ade35440ae813c809f03cc020814b016e28bc02781df1ad5013e027811f81e603ee05b8d70809f03cc0a580b7009e06c4129404f813603ec0b980f3008600342b380b704ce047c027413d83f22be2027c219203a013a08fc0b71a7e055c6b7811f0a2635b208fc62b06564d22087c2ed1b2503ee079814b0082026405b8043010e023418d800d04ce026c08780c301aa08c407784af0cc604149378df505e642343bd834d2172505423481a30cc21a141c3806503fa45a402682df203a03ec09e874f0ef20aac579817f168103ee8c28a650ac63f82027c04f1b4a356c29a8af881e70034133809b01e602f2030c0611a5103ce0cf800d04ce026c0798a1307f6114c07d91ad023e059c0bc93c71dd6037c7ec4179a35a08b41dc849b278e3aba0b3ca1308a646b41fd8179278e059c0d283fb0ce905e61fd81aa823f284c22f84670282479408f84e103a503ee0798a1308a60fec0cf800d01f605e49e3851504ba081409692d30f7a1cf483291d71c3d08166e291cf1b9105e600680f301f6059c1598df107f64f1c91084e502ce284c7bb803b001a026c0b9825d02f6153c6f7862b117903ee509845f08ce099c04d814123ca047c63281d281e7067c102817901e603ea103c13705f2037c7db40fb826e206c75480df1e9903ce0cf8179026e081401d8515096a0034133809b018605048f282af01e60ffc10384ad119e03ec8dc815502ca13841b78213248604140474207801a067c10281790282026c8f280f307fe04dc25a826709c20a6c1b7824901262a041368f512722457482185db1fb103ce0618141055e022c09b803b0a2a12d4133809b01e612b446780fb237205541b7824903c6023c53d81050882138492140f381860504157808b0076099c4cc80f30ace078c1038fbb239e3f22103c137045a024c1368fc71e3a163c0fc8a6482f3067c0bc8de716da36fa0c6c31304ba474c1c141798076067c25a842d001a099c04d808b018605048f282af072e0ffc0bc84ad119e03ec8dc816509c2084c11e82dd031a15f410385d1067d05e61cb83ff0282026c8f28205033e12d4216800d04ce0e0c22b84e105360ffc0a091e5018600ec1b78249172250540bc866322ca01dc33d86850b8905e60618141055e4794045803b26ea46e40e4817921ca164c414429b841e0a6c07d917722ca19ec2ab85c4872f067c28a84b5001a099c1cb84ad01f60dbc2b3824910ce2e9c2208b94872f081415243839c2a473c708420587ea4f1c21684e508d6067c1fa82052392026c25a81c3244200340b9820d02ae474c7e48fc70c562c72102c09b033e12d40e183f52442139400683970a2a36fc0ab91d3040a0e0c70c862b09f22faa1cbc09b033e12d40e183f5244200340b9825d07072c74102862b1b9a474c70c42059b96474c70b41c387ea018c21689a109ca030c0a091e5055e030419a82dd02d6233a0cfc00d04ce026c0cf80bc8343368c7838d98833f06846e08f67034200346e083fb033e070c10293c7045a0d240949235005a106c398434986923b82102cdc11bd5070e0d08dc11ece06841fd800d1b8237ac0d5c22d278e05165098f7702ce0fec27293dd206205141f881c31205067e509845f1eee1a146e08267013605048f2811f1972074a08fc08b028247945098f77023e030c15783fb009210b40cf916b220e1934549852120be43920cfc14123ca067c2f784150c4506860068267013602f40d08f67029e03c41028f55013603540a781ab006a0cf49bb917d1fb10cf67758f071db908167118f07035638c20d0c00d040a068419e8deb045a0e0c006820503420cf46f58ead02ae279c398873d23ae3d621c1cecf005a3ed21aed37706933c1c76c433d840a00346f58f4f244208b4186c8191ec90686102800d04ce026c061814123ca0abc18684ad119e03ec8dc8165067a0ffc27090e505ba084c23d857d040e068419fcb3b0b810cf6133888f1bd64d847a7430d8282030c157809b23ca00ec216833502fa0cf43bd9375061a1054924866321ca042423d901b05b90cf60aa83391f7e3f448f389e686733c1c7ac43358076) (ReplayFast.packedGroup 6 0x34133809b017a052400d8a131eee00ec04d814123ca300c061808b000e019c5498cc724050526601808b0086006c0068149282a059c2ea83ee82ff3fac71692131f89059e229800720621394035816702be05e68d68177a2ba3f6a0b3cfe5028a3f1456b8fd48293022c00d8149036e019c23d8c3707dd05268bb81410086006c003809b0222177424984af04221394035814902be04dc82184572722457494285e11fbd057e0038fcb239e3ef20a4c0071fca3fac7e28fd5167a3ca20a2cfeb045a38b208cc1190a3604ee5dc826f16b104665a38bb304e22f6a088c5130a2a3f92021c043003603ce05b810280d7001c0eb8e328087026c0068267003601ac021814f0dc60e9c28e925f09ae119420584a5017a5024350838a80d7053c37185de808712740a7801b001a099c003809b02e600dc021806b017a370428e80f901e63bcc7e793771fdd03e6082818f053903ce1168dc1000e00dc0a786e30a3a497c26b840b2812038c0948a17149640c428984e50361038e76b88191de101ae0a78e330a26147414e80bd00f20b8a021c17304ce291405e8dc101c601ac0c5804281c738dc0948ef280d701ac11681291dda3b5c289926120ae065a035ce330a26010e28e8b14806f055c0ae8eec8037006c021800d04ce026c01b829900d6028621686a914d61bf428d93c70a0e14242259423220501ae01b80b70036010c02080870a360bbc0a68a2f03b100de00d800d04ce026c01b8101017900de00d800d013600dc0068267013602f400d8043085a0034133809b007601ac05086fd0a364f1c421809f00d201e407981cf070a11ec07185d1075a0b140d140f382a629ac284850701fa198a071c03b018612b423d83210a12067483a861a814301ac00d80430dfa146c9e3871f05de415403c8b5720cd01ae00d8043001a099c04d81ab046601ac535879680d724743cb93030db6296a01bc267017a0fd49e3401b803602dc6b6803700d6006c05080b70086003407181a1239e360c2d88d9e8143471406582bf014203e2071c15d0a2602dc133809b096a228c86493eb109e0ca490280e30882435c0b98f070b7a2bda00dc00d04ce026c05e800d008601ac6e08f77028a006c0798fd902f23f8a079cf450a5e3d8c28a813921f237b200dc00d008601ac0a28a13108e37041338037049e088c00d8f4902fe0e740798fd2803700341338043006e088c127806b028a284c4238dc108a6006c1ce80f30b623d62079c09b04aa11b48628b8c8037057400d91cf235a381a00dce091f52006c78b406b80d602dc020804302ee0032035c037001a01ac13383b280d700341338043049e088c079806b1eda010c006809b02fe059c0d58173035d01ae02180f31e920034111842d24420fd49a4806b0a2a04e407d8e311e563f247f68537154103ce00682670086093c111811102be05247a2839d023204d404987390e6e1e2c3aa81bf0a2a1b04079813b25560d0c2498155271d06fe7938fbf0a762f1a08ccddb1c2a389c28a81188293144c0ae81bf04fa05240e9cf071f5106fe0be85b1033d057e088800d04ce010c1278223085a026c0d58173035e057ca0481b185ea08320afcddb1c2a097429d8b0102be2c1a0d7c51302ba147458241ab885a0a4a0cfcf071c0d044601d800d04ce010c1278223085a4ad4272922107ea4d240888f450336145409c837b1c2a163c87c419b9e4e389c7df91551fc1044623592210a26057444e81fb033604442d891c911c6382c70287591ba504460278111029304d40499057087504466ec8e130f4238a2027cfa31c123c5c8aa8fac806f010c006804f1e9200dc0a480b71b5a3174289815d08fa3c1c6a681111b3d052601b804f00860034133809b017a37040a2814902fe05e47ec41499fa63c1c7f141458c92051201bc043009e3d24023800d04ce026c0a480b71b5a00dc289815d08fa35320a4c043009e3d2400681491b5a36542f98d2a82ff473c333827d1c45059e7a4806b0ce205f20a4c14900863d2400682670c92092c0b3806b1ebe05e68e78f6c82cf10b404d851f013605cc00680431e920e741339349067a055c57f807908821aa450f8b0508f21214581414980863d24216800d07ea19249a4806b0a2a03ec71889991f9103ee0ae88e30ea24aaa035cfe31c563f0c289815d0876415c930404f808e010c00682670136013c0358087016e03ec1678167029206820b3c087085a118c0a681af0502482431140fb8086013c03580b7001a05249f58d6a80d7013c021800d04ce026c05e8f770a5e37043248145027a145407d806b026e0c1a027c04700860034133809b009e02dc0b3417784ce026c0b3c0371a7e35b46b2811f82ae17da01bc4f3027e00dc1d0406b8b62473c7a0404f80860034027811f00d6059c962826d1e8a0bc46c841679a5216c469041499ada16c46b2411f84ce329c1158d2080d7013c04d8d6b1ada359c68e8c4300d61bc2027c043001a013c0a4811f01f64b141368f5122ba3d6a0a5d2c504da3d120a4c42d09ca48841fa846b0c9203ec96291c90e6a3d440df8f6a81f737b42d88de4809f010c006809b009e049c07d83cf27ba139408f814902fa185467e414981f64f7427282a3009e049c0238043001a099c04d824d0292083c12588a681f7013c07d814b027905463dd8fd08297)))) (q (q (q (ReplayFast.packedGroup 6 0x172c045842d0392129c9dd80bb07f600b416082cd06ae44141d48d0480ef01d47a2404f801a172c045842d0392129c027809b1b0a01d605e85cb16f9013e00685cb011610b40e484a703ea3d8c01d80c3001a172c045842d0392129c257924703ea01d403b8cdd03a6488427283f500b2013c04ec21100fe06d42a54077801a172c045842d0392129c0fa809b038604f203ac07501763cba03ac00d0b96022c21681c9094e026c05d81c30a09010e8e88d98805b172c216924706fa3dda00fce2723a2387200dc0071b51003600d80071ae602dc00d8103003e006c006800700ea010c03b8671013a00b47f58ef30a2a055c34c87530ad500b600680070036007c03a804300ee19c404e839d0076054c20782670136024c39c87370ee21d5406385151dce00b40ab83f500b20b9c0c888af049e0414317882a818f001c2b58ee70d8243e49c8852f1eee3b5a04ecfb11d96145424d832f077202747d34077800e38dc7168dcf1c1e1454172404380ea007c00d800d000e01dc21585171b8200ac33880c7026a010c77981570c2a12ec7ef4043826a0e7421580e3019206140219254819304d404987370eaa10ac003856b0191038e04987370eaa001c0c881570193502407140c78ce2001c7a48fa7103250247d9407780ea007c00d800d000e00dc6e080770ce202641ce813501261cdc3aa90950322144c24588151f9502667658f4526ee3e9a03bc0071b9e383c08f8e3280eb007c00d800d000e01d42158077013219c419b80c71fd63d2428a92c50e6e1d5484a81550a361bb2063c007013219c401d84ad0856024c39c87370f161d5480f80c7073a03240aa816b02ca065430a850d0a2a3f544bd8d0b101a1ae2064c007110a0c148608342818f10ac0038fb10a2a26647d383fb0235026671b8e2d1c1e1454360822b0272026406484c2813304e41ce87c50f8e1e2c3ab83430d6e4aaa03bc0750856007c1494075803e006c006800700ea01dc33883370132031c7f5827d1fdd031e003811101261cdc3aa901f212a05747f2938308a6115c5098fca8133001c0a58fb080ef38dc04c8e2c80eb01d400f801b013600ec06181431316222c35f80e5126203fc8a381cb0a8610f403f4075803e006c00680070136041403a84b50a2a031c03b8e371e92193c3388275258901de26e80c30a2a12d4082826701ce19c419b92c5011e1cdc0aa8755119e066412f80d9073a284c7d393fb08ae01dc09d40e78a2a383c09c82350193114c22b8a131c35031e00f801b001a001c06380991c6d031e28a84b5003e006c00680070ce24b1413e87371e8a1d541ce83370331026670785b11c6501d6082801f00360034003809b0212019471681451f620cdc1ce80930e6e1d540cc81910a1a04440aa842b0dd901962538143232a222c8dc89c280870fd400386151fba45bc7de401f803603cc00f4039800e3da200fc0650086006c0068267000e026c0338039017a3da428a8075018e055c34c849b003e0cbc06f87530f9606541cc80c901ce032c0778453077208b404c8fde81df284c04c8fbc81cf145400f8425235a120427640cb821a03dc7e540c98076099c0b981a90a3603241168f728193126c28a8ff3077202fc229848d0ed603ac5d482690cba2e4a063c0071d6902762298a128133146c1fa8b1a80eb001c00d8df280df001c6e78e33239e419471287bd01ee039a016ce2d028a3b9c0168fd48073006c0218065000e0034133809b007202f404c809d0216042403b806f020a001c03380c7019603640648a1301de1d4c0c9819902ae0e6464d8dcf1dae115c9c8851b02761af44d880750e3d03be003873313be039c00f922d1dad039e6e791d91c35032e03b810504ce001c04d80cb02ae3bcc6e7822d258a1cdc3aa81990732097c13940cb832628f43a98733149e09dc138827b258a4ab46e740c780ce38b40a28ee702ae023a04cc00d04ce026c05e81090072006c0218065000e06a40b883890132027628a8f688133055403b8105000e019c0c982730ea603643998a130232026422b8e1b003e3b5a04ccfeb1c5a279c7e2406780ce04b409b8dce80cf456c7164039801a099c04d80bd000e006c021811100ca00dc082800d0072049c06381930ea2019c03c806d9ec218e47b7842911c5019e3a8873d0ea61ccc051809d084a00047768fe5276638ca01cc07700f200ec003801b008604440328037013605cc082800d04ce097c0338125073200e40cb817b0ea2139439e91d71c4a18ec3538afc80cf006c00682670136097c003804300ca00dc0b9822102922c2a032c0430036026c0618c03028247940338041013208c403280e506c20d348c981b72546198c907811d00da4b6c38e406580ce01040a08099016e300c04580430036026c6fa80e7036e0fbc1a685d5186e42e4a0a852301960192073c067028202dc937809b00820264118801b23ca300c02180ef0e0a423425792a3069a0d4485c871d15a64b2433d806d08d1019e0068267013602f403391cb013605048f280c30116010c00d800d04ce001c01d82af01ce0394229825f04920dbc07a84ad036e233c8dc834702ca059c2a0817f026e19a45158189170105fe686817f05ba0fec1234167943229d40c7851b14f503d600d800d04ce026c12f8007022203d40a4c0070cd218e413e8f6e80cf) (ReplayFast.packedGroup 6 0xa1480a409d8246285c07c8a44808f10b42e582f71002146c37e8619008e212c2d7828b0179011e400851b0dfa020c37086d9085a172c30c82f7248e027405e840105120a142c083df202a15a4889804725e612a204ec6fd0a3610b425d80bb27ca028432c87210d420b1c46390c6810710b42e586190be21c7c38d85ab05fa104a03bc1bb0391015621685cb20ba15ec384861880371b3421685cb263e12cc22584e527ca1c24383801a80a7055c0ae8d4a808713940fd92b4805b00540c6827d2086081a015ca1307f602ec10b84e4803f486436485f080370e7c91f4015801a007c00a802b129602dc02a80830036001c6d091cf1b5d00ae0168015803e022c0068007013600540158043095a01dc061855b009210ac1f782cb0b9a00a404e82cf18c236846d493d124061084029846b224a0f5c6b082370f4d02761f691c5134203249014043800e007c0158015001a010c041c0490f0e10a41f691c51342008c1e6845f27ba142a03bc329002900ae00a802b07f62002015c02b002a007c0038a1301ee114c032806d1e0e3dba036cfdb235a3f52032c0071c5a38cc8e78e248057003400a913313f9005600f8007002a00ac6cb8007005226646d4404f800e00a46cb80071b5e174c6d4402b801a00ac21585171f5e0a4a015c09b0286479400f8015001a222c16d802b08520116003804380863c1c6d74043800e3682015c4a70116072419980ac802b007c0038015005610a4215806b0072057c22b81788073001c027402b802a022c006800700860fbc9d7802b1332007c01c402b803e00aa021c03b002a007c0038043008a01847e28fcb04fa02ec1148f8280c304d40038111017600d491687310e6e1d5403084570c963e6c0bb83d307ea016403682ba80c33e542228fe4808b001c0888e2d00d638cc05d83f501f6380a021c015003e0034003804500c23f147d38cf70086057a030c01f000e1464006801f006a001c04d8061028247940218f6908ae45743258fda808700ec04583d309ca0fd495a853d0085018601a8fb11e8a115c325404f9fca3c1c7ea40458076022c0038c7318e201ac70784e5256a010e1b58572802b022c006809b094e011418d80430186050c4c5803b237210ac0328931211a0b5c07f80e522920a1c00a8324808b129c00f808b001a001c04d8043081a030c0a19195131600ec8dc84290856222c84682d701fe03941438045021e3eaa022c34d0735010e253800d0116026c0e485cd028646544c58293015a1b948f28faf08ba0ccc226904705b6139412b888a803f003404d804f0636007c021804506da172c045842d039212c40fa80c3027e12e403b4043803e00b6055800c803f013c00685cb011610b40e484af0962124c0fa809b003e010c09c802d00c2020c04e85cb085a491c0fa8c571b360df48a190150e620c5a04ec5cb011610b40e484af09620272041c00d03ea172c045842d0392124c25884af003e010c0278139005a34a4030c00d0136020c030809d87da038a016c08b03ea4eec05d8f7714260fec01f802d07fa030c2a4845305820b341ab91050b16078c4fc8c6d235a343a021c01f001a172c045842d0392129c25784b1092607d404e8da3001a026c02180e2813b00fc1fe80c6803f013c00685cb011610b40e4849303ea007c09c809d014634a48398d90814700340fa85cb011610b40e48493009e007c04e81390a2a0c6c25780a320e6030c01d80bb1efa0e7411492850126114c39887370f4a1d5480f81990982041424086bd01d649ac2fa85f122c63edc16389f509c9028e006809d0272145418d842d0b96385422b90b10f7a1f043ce87b5017637f41ce80a31c2a488427283f51c5e11ac23a83bd09221aa42cf8bd88147450c70f409d827214540ae808301460274691408382ba14548d6826d010647f43a8800123322292051c1390a2a10b405180bb070637dc1fa80fa8147057428a809da162020c3de401f809e00342e5808b085a0724253849303ea007c6d1851302ba020c3988d27026a48b46c7401f801a07d42e5808b085a072424984af094e013c061803b003e389c7df80bb1f1e08a40a881f50b96022c21681c9094e340c2579247244213941fa8059013a066a00fc00d0a26057400f813501061cc43a8922d017642547bd4083884a1cf43d980a309e209443778aaa803f0c6c00f80bb09ca0fd425d8dfb08ea2a241ce86a91625013e00685cb011610b40e484b103ea026c061804f0486020c020813f09720db403bd2a30726035a027c00d0b96022c21681c9095e12c492381f50136013c073804901de038c1f682cf06fa428c2f8845300ee124c8d691d10dc2381a077c0490f0e030c04593bb01760fec01682c1059a0d5c8f2910503c605040288cde81cf00340fa809b01ce01dc073804f01de03d2084c267017903d66909429235903be006809b00e9039e027800d0b96022c21681c9094e07d404d80e71e8a070c15289991ea1039e027800d0b96022c21681c903ea473c07380ef1c0e174c7d040ef894e124c21684e507ea11ac47182e123921ef409390b11c09039e8e7800d0b96022c21681c9094e026c0e18de913323d32027c00d0b96022c21681c9094e12bc25881f50136013c3c38049018e038c1f681a081c7172c216924726f2032605e826703a1010e1f68042818f)) (q (ReplayFast.packedGroup 6 0x5c00680150136004400f842d0b96021c0e4924703024c7c9f780b90082009c16793e50df20e94901828d062200c403d9244804f172c21692470302156c9f78087039202e41f691c500c6117c25986f90d9a2aac12d82c300a9007e006842d0b96004404381c90486010400b80150136007c91f802708024a64029807500d2405203ac09b001a005c0088041004e007c91f840100a610b42e58087039202e400a85ab0b6a186435984b30892112c3fe8df506fd014e04382cf085a172c0e4924724b244b2013c00d003e10b42e58011010e07241218041002e005404d802700a640549f980698be2025c35784b3074a112414f40538136003400b8011003e009c81b923f085a172c04381c90172090c020801502e60ed488b824107d6049c90c837f0d5e0f8425983a503ce06e422480eb020a49bc855825b00a60494134815702ba145477040539aea35045b686ab1f1d009e21685cb010e072405c8041248e05342518a2f091e0dfc2c086d304f2136a00fc00d085a172c0088087039202e40208017002a026c28e8053003e4a6403487090d9a2aac53383a504b6009c16985ba80d34a6428e842d0b96021c0e480b9008248642f88097006216a48d480550df212cc1d284490cc64e5c0fe4055899a1c72018c6190c3a0dfc37c81ef03d60e94018401f885a172c04381c9263e007c9f282410e124862029c00d085a172c00880870392014c1f9843308964432029c00d002e004428e842d0b96021c0e480b90082026c220806300a640542f880970e121b3455583a504b649bc3314053802a003421685cb0022021c0e480170a3a4c7c28680b90082026c923852f076a445c120821d024e486435e87170e261c2455582fb04b61124225926f013600540b9805302ae057426f928d1dc1014e58f8183090e2c62008c017001a172c04d801100aa02f413381d100d22df402940698ab6172c21692472192118c2a490db23e5015604d8017017a0044024800d0b9610b4923826703a211041e683cb0a92480c37c86cd00fa2aaa008c017002a026c02a80690b2202f40b080111b223c1c6c6406980aa005c2008075247d015600b800d013601a402a8971017a01f6142921880d3005c006809b00d201d405e807d00a7026c00a8173002e014c20781531496144c28a8da280fb10b42e586df225a4ed414782850e46187433c85810fb901d6034809b002a05cc00b800d000e1474029840f02a602f421685cb10c20724527851d0bae099c31887f90ffe202c8298075076a17c452687170e2629144118a5080eb099c21685cb10c207249318239034e1c5c3898a3f1486291452882eb063e0dc2034c09b002e01d40064017816e005a00fc42d0b96021c0e4931f076a4f9438485f0802f005c080801e805b15242e5842d248e2a6c3819379059a0e0200fc017001a005404d80468037007401280b0802f003421685cb002e006c1fe8f7707f64eec50980bb247e117c0158a9b0e12091490c401b801a007c04d801502e6005c20781530076172c00d809f07fe488405d802d202a17c438986d90b8a2a0c135402d802a054c207809b02e600342978553062a0054189807d005a410c7ba401b8b9610b4034803b2762491c064815710c2072498f93e50df21bfc25983a508924e5c076801b21ca082c2f8406989ca0fd414b80c108ea21dc1db4017801a172c2169247013602ec00b836307fa3ddc1fd8a1308be00ac54d86f907564de200bc00d003e026c00a8173085a172c034812701c614bc069809f07fe488428686e10bea0884016817d00fa055c0478105002e114c0ed8f4e802f00ec45581c90ed60e9400b86b307b9034e0068069003e02ec01d80d301ad038e2e5901506ca17c2064c3130692266406440d7801a10b42e580150dc217d42f88221047e14bc4f183b5005a07241a4817d004a0ba43b5819b020a0a52069c5cb09ca4ad42c086e10bea17c41af823f13c62ff49c0856880d30c6c04d801502e6007c00685cb0bae001c034859124421b842fa85f1044214bc016817d00fa055c0948a4f14a618b41bc863680fb3b3c1ae8ee080d3003400f8069013600540b9800d085a172c37085f50be2088411f852f076a00b40e4834925a205f2034c03b0b96139495a83f5052e05ec060911f0b020adc15986e1039a17c200fc00d002a026c6e08047001a172c05d8069029e01f404f84cf003d01f6006801500d2053c04d8173017603c421685cb225a4d241b9807d075a0b14922837e80fb10b49a480790b961b7c2fa851d029e02ec923883b039207cc27e824480d300ec00a800d013605cc03480f1064601f40ab80d3061e29242868485247e01e450b40d3825604a40cf8f4480fb00540068dc101e20c4c06485cb0dbe14742fa833b09b501a66e084b50076172c21692470bae1bac03e80f10be2102411f80d702ae147491f84d709b6027c0348079082e12941b981e10a4a09e401883190a42034c1b48bff01c60394083818b1652494458840e5944628942418a2881c7292c52884831491035e6e080f10b960c4c48380c99da23c1c76640c785621b7c28e9349078a136a056c5cb2792200428d86fd086e02842d78720815702e405b842d0b964f24400851b0dfa0284200861901061c842c086d90d420b040ee40a3885a172c17b88010dfa0fb405e861909d2) (ReplayFast.packedGroup 6 0xc69d413d80063a4209dc0031c8104e60018e808267000c739412b800639b2092c0031a61048e0018c7c823f000c63f411d80063a3208dc0031c7904660018e388227000c7234111800638ea087c0031c7d04360018e428217000c738410780063232082c0031cb1040e0018e5a81ff000c69b40fb80063a1207cc0031c9503d60018d3881e7000c69940f180063912077c0031d1d03b60018db481d7000c74c40e7800639d2072c0031ccd038e0018e9281c3000c73b40df80063a0a06dc0031cd1035e0018e5681ab000c73140d380063972065c0031d0d03260018e6e8183000c73040b980063a52058c0031d2d02b60018e6a8157000c73c40a380063a22050c0031d3d026e0018d2e8133000c74e4097800639fa043c0031ca902160018e5280fb000c727407580063992037c0031cf501b60018c3a80d7000c644406980063212033c003191501960018c7880a707e4314828280330acc0ea819d003100e605d8053096a00e42d24053800602dc92a84b50072010c6dd80530d7a1b7c74b85c9045a22c401a8dc11cf9014e001925509763a1c05b8dbb088617ec0298e9700ce39f403683fd0ae218d2029c0030886102c26b812709a6114c92a80b71b7608b404987390fd6402c29790f1102a39f201ec22d00a500e6001804300c2189c92a851d088612ec05b840b007a135c26a86df1d2e3a2c6de86e31e9204d44238513007100f603080430a3a110c20580b7097649543148627007a0194034806d00d6211c8f9406d80063a541fe8e7c80d712ec036846d00d501b60018e7907fa3a22035c5131b82050c0b984d9164901a60018dc11d01019600180651d2e3a2c0018127245a1cc43d98b7902863912032c6df00cd010e0018061016601940218dc11cd1010e0018069008639c2034c0030c4a39cc28e86df088602dc0338db68087502421f8003081601a492a90eb09a602dc6db80430dbe39ca021c003024e48b439880351cde172402181431c7501a600184532812102c28e80b71b6e503400186df0dc639cc7978ca7026a0efa033c40d0816044c11080e080cb49540018e6f0a3a1692031c46d0f561d8a030c055016635aa02ac0031cbd014e0499003247900de024803726f1013e0018e9a808f18a45b44045893641ca021d28b001e021201cc46d159100de22f83ca8063172c923837c80530e74360822680430ebc88040179afe25fc6d94015a4064712008c42d0af60fcc1f28619183244a2006c0d50355000e00880030205001e1e6914d236608ec0994003816e00340018011002a0fec4008a1308a60eec00380f700ca01b478380cb1dd900366e080038022001c6b980b70006036c001800d002a00442158007017600a400b8ed71c363f1406f86411f79005e0038067002e00d491687370eaa206c34d88151dce055c8be8fd5261a0fd47d880211e322054297845712323fa47ca91551e5100a6003801100063d5c00880071be60f241048f60802f001c6e78b6d1c59000e00880f30006124c20580150022001c014804707fe212c286803100ce005c01b8ed71f9601847e284fb235a12048e44037800e48b483987311fca4194773403188165022014c003001a0054008809b006202f40278029000e10540d980991b2e04d4003922d0e62353c9418dae8063003400a80110006102c20b803b004e018403580310072014c2978055082a131c2f8402787ea00840214003802203cc00680150022009c0038037013605cc001804707fe0114221905d0fbe01ac030822124c2421458d8513213e3f6a023c047076501160038011002a011403580610a3a019c40d803880c3001c01b8ed71f7a3f2c8eb87d316f10116013800d002a00441ff803b000e011c0018037013605cc21492b300b2139412f82972812019c00b80450132054c0308a311481011637081c10be246a44144017800e019c0378e2c8007009c00680150022001c2978553002e4174022806b00a6000a022c01120ba02ec0224017801a009c00a8011013605cc02380bd0aa600ec21f80070a5e00dc04d825f002e01ac7ab8053800e00dc01a83c11e321e64094873d23ae3b7a00bc3ff256646a42d680170085000e76b8fbd1f063f2c7908129044a000a023c011002a001c05d80291a9e365c9bb8dae804f00440798047004e0034008809b00a602f4008800d004e011c25d806b006200e402ad12d0dbe4734206841922e2110c0f9833280a7001c04d80bb0052013c8f7912d04ca1b7c8e68bed22e24d1c67b8332808f004404d8047017a001c0088015013605cc01b803b0a3a014c1fa842909ca4ad401088ab03f5011e05d804680a701940188038804f004407980270a5e003400a8011000e026c0298029009e02f48678099026a3c646cb4053804e14bc0068015002212ec05d806b006200e436f800709a6135c2298127029e447404c8ed71f06047c7e540278022009c08140478a3a013a013c0b70076001c0088015006e026c0b98441004e01ac018851d007100c64cc815e804f02ec21484e5256a097c01081fb207e005e45e82e9113e09c444c4011802a003404d85cb085a005c00880270062156c3c380a3048602e405082f70dfa299c2688720806300340088015013600c405c80ad0155010627f861e8063003404d8015008e0042013c51b0021007e22083cc8023))) (q (q (ReplayFast.packedGroup 6 0x549e38003258a1cdc80f87550a2a026c00a89991ace0fb409b842b0dfa05cc69f91fb0d7a1c7c38d839905fa065435081550c8a05ac28440039ad6005428b8073008e4d243cb80bd01521a3c0018400802b02546b980051ade00543468d3f2032051c6b3852f2192428c03084530911005600a8073008e4a9405e40158a360014000801500c24c6c96287390e621fac3d28017007a402c8668bd30a5e14cc07986a31ace43441f68d830062455c69f846b23e1005e03092c50e721e2c3f5931b000a01cc00080471b66005c6c5862b1ace00a4273839d0d820d149938d6103ee0a9c297804b1d8d00560028015231e1c9c35e8127007a024c09f8db30e72053c31587eb0bcd0056229908508c6359a002c0011ae1000e04481870f2e0ad407e80a50299000604d80b5188a310c0238d1d0136000c00080610a3a1b7c27e806d09a6017c03b4001800235b40028d730846011c68e808100060054110834b0dc217d42fc85c70abe00846b34015800235b424a80471a3a0054001400580c6026a000c0011aa2011c68e809b00a6310c6228005029e02d41a586df2512059c03bd1f51acd001604d806100a6011c28d80b5000a0d2c69f849b0029014e9e2803f1ace31140e2403f93320182002c169151e0e4409040039aa200060008005016a00fc0008003000900fe3c380008007164402380028003014c01f85cb16fa000201fcd731ade01dc0418061100200fc04ac0731ac500fe0d2826703f2086428a803e80a7014c6b2407780a6069402380731ac6000404a8d891b1618a41228076812b01740418073000201840198d63044a026c09b80950e621ecc39d81a5043202043708d731ada35bc21184950a2207e431488eb255e2da43dc82510882171c30385bf0be24ac45ba4083808e347404d851d085e1b7c8b88089025e359c04181c9225a128c2528c432365020e20a84d3188647d203bc1a50432011c690906306ee2cda039c0b50135014e04d80b500ba00cc11781351ac6025439c8771073a01cc0298d6e80e735cc031c0b5000101068428d66801304dc00484c08003011c00081f500ba1a340fa842d0b96146c9e386fd05ee02f404180a9011207fc0a786e10a0e209c0a9804113a649c4354809c800305dc02e80011ace26646b5805f8a3a018a002c04700be0fcc00292a70179001602f8077008e02f40028d6707e610d42bc857f24e64f7402e905d0a1a01cc6b180af02aa2a2432a920f0186018409b9233065e1cdc69f8755203e058c95581950d3e0e6438e86bd0dc226d47a240c3a6e6017a057c29727ba143484591bd071a11d432393551a7e0cbc053c51d00c101de02f851b20b901b6044842f0391017e02f851b00d901ce16d82c905aa0b64328869126ae11442a9821480db017c28e805d0f0e359c0368d9b23be3662036c05d22ba35aa02fc17907f2359c02e805f00c71b7c097405f87f2359c02f89991b31017e1fc8d6722ba018202ecd1d008f02bc04d403f8882011a003c00f01da12d401f80bb00da03fc00386e6807f05dc011805d01a6003c0768137020613942378591256a25dc21583f51342016401f93bb2002284c0398291207e392403f81f901b2218a02ec0db024a32a409182e927f1008e007899901d9001e2c883ed004611bc21589a10092156c0034051844a0f8a026c6fd100a087c30d84190ba203f40de4031883e0bfa017c22d26ce22c200ac999077214b46b34013876210748d84005a75a10bc00090810112001489f85cd0b9e09844bb8014800b00041f68261085e105489e90810a92154481683310b1225dc84582d106fa05d2000c42f0112172c0ff9247002600041f682610fae1614939923f0896001403b85f1282e01240fd400587da49cc225842f0112129413193dd13390006009842f0b96491c0ff8001094a128c89680c72366049c61e8c4d022a315a000c01302be000468d8d271a4a34a40968114800310bc00981ff0f0e4c7c2e593e50d664374259844f0002057c90c86e102a614fa000c22100262d440ff931f092610bc2e580310f0e4f94377804d0002001404a87310e921ecc87a8d470a2600ba026d3e50dde01440268d99022a3522026c511258a1cc439b87b30eaa018c6a38159233213ba018c1ff063a0884009931f0926172c05a842f1af2368c1dc845307864494024855b27ca36ac10c8d5d07961be40fc8441074a28dc1818a90802707fc24985cb085e057c0d680310026013402f805d014e23e4555861d0dde1e4480a83d10442114c06180511b4614540be40518b4601446cc40c39a4a34a4028c51300c500c605a842f0112030c018855f0aa205fc166835727ba316410c927300a1030e21785cb248e06041e8808903c2172c2f8901503fe12c405a815f2406030c99c93aa8303172c2f89015016a057c02593aa82ff00c41e381e082fb4a1c6d1417b80be4b720bcc8e902ef003c05e412f825e088493093470e6a10543ce830b0be105ce21784ad02d20dd20b5c41527c9059e2508517268d059696290211369008609b922d0e7600820b0c50f085e10ac0604063883a018a0afc0af001f02dc04d400b801e002c98e415d845a035a0abc51517d505468d291d4829f0224156414d80920c82001c00307cd052e0018a948293000c64040dd800603720a2c00318f5050e0018c86827f) (ReplayFast.packedGroup 6 0x114c7bb80bb06fa110c085810d0a1a0142004c00907f60002004c0030b9601240338107000e0f4c1e680370df22a72003c009000e0352004c0d3000600242e5801125ba00748b3400981a60024003800b002a01841f98801001e03b409b92330e6e407c4f880c0802b000c006c7870205002e00092b5002a002c0068096802b003c07686b9002900368908f76800f001c0068102800f001c00cc003001e017c0764007800e0394006810300aa000c00780ed08ae42cc3cf901f0a2a04dc3c484c304421af490c400d801a1644000810100063ddc2a48a1308be4eec2e5855b00562a7437c8148801b0394003c003001e03b42fd8009001a0184000800714264eec07b845300fa00f4065400d801201840068429001217ec2c880030002001c01d80270176139402c92b507ea1ae4012800b0076003c2c48659282a084423a807f098a4bea006c0090bf6000c00780ed01f602ac09b800708ae00d48e080ca8013000c00480d2800700fc00180059b820002001c005000600fc01480310042052c05d83ff00320034119809f24420444064850d233a02b2010c08d0206056c05e400382060104014803f000a0114001800d26920ffc1fa8020800701140208029007e001401782670a3a12ec00192610e621ecc023801b023a044c5bc80ea808f14744c59195093a43141c793508007147425d8005006a013c04c80210c4e129c0014045808200fc02285170856212a022c029007e010402285170942001401a804f0132189c001404584660352020c005011a042201fc03100a900a601880290206057c076815b025604cc10d8111001a057415480e68053003c076802912fe040a014c001007604e405b8031027a03b48aa8035010a00bc04890850e6a1cdc229879d0eaa0964297802903ee17fc07680910e6e1d5439c878b006204f41338f491d8e04d41ce82a706820d1418286bd232a463c07885ed016100a62298031027a147401493db1e9203c427385ed261a18a405881550f2e0282018c005006202ec00040319332040c06b8041008601d429792c50e6e407c28a813721f200fc018845325a601940a281190542041201fd2c50e721fac01f832707f6284c22985a3077210146e18099278e02e2021cf77000101060ae80748027442c3de87b30846143c24a83b108da004c2fe84eb0c0a306a01fc22d201500f601981508073050c035865e8013003c00480ec805f08b403a401b87fe147401c40198086039a005c0170036002c01f4015811a043407782b90089002e05d8017003600d401d805703da11ec00a800b03d2006408582e9022201ec09480bf1e324a2c2978537019203e439380cf03a900660f6800b002a015c23d80170036284c017810d02523c64297801900be037200cc0170036015c0f6847b0016043493a87370eaa1ce43c58129007600540f482d105b200640ea820101c20a9c110839d0bda0d143f880b8805f0b440f681e9002a015c23d803b002e006c16c897f22aa00bc04280f1025249d478c87390e6e14bc3c58755003207543388f49054e0e742f683450fe202c2017c01700be006a010c0b901464834086401b816e03b200bc0151426040a00ac00b002a0fec05d83f5088210f40388079058a4f340f6805705a20b3416c82d708f605c400b807b01a2006c13c86530a4e160c0e484c909420e2a00dc2d105ae05c400b807b018a0b149e681f116ae505423485870d02013438d83a50b29005e0f481f105a20b14012841710760ba41d688cb06b60d641a984d722b203a200ac1e900ae02dc07681ed08f600ec03f80d9019a006c09481188017015c1ff81e90176002c0f680b701da005401d80a700fe2164066401583d207b402b8137007601fc06c801b0199002e5098103002a02dc076857f0015005602b81ed002a01841ff80bb014e110c42c81c721d500560f483ff05a20b1416682d90076490a005c51503da015c8ae832f08f6043a004d3eb00be040a002c00f01d9000e2e4802e8003026c0398d63007a017409b801501261cdc80f8003000a00046b6923b1ac90006002803d00ba01cc0048137002a024c3988081002e0004023917702820924434802100164c746b9400b80ba00f40398009026e005404987310102005c8bb802102ca001402380010492050454085d9121e18ac6b4817b1add002601e800323ee01741aa801500e600046b68d631ae234fc004851102b248d42d186991fe6023c39887cb0e92002c08b8621090213ba004c0011ae2000c6b6803d23ee017400a86c10a22002201ecd6b002e00a400b917500ba00543468d3f01261cdc3aa8095000635b42f68d6480630fe441040298a3a497a010c0031ad9005e010846300ba114c00b402180ba00542298040802f00540018d6d0b4635aa00ac07300020d3c6b84003808e34740398005069e01cc02380bd000600541fc8d67012a42142298017000a279c39b875520ee14bc39480210052463c35e803d08a62ddc69f80311ac2355498787968063114c5bb80730002011c6b984a10856145c4bd83f304061e5c0c382b5015205bc0b6824b27c216cc92e805a8053000c00a83f907290086001801507f2359c887878900c1005e09381370d1a1c9c4c380f4802b000c215851b06ce371c6b3926100c21cdc80f81371ace001422b851520861a5c0ab40038a36)) (q (ReplayFast.packedGroup 4 0x14005809f0a1a172c2168787001e03b4037919d001204ec3d387cb01160f540e4856f09263834321400d800a026c00583ff2691002e001800f01da002c008800d00be038a008c011000a006c04d4013800a026c1ff801124aa0302008c061001b008c005c003001a0012004c003001e03b4399879b24c20964110852f20290016002800f01da00244cc805480130064002c009000a040a004c00902060004001855b085a172c923800707a6003c07680bb1eee0fec50993bb153a1524229845f005a1be401b803900d2327c2d140098012000c00780ed00160044009800107f6284c9dd8061088649342298161002a021c01e80ea802b001c2b88be88027001c1e992b100850046024800707a60044958801e8023001c02483d300020fec509801109ba11b442386bb17ca166c2cc8b4b06022f9a008c0010022146c075401187f6001c2b88bf50c5202ec28d80c880170024000800b002602ec008401380de1454000800701be15c461086290176036a008c00701be15c406d862908822fd2005c00707a6005c2c640098006003c07680ef012e019c083800707a60204004809900023ddc1fd8a1327764ac401b84531e02002c21580b9108e104400980e10262300c086400b8006003c076809727763c040198067020e0fec01b85cf1426) (ReplayFast.packedGroup 2 0x10166004c26e8003000a1e1c003800f01da00248ae800b0236137c5bc86990f95002e00180050f0e0024003800f01da002c8ae811f026e10b42e592470116072425784b1093e41bc11092530d7a0592004c00d000e11b420e80030136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30009 : (runProg 6 (evenMask 217) (s30009,get4 s30009 0) p30009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s30009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z4696 u120 120),Z1018,Z1018⟩,⟨(R Z1868 u108 108),Z5796,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2813,Z6979,Z2813,Z2813⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4162,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1225 u8 8),(R Z5098 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2227 44),Z6134,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2978 121),Z7134,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4328,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z5212 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z6596,Z2427,Z2427⟩,⟨(R u128 Z3247 128),(R (R Z7497 u21 21) u85 85),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u16 Z781 16),Z4532,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1571 27),Z5420,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2632,(R Z6829 u4 4),Z2632,Z2632⟩,⟨Z3577,Z7649,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨(R u37 Z1971 37),(R Z5843 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2857 u120 120),Z7005,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4200,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5129,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6358,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),Z7308,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z668,Z4368,Z668,Z668⟩,⟨Z1503,(R Z5281 u120 120),Z1503,Z1503⟩,⟨(R u121 Z2516 121),(R Z6720 u4 4),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z7529,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4574 u36 36) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1634,Z5478,Z1634,Z1634⟩,⟨Z2660,(R Z6854 u4 4),Z2660,Z2660⟩,⟨Z3639,Z7688,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4084 u36 36),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1140,Z5059,Z1140,Z1140⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R (R Z5977 u4 4) u21 21) u85 85),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u121 Z2930 121),Z7062,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4242,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),Z5158,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),(R (R Z6438 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3178,Z7340,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z703 74),Z4424,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1521,Z5341,Z1521,Z1521⟩,⟨Z2565,(R Z6767 u4 4),Z2565,Z2565⟩,⟨Z3385,(R (R Z7579 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z921,Z4620,Z921,Z921⟩,⟨(R (R Z1735 u36 36) u38 38),Z5579,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2696 u120 120),Z6920,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3745,Z7755,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u85 85),Z5079,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2160,(R Z6024 u4 4),Z2160,Z2160⟩,⟨Z2946,(R (R Z7102 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z503 74),Z4288,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1395 27),Z5185,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6533,Z2389,Z2389⟩,⟨(R u128 Z3199 128),Z7383,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨Z1544,Z5388,Z1544,Z1544⟩,⟨Z2587,(R Z6804 u4 4),Z2587,Z2587⟩,⟨Z3508,(R (R Z7603 u21 21) u85 85),Z3508,Z3508⟩⟩,⟨⟨(R u27 Z954 27),(R Z4660 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R Z5759 u36 36),Z1801,Z1801⟩,⟨Z2771,Z6957,Z2771,Z2771⟩,⟨Z3792,Z7833,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R Z4712 u120 120),Z1026,Z1026⟩,⟨(R u101 Z1894 101),Z5808,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,Z6986,Z2824,Z2824⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4172,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1233 72),Z5103,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2235 44),Z6152,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),Z7141,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4336,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨Z2432,Z6662,Z2432,Z2432⟩,⟨(R u128 Z3293 128),Z7502,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u16 Z789 16),Z4544,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1585 91),Z5445,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,(R Z6835 u4 4),Z2642,Z2642⟩,⟨Z3602,Z7656,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,Z4934,Z1109,Z1109⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5863 u120 120),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2866,Z7023,Z2866,Z2866⟩⟩,⟨⟨(R u72 Z334 72),Z4212,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1329,Z5135,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R (R Z6402 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R (R Z7322 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4382 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1507,Z5296,Z1507,Z1507⟩,⟨(R u121 Z2529 121),(R Z6726 u4 4),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3322,Z7555,Z3322,Z3322⟩⟩,⟨⟨Z896,(R Z4582 u36 36),Z896,Z896⟩,⟨(R u128 Z1647 128),Z5491,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2675,(R Z6872 u4 4),Z2675,Z2675⟩,⟨Z3645,Z7699,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4092,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1144 u85 85),Z5065,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5990 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4252,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1382 91),Z5165,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6454,Z2361,Z2361⟩,⟨(R Z3182 u64 64),Z7349,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z707,Z4444,Z707,Z707⟩,⟨Z1528,Z5366,Z1528,Z1528⟩,⟨Z2573,(R Z6773 u4 4),Z2573,Z2573⟩,⟨Z3441,(R (R Z7585 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨Z926,Z4628,Z926,Z926⟩,⟨(R Z1759 u102 102),(R Z5676 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2703 37),Z6927,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3750,Z7760,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4131,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1202,(R Z5084 u120 120),Z1202,Z1202⟩,⟨(R Z2164 u108 108),Z6058,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2950 57),Z7108,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4298 u120 120),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1400 27),(R Z5189 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨Z3203,Z7388,Z3203,Z3203⟩⟩,⟨⟨Z765,Z4504,Z765,Z765⟩,⟨Z1549,(R Z5399 u120 120),Z1549,Z1549⟩,⟨Z2591,(R (R (R Z6809 u4 4) u21 21) u85 85),Z2591,Z2591⟩,⟨Z3536,(R (R Z7621 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u91 Z971 91),Z4668,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,(R Z5769 u36 36),Z1814,Z1814⟩,⟨(R Z2778 u38 38),(R (R Z6962 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3813,Z7838,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1033,Z4728,Z1033,Z1033⟩,⟨(R u101 Z1898 101),(R Z5813 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2831,Z6992,Z2831,Z2831⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4180,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1244 72),Z5108,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6248,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7160,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4348,Z621,Z621⟩,⟨(R Z1494 u85 85),Z5240,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2439 16),Z6676,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u128 Z3300 128),Z7509,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4556 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1592 91),(R Z5464 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,(R Z6843 u4 4),Z2647,Z2647⟩,⟨Z3615,Z7674,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z5021,Z1113,Z1113⟩,⟨(R u101 Z1995 101),(R Z5869 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7028,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z385 72),Z4222,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u74 Z1347 74),(R Z5144 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2322 101),(R (R Z6410 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R (R Z7328 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z680,Z4398,Z680,Z680⟩,⟨Z1511,(R Z5317 u36 36),Z1511,Z1511⟩,⟨Z2551,(R Z6736 u4 4),Z2551,Z2551⟩,⟨Z3372,(R (R Z7568 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z906,Z4594,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5532 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2682,(R Z6878 u4 4),Z2682,Z2682⟩,⟨Z3661,Z7721,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z5070,Z1148,Z1148⟩,⟨Z2112,(R Z6006 u4 4),Z2112,Z2112⟩,⟨(R u121 Z2938 121),Z7091,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4260,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1387 91),Z5175,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z6476,Z2374,Z2374⟩,⟨(R u128 Z3188 128),Z7357,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z717,(R Z4456 u120 120),Z717,Z717⟩,⟨Z1535,(R Z5377 u36 36),Z1535,Z1535⟩,⟨Z2579,(R (R (R Z6793 u4 4) u21 21) u85 85),Z2579,Z2579⟩,⟨Z3469,(R (R Z7592 u21 21) u85 85),Z3469,Z3469⟩⟩,⟨⟨Z931,Z4640,Z931,Z931⟩,⟨(R Z1763 u102 102),(R Z5703 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2738 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3756,Z7782,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4142,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1208,Z5088,Z1208,Z1208⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨(R u57 Z2954 57),Z7114,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u91 Z1421 91),Z5194,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z6556,Z2406,Z2406⟩,⟨(R Z3232 u64 64),Z7393,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4514 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1554 27),(R Z5404 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,(R (R (R Z6815 u4 4) u21 21) u85 85),Z2600,Z2600⟩,⟨Z3550,(R (R Z7627 u21 21) u85 85),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z980 91),(R Z4678 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R (R Z5775 u36 36) u120 120),Z1848,Z1848⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6968 u21 21) u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3823,Z7849,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z4906,Z1038,Z1038⟩,⟨(R u101 Z1903 101),Z5820,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2853 u120 120),Z6998,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4190,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5112,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),Z6283,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨Z656,Z4358,Z656,Z656⟩,⟨(R Z1499 u85 85),(R Z5269 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u128 Z2464 128),(R Z6713 u4 4),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3309 128),Z7519,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4566 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1606,(R Z5471 u36 36),Z1606,Z1606⟩,⟨Z2652,(R Z6850 u4 4),Z2652,Z2652⟩,⟨Z3632,Z7679,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,Z5033,Z1134,Z1134⟩,⟨(R u101 Z1999 101),(R Z5954 u4 4),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2916 57),(R (R Z7055 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4230,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u74 Z1353 74),(R Z5152 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2342,(R (R Z6428 u21 21) u85 85),Z2342,Z2342⟩,⟨(R u121 Z3150 121),Z7334,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4408 u120 120),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1516,(R Z5330 u36 36),Z1516,Z1516⟩,⟨Z2558,(R Z6742 u4 4),Z2558,Z2558⟩,⟨Z3378,(R (R Z7574 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z913,(R Z4608 u120 120),Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5552,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,Z6890,Z2689,Z2689⟩,⟨Z3670,Z7737,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5074,Z1193,Z1193⟩,⟨(R u44 Z2131 44),(R Z6014 u4 4),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2942 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4276 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1391 91),Z5181,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2380 u102 102),Z6494,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u128 Z3195 128),Z7364,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u16 Z728 16),Z4472,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1540,Z5383,Z1540,Z1540⟩,⟨Z2583,(R Z6797 u4 4),Z2583,Z2583⟩,⟨Z3488,(R (R Z7599 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z935,Z4650,Z935,Z935⟩,⟨(R Z1788 u36 36),(R (R Z5713 u36 36) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,Z6953,Z2755,Z2755⟩,⟨Z3784,Z7788,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4152 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1216,Z5093,Z1216,Z1216⟩,⟨(R Z2221 u108 108),(R (R Z6118 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2974 121),Z7128,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4318,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),Z5202,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6564,Z2415,Z2415⟩,⟨(R u128 Z3239 128),(R (R Z7491 u21 21) u85 85),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4524,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z5410,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2623,(R Z6824 u4 4),Z2623,Z2623⟩,⟨Z3566,Z7643,Z3566,Z3566⟩⟩,⟨⟨Z1002,Z4686,Z1002,Z1002⟩,⟨(R u104 Z1856 104),(R (R Z5783 u36 36) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6973,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z5799,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2815,Z6980,Z2815,Z2815⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4164,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1227 u8 8),Z5099,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2229 44),Z6136,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),Z7135,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4330 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5214,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,Z6654,Z2429,Z2429⟩,⟨Z3251,(R (R Z7498 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z783 16),Z4536,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1572 27),(R Z5421 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2633,(R Z6830 u4 4),Z2633,Z2633⟩,⟨Z3589,Z7650,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,Z4929,Z1106,Z1106⟩,⟨(R u37 Z1972 37),(R Z5853 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,Z7006,Z2858,Z2858⟩⟩,⟨⟨(R Z324 u8 8),Z4202,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5131,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6362,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z7317,Z3105,Z3105⟩⟩,⟨⟨Z669,Z4372,Z669,Z669⟩,⟨Z1504,Z5283,Z1504,Z1504⟩,⟨(R u121 Z2519 121),(R Z6721 u4 4),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z7533,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4576 u36 36) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u128 Z1636 128),Z5479,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2662,(R Z6869 u4 4),Z2662,Z2662⟩,⟨Z3641,Z7691,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z5061,Z1141,Z1141⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R (R Z5978 u4 4) u21 21) u85 85),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2931 121),Z7064,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4246,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),Z5159,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R Z6440 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3179 u64 64),Z7341,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u74 Z704 74),Z4428,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1524,Z5354,Z1524,Z1524⟩,⟨Z2568,(R Z6768 u4 4),Z2568,Z2568⟩,⟨Z3386,(R (R Z7582 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z922,Z4622,Z922,Z922⟩,⟨(R Z1737 u38 38),Z5584,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2698 u120 120),Z6921,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3746,Z7756,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z5081,Z1199,Z1199⟩,⟨(R u74 Z2161 74),(R (R Z6050 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2947 57),(R (R Z7103 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4290,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1397 27),Z5186,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z6534,Z2392,Z2392⟩,⟨(R u128 Z3200 128),Z7384,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z761,Z4490,Z761,Z761⟩,⟨Z1545,Z5389,Z1545,Z1545⟩,⟨Z2588,(R (R (R Z6806 u4 4) u21 21) u85 85),Z2588,Z2588⟩,⟨Z3510,(R (R Z7618 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u91 Z964 91),Z4662,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,(R Z5763 u36 36),Z1811,Z1811⟩,⟨(R Z2774 u38 38),(R (R Z6959 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3799,Z7834,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1028,(R Z4716 u120 120),Z1028,Z1028⟩,⟨(R u101 Z1895 101),Z5809,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2827,Z6988,Z2827,Z2827⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4174 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1235 72),Z5104,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2236 44),Z6154,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7142,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4342,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1473 u21 21),(R Z5225 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2433,Z6666,Z2433,Z2433⟩,⟨(R u128 Z3294 128),Z7503,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u16 Z790 16),Z4546,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,(R Z6837 u4 4),Z2644,Z2644⟩,⟨Z3603,Z7657,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z4952,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5864 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2872,Z7024,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z335 72),(R Z4214 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1330 u10 10),Z5136,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),(R (R Z6404 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R (R Z7323 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4384 u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1508,Z5305,Z1508,Z1508⟩,⟨(R u121 Z2532 121),(R Z6728 u4 4),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩,⟨⟨Z898,(R Z4584 u36 36),Z898,Z898⟩,⟨(R u128 Z1650 128),Z5492,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2676,(R Z6874 u4 4),Z2676,Z2676⟩,⟨Z3647,Z7703,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u85 85),Z5066,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5992 u4 4),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z7083,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4254,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1383 91),Z5171,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6456,Z2367,Z2367⟩,⟨(R Z3184 u64 64),Z7351,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u74 Z714 74),Z4446,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1529,(R Z5374 u36 36),Z1529,Z1529⟩,⟨Z2574,(R Z6774 u4 4),Z2574,Z2574⟩,⟨Z3443,(R (R Z7586 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨Z927,Z4632,Z927,Z927⟩,⟨(R Z1760 u102 102),Z5677,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2729 101),Z6928,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3752,Z7761,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,⟨Z1203,Z5085,Z1203,Z1203⟩,⟨Z2170,Z6066,Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7109,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4299 u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1401 27),Z5190,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z6551,Z2403,Z2403⟩,⟨Z3204,Z7389,Z3204,Z3204⟩⟩,⟨⟨Z766,Z4506,Z766,Z766⟩,⟨Z1551,Z5400,Z1551,Z1551⟩,⟨Z2592,(R (R (R Z6812 u4 4) u21 21) u85 85),Z2592,Z2592⟩,⟨Z3543,(R (R Z7623 u21 21) u85 85),Z3543,Z3543⟩⟩,⟨⟨(R u91 Z973 91),Z4672,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,(R (R Z5770 u36 36) u120 120),Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R (R Z6965 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3816,Z7840,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z4730,Z1035,Z1035⟩,⟨(R u101 Z1899 101),Z5814,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2832,Z6995,Z2832,Z2832⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4182,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1249 u120 120),Z5109,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,Z6250,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7161,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z639,Z4352,Z639,Z639⟩,⟨(R Z1495 u85 85),(R Z5258 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6678,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨(R u128 Z3302 128),Z7510,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4560 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1596 91),(R Z5466 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,(R Z6844 u4 4),Z2648,Z2648⟩,⟨Z3616,Z7675,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5022,Z1114,Z1114⟩,⟨(R u101 Z1996 101),(R Z5871 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7029,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4224,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u74 Z1350 74),(R Z5148 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2325,(R (R Z6412 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R (R Z7329 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z681,Z4400,Z681,Z681⟩,⟨Z1512,Z5318,Z1512,Z1512⟩,⟨Z2553,(R Z6737 u4 4),Z2553,Z2553⟩,⟨Z3373,(R (R Z7569 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨Z908,Z4596,Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5533,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2683,(R Z6879 u4 4),Z2683,Z2683⟩,⟨Z3663,Z7728,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,Z5071,Z1158,Z1158⟩,⟨Z2117,(R Z6007 u4 4),Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7092,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4264,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1388 91),Z5177,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2376 u102 102),Z6480,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3192,Z7358,Z3192,Z3192⟩⟩,⟨⟨(R Z721 u80 80),Z4460,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1537,(R (R Z5378 u36 36) u120 120),Z1537,Z1537⟩,⟨Z2580,(R Z6794 u4 4),Z2580,Z2580⟩,⟨Z3470,(R (R Z7593 u21 21) u85 85),Z3470,Z3470⟩⟩,⟨⟨Z932,Z4642,Z932,Z932⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u101 Z2740 101),Z6948,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3757,Z7784,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z181,Z4144,Z181,Z181⟩,⟨Z1210,Z5090,Z1210,Z1210⟩,⟨(R Z2217 u108 108),Z6096,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2955 57),Z7115,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4312,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z5195,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,Z6558,Z2407,Z2407⟩,⟨(R Z3233 u64 64),Z7395,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4516 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1558 27),Z5405,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,(R (R (R Z6816 u4 4) u21 21) u85 85),Z2616,Z2616⟩,⟨Z3551,(R (R Z7630 u21 21) u85 85),Z3551,Z3551⟩⟩,⟨⟨(R u91 Z982 91),(R Z4680 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1850 104),(R Z5776 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6969 u21 21) u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z4910,Z1039,Z1039⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5828 u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2854 u120 120),Z6999,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z300,Z4192,Z300,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5113,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6286,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u64 64),Z7167,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,Z4360,Z660,Z660⟩,⟨Z1500,(R Z5270 u36 36),Z1500,Z1500⟩,⟨(R u128 (R u104 Z2469 104) 128),(R Z6715 u4 4),(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z7522,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨Z830,(R Z4568 u36 36),Z830,Z830⟩,⟨(R u16 Z1618 16),Z5474,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2654,(R Z6851 u4 4),Z2654,Z2654⟩,⟨Z3633,Z7680,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4078,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1136,Z5039,Z1136,Z1136⟩,⟨(R u101 Z2000 101),(R Z5958 u4 4),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2923 57),Z7056,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4232,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1355,(R (R Z5153 u36 36) u120 120),Z1355,Z1355⟩,⟨Z2345,(R (R Z6429 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3155,Z7337,Z3155,Z3155⟩⟩,⟨⟨Z691,Z4412,Z691,Z691⟩,⟨Z1518,Z5331,Z1518,Z1518⟩,⟨Z2560,(R Z6746 u4 4),Z2560,Z2560⟩,⟨Z3380,(R (R Z7575 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z914,Z4612,Z914,Z914⟩,⟨Z1712,(R Z5555 u120 120),Z1712,Z1712⟩,⟨Z2693,Z6896,Z2693,Z2693⟩,⟨Z3727,Z7738,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),Z5076,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2148,(R Z6016 u4 4),Z2148,Z2148⟩,⟨(R u121 Z2943 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z499 74),Z4280,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1392 91),Z5182,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2381 u102 102),Z6496,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u128 Z3196 128),Z7366,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4476 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1541,Z5385,Z1541,Z1541⟩,⟨Z2584,(R Z6800 u4 4),Z2584,Z2584⟩,⟨Z3489,(R (R Z7600 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z936,Z4652,Z936,Z936⟩,⟨Z1791,(R Z5721 u120 120),Z1791,Z1791⟩,⟨Z2764,Z6954,Z2764,Z2764⟩,⟨Z3786,Z7789,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4154,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1219,Z5095,Z1219,Z1219⟩,⟨Z2222,(R (R Z6120 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u121 Z2975 121),Z7131,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5204 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,Z6577,Z2417,Z2417⟩,⟨(R u128 Z3240 128),(R (R Z7492 u21 21) u85 85),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z776,Z4526,Z776,Z776⟩,⟨(R u27 Z1565 27),(R Z5412 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,(R Z6825 u4 4),Z2626,Z2626⟩,⟨Z3570,Z7646,Z3570,Z3570⟩⟩,⟨⟨Z1011,Z4688,Z1011,Z1011⟩,⟨(R u104 Z1857 104),(R (R Z5784 u36 36) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z4704,Z1022,Z1022⟩,⟨(R u37 Z1885 37),Z5805,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,Z6982,Z2817,Z2817⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4166,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1230 72),Z5100,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2230 44),Z6146,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2980 121),Z7139,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,(R Z4332 u36 36),Z565,Z565⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2430,Z6658,Z2430,Z2430⟩,⟨Z3263,(R (R Z7499 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z784 16),(R Z4540 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),Z5424,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,(R Z6833 u4 4),Z2639,Z2639⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z4930,Z1107,Z1107⟩,⟨(R u37 Z1973 37),Z5854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2860,Z7007,Z2860,Z2860⟩⟩,⟨⟨(R u72 Z331 72),Z4206,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5132,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6364,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R (R Z7320 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,Z4376,Z670,Z670⟩,⟨Z1505,Z5285,Z1505,Z1505⟩,⟨(R u121 Z2523 121),(R Z6722 u4 4),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3317,Z7534,Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4578 u36 36),Z883,Z883⟩,⟨(R u128 Z1641 128),Z5480,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2665,(R Z6870 u4 4),Z2665,Z2665⟩,⟨Z3642,Z7693,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u85 85),Z5062,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u57 Z2067 57),(R (R (R Z5980 u4 4) u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),Z7065,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4248,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),Z5162,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R (R Z6441 u21 21) u85 85),Z2356,Z2356⟩,⟨(R Z3180 u64 64),Z7343,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z705,(R Z4432 u36 36),Z705,Z705⟩,⟨Z1526,Z5361,Z1526,Z1526⟩,⟨Z2570,(R Z6769 u4 4),Z2570,Z2570⟩,⟨Z3388,(R (R Z7583 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z924,Z4624,Z924,Z924⟩,⟨Z1752,Z5586,Z1752,Z1752⟩,⟨(R Z2699 u120 120),Z6923,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3747,Z7757,Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,⟨(R Z1200 u85 85),Z5082,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2162 74),(R (R Z6052 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2948 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4292,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1398 27),(R Z5187 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2395,Z6536,Z2395,Z2395⟩,⟨Z3201,Z7385,Z3201,Z3201⟩⟩,⟨⟨Z763,Z4496,Z763,Z763⟩,⟨Z1546,Z5390,Z1546,Z1546⟩,⟨Z2589,(R (R (R Z6807 u4 4) u21 21) u85 85),Z2589,Z2589⟩,⟨Z3512,(R (R Z7619 u21 21) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z967 91),Z4664,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,(R (R Z5764 u36 36) u120 120),Z1812,Z1812⟩,⟨(R Z2776 u38 38),(R (R Z6960 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3810,Z7835,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,(R Z4720 u120 120),Z1029,Z1029⟩,⟨(R u101 Z1896 101),(R Z5811 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2829,Z6989,Z2829,Z2829⟩⟩,⟨⟨Z247,(R Z4176 u120 120),Z247,Z247⟩,⟨(R u72 Z1239 72),Z5106,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2239 44),Z6156,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7143,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4344,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1476,(R Z5231 u120 120),Z1476,Z1476⟩,⟨Z2435,Z6668,Z2435,Z2435⟩,⟨(R u128 Z3296 128),Z7506,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u16 Z793 16),Z4548,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),Z5456,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,(R Z6839 u4 4),Z2645,Z2645⟩,⟨Z3613,Z7658,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R Z4975 u120 120),Z1111,Z1111⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5866,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7025,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z352,(R Z4216 u36 36),Z352,Z352⟩,⟨(R Z1331 u10 10),Z5137,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),(R (R Z6405 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),(R (R Z7326 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4392,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1509,(R Z5308 u120 120),Z1509,Z1509⟩,⟨Z2537,(R Z6729 u4 4),Z2537,Z2537⟩,⟨Z3339,Z7559,Z3339,Z3339⟩⟩,⟨⟨Z901,(R Z4588 u36 36),Z901,Z901⟩,⟨(R Z1653 u80 80),Z5508,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2677,(R Z6875 u4 4),Z2677,Z2677⟩,⟨Z3649,Z7719,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,⟨(R Z1146 u85 85),Z5067,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2106 121),(R Z5994 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z7085,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4256,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1384 91),Z5172,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z6460,Z2368,Z2368⟩,⟨(R u128 Z3186 128),Z7353,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u74 Z715 74),Z4448,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1531,(R Z5375 u36 36),Z1531,Z1531⟩,⟨Z2577,(R Z6776 u4 4),Z2577,Z2577⟩,⟨Z3446,(R (R Z7588 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z929,(R Z4636 u120 120),Z929,Z929⟩,⟨(R Z1761 u102 102),Z5678,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2732 101),Z6929,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3753,Z7763,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z176,Z4136,Z176,Z176⟩,⟨Z1205,Z5086,Z1205,Z1205⟩,⟨(R u44 Z2175 44),Z6086,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),Z7112,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4300 u120 120),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1403 27),Z5191,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z6552,Z2404,Z2404⟩,⟨Z3209,Z7390,Z3209,Z3209⟩⟩,⟨⟨Z768,Z4508,Z768,Z768⟩,⟨Z1552,Z5401,Z1552,Z1552⟩,⟨Z2593,(R (R (R Z6813 u4 4) u21 21) u85 85),Z2593,Z2593⟩,⟨Z3545,(R (R Z7624 u21 21) u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u91 Z977 91),Z4674,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1845 104),(R Z5772 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2784,(R (R Z6966 u21 21) u85 85),Z2784,Z2784⟩,⟨Z3817,Z7843,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z4732,Z1036,Z1036⟩,⟨(R u101 Z1901 101),Z5815,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,Z6996,Z2843,Z2843⟩⟩,⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨(R u37 Z2278 37),Z6274,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7163,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z640,(R Z4354 u120 120),Z640,Z640⟩,⟨Z1496,Z5261,Z1496,Z1496⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6684,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨(R u128 Z3303 128),Z7512,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4562 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1597 91),(R Z5467 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R Z6845 u4 4),Z2649,Z2649⟩,⟨Z3619,Z7676,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z5026,Z1115,Z1115⟩,⟨(R u101 Z1997 101),Z5872,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7031,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4226,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1351,(R Z5150 u36 36),Z1351,Z1351⟩,⟨Z2329,(R (R Z6413 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4404,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1513,Z5320,Z1513,Z1513⟩,⟨Z2554,(R Z6738 u4 4),Z2554,Z2554⟩,⟨Z3375,(R (R Z7572 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z910,Z4598,Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5535,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,(R (R Z6888 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3665,Z7735,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u21 21),Z5072,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2119 44),(R Z6008 u4 4),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2940 121),Z7093,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4268,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1389 91),(R Z5179 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2377 u102 102),Z6484,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3193,Z7359,Z3193,Z3193⟩⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨Z1538,(R Z5379 u36 36),Z1538,Z1538⟩,⟨Z2581,(R Z6795 u4 4),Z2581,Z2581⟩,⟨Z3472,(R (R Z7594 u21 21) u85 85),Z3472,Z3472⟩⟩,⟨⟨Z933,Z4644,Z933,Z933⟩,⟨(R Z1786 u36 36),Z5707,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2748 u85 85),Z6949,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3778,Z7785,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,⟨Z1212,Z5091,Z1212,Z1212⟩,⟨(R Z2219 u108 108),Z6106,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2956 57),Z7116,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4314,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z5197,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,Z6560,Z2409,Z2409⟩,⟨(R Z3234 u64 64),(R (R Z7489 u21 21) u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1559 27),(R Z5408 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,(R Z6819 u4 4),Z2618,Z2618⟩,⟨Z3563,Z7633,Z3563,Z3563⟩⟩,⟨⟨Z985,Z4682,Z985,Z985⟩,⟨(R u104 Z1851 104),(R (R Z5779 u36 36) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6971,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1040,Z4914,Z1040,Z1040⟩,⟨(R u37 Z1969 37),Z5837,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2855 u120 120),Z7003,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4194,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5114,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6349 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u128 Z3089 128),Z7168,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z665,Z4362,Z665,Z665⟩,⟨Z1501,(R (R Z5273 u36 36) u120 120),Z1501,Z1501⟩,⟨(R u128 (R u104 Z2475 104) 128),(R (R (R Z6718 u4 4) u21 21) u85 85),(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7526,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4570 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1620 16),Z5475,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2656,(R Z6852 u4 4),Z2656,Z2656⟩,⟨Z3635,Z7683,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5057,Z1138,Z1138⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5966 u4 4),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u57 Z2925 57),Z7058,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4238 u120 120),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u27 Z1368 27),(R Z5154 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2348,(R (R Z6433 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩,⟨⟨(R Z696 u10 10),Z4416,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1519,Z5333,Z1519,Z1519⟩,⟨Z2562,(R Z6765 u4 4),Z2562,Z2562⟩,⟨Z3382,(R (R Z7576 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z918,Z4614,Z918,Z918⟩,⟨(R (R Z1733 u36 36) u38 38),Z5556,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z6898,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3742,Z7739,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),Z5077,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2150 74),(R Z6018 u4 4),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2944 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4284,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1393 91),(R Z5183 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6510,Z2382,Z2382⟩,⟨(R u128 Z3197 128),Z7367,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u16 Z733 16),Z4480,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1542,(R Z5386 u120 120),Z1542,Z1542⟩,⟨Z2585,(R Z6801 u4 4),Z2585,Z2585⟩,⟨Z3491,(R (R Z7601 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u27 Z941 27),Z4656,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1797,(R Z5754 u36 36),Z1797,Z1797⟩,⟨Z2766,Z6955,Z2766,Z2766⟩,⟨Z3787,Z7792,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,⟨(R Z1222 u8 8),Z5096,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2224 44),Z6124,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2976 121),Z7132,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4322,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z5208,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,Z6578,Z2418,Z2418⟩,⟨(R u128 Z3245 128),(R (R Z7495 u21 21) u85 85),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4528,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),(R Z5413 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,(R Z6826 u4 4),Z2627,Z2627⟩,⟨Z3572,Z7647,Z3572,Z3572⟩⟩,⟨⟨(R Z1014 u4 4),Z4690,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1860,Z5789,Z1860,Z1860⟩,⟨Z2808,Z6977,Z2808,Z2808⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5807 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2819,Z6983,Z2819,Z2819⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4168,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1232,Z5101,Z1232,Z1232⟩,⟨(R u44 Z2233 44),Z6150,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),Z7140,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4334,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1469 u21 21),Z5216,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2431,Z6660,Z2431,Z2431⟩,⟨(R u128 Z3291 128),Z7501,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u16 Z787 16),Z4542,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),(R Z5427 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2641,(R Z6834 u4 4),Z2641,Z2641⟩,⟨Z3596,Z7655,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z4933 u120 120),Z1108,Z1108⟩,⟨(R u37 Z1974 37),(R Z5857 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,Z7022,Z2863,Z2863⟩⟩,⟨⟨(R u72 Z332 72),Z4210,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1307,(R Z5134 u120 120),Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R (R Z6401 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R (R Z7321 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,Z4380,Z671,Z671⟩,⟨Z1506,(R Z5294 u120 120),Z1506,Z1506⟩,⟨(R u121 Z2525 121),(R Z6725 u4 4),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3321,Z7552,Z3321,Z3321⟩⟩,⟨⟨Z894,(R Z4580 u36 36),Z894,Z894⟩,⟨(R u128 Z1645 128),Z5488,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2670 u36 36),(R Z6871 u4 4),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,Z7695,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4090,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1143 u85 85),(R Z5063 u36 36),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5988 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7066,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4250,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z5163,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6444 u21 21) u85 85),Z2358,Z2358⟩,⟨(R Z3181 u64 64),Z7347,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨Z1527,Z5364,Z1527,Z1527⟩,⟨Z2571,(R Z6770 u4 4),Z2571,Z2571⟩,⟨Z3390,(R (R Z7584 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨Z925,Z4626,Z925,Z925⟩,⟨Z1754,(R Z5670 u36 36),Z1754,Z1754⟩,⟨Z2700,Z6926,Z2700,Z2700⟩,⟨Z3749,Z7759,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4130,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨(R u74 Z2163 74),Z6056,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2949 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4296,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1399 27),(R Z5188 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,Z6549,Z2398,Z2398⟩,⟨Z3202,Z7386,Z3202,Z3202⟩⟩,⟨⟨Z764,(R Z4500 u120 120),Z764,Z764⟩,⟨Z1548,Z5394,Z1548,Z1548⟩,⟨Z2590,(R (R (R Z6808 u4 4) u21 21) u85 85),Z2590,Z2590⟩,⟨Z3515,(R (R Z7620 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u91 Z970 91),Z4666,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,(R Z5765 u36 36),Z1813,Z1813⟩,⟨(R Z2777 u38 38),(R (R Z6961 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3811,Z7837,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1031,Z4724,Z1031,Z1031⟩,⟨(R u101 Z1897 101),(R Z5812 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2830,Z6990,Z2830,Z2830⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4178,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1241 72),Z5107,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2242 44),(R (R Z6241 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7159,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,Z4346,Z618,Z618⟩,⟨Z1483,Z5233,Z1483,Z1483⟩,⟨(R u44 Z2436 44),Z6674,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3297 128),Z7507,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u16 Z796 16),Z4552,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),Z5457,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,(R Z6842 u4 4),Z2646,Z2646⟩,⟨Z3614,Z7673,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,Z5005,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5868,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2881 u64 64),Z7027,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4218,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u74 Z1345 74),Z5141,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2320 101),(R (R Z6406 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R (R Z7327 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z679,Z4396,Z679,Z679⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,⟨Z2541,(R (R (R Z6735 u4 4) u21 21) u85 85),Z2541,Z2541⟩,⟨Z3341,(R (R Z7567 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z904,Z4592,Z904,Z904⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5530,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2681,(R Z6876 u4 4),Z2681,Z2681⟩,⟨Z3651,Z7720,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1147,(R Z5069 u120 120),Z1147,Z1147⟩,⟨(R u121 Z2109 121),(R Z6005 u4 4),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),Z7086,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4258,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1385 91),(R Z5174 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z6472,Z2371,Z2371⟩,⟨(R u128 Z3187 128),Z7356,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R u74 Z716 74),Z4452,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1533,(R Z5376 u36 36),Z1533,Z1533⟩,⟨Z2578,(R Z6777 u4 4),Z2578,Z2578⟩,⟨Z3454,(R (R Z7591 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z930,Z4638,Z930,Z930⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨(R u101 Z2734 101),Z6930,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3754,Z7766,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4140,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1206,Z5087,Z1206,Z1206⟩,⟨Z2207,Z6092,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7113,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4304,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1404 27),Z5192,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2405,Z6554,Z2405,Z2405⟩,⟨Z3211,Z7392,Z3211,Z3211⟩⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2594,(R (R (R Z6814 u4 4) u21 21) u85 85),Z2594,Z2594⟩,⟨Z3546,(R (R Z7625 u21 21) u85 85),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z979 91),Z4676,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,(R Z5774 u36 36),Z1847,Z1847⟩,⟨Z2797,(R (R Z6967 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3820,Z7846,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z4904,Z1037,Z1037⟩,⟨(R u101 Z1902 101),Z5816,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,Z6997,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z287 72),Z4188,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5111 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),Z6281,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7164,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z642,(R Z4356 u120 120),Z642,Z642⟩,⟨(R Z1498 u85 85),(R Z5264 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u104 Z2463 104),Z6696,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u128 Z3306 128),Z7516,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4564 u36 36),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1598 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,(R Z6846 u4 4),Z2651,Z2651⟩,⟨Z3620,Z7678,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,Z5029,Z1132,Z1132⟩,⟨(R u101 Z1998 101),(R (R Z5902 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2915 57),Z7034,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4228,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u74 Z1352 74),(R Z5151 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2341,(R (R Z6425 u21 21) u85 85),Z2341,Z2341⟩,⟨(R u121 Z3149 121),Z7333,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4406 u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1515,(R Z5323 u120 120),Z1515,Z1515⟩,⟨Z2557,(R Z6739 u4 4),Z2557,Z2557⟩,⟨Z3376,(R (R Z7573 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z911,Z4600,Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5547 u36 36) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,Z6889,Z2688,Z2688⟩,⟨Z3666,Z7736,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z5073,Z1183,Z1183⟩,⟨(R u44 Z2128 44),(R Z6010 u4 4),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2941 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4272,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1390 91),Z5180,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2379 u102 102),Z6488,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3194,Z7360,Z3194,Z3194⟩⟩,⟨⟨(R u16 Z726 16),Z4468,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1539,Z5382,Z1539,Z1539⟩,⟨Z2582,(R Z6796 u4 4),Z2582,Z2582⟩,⟨Z3475,(R (R Z7595 u21 21) u85 85),Z3475,Z3475⟩⟩,⟨⟨Z934,Z4648,Z934,Z934⟩,⟨(R Z1787 u36 36),(R Z5710 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z6950,Z2753,Z2753⟩,⟨Z3780,Z7787,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4150 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1214,(R Z5092 u36 36),Z1214,Z1214⟩,⟨(R Z2220 u108 108),(R (R Z6117 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2973 121),Z7124,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4316,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z5201,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6562,Z2414,Z2414⟩,⟨(R Z3236 u64 64),(R (R Z7490 u21 21) u85 85),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4522,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),Z5409,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,(R Z6823 u4 4),Z2621,Z2621⟩,⟨Z3564,Z7640,Z3564,Z3564⟩⟩,⟨⟨Z989,Z4684,Z989,Z989⟩,⟨Z1854,(R Z5780 u36 36),Z1854,Z1854⟩,⟨(R Z2804 u102 102),Z6972,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨(R u37 Z1970 37),Z5841,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2856 u120 120),Z7004,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4198,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2296 37),(R (R Z6350 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u128 Z3096 128),Z7170,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z666,Z4364,Z666,Z666⟩,⟨Z1502,(R Z5274 u36 36),Z1502,Z1502⟩,⟨(R u57 Z2490 57),(R Z6719 u4 4),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7528,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4572 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1628 u64 64),Z5476,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2658,(R Z6853 u4 4),Z2658,Z2658⟩,⟨Z3637,Z7685,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4082 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z5058,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5974 u4 4),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u57 Z2929 57),Z7059,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z406,(R Z4240 u120 120),Z406,Z406⟩,⟨(R u27 Z1377 27),(R Z5155 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),(R (R Z6436 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3176,Z7339,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z702 74),Z4420,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,Z5338,Z1520,Z1520⟩,⟨Z2563,(R (R (R Z6766 u4 4) u21 21) u85 85),Z2563,Z2563⟩,⟨Z3384,(R (R Z7578 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z920,Z4616,Z920,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5568 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2695 u120 120),(R (R Z6919 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3743,Z7754,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),(R Z5078 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u74 Z2152 74),(R Z6022 u4 4),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2945 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4286,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1394,Z5184,Z1394,Z1394⟩,⟨Z2388,Z6518,Z2388,Z2388⟩,⟨(R u128 Z3198 128),Z7368,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z737,Z4484,Z737,Z737⟩,⟨Z1543,Z5387,Z1543,Z1543⟩,⟨Z2586,(R Z6803 u4 4),Z2586,Z2586⟩,⟨Z3495,(R (R Z7602 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u27 Z945 27),(R Z4658 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R Z5757 u36 36) u120 120),Z1799,Z1799⟩,⟨Z2768,Z6956,Z2768,Z2768⟩,⟨Z3789,Z7794,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z191,Z4160,Z191,Z191⟩,⟨(R Z1224 u8 8),Z5097,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2226 44),Z6130,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2977 121),Z7133,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4324,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z5211,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z6579,Z2420,Z2420⟩,⟨(R u128 Z3246 128),(R (R Z7496 u21 21) u85 85),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4530,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1570 27),Z5417,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2630,(R Z6827 u4 4),Z2630,Z2630⟩,⟨Z3574,Z7648,Z3574,Z3574⟩⟩,⟨⟨Z1016,Z4692,Z1016,Z1016⟩,⟨(R u104 Z1863 104),Z5793,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2811,Z6978,Z2811,Z2811⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30009 ok30009)
