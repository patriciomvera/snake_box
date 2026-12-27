import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 12684992653) (lf 16912613500) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 129751499767816) (lf 5436465223) (lf 5436465223)) (lf 1144045712696983726)) (node (node (lf 1206988891270258692) (lf 13087473688) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 93696104730989123072213014) (lf 13423067166) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 8781713105571002810380) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8523833435)) (node (node (lf 10404224882845128286226) (lf 1008911878976176192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661785629) (lf 138553498501216) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 140752253354076) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 1368103) (lf 954848892573876252) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 16577790056) (lf 581699) (lf 581699)) (node (lf 9076843046387410583718) (lf 999920069864292432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580942) (lf 8781541966586139164680) (lf 184724396580942) (lf 184724396580942)) (lf 2056419)) (node (node (lf 96766755176584) (lf 13087506460) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515577) (lf 900822191598682156) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8560181047596826542106) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 51129237069837) (lf 1035944475614822484) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 846775145363636232) (lf 139101174472877) (lf 139101174472877)) (node (lf 17181712604) (lf 8707746005082144538672) (lf 17181712604) (lf 17181712604)) (lf 141304358772929)) (node (node (lf 57727112241161) (lf 810742500590780460) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027664488512300269574) (lf 1044938474622779443) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 128108608430249) (lf 3473719))) (node (node (node (lf 11208302727) (lf 83572548526104) (lf 11208302727) (lf 11208302727)) (node (lf 97318524526737) (lf 9297933718055750565916) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433477) (lf 122055186694156) (lf 7852433477) (lf 7852433477)) (lf 16712114405)) (node (node (lf 14295670937) (lf 1135014319756378152) (lf 14295670937) (lf 14295670937)) (node (lf 16711622825) (lf 123157382692916) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 12617121852) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653533)) (node (node (lf 990895282651873420) (lf 1144037459983581280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341883) (lf 10335182874) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777348) (lf 8117459212916736180292) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3178761)) (node (node (lf 15637881001) (lf 1135006071808557108) (lf 15637881001) (lf 15637881001)) (node (lf 127556839325892) (lf 135804450734160) (lf 127556839325892) (lf 127556839325892)) (lf 16846266603) (lf 3211591))) (node (node (node (lf 110512261111943) (lf 116557897359444) (lf 110512261111943) (lf 110512261111943)) (node (lf 417811) (lf 116558702215196) (lf 417811) (lf 417811)) (node (lf 1108007568553951430) (lf 891789697402585100) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023639)) (node (node (lf 14429642899) (lf 878307492533633076) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 15034024032) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451415) (lf 120959567364166) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634616894)) (node (node (lf 1859747) (lf 1144050654123114616) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705601592) (lf 16577495108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074085041039229124) (lf 990900775847329862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391763)) (node (node (lf 4094042157) (lf 125357748519012) (lf 4094042157) (lf 4094042157)) (node (lf 1695939) (lf 8707493781512778776584) (lf 1695939) (lf 1695939)) (lf 130307497500845) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 1062952877965025420) (lf 1144052853481914492) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 7305703361494888349704) (lf 6375989319) (lf 6375989319)) (lf 9372022478413690945710)) (node (node (lf 918828891648401546) (lf 774704907143184412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515671) (lf 13423149096) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 108861986488346) (lf 8255152219) (lf 8255152219)) (lf 16980599003)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 95509714830349899919622172) (lf 136354877866086) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510338129) (lf 140752387571806) (lf 6510338129) (lf 6510338129)) (lf 70926889590881)) (node (node (lf 11342766243) (lf 1035913685866692636) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 16577822828) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 1062971565098647632) (lf 66527500755045) (lf 66527500755045)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 130853696299174) (lf 7822176177757792567324) (lf 130853696299174) (lf 130853696299174)) (node (lf 6107603027) (lf 8707854069482969071624) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 1728659) (lf 1135014318951071772) (lf 1728659) (lf 1728659)) (node (lf 4362543145) (lf 9298023798844391161900) (lf 4362543145) (lf 4362543145)) (node (lf 53332555817045) (lf 103365904662576) (lf 53332555817045) (lf 53332555817045)) (lf 68726792364093)) (node (node (lf 1279072873654468620) (lf 1008923977362178134) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 139100905971869) (lf 1112510063367127048) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 990888681219424304) (lf 15772475619) (lf 15772475619)) (lf 141303956119745)) (node (node (lf 10920940892388331929608) (lf 963864887921655852) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 127008023060679) (lf 107764152664132) (lf 127008023060679) (lf 127008023060679)) (lf 136904835670185) (lf 3350935))) (node (node (node (lf 891803995751907463) (lf 94567664803884) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 106114751766697) (lf 9297942725255005323292) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206597) (lf 140746884644876) (lf 134705007206597) (lf 134705007206597)) (lf 16980549845)) (node (node (lf 116560313385106) (lf 878304193461829676) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094124059) (lf 9298167921729048674362) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 129754989428796) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527037)) (node (node (lf 6375596059) (lf 15302418532) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 882803943590625306) (lf 12953575599) (lf 12953575599)) (node (lf 15906676963) (lf 8781541999571487998020) (lf 15906676963) (lf 15906676963)) (lf 3178765)) (node (node (lf 128104984289417) (lf 12483428410) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839309448) (lf 140754065293392) (lf 127556839309448) (lf 127556839309448)) (lf 68726792478821) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 123158389719136) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466515) (lf 9371954881531346681884) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 8781541968785162420236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956283625)) (node (node (lf 7895918115861830975622) (lf 1135014320561684532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 15302459492) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 130855172161606) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 12148121763) (lf 864774701003046936) (lf 12148121763) (lf 12148121763)) (node (lf 106115557171377) (lf 1466448) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 1071965570347958342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293467)) (node (node (lf 7315365933) (lf 139651399680126) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 8117261021547782684680) (lf 1794243) (lf 1794243)) (lf 1067481769849749676) (lf 3342685)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 401455) (lf 7896161310237346398232) (lf 401455) (lf 401455)) (node (lf 778319) (lf 7305757404690416893960) (lf 778319) (lf 778319)) (lf 2023669)) (node (node (lf 148439304617990) (lf 109964250284060) (lf 148439304617990) (lf 148439304617990)) (node (lf 1466519) (lf 126455112319016) (lf 1466519) (lf 1466519)) (node (lf 8255135771) (lf 127553684439066) (lf 8255135771) (lf 8255135771)) (lf 16846250171)) (node (node (lf 120409073901723) (lf 1144019867797536832) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665325) (lf 630578718045208584) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838173) (lf 130857722298476) (lf 8657838173) (lf 8657838173)) (lf 14167680482238421467232)) (node (node (lf 11745419427) (lf 1144000076923781148) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259480481796) (lf 16577839214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 9445732885811436437596) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 9150341751067296202780) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 7305604284502109274124) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 10537345171) (lf 1116999920575774750) (lf 10537345171) (lf 10537345171)) (node (lf 8120639529) (lf 123156845821996) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 120958090969136) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768221)) (node (node (lf 14832345243) (lf 1135024766928781398) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401632412) (lf 9396215820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430972003) (lf 8117450201319434911804) (lf 59930430972003) (lf 59930430972003)) (lf 1157564758855778496)) (node (node (lf 11342766217) (lf 1135001673762045996) (lf 11342766217) (lf 11342766217)) (node (lf 7896134315035445444742) (lf 1062957276212330564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1117020816129196200) (lf 3547567))) (node (node (node (lf 1188972292462395396) (lf 98965711314996) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 864788446912544936) (lf 900822190524940316) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364932) (lf 7231970430594467725324) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757)) (node (node (lf 2080579607) (lf 1116999921515298860) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 125357211287616) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 13153992772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872513900345131196)) (node (node (lf 104464276209814) (lf 1117019164512288870) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325087) (lf 16577331248) (lf 12819325087) (lf 12819325087)) (node (lf 15906709733) (lf 8191345268403510935620) (lf 15906709733) (lf 15906709733)) (lf 3293453)) (node (node (lf 7181033517) (lf 1008911879311720512) (lf 7181033517) (lf 7181033517)) (node (lf 876611) (lf 5682227753418909384712) (lf 876611) (lf 876611)) (lf 1639370194860933164) (lf 3293515))) (node (node (node (lf 900812294652502150) (lf 136352529252472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685090997) (lf 9298185919634883772444) (lf 12685090997) (lf 12685090997)) (node (lf 8120967255) (lf 1044912086343876620) (lf 8120967255) (lf 8120967255)) (lf 9445854497302812360888)) (node (node (lf 10268893321) (lf 12483387450) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 16644636792) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 15570108496) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824383)) (node (node (lf 15369347241) (lf 711654512695427100) (lf 15369347241) (lf 15369347241)) (node (lf 869299194305118384) (lf 14765416540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608643271) (lf 8707854103567829532742) (lf 128108608643271) (lf 128108608643271)) (lf 3359007)) (node (node (lf 59926672416781) (lf 1144031962760986710) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925259) (lf 96766150443016) (lf 1925259) (lf 1925259)) (lf 1957999) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 516143) (lf 9150548914451132366872) (lf 516143) (lf 516143)) (node (lf 16040845519) (lf 882780299124572168) (lf 16040845519) (lf 16040845519)) (lf 2007219)) (node (node (lf 9731932296) (lf 963877533110681628) (lf 9731932296) (lf 9731932296)) (node (lf 1368215) (lf 7084360466799689891884) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 7305757414586021543962) (lf 14832853147) (lf 14832853147)) (lf 70926889607277)) (node (node (lf 8043618171440365453450) (lf 1638595) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 12013600776) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589668572) (lf 8707709976285125509168) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002337)) (node (node (lf 15503515783) (lf 1144001176435408926) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276696404162) (lf 1112496871911751728) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 128108608659657) (lf 3522869))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 1369121227842879528) (lf 7084324429206577840156) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 107761535320076) (lf 14698569875) (lf 14698569875)) (lf 7852564565)) (node (node (lf 14295474323) (lf 963877533915988008) (lf 14295474323) (lf 14295474323)) (node (lf 12953526441) (lf 102266661453876) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 130853695766576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067049149)) (node (node (lf 12684861581) (lf 15033983072) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 1112497969007476748) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 9445615774628938547260) (lf 64328745918533) (lf 64328745918533)) (lf 3318163)) (node (node (lf 12416589993) (lf 864790094165835828) (lf 12416589993) (lf 12416589993)) (node (lf 128106595147973) (lf 135802974240838) (lf 128106595147973) (lf 128106595147973)) (lf 893035) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 107214867136570) (lf 92918464454791) (lf 92918464454791)) (node (lf 864788446778294416) (lf 1026930676673052700) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 122609976631495) (lf 7305793435686459179020) (lf 122609976631495) (lf 122609976631495)) (lf 974935)) (node (node (lf 10671562903) (lf 109962840858670) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 1008922878186094676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 129755526299716) (lf 53332690034719) (lf 53332690034719)) (lf 9445872510601273245884)) (node (node (lf 1335331) (lf 16644595832) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 9445723865418042146884) (lf 134706081079493) (lf 134706081079493)) (lf 3244303)) (node (node (lf 1342130966965370924) (lf 1144019868133081152) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 630578719991365640) (lf 1679555) (lf 1679555)) (lf 139104127639781) (lf 3244369))) (node (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 1548469) (lf 138548935098396) (lf 1548469) (lf 1548469)) (node (lf 6510256153) (lf 8707854071681992327180) (lf 6510256153) (lf 6510256153)) (lf 2056315)) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9150593983432754987092) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 122060555403356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766)) (node (node (lf 125355869667490) (lf 810733704497758236) (lf 125355869667490) (lf 125355869667490)) (node (lf 1153027620231119024) (lf 14899634270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526599) (lf 8707863110767084290118) (lf 131407143526599) (lf 131407143526599)) (lf 3408169)) (node (node (lf 15906250925) (lf 1144037460319125600) (lf 15906250925) (lf 15906250925)) (node (lf 13758931085) (lf 9127460872) (lf 13758931085) (lf 13758931085)) (lf 13503584176538449985582) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 15906349229) (lf 17046831230) (lf 15906349229) (lf 15906349229)) (node (lf 6376005711) (lf 130851011411976) (lf 6376005711) (lf 6376005711)) (lf 1076488969238724782)) (node (node (lf 95118293082253) (lf 1116999920173121560) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515699) (lf 105564391079976) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 96767358402586) (lf 1794139) (lf 1794139)) (lf 8523833403)) (node (node (lf 10404368998033204142098) (lf 1008913531800387648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810925) (lf 139653010145376) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338141) (lf 127558247841886) (lf 6510338141) (lf 6510338141)) (lf 70927023808609)) (node (node (lf 3154452519) (lf 963856091828633628) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 15838576691) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062970465587003472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 8264852999531353325596) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 9445624753240890982408) (lf 184724396580942) (lf 184724396580942)) (lf 2056403)) (node (node (lf 10109185075051814371347) (lf 1116978478823964700) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362543157) (lf 102266124582956) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 9445624763136495632410) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 51131384569883) (lf 14228676692) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 1112497968739041288) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 8781532981377116962864) (lf 6913040483) (lf 6913040483)) (lf 141304224751841)) (node (node (lf 57727649128457) (lf 837764098355052588) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736546106338197510) (lf 1044938475629772860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835899593) (lf 3440955))) (node (node (node (lf 13355786375) (lf 85771571781660) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783081) (lf 6862972507520915324956) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785989) (lf 127552744914956) (lf 121510330785989) (lf 121510330785989)) (lf 16712114389)) (node (node (lf 14295670941) (lf 878297596391964716) (lf 14295670941) (lf 14295670941)) (node (lf 16711622809) (lf 9298167918430513791028) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 120958896275516) (lf 139103322218709) (lf 139103322218709)) (lf 141304224653501)) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 12013748250) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 8191246189211708604484) (lf 128108474425541) (lf 128108474425541)) (lf 3211529)) (node (node (lf 15637749897) (lf 864793392700719162) (lf 15637749897) (lf 15637749897)) (node (lf 110514207752328) (lf 127555362160720) (lf 110514207752328) (lf 110514207752328)) (lf 16040943843) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482931) (lf 8265105201110486532124) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 8117459182130410602508) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2039929)) (node (node (lf 10671546503) (lf 1035935128759353396) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 1117015866312949856) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938719) (lf 122059079008326) (lf 52232909938719) (lf 52232909938719)) (lf 115457101795695841518534718)) (node (node (lf 11611218083) (lf 1144050657881211000) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664705568816) (lf 13289021510) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 999907975236288582) (lf 1892455) (lf 1892455)) (lf 3162395)) (node (node (lf 3288702989) (lf 1638544) (lf 3288702989) (lf 3288702989)) (node (lf 1794255) (lf 9445363544462503018504) (lf 1794255) (lf 1794255)) (lf 139104127393965) (lf 3195229)))) (node (node (node (node (lf 286727) (lf 3162479) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 963880281621315608) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8117360100739585015816) (lf 7449731143) (lf 7449731143)) (lf 958563)) (node (node (lf 918828892453707914) (lf 837755301926486044) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2023609) (lf 1117002670025932840) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 10335420442) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 87421711769747) (lf 1116998270033264704) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187765) (lf 138555109113976) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838175) (lf 129757942218856) (lf 8657838175) (lf 8657838175)) (lf 70926889590849)) (node (node (lf 11745435815) (lf 10470162460) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 15972810803) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1071978764487606352) (lf 57731273498665) (lf 57731273498665)) (lf 3211569))) (node (node (node (lf 873787397950750854) (lf 3219847) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 130854635831471) (lf 8412471988117571960860) (lf 130854635831471) (lf 130854635831471)) (node (lf 5704933395) (lf 8781641045777941495816) (lf 5704933395) (lf 5704933395)) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 878294296917508126) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 1008916279237279788) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 107763951239216) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672658419772)) (node (node (lf 1279072875734867994) (lf 1035945575126450262) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139100905906333) (lf 1112511162878771208) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 999895880608383024) (lf 15504007331) (lf 15504007331)) (lf 1157564759124410592)) (node (node (lf 10920940896786378440712) (lf 1008900884195442732) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127007083520135) (lf 1112511166905303108) (lf 127007083520135) (lf 127007083520135)) (lf 1117020816129425608) (lf 3375425))) (node (node (node (lf 1122313) (lf 94567664214060) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 6862999529118679597084) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 7231916387398939181068) (lf 14832804037) (lf 14832804037)) (lf 16980549813)) (node (node (lf 116560313417874) (lf 878307491996762156) (lf 116560313417874) (lf 116560313417874)) (node (lf 94905178124558541550665754) (lf 126456320278586) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 130854501072956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664395965)) (node (node (lf 10551960982613777399830) (lf 1135032463510175844) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 11811577904) (lf 12953575583) (lf 12953575583)) (node (lf 15369789637) (lf 9445624786226239815748) (lf 15369789637) (lf 15369789637)) (lf 3195149)) (node (node (lf 128105521160329) (lf 1135009370343440442) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 1062970470351863900) (lf 745551) (lf 745551)) (lf 68726792478765) (lf 3195211))) (node (node (node (lf 756688309946753158) (lf 1179787) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1387141674337476658) (lf 8486529180390187106332) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 6510272597) (lf 9445624755439914237964) (lf 6510272597) (lf 6510272597)) (lf 136905641238713)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 1117018065336205412) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 140750776959046) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887615)) (node (node (lf 15369347235) (lf 109961364504600) (lf 15369347235) (lf 15369347235)) (node (lf 141300197728441) (lf 974928) (lf 141300197728441) (lf 141300197728441)) (node (lf 108203214755541699262988326) (lf 1153030364848586822) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326235)) (node (node (lf 7315234829) (lf 1008922874427998292) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 8191047997842755108872) (lf 1925315) (lf 1925315)) (lf 1135037413930401964) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 8265096191712208519192) (lf 7449485359) (lf 7449485359)) (node (lf 909391) (lf 8117414143935113560072) (lf 909391) (lf 909391)) (lf 2056437)) (node (node (lf 148439304618014) (lf 954848892238331932) (lf 148439304618014) (lf 148439304618014)) (node (lf 1564839) (lf 136350717116456) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 129752707727386) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 6862900449933387776138) (lf 1144021520621748288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021045) (lf 630578722608611336) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 140753327095916) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421270592)) (node (node (lf 15503515811) (lf 963857191340261406) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 17181335680) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598311464) (lf 9445777921807710224476) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 6420241642551826022428) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 693631313797922828) (lf 14295916691) (lf 14295916691)) (lf 8389566565)) (node (node (lf 12147957907) (lf 878296496611885096) (lf 12147957907) (lf 12147957907)) (node (lf 12953526453) (lf 9298167914032467279916) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 122057602613296) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768189)) (node (node (lf 103914386186381) (lf 1035951072684589152) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 16577036300) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520133) (lf 8560172059089269456956) (lf 59930162520133) (lf 59930162520133)) (lf 1157563659344150720)) (node (node (lf 15637749927) (lf 1008901983707070510) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 1112518863486812228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117020815994978472) (lf 3178821))) (node (node (node (lf 1188972293469052934) (lf 98965710725172) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 797232803100295312) (lf 8412553052910864777244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 7305757406889440149516) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 5838675991) (lf 1135001673426501676) (lf 5838675991) (lf 5838675991)) (node (lf 138001528610971) (lf 136352327729216) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298154428528259072156) (lf 120959433146436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445872513900345000124)) (node (node (lf 122056462254230) (lf 1135033563021803622) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 8560280149878373056580) (lf 134705812644037) (lf 134705812644037)) (lf 3326221)) (node (node (lf 7181131821) (lf 12886081600) (lf 7181131821) (lf 7181131821)) (node (lf 876635) (lf 76974940848136) (lf 876635) (lf 876635)) (lf 1639378441399517228) (lf 3342667))) (node (node (node (lf 900812294652559497) (lf 138548129915004) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685090997) (lf 126454307012636) (lf 12685090997) (lf 12685090997)) (node (lf 6510272537) (lf 1152998479011381260) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284664)) (node (node (lf 12416393353) (lf 13087752250) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860061) (lf 16913072252) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 15838576720) (lf 122610245099679) (lf 122610245099679)) (lf 140203773386943)) (node (node (lf 15369412777) (lf 756690508969213980) (lf 15369412777) (lf 15369412777)) (node (lf 9445602264933595545776) (lf 14764925020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777095) (lf 8781641079862801956934) (lf 131407277777095) (lf 131407277777095)) (lf 3440927)) (node (node (lf 59927477723149) (lf 15033565280) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634058124478226382986) (lf 103363220307976) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 69826438291503) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 909359) (lf 123155503644696) (lf 909359) (lf 909359)) (node (lf 184724396580942) (lf 8117459179931387346952) (lf 184724396580942) (lf 184724396580942)) (lf 2056439)) (node (node (lf 96766755176584) (lf 1008892087766876188) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023591) (lf 900818893063749676) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 7305793443383040573466) (lf 14967070931) (lf 14967070931)) (lf 68727732019293)) (node (node (lf 8043618172539877081226) (lf 138551888470140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138589) (lf 9127780360) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101313244) (lf 7305793455477668479024) (lf 15101313244) (lf 15101313244)) (lf 141304359002305)) (node (node (lf 8486285992611741450374) (lf 109962438246440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276964839618) (lf 882808893070671932) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 128108608659625) (lf 3359031))) (node (node (node (lf 319495) (lf 3211649) (lf 319495) (lf 319495)) (node (lf 1369129474381430828) (lf 900814493943431196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 108861046964236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533)) (node (node (lf 14295670931) (lf 1008913530189774888) (lf 14295670931) (lf 14295670931)) (node (lf 12953526425) (lf 9297996781644673400884) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 140749300564016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719085)) (node (node (lf 14832345229) (lf 1117015862219309152) (lf 14832345229) (lf 14832345229)) (node (lf 4362592287) (lf 98415686582284) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777378) (lf 8117459208518689669180) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3326211)) (node (node (lf 11879653513) (lf 109963243552820) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 1112510067527876678) (lf 110514274869385) (lf 110514274869385)) (lf 909419) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 105562781081664) (lf 110510650499207) (lf 110510650499207)) (node (lf 434227) (lf 13423050780) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 882782498147827724) (lf 122609976631447) (lf 122609976631447)) (lf 2040055)) (node (node (lf 10268893319) (lf 13087653934) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450842) (lf 1135023667752697940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701911) (lf 130855037943876) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 13153894451) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 8707908145663846449220) (lf 16443613413) (lf 16443613413)) (lf 3260687)) (node (node (lf 1342130966965354530) (lf 116561655496788) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 8117197971152999383048) (lf 1794253) (lf 1794253)) (lf 139104127639725) (lf 3293521))) (node (node (node (lf 147336437276676) (lf 954870333587488792) (lf 147336437276676) (lf 147336437276676)) (node (lf 16443220149) (lf 139648446742556) (lf 16443220149) (lf 16443220149)) (node (lf 8120868889) (lf 8560289126291302236172) (lf 8120868889) (lf 8120868889)) (lf 8523849851)) (node (node (lf 50029859676187) (lf 1144021520219095098) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738221912093) (lf 123159664394326) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 127558113624156) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2105473)) (node (node (lf 125356406538402) (lf 837755302262030364) (lf 125356406538402) (lf 125356406538402)) (node (lf 1153027620096901296) (lf 14899142750) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407143297191) (lf 8781650087062056714310) (lf 131407143297191) (lf 131407143297191)) (lf 3424553)) (node (node (lf 103915728511117) (lf 15302000740) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611405) (lf 120955406614536) (lf 15906611405) (lf 15906611405)) (lf 140203773452495) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 15906218125) (lf 1135043455203901560) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 140746616209416) (lf 7449747535) (lf 7449747535)) (lf 1144045712696787118)) (node (node (lf 774704907479523466) (lf 1135014318682636312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564857) (lf 1026930677478359080) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 103364428267546) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 10404369013426501156891) (lf 1035935129564659776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810909) (lf 126459138850916) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 129757271130206) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808577)) (node (node (lf 6912548903) (lf 1008892088102420508) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 15839158380) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 1071977664975962192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 104465417232550) (lf 9371657643955939688476) (lf 104465417232550) (lf 104465417232550)) (node (lf 22549364817) (lf 990866690986868744) (lf 22549364817) (lf 22549364817)) (lf 2056371)) (node (node (lf 1237139) (lf 1116999920441557020) (lf 1237139) (lf 1237139)) (node (lf 3825639465) (lf 9297996777246626889772) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 990876586591518746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 98415418146824) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 891809488611885104) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 10920724719606218145800) (lf 864785696119324716) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12027736550504384708614) (lf 891820490371940420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136904835899561) (lf 3506491))) (node (node (node (lf 13355901063) (lf 86871083409438) (lf 13355901063) (lf 13355901063)) (node (lf 97318524493969) (lf 900815593455075356) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804051) (lf 129751768203276) (lf 14832804051) (lf 14832804051)) (lf 16712114357)) (node (node (lf 98966516727954) (lf 878300894926897196) (lf 98966516727954) (lf 98966516727954)) (node (lf 9150449853405299277976) (lf 105565599039546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 122058407919676) (lf 123709890928797) (lf 123709890928797)) (lf 141304224522429)) (node (node (lf 2080595991) (lf 1035953271707844708) (lf 2080595991) (lf 2080595991)) (node (lf 8523341871) (lf 10335739930) (lf 8523341871) (lf 8523341871)) (node (lf 15638241507) (lf 8560181070686570725444) (lf 15638241507) (lf 15638241507)) (lf 3227913)) (node (node (lf 101716705222793) (lf 109963646206010) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044945627757707400) (lf 135805256138832) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16846282987) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 123154967126112) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532083) (lf 9371909845535072895004) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 8191246158425383026700) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658034793)) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 1135030264822464608) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 127556637229126) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985967)) (node (node (lf 12148088995) (lf 1144052856904466556) (lf 12148088995) (lf 12148088995)) (node (lf 106115691421873) (lf 16577511494) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 1044943972181082182) (lf 61029942616135) (lf 61029942616135)) (lf 3195163)) (node (node (lf 7315267629) (lf 136352864796792) (lf 7315267629) (lf 7315267629)) (node (lf 1925327) (lf 84671522357256) (lf 1925327) (lf 1925327)) (lf 1135037413930598604) (lf 3244381)))) (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (node (lf 3288719399) (lf 1008916277895102488) (lf 3288719399) (lf 3288719399)) (node (lf 647239) (lf 8707655911099364409352) (lf 647239) (lf 647239)) (lf 1007715)) (node (node (lf 148437157003270) (lf 864776899690758172) (lf 148437157003270) (lf 148437157003270)) (node (lf 1564851) (lf 123156577386536) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 120956614574106) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 139654620758136) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 130857453863016) (lf 70925010329681) (lf 70925010329681)) (lf 70926889394241)) (node (node (lf 11342766215) (lf 1116978479159509020) (lf 11342766215) (lf 11342766215)) (node (lf 1459221260487139394) (lf 15973376110) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500754985) (lf 1153043558988234832) (lf 66527500754985) (lf 66527500754985)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 130854635823270) (lf 8486258964412544385052) (lf 130854635823270) (lf 130854635823270)) (node (lf 6107619411) (lf 8781713103371979554824) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 14161207443) (lf 1008893184392585246) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 13423181868) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 108863462883376) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792886373586534460)) (node (node (lf 10537361549) (lf 14362894422) (lf 10537361549) (lf 10537361549)) (node (lf 7084401006900703232156) (lf 9395658764) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8634112179769926238370) (lf 8191345257408394657840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 10920940896786848227336) (lf 11543904300) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 127008023044231) (lf 1044942877702815812) (lf 127008023044231) (lf 127008023044231)) (lf 1117020816129425576) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 95667176431662) (lf 22541666164741) (lf 22541666164741)) (node (lf 106114751733905) (lf 7084360458003596869660) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482325) (lf 7305703363693911605260) (lf 16443482325) (lf 16443482325)) (lf 16443547861)) (node (node (lf 116560313417880) (lf 1008900880973979692) (lf 116560313417880) (lf 116560313417880)) (node (lf 105016045559963) (lf 13423345728) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 140750105870396) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104127525053)) (node (node (lf 122606218076311) (lf 1144039662764933220) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 12013928496) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 990899676335702084) (lf 134706081112293) (lf 134706081112293)) (lf 3244301)) (node (node (lf 8560118009301034123400) (lf 109964048859200) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 876623) (lf 1062971565098647603) (lf 876623) (lf 876623)) (lf 68726792429613) (lf 3244363))) (node (node (node (lf 900803498022609030) (lf 1597584) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11363716799950966136882) (lf 125354795368476) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885333) (lf 990868890010124300) (lf 8120885333) (lf 8120885333)) (lf 141303956185273)) (node (node (lf 1677910025) (lf 1008913531397734458) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 15436677222) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 14764703824) (lf 123710025162911) (lf 123710025162911)) (lf 141304358756543)) (node (node (lf 15369412771) (lf 1008889889079164952) (lf 15369412771) (lf 15369412771)) (node (lf 141300197728433) (lf 2023504) (lf 141300197728433) (lf 141300197728433)) (node (lf 108203214782563297027211302) (lf 8191345269503022563398) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440925)) (node (node (lf 33538393350157) (lf 1135023663994601556) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 8559982879317617229832) (lf 1925339) (lf 1925339)) (lf 9298226494919463764140) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 9150539907251877609496) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8560136001704948105224) (lf 14966972615) (lf 14966972615)) (lf 2007267)) (node (node (lf 97316510998665) (lf 954870333855924252) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564823) (lf 95669054717996) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 130852219371546) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 8043492070650799079562) (lf 1638539) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021037) (lf 1112466082901360648) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838161) (lf 140753461313646) (lf 8657838161) (lf 8657838161)) (lf 14167680482238152835136)) (node (node (lf 11745419399) (lf 1008893187614048286) (lf 11745419399) (lf 11745419399)) (node (lf 954875284611965122) (lf 17181892736) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621361843598295080) (lf 8781713150650979549278) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3473717))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 35737416622121) (lf 6641602571436743295004) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 96766418878476) (lf 14698602707) (lf 14698602707)) (lf 8389566549)) (node (node (lf 14295441555) (lf 878304193193394216) (lf 14295441555) (lf 14295441555)) (node (lf 12416622745) (lf 123156980039726) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 127555160834096) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 15033524320) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 1112496869495832588) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745951333) (lf 8707746011679214305340) (lf 64328745951333) (lf 64328745951333)) (lf 3227907)) (node (node (lf 97318121824393) (lf 11678122030) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 1112519962998456388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925227) (lf 3195205))) (node (node (node (lf 1188972293469052932) (lf 107214464483380) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 864788446912544912) (lf 9297996768450533867548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151175) (lf 8117414146134136815628) (lf 5839151175) (lf 5839151175)) (lf 1040503)) (node (node (lf 5838725143) (lf 1135014320024813612) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221082) (lf 138551351017536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976408625308) (lf 122058944790596) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445872513899808129212)) (node (node (lf 122058542669978) (lf 1144040762276560998) (lf 122058542669978) (lf 122058542669978)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 8707854102468317904964) (lf 16443580645) (lf 16443580645)) (lf 3162383)) (node (node (lf 1342104577880981538) (lf 1116998270368809024) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1486246157188972610) (lf 6493884492663606050824) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13429788191944845590572) (lf 3178833))) (node (node (node (lf 1155211) (lf 139647641542782) (lf 1155211) (lf 1155211)) (node (lf 1515701) (lf 9150620974244193681436) (lf 1515701) (lf 1515701)) (node (lf 8120885273) (lf 8191345237617185357836) (lf 8120885273) (lf 8120885273)) (lf 1121531563521933496)) (node (node (lf 101165338640520) (lf 1116999922454822970) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977645) (lf 8265105231896812109908) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 15972810832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106302)) (node (node (lf 15369412781) (lf 774704907478728732) (lf 15369412781) (lf 15369412781)) (node (lf 1153027620231151800) (lf 16577691740) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777063) (lf 9445723866517553774662) (lf 131407277777063) (lf 131407277777063)) (lf 3490079)) (node (node (lf 12685025453) (lf 1117015862554853472) (lf 12685025453) (lf 12685025453)) (node (lf 14832738501) (lf 107761266884616) (lf 14832738501) (lf 14832738501)) (lf 13503584176538450182222) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 9150593950447406153752) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580942) (lf 8560181037701221892104) (lf 184724396580942) (lf 184724396580942)) (lf 2023651)) (node (node (lf 11812348044) (lf 1008913529384468508) (lf 11812348044) (lf 11812348044)) (node (lf 2023575) (lf 9297969755648862617644) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 882790194729222170) (lf 16846151899) (lf 16846151899)) (lf 68727732019261)) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 16577003528) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 882802289357127728) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969569)) (node (node (lf 1384489) (lf 1008898685172187176) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1112496872717058108) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3408183))) (node (node (node (lf 581639) (lf 3309953) (lf 581639) (lf 581639)) (node (lf 1369129474381414440) (lf 8412490002516081475612) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1744981) (lf 9395896332) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 12147990681) (lf 13087604776) (lf 12147990681) (lf 12147990681)) (node (lf 16711688377) (lf 105565196386356) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 107764756545596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719069)) (node (node (lf 14832607389) (lf 1117015865977405536) (lf 14832607389) (lf 14832607389)) (node (lf 8523358271) (lf 135799081926668) (lf 8523358271) (lf 8523358271)) (node (lf 13134568226422340206660) (lf 8560181066288524214332) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3547567)) (node (node (lf 15637815465) (lf 1008905282241953844) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147913) (lf 1112511167039520838) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3342661))) (node (node (node (lf 92919001325703) (lf 107215269789760) (lf 92919001325703) (lf 92919001325703)) (node (lf 483379) (lf 1117002669220626460) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 8707745985290935238668) (lf 118211661586583) (lf 118211661586583)) (lf 2089207)) (node (node (lf 14429659287) (lf 1135014320159031342) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078618) (lf 1008923977697722454) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 140750642741316) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726687)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (node (lf 70922862567473) (lf 13154803780) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676933) (lf 9445777908613570691140) (lf 15906676933) (lf 15906676933)) (lf 3293455)) (node (node (lf 1342130966965370914) (lf 117661167124566) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925325) (lf 8190984947447971807240) (lf 1925325) (lf 1925325)) (lf 139104127590605) (lf 3342673))) (node (node (node (lf 147337511018500) (lf 963877532842246168) (lf 147337511018500) (lf 147337511018500)) (node (lf 2007221) (lf 900815593589293086) (lf 2007221) (lf 2007221)) (node (lf 8120967193) (lf 8707863078881247084556) (lf 8120967193) (lf 8120967193)) (lf 8389615707)) (node (node (lf 50031738724379) (lf 954870336271843392) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311917) (lf 9150593984532266614870) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 129757136912476) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841401)) (node (node (lf 125356406571170) (lf 864776900026302492) (lf 125356406571170) (lf 125356406571170)) (node (lf 1597507) (lf 15570108467) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 9445732873716808532038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457321)) (node (node (lf 130304812916909) (lf 15436218470) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738445) (lf 122054918258696) (lf 14832738445) (lf 14832738445)) (lf 140203773452463) (lf 3506535))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 1144050654458658936) (lf 130304812884109) (lf 130304812884109)) (node (lf 663631) (lf 7231916385199915925512) (lf 663631) (lf 663631)) (lf 1144045712428351662)) (node (node (lf 918820095555379338) (lf 756690508633669660) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515687) (lf 1035937876733116456) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 107762474844186) (lf 6241869907) (lf 6241869907)) (lf 16980599019)) (node (node (lf 10404369013426366930962) (lf 12886040640) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570745373) (lf 136354743648356) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329693) (lf 130856782774366) (lf 70925010329693) (lf 70925010329693)) (lf 70927023611969)) (node (node (lf 6912598055) (lf 1026906486611935260) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 15838666860) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1153042459476590672) (lf 1908841) (lf 1908841)) (lf 3326251))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410598) (lf 900812294920142876) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167571) (lf 8191345235418162102280) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 1269907) (lf 1134992877333479452) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 900825490133614636) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 999883785980477466) (lf 1810525) (lf 1810525)) (lf 68727329366077)) (node (node (lf 1279055281468424204) (lf 1135023667417153620) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 139100905971885) (lf 135798813491208) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 8191246178216592326704) (lf 15369789603) (lf 15369789603)) (lf 141304224555201)) (node (node (lf 10920940896786848227366) (lf 109962706681900) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127007486189767) (lf 1112497972765573188) (lf 127007486189767) (lf 127007486189767)) (lf 128108474212521) (lf 3309885))) (node (node (node (lf 13356032135) (lf 92368641548328) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783057) (lf 8412499009715336232988) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916741) (lf 130851279847436) (lf 14295916741) (lf 14295916741)) (lf 16980549861)) (node (node (lf 116558702772370) (lf 837764098019508268) (lf 116558702772370) (lf 116558702772370)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 127555966140476) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 4228112411) (lf 15301959780) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 16577151002) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 8707755023276515573828) (lf 130307497681093) (lf 130307497681093)) (lf 3326217)) (node (node (lf 128105521225897) (lf 1008908580776837178) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 129754385449040) (lf 127556839325832) (lf 127556839325832)) (lf 1941613) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 123154966773827) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 8560181039900245147660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 113643749955258445950943288)) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 1035953272043389028) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 129755660517446) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985951)) (node (node (lf 15369314467) (lf 774702708455473176) (lf 15369314467) (lf 15369314467)) (node (lf 141300197744817) (lf 655411) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 1062958370958999622) (lf 61029808365639) (lf 61029808365639)) (lf 3277083)) (node (node (lf 4094009357) (lf 138551888052348) (lf 4094009357) (lf 4094009357)) (node (lf 1695883) (lf 693629114774667272) (lf 1695883) (lf 1695883)) (lf 1135037413930598572) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 1117002668952191000) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8781442887394336833544) (lf 7449862223) (lf 7449862223)) (lf 111830139851395718072385586)) (node (node (lf 148439304486918) (lf 109961632899100) (lf 148439304486918) (lf 148439304486918)) (node (lf 1466535) (lf 125355600674856) (lf 1466535) (lf 1466535)) (node (lf 6107586587) (lf 122056126218266) (lf 6107586587) (lf 6107586587)) (lf 17114816699)) (node (node (lf 102815008776339) (lf 1135014321366990912) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472891) (lf 139654889193596) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321745) (lf 140753058660456) (lf 6510321745) (lf 6510321745)) (lf 70926620958785)) (node (node (lf 15503532199) (lf 1134992877669023772) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 15972884590) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 1062977062656868432) (lf 66527500738601) (lf 66527500738601)) (lf 3326257))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 92369446043676) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 14161240211) (lf 13087522846) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 1117002670294368300) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 11811815472) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768237)) (node (node (lf 12684861595) (lf 1117010368419266646) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401697964) (lf 12013633548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 7305793462074738245692) (lf 1876069) (lf 1876069)) (lf 1157564759124213952)) (node (node (lf 11879653543) (lf 1116987275252531244) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093634) (lf 1112516664463523908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1049465172316979368) (lf 3522881))) (node (node (node (lf 1188963496369373188) (lf 107214061830190) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7084346957107568115856) (lf 7084387479601361141788) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443416773) (lf 8707655913298387664908) (lf 16443416773) (lf 16443416773)) (lf 16443547829)) (node (node (lf 1677910035) (lf 13087637548) (lf 1677910035) (lf 1677910035)) (node (lf 138001528627387) (lf 123158187999296) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344028) (lf 108864805060676) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345131228)) (node (node (lf 122608365592731) (lf 15436636262) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 11812134960) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 1044942872669454404) (lf 130307766132933) (lf 130307766132933)) (lf 3260685)) (node (node (lf 3959808045) (lf 963875883037933632) (lf 3959808045) (lf 3959808045)) (node (lf 745539) (lf 1062971569863491678) (lf 745539) (lf 745539)) (lf 1639378441399517284) (lf 3260747))) (node (node (node (lf 900812294115631238) (lf 136349106659448) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1387172460663054386) (lf 9150611967044938924060) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 5839167513) (lf 999876089399083020) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284712)) (node (node (lf 3825410057) (lf 1035935129162006586) (lf 3825410057) (lf 3825410057)) (node (lf 33539064438813) (lf 1117019164847833190) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862863) (lf 14898937936) (lf 140202833862863) (lf 140202833862863)) (lf 140204578824415)) (node (node (lf 12148121769) (lf 10201727000) (lf 12148121769) (lf 12148121769)) (node (lf 141300197695665) (lf 14764703795) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 8560280150977884684358) (lf 131407277777123) (lf 131407277777123)) (lf 3490077)) (node (node (lf 59927477755949) (lf 1008923973939626070) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794187) (lf 8707556831907562078216) (lf 1794187) (lf 1794187)) (lf 1135037413527748780) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 385063) (lf 8265105198911463276568) (lf 385063) (lf 385063)) (node (lf 16040714439) (lf 7305793433487435923464) (lf 16040714439) (lf 16040714439)) (lf 2007251)) (node (node (lf 96766755176584) (lf 963856091493089308) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023615) (lf 6862999537914772619308) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 7231916395095520575514) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 8043618172539944263818) (lf 1638467) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021021) (lf 9127223304) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490653) (lf 7231970450385677025328) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002361)) (node (node (lf 15503581351) (lf 10604380190) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649893058) (lf 882803945067020336) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136904835916005) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 6862963500321660567580) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 103363488743436) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 12147990675) (lf 954870334661230632) (lf 12147990675) (lf 12147990675)) (node (lf 16711622837) (lf 7084387492795500675124) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 129754184122416) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 15033172035) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592315) (lf 891789700019830796) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971973) (lf 8781532987974186729532) (lf 59930430971973) (lf 59930430971973)) (lf 3252619)) (node (node (lf 128104984289447) (lf 837768496401563700) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 108863664291910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449976939) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 102264246198330) (lf 84122371432583) (lf 84122371432583)) (node (lf 864788446912512144) (lf 963880281889751068) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6376054855) (lf 8560136003903971360780) (lf 6376054855) (lf 6376054855)) (lf 974951)) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 139650862661696) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 127556503011396) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 122058542669974) (lf 16644137080) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 8781641078763290329156) (lf 15638241477) (lf 15638241477)) (lf 3211535)) (node (node (lf 1342130966160048162) (lf 1135012668878323776) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695949) (lf 7305541231908302716936) (lf 1695949) (lf 1695949)) (lf 1639378441399468076) (lf 3211601))) (node (node (node (lf 1269899) (lf 702645114081869848) (lf 1269899) (lf 1269899)) (node (lf 16443187381) (lf 136349911810076) (lf 16443187381) (lf 16443187381)) (node (lf 8120967253) (lf 8560280119092047478796) (lf 8120967253) (lf 8120967253)) (lf 1153058410315186360)) (node (node (lf 1269787) (lf 1135009370007896122) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 9150548947436481200212) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 17180917840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230)) (node (node (lf 98967590600866) (lf 783712106733486108) (lf 98967590600866) (lf 98967590600866)) (node (lf 1153027620231151792) (lf 14898937907) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608413863) (lf 8560289158177139441734) (lf 128108608413863) (lf 128108608413863)) (lf 3375401)) (node (node (lf 11879686285) (lf 1135030261064368224) (lf 11879686285) (lf 11879686285)) (node (lf 15906480325) (lf 108860778528776) (lf 15906480325) (lf 15906480325)) (lf 13503516619794991923246) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 900806797361922076) (lf 7449600047) (lf 7449600047)) (node (lf 22549241934) (lf 8707754990291166740488) (lf 22549241934) (lf 22549241934)) (lf 2023635)) (node (node (lf 11812348040) (lf 10470121500) (lf 11812348040) (lf 11812348040)) (node (lf 9076653869361316282518) (lf 7084387488397454164012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 891797393983979546) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 33537051025421) (lf 1008922877850550356) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 1112485874110955528) (lf 106115557073053) (lf 106115557073053)) (node (lf 17181712606) (lf 8560172052492199690288) (lf 17181712606) (lf 17181712606)) (lf 141304358969537)) (node (node (lf 26940786663433) (lf 11275468840) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736550504854511682) (lf 891816092325429308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136904835915945) (lf 3424567))) (node (node (node (lf 10134560903) (lf 136348770959427) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820741) (lf 120955675049996) (lf 6241820741) (lf 6241820741)) (lf 16980582645)) (node (node (lf 14295474329) (lf 1116999921246863400) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 9298023803242437673012) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 108864268189756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719037)) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341791) (lf 1071933685114978316) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170628) (lf 891820483728162884) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3383707)) (node (node (lf 12416524425) (lf 12080775220) (lf 12416524425) (lf 12416524425)) (node (lf 128106595131529) (lf 120958292295760) (lf 128106595131529) (lf 128106595131529)) (lf 15906726115) (lf 3162439))) (node (node (node (lf 110511187370119) (lf 13422952587) (lf 110511187370119) (lf 110511187370119)) (node (lf 417827) (lf 1135017067730141212) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 9445615748240659480588) (lf 122609976533143) (lf 122609976533143)) (lf 2023655)) (node (node (lf 10671546515) (lf 878304193998700596) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 1117010368754810966) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 13288210502) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711704186634747966)) (node (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 13154312260) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 9445795923012080205892) (lf 16443547845) (lf 16443547845)) (lf 3326223)) (node (node (lf 1417261) (lf 123158725263456) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 8559919828922833928200) (lf 1679499) (lf 1679499)) (lf 139104127590573) (lf 3227993))) (node (node (node (lf 147337511141389) (lf 1008913529116033048) (lf 147337511141389) (lf 147337511141389)) (node (lf 466983) (lf 900822190659158046) (lf 466983) (lf 466983)) (node (lf 1549304248956272724) (lf 9445777877827245113356) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8389615675)) (node (node (lf 50031738740763) (lf 963877535526600768) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 130856648556636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841377)) (node (node (lf 125356406571176) (lf 109961632940060) (lf 125356406571176) (lf 125356406571176)) (node (lf 565315) (lf 15570231400) (lf 565315) (lf 565315)) (node (lf 9076870068535266394278) (lf 9445777909713082318918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522857)) (node (node (lf 130304007577741) (lf 16644178040) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 127552476479496) (lf 15906480269) (lf 15906480269)) (lf 1144045712696983758) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p31956 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109477bc4b91d771f8c3eb4803900620ac3eb405580623aec03e405380aa00040294ef5824a10fc7274df980ea37e2729cde70a6e394a779c44b07353bc61c1839a9ddf03646cf4e4d8cc2393216bc26505ad3bb6161829e9dd73b9c1f94e4b8cc2392a774cb0d0d293b9e2e285c30c553b9620384111ac53b5e15983708f1b1fac3c68ed69ad335ec6b4840f1ac535ee20284031af53b8e0f285d29dc303ac0634edf8de613ea76ec6e90c093b6e34582d69db30e243154ed7842208ea76ac2bb06e13b4e28384ba9da31e044004ecf81e60a7a766c1a317ad3b2e10489ac9d93101c66f47538f521d4a3f1c82b0fc53b1e33084649d87124c3748ec29d8b124c761c51709f53b0628984249d7f0e0c1fc8557072d383603b80a71c193af628a84249d771d4c3d48eb98fba109275bc02d00f93ad6330865d09fd3ace330865d09e93ac61ee83d71d5f15cc3014ead837e01c2335c66b0c553aae01680509c2b38540634767901e1d9a35fc50f19a51ace35986bf0c553aa602183bb07653a9e11286089b631aa40f981250ba636c403f4ea587b20f7c751c26904ce00aa750c50f19f13a7e34b85d29d3b1fac3c64d918dd21caa6c6c7dd0fd210741e584b88a17142c6c3cd870a12143c6c84d878a16361c2818d8c8a17142c28a85111b013a6e1c28da9053e0ecc1da818907ce1054015843708c5072e0e580f300e13a661fa844b07293a5e0c28d98900f1fac40344fd87f2022a27cc4fd07c613e274ac3e507da13da70fc0e108c51bde32e83531c3d0c4632e86f685ab099418882d502d23a4e053802a9d230b040e64e7384ca39ca747c64301951d56027875510521d02746c07702a53a2e01a8e8980fa1d2c4158743009d3a1e2038e8580fa3a0e3a987a90fba107a740c7530b721ea43e9c7d307a939fe1bf8031083a0e3c73ec7b50fad39ee0188e7980fa107473bc7530f521f7273ac2b7018939ce1a882d49ce30d341b946738cb619ca49dc65b12751d1640d87449cdf39bc44582f1111139be1798307118d39b611281970bfd39ae3ab8e699056200a6e7c65b1b9d399e1618dce9ccb019404b4e6380ee0d2c730c0e502a1397e04e88429cbb027443542cb84ba0b2a72dc289050a0542419c8351065396632d82c10ce1395e24681490205395614a83788f6b20ac3da4e539bfe0e42728c7630e91393e1bf8e478062391c03d493b8b5224ea726c0e51c9710bc2324e4986fe01f4723c38f1c8b1d4c3d487bc9c871f0c40d87588f5f1ebc3d888309c830d541124e3f80ee01d471ecc41029230ba71dc3131c1538e60908be49c6f192c065484d8466213271ac85b10de1c1443a4e33831e1602718c3491c61386e32d82c11c3538c60c582430449371632d85a50ce1255e32d8e1a9283062c11249358c461b4a488c3570c05242e49a89570e1e241a3ccc799121524060d382811b8a1dda3ccc90112211cf639e879884db096c136477d90261df2488c9110e1e2502410c823104138be32386d292031c0c38289009c4b01dc1328e2482ab1e4c40f415382a60a540aa4e2d8592323a715c64b0da538a632586850da5389e29285609c4b0d1c16a47fb90261fea711c65b0c8238841438670902b196c32282b70ce11cfe39f88150c1d388629285808f2720bc3c94e1f8d1e1bda0d0c2a504b606846e3826e8f371cfc3cd82809c3b1eb43bdc8230ef51fde41a87f69c3718fc3384e198c4a0a7a70bc6850c55385618d80c89b4f09946d34e1384ca1974347862a9b4f1a3c6d34e118fee20d43bb46f583d616e42e9422b8d0a1bd2114c229052608aa707c15f0335383624c81148db3099416b861b053d1b5636c86130da9382e132868b05b5382633080dd085e118a586c26505a91eae1b182811b8a1eaa50bc65b142d0dee32f81930a5615fa1bbc37b050a0dda585cad316161c045864e078c9a1582702c2bf0399021e03a80868fff0dbc1b3829e8e731ce43ff4e0380ea08141ff80889c03379c6f48dff900a1ede40d87b69bfb0ae40e68dfb85260dca6fcc3fd0276021a33bc2bd0ced0ece1c283b29bef196c49d496180ea0fe4044493b858219da485c96112761c1c4854df58c26188c2284df383ee022250ec2bf01ba03d250cc18f0b05285616086749427284c50a8a1908d628726f8c2c30ced285e16186749427284450b846d142528462388477142137be0cb85250afd37b6320866e9bd708e43a5882b0f151e0641487809bd30dfc29b802f07211cde03e874d0e6e1edc1c84de78a6e17426f2c2b306e9378e3a78de1901e1f9a3c2c7390f09377e24d862a8f0720ac3c14ddd807a376e10a80909bb302446d9cdb30f05375e24f83f29bab1aa42ea4dd3806e01426e8c5bb0426075a6e7c63f0ce5373615d83789b9720bc40b47bf90521efa6e4c5b90ba1371e14087911b8b20d43cd4dc3837601ba6e0c78110521d226dfc03d012136f60e1806e9b5f0d643428dae9b770f340eb4db98e9236de41487548ec720a43b14db58eca36ce41587569b63201c3f587509b5f197427887190ded36b6058802a9b5710643034da98cbe063c14f4da786a60b726d2c3530d1e0b626d1c167005536861fc83969b3f0aec07a4d9d8cba17f4584c1970b092a4e584858b1525366e0c7857e838f037423141b7838e06dc14f4d998a4615a26cbc1630055) (ReplayFast.packedGroup 6 0x3fbe35d862a9fdb0fec7f5c6c10bc928463a887490f0a36dc5084fe987ee0eec7f3c55d1e153f9641a8fe38eae3c7403f4fe18e9202021d2c46f07493f7e2ae8ef09fbb14942bf460f8fe2183a7edcdbb1ecd3f6638b86d29ed7104c7b54fd787ae0f942f44fd5885e118a7e9c0c302fd3e7e2098f9e9fa31d9c1ea4fcf8b7a17a27e6c0bd02fd3f2e22f80e89f6712147d94fc98ea601ea7e3c5510bd13f160dd817902fe006c05e806a9f870fdc2ac85ed0c923bc27e0c6490da51d063df87409f7f0fdc2a785e89f7b0eec021806c9f771ba427a42d98d260b627dcc0df01c600aa7dbcdb7011d1d6e3b3875b011d3ed62b983ae9f67140c25c4dd78832375a7d8c20b01213ebe34f85d29eeb08447ba875701213dd63c185b904223dd43d04fad9eb20e426ecc2111bb23d127d5c79d10013ea67d181d69f4f3d1c0354fa583ee02127d1c7870fa53e861fc80869f3f00d46ed4f6d82c23db27cec7eb0ff13e6e3a4807e9f3300c47cbc43f071d3e560af802a820b122c0824f93888e18aa7c8c54b0abe18aa7c7c21b1f1b20442fb4f8b80860eec0374f898ec6122c08380110f393e1e2b283a29f0b20443e24f83806a013a7c0c2c703b53dfe05381149efb00b403d4ef387ea3bca7bdc031071d3de622b8d7a9eef16e43ce4eaf882e3aba7bac01303ad3dce01a808e9ee307c475b4f6f882e0ec27b6c5450ade14b27b5c0351ed3086c0484f67806a02427b2c21315293d8e05380c69ec301f400080909e8b16e47a0c21103b13bee0e180709dbf16dc10a8d990122024c272800d0f393b6e347835305ad3b0e10a8dbe9d2f052472b8009011d37ce01280c49b3316dc10a85f8838b15cc1d941b5836a071414f4d7b807a0e826b4c0350e9236dc0484a118122002c0eb483d87ea3c2a41ac2111b7d20be1088090905b00b47a2482b81b203d2414c4011e81208e200841e90370dfc77d481988323b7a40bc6571d2d204e03a8df2901711f450846678cae36622b5c6570ad515b632b856c8ad3195c2b4438f86fe0e3a1c6c37f07190e461bf83908ca7194c33346e18caa1b82371c6550dc51b7e32a86de873f0e041cf43a587020e921d1c38107451fce2c48af084d7096c135426f84b609ba1d0c38107411fb61328eda8f6335a42008d7a8f531064761477f8f621dfa3b0c8230ec100563d480148f0f1ea43c3476b8f521daa3afc7a90ebd1e8641587a08edf1fb43b747f190261fca3f5c82f102d028e41780a28fbf20bc41647d1905e1fc23b8c8350ee11f3e3f5883c8f4f1fac3d3473590361cd23e6c81b0fbd1f0e40d87c28f3b20a43ce47cb9052202a307c8190c1d0f563e783d48f931f341ea47a18f960f523cfc7d107a91e763e483d485031e8414047618f3e0a0239dc79d0501028e3b080a2802b1cec00a47358e6a00526dfc40d1b7d399e32d8e6689fb01d427e4e338cbe38ca70fc4371c3d08ae32e822a9b8b0b046e24e238b2e388a710c65f1c4137c632d8df09bdb196c6f646778cb619da50ac65b142937be32f8dee9433197c50c411780ee045a089c0770225046603b8118823701dc08d43b7870a0eda1d7c385075d0b7613282dc85b7099416d411580ee045221dc3870875022e03a808a810b01d404246758cb619d2338c65b0ce119be32d866e872b0e0c1ca46f98cba1be22c0c65f0b012c2632f8b088b0b197c2c2457d8cbe15f26cdc65f1b3515fe32f857e8b07197c2c143b5870a0ed21d8c385076114b61c4852c87330e0c1cc408980ea02220e3c661038d1186330846088d3198423444638cc2118a233c66108cd0e6e1c1839a9b430e0c6d04f5f887a13327aec57b03353d6e13a80c49eb31ed43a1439b87ea11242af839a9eaf105c1f94f31892e3cc27aac1bb00d53d4e22b83d507421f2c41587c09ea30f5c1f184cc90231fac4084f4f8a86154c3154f4d87ea0e5e1c183c7072d3c0e1fa8383073a3c0c74c46dd8dba17e274cc3831d311d2e415874a9e9700f41c087430eae1f040278051011e02441d080d30686060c7a2474b8e963d227a3c03f1e8d3d260f5807c9d330f1c74c4f4780820a7a7a2ceab009e0abc4804e119c22069a7a1cdff0ba13cf60188f3c9e8300b479e4f3f87063a623a3c7a90e8d3cf6741807a9e77191c3684f398d5212ea79bc0371d55372e140860f1b961e7279ac1c1053d3cce15d80c49e6312543154d8b801e041a39bc0310e6d35a66b484090816362a797c14112e93cb661e811f19153cae3c287688ecb20ac3b24f2999da048c6454f27804a0322792c3c30b5d3c8e0e1817e9e4330dc661812119093c7e3a18f1d90561d2a78dc38707e53c2e1c183969b4b00b47854d399a621a7c69c480f84ca36923f3c90312261c0c48647b98fce203c3dc468d8d1a0c4278cc6a90ba53c561a58f1502ad0b66132835105b1230e4618125024630ba461cc3f023e3232459c8b3119608d446144658cc2185c2324f1793b2274438189d49e2b0a241b84e6186aa3982789c62b1dce0e241f94ec9881a3b223c7c7a90f1d3c4613a81769e1f10bc3154f0d8a5e1652785c1a31ba514c64178531102f205c3074f019e02041a784c12d014e032a783c01b02f13c1600d81768eeb1fb43ba4f038896155c1cd4f01801e076a77fc00503b53bf61c183bf1d313bce1c18ef29df700c429b87369df3)) (q (ReplayFast.packedGroup 6 0xc47244e578cbe19742ff4afd806a014257cc04507652bde01a914895eb167433a4a139b6a395a405ca1310162bd4239846f15f12bd657b847915f9202e23d880b08ea2bd2861c0cd018e098c86151759e8e01c28b9ca8915d2163c57851718b6e10143ce516f942201fa87dd0fb084145b60a184f6a2d71f5c20f51698806459e8b287d722c1459624284030f41458e1d4860889ab00f41d144cf899e0f6c26a51618a1e10728afc0e301b201b23dcc38f0f7212e28aec02d006a3d9c0478eab009e0d0c0688231030620b2139c0f304e603128adc001011d45662dc81daa2af00dc1d051558a1e10fc20e91539cfa0e3a8a8c03100f5423675d84208bdf0ffc84645a98b5228522f3c5e707ba17ba70ec49f022d06460158ea303220a7a1b1ce1d06c51a1e343868907e51b7e16180f4868b0d1436f514f803605f28a6c21303b12bbe1de804303892bae1c183f507e51cde1bf873695cf19ec36f4a8b85f209b2543ccd30d3e3362542cae715162a1c2c48a8495cf2bac2c7858d15cd2bae577858b15d538066f48e010f6e0f348a5c7d9083d4526203841f21fa02428a3c5bd0bd5451634283109da71214769514382921234863808e9c231d3478e87b71c220e428a0c49308320fca89fc405083d44f687e8dbe9b571ba46d5513ba26e3e1a89cc3e30c1144de8778822a26b07dc04551338b6a1a5c2f551318f3a20042e9512f82b6061c0eb415d82ba056c8934e11806e1d0c3e0804f00a20e8c1578e10a25b1d14770512b8efa1e52847d08f1efd449e0d391270a7544a61f685e8a24f1f443bc512587da1332891c5171f754486223902aa23f04ec045511da1fa107288dc44f1f25443e0ff854f221d446624590aaa22f127c88ac12d1efd444e2ab81bd1de207dc0bf80c30115444687a841ca21f022c77884c90bdd3eee20c8fba9f031e0c78e85b903d61e8403e8483000a3e0408c4eff8f063c742dc81eb0f4201fc03e80fd1dfd44361ea8de1096d40062a89000a217196c2d650298bde17a43439028a213153c7e751019e3a4404883c7d7083944162e085bf0892440e221862aa20300dc3a4874d0f7e1d140278473074143fe40385d09f6f3edc3ea50f9880e43e420e50fd8ebe1f7287dc79d0fa943e63ea8db71ee543de3ea841aa1eb1d1c3ee40a381461cea871d0e3074543ce36084caa0bf157482f4f4d8aba3d32878c7ed023543be3e187d8a1db200c41150eb900e1f6c20f50e9805a439e4118e7700f9439624587a0a1c7162c6e950e19b6e1e22293c3850a4e149401583b50766105470f4ead81e63ab286fc51709a143761088db70f02376c86dc00b213d3bae1c28eeaa1b315dc14f50d7882a0eca729c37f1ca543566db90b0a1a7127c0ab50d1812a3e92867c175019943360178f96a19707942068dd8a19316f430250c78ebe1f4a85acf3f216a3bca862c1bf0362365c861c0a5053d3e367c6879e9fa33f4408350c1878e368285fc2d70d220fca83fc1e520fd42f60ce8252a177102c81050b98e8e014285bc5250c5542d62ab83c6a167127424d8546a14f16e40f290a6a16300f4206808e8f931f0c3e44ee1805e3b82857c08b215b07dc04f4f099e1205d427e50ab8b721e8280ec3bf203942a637485fea14704b485150a78f3a20042e850a58276428e0fb84fc9dd7105c77550a1842a024a84fc5b903ca075a84ec5b903ad411e08c90470229376e2098ddaa1370ff409a8086a1330a9c3295097843636fa84ac4d1099a1924343862aa127050c7b9509186b6095a847c35102311f7e3ef86aaa11b0254845c1ff0111422604a88128a8f151c2ac862aa10f11ac1d0508587763cfa841c1431efd420607284669eb703cc7ad507f8b72379a83ec40f0f3941ee0ac8dd0a0f3111481550778016374283ac4371d8d41ce0989071814e0462837c3f302321a4416b506d88b610ea835c0a920d3116421d506783d61742832c5571de5418e0b6802aa08b0fdc82250619f223bc27c3c40b1f0d417e0fc817ea0bb40ac1f94e11830a384440b505b81e63d1a82cc01b02f5375e7738dd69b8316e40f581db1b8201fa82bc6e90a4140e61c290389ec704c47b1505580da01c40dd809ca0a703c414f5051808e0a7a827c35105ad36e60478db900f541362db85d0a0970fec363844d09a541262de8dd780ee375a823c3510fd941162ae8ffaa0870eec22580c701960364820c2b501e940fe816807aa07b07ac40d41c5882e071281dc3ff040a022a81cc5bd1ead40de3608dcea033191480c503588220524049503380ee029c0628165005540c60628651018d40be03e902d9c8a0e42815c5c1205316fc315500f806208448078dbea04f0e8c10585630c05409622b83a0a00716f42a89002a0470e0c1fb83f2a04316ec3d04ee1871e013c21e8ee0a03f0674028501d87ee153c7854fe787ee3f9a80dc5bd1d5d3fde2088ff6a0330adc3395017815210ea80ac02502f13fe67fc8f36a02308448088dbea0270e8c7218dbea0073db48014f1f9e3e3aaa808c02d201f1d5c806cf1d2017078c03e500983be01f2803c4a10c5540163fc87d10a75400e1fd85e51e371b1c35a8f311e3618aa800c1f9037a05e401280c69fff0d3c3f64ffd9ff236927fdc5bd03f217a27fccf1f1d6d3fde0a4808e9feb36dc7b54ff38aba3bca7f8c1bf00d5) (ReplayFast.packedGroup 6 0x4a9e0e18072a54b12ac2e751f381ba11748f952a38c9e1582488c9110bfd366e292859b1b354a86018929f880e455294ecf3109a61a5c2eb4f5f8aae0e62130cf7b1ebe454200ac40706fe098412f8035005e107c00a87dca537025493b52998262383294bc3bb1e15463e01b918ea52b10048ea5293893204dc2694e43840e02226eec03d081a390c6ee52918aa205e2161c2c30ce54a3e3eb928aa51b00c4805528b880e4582944c03122a94a1e018917f0fae3c7473487b500fa4a1c1c85077a0ee376a86dc7d51b6e1f5c3c1821121b620ba943c5cd0de94a16059802aa50710f4724528183e2206a76cc3871db149fe0179154a4fb08142f6527b825a44d293cc22f013d49de1fc8812a4eb25b423a89eea4e7190c33752718a5e4132937c405083e1d2e3a587d6a17b082c85e526d83d63a1a935c1eb21d149a6301860106b217142788310a4cf0fdc77852659b6e20ba931c0372049498625c840321193f7e1fb8fde85b30eec1ca411182220b6292fc211080e107c8a487d700161e0c84f524d814e046a85cc411011d36ee1088dbb105d3ffe85c87bc8c0f10bc2304315862a3ffa300c60707ca18020aad24d02aa426292ec3ff01153f4616485bb1fa1496e05381129f2b0e140238f94a04b10248124e2d80ee38b292ccc850292331292bc07700ea3c864618f209cdb0fc41f38e6d0451495613c817ca4a7373c2f25251869e0892927c06301891ebe3d786aaa49b18c4136524b8e4a0af46e75249898e1482923c1bb02f1491631f866ea4870d3c3025241804240646fb817a9b171e043b181d903aa0f4c6c54e519b6e003404741038916040c728807e9cc701dc0a983ef07ce398c393871b09e948ee322923aa47f00e401d8760a47b122c8f58009105d3f6e3a48db70ea21e147ed436385520d8c0d3523b856e19d23b3c40d0ecd48e61f883df03f217aa91bc3f107be1b0c2f552359006174a919c6cd0bd548c600680909fcb078c7f2522f870a0e1c8dd486990d22194015522d8e2e373a738c2bd0e3e39c27c3c643142d390e7218f86a4570a542314f2b89160b248f58f2b229948a618f8376a44f1f8c25d5225883e1f5c3ea8f1d1b6e08447b05223840204fa910c7d71045487e13881bf02ed487628084faa43708e4154823aa43304d404552179b6e48563ea8822a3ef47dc240500d904640343eb5213880e00d40d18dd2a4231f5c89f46cb8d9618aa907c49b09e9483626884cd07e61b2c35c84451db1482e13881c102ed48260968086a1c33e7c10a90e0a40f20bc8c4cdb72311468e20891a2a40b20bc870d0e10471480e1008088a4030804045514d8b7645326f5c0371bd6208a8ffc04300dd47f63ea8db7212d47ee01e8f86a3f33aec25d51f78f9a1f628fac351053d34d626180ca98bb31740f38d34a3e740c422880c6a3e31f1c3af9096a3df006c1bd83b2a3db010c1d94f698a4a15f2755c407006a107c6f5d0f500a1374e20f90f51d5534866db8f688e8300dc6e987411f0d1da66f5807e87a3078469043cf879e00441e891eb05921da43c281daa3d70b240918106a3d309e40bb51e78362057c0bb51e5814a03c406441038242040a8f1cde300fd198e2ad85490c55164633188150b2616440ce852f02fd46062829180a2530f6c894456b8a4615aa871c02f0fae1f543ec87b50f7e1d148718390a3c310142104d7b881a35ea8efc8390dc1461e8be9186a3bb1544813c3ff040a3f3a3b3c03d1b6e1efc813809087ab16e40f482c907aa1e7c3b38785020e003c8ac51db805e0e3a8ecc3bf1e1535ee3df8db7007a35ec047845322d9475e8978666a3ab00dc1d151d383e201f27afc11d1ebd474607284629f9315442f347e989763f243f447e58fca1edc1c651cf8d86179a879c4930a2e43ca8e6c3b91fcd46de01691b6a0a3011482851cb87f20e528e4c0d909ed108e28a8422a38f02541e151c59e4e05f28e1c0830411470603280f4a37f0b5c08c50099e3a40227abc3851ead3ed620b8fb4a37b0aec1ba51bb81ba3b1a8dcc295050a03d24c1c98d130211b44c151b7806a101c888d111009d3a2601a802d1d1146d684c815504dd46ce1258376a09f04648278114a36303248d7c02502f546b617189b8a3570fd477851a9881a35ea8d3c4071e794696203841ca34705247b951a1833a014a8cfc6cd0d9615828cec13d0199466e26186490d9d1be627883590df104fe1fe813f0115435e76390d708c5466605a802aa32f118c405519582be0fa41f7804100552a5e4df89d305c2272251cc2fb06020bbc55b4a35952e464c51a82e11471464e54b82e505d62a628c8c1f9228d29fe0a482c914fd3eb6284841c953f15cc1128602952f28dc54b82f7153d2a967d68aa9153a0b845524fad9f5a2a7c1768a989f5b0b9c17c8a96994300bc7d6918e81b7052465040d781b6035c015518f805e013a8c6c03100f9462e20380908eab101c01a8755012146263ea841e9d2f1d8c6db84111d2d461e29b8390a07f00c481f4adf807a4522507c0e1005528362b78602811b00d40464a0b94162b7c5068471141d2b7e23a847315c5282e56e8a0b08fa2b7a8c2c4070125460e28491818806108a8bfc407083d45f673e841ea2f739f41c6517987da45de1ed85e4a13318c484c46ad84da1ab4418c73d106129ce2c68a729c93))) (q (q (ReplayFast.packedGroup 6 0x4f7e13c9090a7bb1d0c3ab915ca7b710fc61253d9880e45fc87e8092a12337cc8f44e1180623842184c11f06111e9e01e87491cf639243df9086861302043a887a71b160b24105909106114f5e13a9050a7ab1e0c0eb53d38802106a708c40d1c213f867f08eb6a05f14bc81753d18cb6197439853cf83ea4ae29e6c1eb1d6d3f8620980350e921d346db8745011e02447f0804ea7970be44d053c98792278a0e2c4170ae6071457c93b3036d4f1e20993c584362846508807ca787401c08d53c1880e4ef603e87510e921e146db93bc9f3b1a047ce5153a2a6107a9dfc7590f863de29ded39f01214eee2d7856309a947fe1de91fea77300c47434e45806210fc0928e44a76f07d48f44d85887e36129dac19d1d55071620b8573038a16c457c80470cda0a7c9d9c2230dd618027f0c0d1068608744164d8b8592047c6c58fe084c33c743da82608beb195432b85f4a60709e49815331a66239ea9d8c03121cd4ebe1f6843b1dcd4eb60f18e7aa757100c2848e7aa753047c664430f868e0c3c3f6474183461d029d3c38902c200aa536c58f14d94e562029394a74b00c48c353a38bfa13d29d0c2b3053d402601891f3104614bc3eb900902f14e7e005909ca73b02a4228539b859245329ccc00f1f514e5e2fe85ac9f1b16dc7c653958b6e17da9c9cdf505b94e4613a80cca1ef143c87b538f8a1e4cfc9c6c40521ed408681087d6a717460c8779024a713200c20d53878a6e429a9c2d36d083d19ae14f8f350cd616b29c1c6a9024612ea9abc48d2155459621f850f06fe460c3eb935722c90f5624583d4a7030d241b94dff858e41ca2eac3911bfe17529bfc35d19ed4df6297817ca6f7140427b5307827209e46f99306a26307bc3549130a6f345943eb5377841618029bac69105b54dce0b4802aa6e315ec1db536f90464db63eb87b523b61f643a287d50f7e10048ab846f231d4dae94587d726d31ed48665367805e4d9620091549d3f447c9a981df1d3d4d8e0b0852ca6c31a5c771c5b91dc54d7e0f08dd0885b10b47ce535d8a0a2ff286fc49321bd4d6e0f786a926b316dc2e9535787a61ed43f185c9871a172425b53558dde1a529a9c3fd0276134a9a8c02501954d3e065934d804a05f29a5c43f185141c60969070a00b148c8028568a4e307bc93848178fd61fe440b53498f6a476a9a3c6d70e594d1624683d4a6871b6c3045341890a429a192c32502f54cfe2459170a67b11d4496533b88a2032299cc781213d4cde2288922a66b056484e40ab815600aa999c26304ce05ea998c4010806349a997c20126514cb6134826301914cae1e089e2a65304e4042532781e202940635325837e06c414f433186b60cc2991c12f02314c8606c829ea63f03c405280e8a63b43ac83f531b885a3d0e7ce91d69da314dc2dc81e51da200147a152ff8fb6204497f53198fae39a46e453178916048c1ea5315887e33ea768d07f1da2427a86cc43d0719072e1de81cb21b20eca989c34f044d4c4628d8ae0a5ff16ec97f4f11837e3c42987c02502ed467613c919ca61b1a842e94dc983ca3722898c5b722614c2e13c832ea4330ff490c5309a2e21f52983c20123d13cd60d98f34a43b16dc3eb880d23c217e436d921c9c1f15d4707478b9cd21e2a982c0a7025a031a981c0a7025e0312980c49f24994bfe10985f6a5fb0d2c1b852fb825a496a95ac3fd256941ce24c9072a5f3098c133817ca5ef06e413a817ea03f00cc80f8f06a5eb49340a052f39bc60202978c48b024212ea977c3db07da17aa976cccb024a33fa975c42f08a14ba620284229c8b0204722838e97d7122c2428beaa5cf07f436685e6a5cb10142008ce8a5c7197c1db52e1878201ba96fc1fd24654b761fd85e507da132a95dc3d72575438e200803721c5304e0f38c12a34309e48e2817f01d6468283ec4850b7641f296dc1b92585329e2458485194d4b66131826506654b5e134826502314b5606f80d901893d660bf817d033a009406280cb01d610f40298f5923b54b4e0188e84a5a310fc7245083825e420a967c0a7025e09e406550078946401a966c3db25970fb42f652c9887e12fa963c15f02f14b160148176a58709c40bf43e587ae0f942f652b38cc2039414f52ad853e057c8f4510b8d86451279ec65f22151b762028f3c881f103c36e51f380624acc4115193872239f48c040e181c247ca293c61d0a4d450e2089142a087410c79f4dd983ca37627b0c4071ec13cae0f08f2a820704840814a399472464a784cf092579432e01e90caa48307e49564155854e05528f5c48b23d50f3e6f692408027004c1e74f79881a3de2887c3ff221d444e1fc91129f9701147e54fc783f23f1a7a2c1e51e89390e1ff8e42a5830d2c8de44d5881a135291bc1fd246d2bd63218af48dbf037436f48178b16205a7a1cf430721447e1fe911ea57f1c8c73352bd87f23bc27b6c0dd1c95170e2e18f6c9c3f198470f4dc58c82371295dc3e50bd54ae613c817e9b6b101c95b4a099b6a04224ecca0713b21c2c50452b7a566107a919c3fb24654ad624c8f56918f079c46352b39cfa0e42956c3fb039215440bf8ffb02f2057c0b085e70d824acc00d92aca5670ef42c290190b594ab69568070a56303640ab4e7f880e145473f52af83be14bc2f652ad9cce16ca955c1e31c914aa61c88e7d227d) (ReplayFast.packedGroup 6 0xf1c7f3541f8d82179a845c3ff21151f261c084850f92498aa0ec00f03b9506e15881a6a7fb029c7c053db818205fa9ddc12d1f414ea61c18ea2a69f146c4ef50ff8a5e43fa9a5c6230da14ca606e84669007200c826531583f64ca2255c4ab07194b9e2828c40a5bb03ac24049358c2e24d2184c0310f6a0c241c846cba45e13d235cc6b90d95386630d8e1897cf2f9c660528384f20cb28d0c1e717e53b8613c8ee095e32bc4576858d151144b61bd8178a0034ea464947fd8ffa4002869ce4720293f6e86981189c8f06e40d7829e8ffb02042c3815b1c8e06ec3fe903f0a5e4f3c7ed503d92e6162c4c447fd83ce0e2c0ef811d0ffa3322723c0810b0e077c7238fdb82b6079c6644e8b9992049467e4e4782b600c41bf8e8b1fb640fc03d8e470a5e1d3421e874523424d2a7edc27902b600c408e8c01207a1d0c3da8ee187220e3c297843d269d3a2e0ad8031071604f4a0193ff0f7a06743a38afd1801361680a8ee08ffb06ec9ff43098a5e179a0aec28702b909ce9fe8f78810300c4139912d010240bc18493151c910c266788e49087a101c73d850125ba1b04203803100fa3c743eb84231a1d0206040912d04e600c4745902f1b0a0724018807d1c921d246db87bf1fb61ff46df84d50416158c2d681f906123f227edc03127623abe94f8ce09b0b2bbc72493b9217a3612584c5e70bd23f3c12c82530b7e492c58485ac9d1744b492080808613492c128415d850a08b2040c081225a09cc1848e4927b600c47458e491d6e1d243a687450f6e0e442978afd055e06743df815b02ba0e2c1e193bb0ff9057631c8eb70e9236dc1178f6b1b0a16f4757820b02ba3f6a184c273277102068968273006201e404c902f25064b9ca0d8cc101021d243a68db70e8a2fe41fd803115fa0c242f285bd1ed633d2184c19d19821a5c0188308a837101c73d8e490a0210f496e86c1080e39ec067851518092f9e666850d198902060188eb70102047c5f3528387f607f409e86cd25de4a0c2695419a64e032c134829ea5e7143473d4ed38062049497986a31da54b9e1fd907325320d4497353e7878616ca9eec14d053d4b9e97382d70fda17042f25101880244024b5c9e508f625aa9e3c1fd239d469e1f684d2a25b09cc80050bd8b764f1a800c15b00623a1c679482d82b63002067ce4900623a2c203882c8147033c051427383ce09ca6dace570fd5305667e812119252e8e89490470bcd2e8618980ca96a70ef41d8427396a609cc6638cf1037600c49e7852f1b6909ce01882731982101c5d0924122aa330a5d0c15b199109ce0e4815b04e62d5c679427383922d5c8d381c903be056c018811d170a2e2413c91e923ce009413980c5019603c421e829f1cfe4a7c1b28d1319fa1b1419a4b7f86da344a5abc551279d2d4e5bf8cc116a63054018840717422e8c9ee8f1d00f604743da803522fe4f9c3ec802522592d4e5bf8cc103be056c0188079037a02646648bf316a62d5c20393dd04a63d6478e820b071e01ec3aa843d023a03ac8004f598f661ef46db874721792dfe0ef803104f250646788bff16fe2df420393dd1e3a1ed403d8391023a14bc7ac503d806240f40ce8afca83309e40ef815b006206f40bf852f0aa20e443d987bd1b6e1d1c5c38c0119e62e0c203915ca82f1edc3ec917ea50f1b341fd85eca17b2bf485e8f669c73187c228481b9c722fea0adc1eb02b64a1c40d8cf0a0b701bc82d8072a82b502c129825906921ffc8de53778ac64dda3fec43f1ac11fe680c86730c8205ea3f5c29f280a095c1d0c34d0c09056e2c381eb250e056ca0a85f107410c261848c8a874300c41bf807d0e6e39245b58b670ea21d243a985390a66103401e85b914221e146db87bf0fa60e841d1821923ae42c421484e30ff21ff406a87eb0eea12440a5415ba50e056ca0a8aef19bd505694381eb19ea16dc9e3541388d646a2a02c221280950460978f7ea81f197c32d85b0a78f00c49e3540d86da0962a05c26304ce05daa04c0f11f4d501e94c814321615016111829ea8070e441c7852f087a07d413c813d269d500608c80af0c554e8613193a0a07b00c49e7827923d214bc0128391018a1ef407587471f05056e81e928702b633c28d0c1f523414ffe13c93cf23d200940b08e0701954ff63df8748a7f7158c79253c18a5e47ca7f0c1f502fe09441b6901882030b248ac800f020138463919018879b0db4128415ba50e2fe4943858703d6056c75b822f00622d9c5b58cdf1fc238420add28700f202640ad81eb006200d475b874d0e8a01440ce87370a5e161c11783cd16ce2dac7f08cf4879b15cc12982570c0216b40fa83cd069a0af41ba482d88f239ea1e6c5730c021c7c2d6425f81d64c0a0add3c117f24f041058587006200d40f58e8b1d6e1d443a4874d0f0a36dc3a28f67011a0f34068820b045e42740ec825f02b60cfc5b5882ca783082c01881eb27814fe636d8f170e0a1c1c4fa53f783764b829a3c6110c3619749a353f5824a047c65250e3a1c6208a96dc1f525b54fce9ca88110fb644fa9f8c5731f6a2be42ff891108c6188c18853ef88221e729f6c1f504a14fae02183b4a7d3414422f83b6a7cf2e845d181df006245fc3eb87d50fb21ed46db874507224574297924718294f962db85cea7c7197430053e1890a12da984d309227d)) (q (ReplayFast.packedGroup 6 0x4f4906506f80ee41ba74dd0511d3516462c38590a12b0fb484a4f7583ca3dd2a4fc02f0e815276053908f0c51074e37285fe820f01ec03f848b00061e840e98106a937086c8c554138f7e504aa4cc0a7025a127c0a18114a92f36ec94f5495807a1ba420c90138c0a17fc1058563202551be203946e8397010c0e54edd88323b72947c07f1e3a4a3a68cc1eb03c63462846d08d097136ee00080051b753bde210843d1ded524e0f18e84a1b7436c89f5491825a0212a47c0431b7952361df8ebea9170ffc2ae91dd072d5226102911ea89b05842bc944ca90f08548a450f5883e43d47c141c587720712a42d13f1fea1f52a41c02d24d936163da87451b0944462009110a90308142f4547f922208929b4c5ff12221a327cfcf9f26d21d5aa3ecded24e63bc29f2d2650e91428620990a0a78b07ac9e251f1a3e247ea7eac46307612be657c8fd4895714dc2db837f1cd21ed43d084ab27c951ee203918700024522955d01901893e1621f92aa881747ec7c285650b6e102c2fb4e079c0e19343138450864b0c940bc5479803601ba308c6110c324c92a3bcb0b28ee2c3e3828b0ea8ef1bf456a4b0f8e162c3aa3ac24305724e02a39c74d0f6e3e62a38c49902621332168c4a305a14a4e77f87d6a087029c821476f8ede4a4aa37c509083a43bc7bc52618a0a1214930546da57a13f42ef84d2a77b07c410893bc9c3b4bd470e546b882a51a602183b31b3601baa33c76b0fa542de24d849d07da106437491470bd217fc35d90b69097212c3ce51bfa1b6107a103c20721e71b0c8a3507582423df2818c40522c12e8609992008f2f0fec879452b832614ac2c0476f827a029c5d09072825709b4095876f0f2d38e606e83a901ea41d42c0805f032600aa53dc2bd0c82293e3948672949b46f41bb83492372019412948178cae148c40b4a4ba5761812314c0a71eb601dc30886191bea3d1c31480c101e20a7c992815f02f600ac3268ed88c53029c6fa90312606114421891be8c23184471c46198c5218642284a3994f629dc3818a66946b28d451c8a4f14960b8c5264a4f85ea0ba452754658a1627bc4fa846d13d5518e37e89d6a8c34fe44fc544d8b7e14b2726c4931f7639343d4460fa89a376a22ac4550c1d13be82c807089d313bc27483f2a8bf15740bc545d87f61b048a350b9824201ea780c03521711e1e32186728ed71dac3c38f00975318945d45137a26e4a52a2dc3dd07b60d341a386949f033c7420381eb1e9201fc003811d1f013bfe78e8f49000e3bfa6e8c0051ba1515e0f38e86a8a307e40de855102fd4ed60178eaaa4f347f489f5207a27e43f47cf510783c642f27b0c407006a481a791c5bd07f64502751c02d1d0d2e964e289bb05c22732427c9fd0b1a267a312c6250422213a5cfc7d70faa3c746db8f60909f1894117884f013a0a3c146822513692e4e20390db08412d8e02e802a965f10048834b2187ee153c2f243cb87961ee242ec203165d216610185511e45213e42790f716c6189242ad1891069213e03a884f1d4600cca288624909f1894117828d05064ed41b88b93051e0e1400e9457040a49e41128ba5070a0994131885910aa217442782e1046a2c845cf802f1bd52e965d28bb1080e516686d8822a8af01d4133826900561894117828f0506098c0be8177039a169c48c53b5a76a4cbaa2ac13909f9514e0d18dea972718945c9803328a308448a453b5a4f218924dcc9b913860bb44eb53a9840a2cba5b1cb6326fb084456f50f780ea51225c9c07527512e360f5802d1d092e160fd911e96f302546fc4b71843616ec0f38a1096ab079c85e4b4d83f25142597c26704c615740be4b199b6e43da312cb2f169a2d545c285ef163200d40ff83ff080e447c92e812d02722d0c8c486250c320244047820b043605245c68b790b7a451c20c8edd0da52d565c98b5505060a44131826926fa2dc409d9446a6fb2e4c5ae8b5526d62c625aac09516ba171c31286190c5237e498a8b7108a22d5436b843f0d5227b25c9cb9316e23d660fb911e9727101c0fb850f05060a444b084fd1726025408e80f5083a1f5c3f184bf087a4cb25c9c26504c61a5c354869f16aa2e4c1b6832e965f2d345978f5916ba4ed49be8b8522fe1f5c3ea8f1d1b6e514c0ef9450a8a73d8410d904517194df6133826322fe1f5c78e8e690f0606eca28817b26fa077c0fa852f000a01fc5aa85d705e645629dacb2f163200b49da937da816077c7434f59965e00c4203826704c61ff40fc9451163202647ac937d072151460dd940aa89f0fec81c544d9b6e512e3ea91a4a8930e140218ea2a1ab100420e90d50fa9511e07a80c4a88b081c92e544380ae03d2a20c49925ad50fe041809c8ec71d8c8f5543d87f640a436385e6a64700348b8526f805a49ba87fc75121fe3bca168c0a705a24c8a6e0c2c702b23702a1dc43d259d4c2e0fa930aa873077c12854378a361cba41ec557107909de13b855502fd44b63ec811d0e8a4242876d0ed26b1436629790d89deb3bd46604f258aa216fc0bc815f0b0a3c9250cca191ed244b2a1ac55d072d50ce79e902aa863029c0a0542f8fb244faa16c1f5037a09e4a13542b88a6405aa14c3e309a5509e065802523d142460168279006e3cdc027819d01d64242a12c1bd0aae4f3a5abc1bd16ad508e0fd8960a843) (ReplayFast.packedGroup 6 0x40ec07a9241045a28de6218c91023e331a116c1f9016602f40dd8a3714ca094c6e18349032a46f4a2e822c94cb015c4489062946f06ec0fc8a25a48e51e41238a51148a288e0e78a3a91ef02cc05e87eb021e030447b92c1237a496c1a48a652082434480c8a8f144a288c0fc8a37147315442d94a23821e02f48de90d1151e4064532834d0fd629e451c8a22944b0e0c1cc8175144a418a511ca231aba05d42d94a79821e02f48de90d1151e4064532834d0fd629e451cc521147129e636a901921a233344f681df02ea16cc6c98e4518fd288e36a8a2314f2317c69c8cc898bf1a8c3508d5494471b546668d591abe288c62f4fdba75e1812737ccc71922048c67d4a379922310c66382c9146d23de15a88f7037603d247bc7eb11ee503c5c048f791ee098c3ff815f06ce02f4820905b00ae22449424a3783ce28da47bc2b506ce02cc05e810f14d203d404a88f694d33e9447b47eb8b0e48ec3f54a5fa4ae223a4f6ca5f14a20bc451d48f793da3c823f5c7eb14d2091c47b827d1cde0ad48e04e6f8b0e03048b9891515e214942b08383072a165c1eb83dd109e18142bf48f78fd629a415a91c122e62454578854904fa02cc12385870182098c47b8a4b14e73e542bf4a4b8af616f420b884f0c0923de32f8549048e092c50c8e210b7a0a4c8de8edd1b3e4ca48ca843b0c561abc3728a4a91a729dc5398a2e906f0d2c54944f989f220dc66248a79cde234c47b82ef114d3bbe02f80f49c4b10ec34a862a909f19741a693a08fd7213c53482530fd605d44fd4b0781664e9c94283850b01213e4ff8a6915ce213a576c58d13f92b9e1a4865f032e4e82549c9ed02a12a3e1a5925b1e410eae292859707561602538c05f07560122534c173049a27ec3f5ca650fd51fce3f98aec94cb06ec82047eb8a5e161c06082b504c629945348a8914e20e0c77883d707ba2a3c549865f0b2e1fac2c14a938a5e1b2a547c3bb01e92a260328d9e94e329a4532852f0b0e29c40b486cb10c64a1402f83ab0789218e431895894e314bc0bc815f14e246f414b941494eb07a46284a718a5e098c3ff865f0d9529a6297917294bb289c2c78a5c94cb14bc01080bd110e05e412581f90d96197c05e83f107de0f7c1f3858701820ad4131827d24ae13342698727237a1b4414986210fd615fa531d2571085221e451858f110d28c653a858b146127b67ed811290e329c452982f11479165e0c9859690c7163c45e46cb951e2a4c5834691896a12cc48f459783324a12087c347056a098c05e89ed05ae186c0878f471ddd063625a84b313d50446544858b15d9043e0888e25056a0d1c16b8e1906e202f44f68b0d021e3e54131861b1c8e1a443108edb0fda0634942819b056a0f8413191bd018218142be85970e56055c2768959125a11b4491459786e2391c2ce859701ea05e4125905a82230ad41a382d71c320dc476d80bd13da04448de818d1c4a03041238195250a055c1f086cb0e5213b4438892308da218a512c05704a5288e0f986a9148128865998b75024a2d624f6c34713da3dfc58649ed87c60fa4a5a4837906e27b453184e714d127b626f84dd14c920de5118a2109b628923efc98f13da12c44fb46d987523b1a0c6c15f0db106260c68188868319fc1a08ae7106e07943ef546d904651ae87791a8a5e351aca5451f7887e47dc8b045118a221a7c9784803900644fa9a9d06b20c13f0e03a94ab0b7a0814a26849b093a3f0c3154f3b89260e0c1fe807502763bcc225946d099a4d4c28b86871e7543e60a490f8a99b086c2fb54b587b652d2a65c1eb1cf145b66db879d011e120c8b654c9807a44ea816c02f205a3ada809c03d081a404aa63c66f1bda18fc2f254c5880e1ecc3db8db70f7e1f6485891a909ba1072a56c0a71f0143ee3cf90fb0f3a201c3d985cf095e0e320c4c189005542068408e1f08c210d408d43cb887e0f2c8aa479787f6124c360879709a210f4a5654c386fe41f2376c6ed06aa13ea892c3dd2249530665b903b186952fe31890990fbe207a080c7650f060402205c21b081552f622792bca97713b484054b98c4e188425254b78592321a582ccc90592324a3f2c43f0fca12fa3e4c4090f912a46313861508a12a3e5828a8f0b122a42582c58f0b1a2c12a22c139288952d658682d7014e128c83754b3890a104401a8f74a0bb0e0c859905ca17f127c88a9071029e2e8485f5029888e113c81454b182724802a57c09f1bf12cbe000929e953b393c78e8a9d165d52b608e8e4ea5274a4c8bf54ab8b7a10648114ef98a1e3be2a3bc3f705b14e362a38f0a9df7010c1de8efaa1f3142487c5171a2e24e32a09c80323c1444601b911095530fb43b34a9da8261d2254cc43308620462180c12d20750bde17b8a99060e0c0455f4a9985ee2aa41828a9885ef0bec17f82f715392c3e0c18231034d1eae32b82a9030a1eaa55bc30305e22ada55dc2e305fa0bd455d4b0ba8ee2c2c5878ad6a953010c1dd8fbd00de38246cd93eaa94f027c70154a58776010c0384d1983ce3462a3bc6db28ed383e0d98e0ea56b01dc95a4f09825a3c2285dc381217536662098d98a89b1524a26508f814e423a103c3ff040d09de0e08276a0d7126c835531f807e4c7aa51c64325d552860fc8fc896d318945b44bc78c4a2f1a7a5c40d1e952a7e20b8a9ea41b)))) (q (q (q (ReplayFast.packedGroup 6 0x36e05e8837033603041bb8a8f056a20dc36c818d0b2e0ff40cd8377223e05d46fc8973018201d43f5834b109e299c28b872701ea2a2447b830709a6018c02b91730b66181424a83e9250a340c0e391ef12e2036c22b8a5692e720dc03a80c1056a14045268df9223e05a4a219284906f06340608837017a40ec36a872714ce298441b80bd20761b54392818d08ee29da4b8ca1f00ca25c241bc0bd20821b640c6883712ee01945224837831a02f482080b312e6021c1ec80bd106e25fa4b9c84f031a1fac14b80bd2082043c4b9807500ca015c4c6928502d2288a4c6c075018200a451b497392e602140328a5092e7030403a8169146e015c4bd4899930e26342c78972906f01d402f806513e200aa3f9c505195d137e4c2897109be2642267ca5d14b106363f5834b021e047492d818c84131fcc574418d8182066c42786d9031a0ddc393820901661ca4267911f023a01d4045808507b2027c031805720c62662267c0c10336213c36c818d06ee1c9c10487eb099e0ad40ba80c1021e066c42786d9031a0ddc393820900ea1ca43f5829702d205bc44c8eef146d133e060811d00ea0ff426991b907d2021c02b88368413047479088f7060e18141048fed02ea0fec2f5430787ae50a20c6c11d0fd60d2c36c884f0336043c060837724b6063479084cf224a3d4436086050413082462f830703d2264c64a8f651905264e0f4811f186a3d946234307995207947b28cca831b043c3f5834b023a496c42780c100ea264c0c683852082010c9428a6900ca0c1a259ccfd1992048c6494307823a133c25981690116224c6618f29060e12d62848ea0860f2aac1838ae4896712cc25884b515c912ce56c84b315b529a608e89f182d202120c6c11d1326043c3f5834b052e213c4f8818d00ea02cc1a582970182098c045808507b20f6c449945b00ae4ca4942843b04fa293e0b0862a831b047406084cf00ea496c0b48a3700ae017c0c6808713be224c9948cc30b623a847944a3784fa02cc1319285274e0fa41f5922f1c4927c608e8075033627c41ec809f009220dc04249f1823a027c0434995997a27c4669499380ea047406089931bf2447c5268169250a015c6cf4993823a066c1bb8725021e1fac1a5925b13262654031809e932b1fac1a5810f023a496c0cd83770e4a264c03a80b3132a022c1ec899920c6015c04f49f18246321a4ccc89900ca027a4cac19b06ee1c9408787eb0696047492d8175151222624c9c11d056a01d4043808507b205d40b7816914f222668b985b31cdd1f7e2828b92831b04740c687de91270f5c1ed84fa8b6316c4449899909b6264a449c4dd09be27c23f5c2b503360dc236cc19b0c3b0d24112461b83ce362a0cac349032a4e82296c50b130908fe30d88a2845b011c20b93708337066c80c82b5018214b405e827d047e08b407a8eef00ca01a4421861d2509066e15a80c10a5a02f413e823f016608b407a806500d2017c0cd861d113e00aa30ec0c102d2057ca0a86611305186e44984771135066e131865b2476168c3ff859d02be066c963423f912a48bc44c846d08d62294527889c833708fc0cd4597821e02cc05e89948a5b165c29687eb0c361874737461b8a5a1fac51b4545823e321a296c1bd045a2b9c327816d0b46154429682970c3619742a286d90dae1cac8de46d9856a06f4573816d0a5a151405986d9023a08b40608a4d1dde418a526c3d907d213322a2c2970db2047411680c1056a03d477791bd21a24a143938a2107b20fa4269452d837a2b9c327854502da14b436c811d045a03041318a691e6231fc12983492742065494283d91db2134c3588a4c98ff0ad48e0822c98bf40046224a69856a06f411691c1016614b408e810f04a60d245344ae78a5a098c79e8ae70b5a05e480c815f0ffd2b9e296822d15ce2a241294a2587060f0a296c52d07b2289253cceef250914b6125811d018214b42cb80871e42134c1f48a258db208b415a8eef106f05a49424597823a043c05989948a5b0474087864b03f202cc29690730232128c36b452d823a092c7d28169106e07e40ba864b04921b643f580c104c628dc7908f3d099a44941f486891e621b4429685970ffd20de36c822d056a3bbc3939285258246f41f083e9245e0d3463f46d9823a08b43f5810f0182007c1f3807500ee0f7c1f78a7902de289441b9257146e134c32592bf0e4e05d40fc91bd0a3e16b4368834d09fe188c36c4a2587de0f7c03b8075023a03045124a7987de0f7c03b8075023a030453c84d31e4129e615a80c1045a0fbc1ef807700ea29e407a872700d2293253cc11d144b1334790422d922a08b24f7c4130b6e4f124cac83724b523de1ee91a685e70bcc4e582ef13610bce18382f3134518766fc824b223d08b613e82b5045a03d22d8c9f913de139c4ca422d91ee043c83980b3017a1fac06090d1106e16c451b822d049625fa116c7eb021e23dc83980bd21a2030405988370b6228dc1168f3f037618745124a65a7d60ec420b837a8c3b06ec05980bd0ac2299430e93a704a60654a0a45b1856a317c0dd80b304c6503c53c85b30b6215145738f3104a6015c83183e107b23b6491784cd09a61c9c3428c7f89fe147a62fc673151f492c39484ce94f306eca078263049605d482d85b306ce19ca116c2b5021e23dc83980bd0fd6) (ReplayFast.packedGroup 6 0x321c64587730145136612f8c2f0ffa1364642825f185e00c4a2b8c8a89b3322c12f8a430d9a13623b9d0450f8650bc64a40a381462f9480e90451fd2324464a91fb1911136612f8c2f0ffa0fec0fc8c8b23220c249088c9484bf028c5f2809510260ff46469277190e322c2f78c9321a204740fb81bb265e3214354850f0fca14bc783817f017a3d52051cc8b04be30bc0518c8707f244d40fb84d9192a41146498773223e32323b9c407083e1f5c73487350272321239ac5b903d23c6226cd485191510ae6db949a814729346498c8b005e097c6178b41168a00d420391870146462c3ab87590f061ed43a2839115fa14bc3f5819d03ee4cd40bc40a3805e322c5268c93080e461c648825f185e2d045a284d90a5e07dc0de817902b2086410b8b41005e101c5a2803506fe45f48ed914b0e8a1cd457e8f8308560abc05144d9880e00d4017837f072232843d987bd0f6e36dc3a387d9011e2bf48d2834301a2060c15787610ee6052c2dc84d927dd2936645802f04be30bc1ff8407149a086c64a8ffb14a314bc95b4a4d95ee322a51fd4451909097e645802d1d0e322c03c8b471686077c12f8c95227e1f5c78e8f7d147e293464981e7190a1b341848c870aba3f7c8829286949b322c12f926f1929097e645825f03d6079c6498c85149716f496f4a498aba40a47ef4a478c924482522d0cd1fea1eca51fcc2f147e07ac60a4a3f985e290c6468b43147d290e6178031253e323251dca430fae28ea521cc2f14823054790811d0f6a09e41018a43190e15747f3817d02fe01a46f94a4380623b82520cc2f03e228ec03ec7d70faa3c743c18db71b7601f212fc25f191928ee9458c8c9443078c6e8900a84bf101c12f468987ee499c835855884bf189401691550a1e39e420e87d71e3a3df483a8a3b147e01dc092811d0fb21d140ef84a700f2097c65e8a2107ee3f7c2ae844f088e029c80f902b274e17b43158689208d097e312802d22aa143c73c841d0fae3c747be90751476097c51fc1df094e01e46438b471e420fdc7ef855d089e111c92a902b02c217b451ec6b70c5528ee287802d1cf210743eb8f1d20ea28ec287841d0fae3c747be802d1cf2129c51e81eb1d1528f6287825f84be46da127c30b049d28ee0f58c92946f07ac65b4a338b7a146c76e85208b27014c23a859286af096c19d8dc7144d08ae1ab8685228a08ac3698f230da128c638b91448ce30af43384a2d857a1ca43c3468d869a1a32515c3552641289e31b8a8a9447190c1614189831201c250fc3291c55283e0868e7293e3039c50749ed81ae015a4e5c42f21ad27060f0914c933340ec1fe855d1fbe4414264927c932707248ff4991818e032413c8140931b13142284985898611424bbc587010125ce1478283039a502a453c02f1ed61d5c3ac87b50e8a229c1c849718c4a2eda469cd691d6d229e2c58afc913f085420992048d0310142db88010f9617d4404878f1b6e08546cc8ddb012608ec90d833d2646139491f868123bd22662dc8db091233724735882e911f36cc8c5478b842237243c58238910f073499948719b6e462a41bc403237d1fce4e082e113950e561dc8fb507ba17141ca8f0b085e3d3a3f5c02f006a101c20f9149031a3aac3ea8183055e36dc587808f0eee1e6e1a180d10f3515662ac905c8db300d4650464f8a2633422bfc9f513ee1bf44fc452595da27fa267ccb30fe632c21d5c1e51ec90e9e0f281eb18950c1e34a8ed885e30d241238378847f0d34188419b805e063620390f4821f0fbc1f4802a81eb06c4963405784f2015a06dc3d907d617b202fc3e511264b2c27d405783360ad402b829306e1017624d84fa80af015c2c3923b00ae036c05e80b3031a066c02e80f507be0f6402f9063047d017e0c680b3017a015c0cd805d00be071c53884ce80bf0ad4087818d016602f402b805f0336017436c81751dde289c4f68a45147608c4654405d8b0e381402e806902ca223c448802a847f133c7328898838f071c5188a6e838f071c51585891459071e2c6858f14d503d602f80570b0e02f40c680c1056a234c07a864f02da05d42928fdd113e451c58385611dde0e5207ac18d017a015c0e3917311a6017c02b858701661fac14b86d9109e043c06082b51dde03d20e3c887128d03d613e82b504c628dc9d380290a560dec71c83a71fb5017e060819b031a02f402b80f50db2192c02f81c70b0e0594702805d00d2082411f8b06838f030436c818d017a015c325819b01ea017c8b98a891315017e2c3884f02da05cc4698e210a4a15fc5258e27070a105c11f8605160e0f741d5839480af0ad402b864b00be1c94339405f8336015c07a80db017a063402f809d0182261423b898081eb1c9c1bb405f831a02f453b4057856a071c06d80bd031a1fac14b884f0336043c060816901ea015c72f8a3680af015c02f897e838f036c05e818d0db2066c08782f10a5e0c1c0e388370bce21c451f85cd1a32313a438ca55039e290241bc18d017a066c178830703c2063405e8a3e8b2f018c07a4307995214bc51f81e50bce3322178c0db017a063436c819b021e0bc46548597060e28fa2cbca53148e073c51e430783ca33242a881e318ad0bc605e818d021e21c40b680c1021e063405e88a70fd60a5c42782b501ea28dc02f89ec838f290c52482f11465)) (q (ReplayFast.packedGroup 6 0xe1456f8cea9c03197c14b829b0cba3a9a6f9c7670fa937460c1879b0eee069a54eca9d22a1371e0f193b09b8700b48064db388ae24b26cfc38507060f026c9c90f11d20b8447c4925923e24946c5c387070a11f4238887b237624726b4c46d08f621f22acc3f70ab1357e04a94909abb03c47e54d59851239525a9c04316a5355610d91849a7301dc24c944e9a33185c9a54ca184d2413a64ac4cb01861342649c0cd273a0312648cec321fa44fa647c88f0fad09a613480af0cc532360cb8e210bfd322e32f865b15e132263928670990f126c3314c85893a198a641c2111a4525ae4b589da98ff11ec4f24ae9999a07b465d45838526160448845298b02160c29486f308321812088c11115d1317e02181990b0130be1118edc97cb10442428f74976f0ee47da4b478d0a18fc38b86d084d713247e041a5854a0694895826a968b080427e4b438d161b5a5a0ccb1165f143c6574b1983ca30d22b6c56d196d2c1e0f58cf296033c440128f5a95db07ac61b42b5837e01cca3c82b502ed02ae03b803f015528ae15d834914560a7c06e84fe84930ae4124837295cf0ae4124837095cb0acc18c83708b2f03642cb4adb9d0601fa555d051076d2aa68559220867f03e419f4a8f803e03120c3c657030e1e6a545c2b306320dca0cbc5ff032e1812544c3f70aba17a253cc3f7271929c62958581071200aa537c5bd0bfd1136222844d1e25182e35785e48a8307c410893bd0b72001400081d71b6620ba29ec53d0c161502535c03128e6474a47bc2030bcd0bfe17f88f694d33bcc1b08f9094cf125c34384d294c30c249104a4f8d6e1b247ef855d088e293c2aa4a5d95fe2c043858ace86a70d4c16e452793ee27d438589d087df0fd416c844308924a5c02183bb07c60fbc24b83af2892149c31543af8cc2197c1d74a5983be0c2252bc57926c5295679884431dce2baa529c289050a055a2ecc5d90bba0fca3b7c3f508961dba526d0b32955290e24985171c9a132a520c063019128fe1e289189477282410180da8aab080c92a41d387d60e241c383e10aaa16640e9862a945319242284a138d5e1aec76c4a098d6e1b2476c48a787fe04b490487fb013d227e09981fb09f91e96149828503991dd601886cd246617940ef902e89e713cc8e8433f867e0b2c0a587750f49223e3f187a1226612ea3fdc1ff24b91fae203929f22c200047db47e586fe43ea3e5c49f0229136620c87b3155213623d6c5b7080e07ac10d8a11000a0004447909c8f2f07c48268801101236dc3a98ddb0002474a2fbcf6b0eba20442dd821b0826229c2fb476d82861d8690b90b08d0305248d1848d1411165650991a28b2715b40f08cc88adb077c0f18c4519e615b4a2a8cd88adb101c108922319fa15b4597918a8adb488c58c8cfc89b31ecc3db8d7b0fb214049e9436181520d8223fc459076d0d8609e8279088a032a19cd15f02ad0bfe1f6904b20f10a0618487d68147145c3cb40338066028c64181e303ca07846178a3f192508e60d190e0841b084476840338066322a094c0470af60eca093c50f211900ce26c8c910146320c5a38b43006630bc0938c932502321c0948c8910461f5c78e8e6900fe047452083f50736112c779852f0a964a72094c0330252028c64184d9192230bc0938c932502321c8428a40824f00cc6178127191204a47f493b9190d04a661784d91922028c641921317c9049e0518c83006630bc874882327622f943eb8c871e3a3f7c03f844b147500ce0198be5024e321c0948fe90d023222094cc930146497c641412789b232440518c83080e107c3eb8e69024e41fc64941278146320c203841f0faa36dc3eb8783291232346dd91548067101c0518c8309b232440d1807916822d1420f87d70fb61f643f18e9d0e8a08e411e8053067203ac07780ed041a1d843b68361190e00cc1408127191e4c1c2848c8505fe3234094844b027628a21b0c4d9192200bc94f8e01191a52246494127968a2d040518c8309b232440d1841f0fb21d1402980ef01da1f6c74e8239047a0ce410687610eda1f5c3f180790066323c2848361191a0a047d982ff024d0a060518c8303461f643a2805308f611bc14042ff890a3ecc17f84b686c33bcc0b8911e8067136464880a31906068c20f87db0e721f543df87d90e8a014c1fc87cb19122d145a080ef01da3a7411c823d067208343b087ad0fae39a420a80330502199423f8361191a0b7c79d420d81460834641447f8672028c6418b4716861eb41b082130e6a32547e18c928503028c64181a30fb21f343ed87390b2a14bc95e8ef3087a3234287847e8067322426c8c910146320c0d187d90e8a014c07680ef0fb63a7411c823d06721ce45a08b4508a6164c23a8563030e16541db82810a4600cc3fd856c8f97012c1ce9157072e1dce23a8f0c8deb37ac89f819d0fae05e43c1907a89b313646448c8b0d0310048c480a3106a320a26ccc8b09b2070c8ff83bd008601c4051809d0d02324c2a882051f9a40ea340c4d915de32540518c83080a436a26ccbe50146320c7b08c8a895b08544008809100e1a043e5878f0fb6366411d870723c100ce0518c830066227a12fc50f1cf1028e0518c9309b2321c645825f185e101c8bf87d70faa3c7473481eb1e9216e437a807f0ba2001c297879d1de612b464640a389b2) (ReplayFast.packedGroup 6 0xc4c3e844f18e0e1f9a178c27f19d60e241c38e1305e213c47d9890d1f6a243a278c325023a036c013831309e10bc6192811d05e2369a193cceb064e09fc73242f187d2009c08c82f102291c0e7db870b0e0a2592193c327074f23fc07ec0db06260c9413f8ceb04c6192c44e8027023a0fa408c869707060e9c48988eb0e06336413c811d07b20e0c1c28b47011607dc0d680fd1936325c20093891dc503f61c1837d070a03f4a5b8d2f1a2e10042dc8fab1dc52d1e1c18b470a8a30e25a3c38319790e9e131864b113a0e0c38283a711f523fe192811d04fe33ac0138385019603143248f6d14ea130c47f87070cba1a145b48ed891ff23fc238890294eb0c94514c11d004e032c4a1c64907060e1c2284327864a047413f8ceb004e243419583270d9f130c065832504fe243406d86cf0627192c34583130da11b3e1c188f5074f0b9413c8cbc864f0e0c1c38a2901b61b54192811d07b20e0c66c86cf064e022c468942d074d1b3e08e802701950cae08e80270e0e19743428b691db2192471b4325864a1b3c19588a104fe33ac4a18e650e1e131c49c4943864a1b3c19588a119d629d42638943127929d619287788b4b0e241c192a2864b0c94367832b1142036c67585a5098e2d1c54345a58b4a09fc06d8ceb07120e0c014901916ba05ea192c5a519d6228453a827f01b60e241c18029064a2d763208fdb0ac1258e49c89438e1e2562383c70712861c1449e47078e1e1c1c4b14a8792ba1c1c49c4a758cb60cac1c483870d720a0c6e74a3f88f621e2195c27f06562422367c27f12110cae1c18ceb01b62a1c19545a592762462275c387070a13aa195c8a101b633ac01485a5147e1b54194832b02fa191c72a86ce947f16943bcc27f1cca33aa2d2c5a50ef128ee32184508ef3036c1c48383147619043bc8560947700a480c817b1276246a2d2c8a101b600a436a863f06520cac0be8389070615842d292c4944f33ac1f483d9004e22a4269870b114a288c955494b855e3742431c46f12590e864ac895d0dfa256a150c70312b109fe150827f074239cc0de802923d10e8613f82a110c6233c4a588db07420acc1ba8347039e23ca4a5c27f048e21b2431ce7304fd1fd601482bd0ff11f468cd80ca8c770c746f243a1837a4b1218cc349074109fe01383770fa248a418c827f07d60e0c1f0863a8fa30fac1c183e10fa20de431dc349069a181431d47d186ee0a84014920a89e3192406542f189e21bda150c86d054246cc15080db05e20e0c1c288cf0636025451f431b98ba07ac53a42f186ee0a861c182a1063e0c6c3e892c505720bc23e8c24d258917364678321929217344ad42a19e96036c01382a1064209342c2873d102a3a3c338473d90c625222c2c389070600a42b0827b02ed0c861508f4b07060c842c282f186f20bc478c863b9906236a2c2c389070a0a1c15c85811d4d0c8640a82bd12ae0ccc1a383788543092c01383210632256c0628ceb1be237344ac834d0dfa257206dca270706036c66b427f9e660de206dc3eb07b2036c2a885e484df220423d892281b73d940ce827f01b6492c71380db064237ec7b2819d0bbe289c2e3838907c20e142d687d10b0a43241a4938115160a8447289490c7614f43fa873d04dd1f467b2819d0bbe3cf406d83211c4e0fac1ec838900460f84013834d0d0a2a2c1b9828305763c6c7e080c884ff00a494840db81b624220d6ccc1059232720d4c1ad04fe06a2113c02902f1036e5138e2719d60e0c1ad822716ba347c7ed80da8ef3168c48d40db87060e147138b5d1a36089c1f583d901b6077c68e927d189643a47b2819d005205ec1c18b5d1c4e089c5138a3b1a2e0aa42e381ad0ef240643e88b970a7a252a5cbcceb0e160b9c7db8edb11e928ee1c18b99172e28ea5aecceb07060d747e68cbd16c215441c18b5d14753f6e71c8e649f9b33ac113835b1f9a39927d9cfb312be1c3c49f4fcd9be220549398a09804e0322113ca271c4e33ac1c18227175e2eb468f8a0906ba34ca113cf651c4e33ac1c18fcd1fb6098c32582271fea395476c4ff597320d745ce422784c60d6c0ce838307c20c9c504865f052e0a6c32e8b9914de08dc11388b29fb73d940ce8fda9fbb11b44944fdb805215440bd4fcd8c7e196c1f583d907120e0c1c3802307c2009c6e790191cce0a0c78d933a930b19244c24fb792c61c044af4f659eca22f2641c21b19053d967b281c31c4e0f647db8205013e02227dbc1c31f6d3f0e2a883eb07b217927dbc09b10d93ed638489029f671c2c386893c9ecb289c7a5c38319ad37ee1438dfa89d713ac2304f1987d60e241f083850b0516362c68958944f161c1f583d9298e289a789c58b1179289e4ac866519d5227632e86851db10a8e1518a26895f12bc44e4f0d87060e1403383c49ddf0e0c1c28ba70aca2ed269bc383070a34bc2b28d369d4f25644a7858d8b1a22f2713ce271d430e0c1c283c112313a0e72b8bb49ce7092c4364e6f805a3adc78e8f4a8c9f193c6694e6592b6256438589089cbf24e44ad870912b13956342895d0e0a2562722c95d0e02256a71cc5a31231389e1f583d91f8d3896206854099d733ac67b48e1846e24642d388bc9197238417688ea918b231446582e911c1231617182e1118933ae1c28ceb08020fac1f08e25043634546f9841e9c4b))) (q (q (ReplayFast.packedGroup 6 0x13ee436806511ea0fa41c383e1070a0a541a584fb08d211c2220c03d17c9074e48c802703a622ec220865b018a247435890188883031c48c88bb106211f2189c66108e1074e48c886d07060e1445580c71062244a0d4c0651225031e48c8027117623a4063886d123223f470881a90106131c08e816f11d21a5c0ba873d10da02746cf85ad0ac6140404081d3234a31b4165c43f1245074e1c287d70faa1f8c3df92c9130906a601381a9123222ec47480c6835323f448c88bb01864924393872311d6492439187270df623f432580c3098e21b41948919117620c41c18029070e0e14465831316861b5c47f867907820f0c28d85870096019c26b82cb03a63b1c14a8299044a05e44598ca911ae1b8441c88210ef606a445f88b7055a110432941d389ae161c01486fb01860ca4131817903a608a43d188b391c222ca3d1c8ff1952235c370890d10710b2e26b804b11fe21b41f48385045e02540a092f501ee52ec48688390f461b8447d88d7059524363bd81a9117e35a445b48cb84c60fac1ec8a130bd215440b988cb170123f64b284c7123222ec0138943019123ae47e8a3f1219237e4368383070a0f041e180670b59232632d863f1db1231646288eb1192237a4c2c4d518c5259648c802711cf22ec062483192320e0c1c2883111ce0a441418e4b117648b430c84c308e1258e1c28a24917721b445cc383070a22aa418c91910da0e0c1c28831115701941e148318cba1a1448e8a088d5722ec45c84dd115518de2a8860a854718dc15188310d5525367948cc08b4b16949624949851a0a92150c2a112b923d647a873119d513d63c884f492770de407e491d87120e1c48e49298c8e227248fc383070e19344c6479587120e143ca491d84c6192c31548c985ea232248dc6850c7e3f62489c79112861c1a487c31511e5235e47d82e311ad23fe19e833711f523d64b1890888ef1b54492922f08ee3f72145c28b052e0dc2150c2a1127123a61c183871309239e324889c91970e241c38ea70e7a197c45886471c2d22c61c4838510c615f2457c95d0be717cc4a7488385360a3c509487f87060e1c328845090fb0fac1ec85e502ea17aa43dc1852835161618f83eb07b217ac2c247038e06364a431c3eb004600741f08027070a1fd60cb8a710bfd1fc6467830311c91c0e38188ca8fcf196c32e872c8fa30c94496458992b2253c2c489488f2b063c2d085808e7f0a2414c81cc8dab249436a847b08f224f236ac87f0daa220a383c73f10fa1c1c43d473f8e7e1c1c239891e8e7f24a423c891c88fb1e44238c4710e7e24a423e892e88e321fc441847110f91e461f4838707c20e142308ec701ca13ea3c3c387070a039423447798c6e18b4473473f88ea11cc49e470788de11ac43f43458be60d1212dc30704b62592381c2f905ce237a1afc33705ce0d7a37ccc3f0d5230da1d3c291074d0a961a682a48dab11dc6c546cf814a3572305c5c10c151a660f0939a8cb34ea44cc465587fe49f2320c04314c918f617e8ab68b2f00c41c842bf857e165a31ac3f7221114ee31f8c8889e710d42794129882e04a2183c697060d13c62069494898b105c9f8442787b642da1d3c28927d10e861ee909486af145c72643138cb64d1a183cceb060e0c4c72f432b856605da193d31f053d0c4e48c8383070a0f0c18988811232019443643138626096c4ae84eb26790c9623a888086272564183c0fd123224ec3fa42f1829200ca12dcceb0db6096c1d042c388f62212152c3eb07d20a5c1a3830684b733ac07e82f10586248c80c82a511d218f433b8a7b0b0e096c48d42a599d60bc416189230c6a03f433b8a7b0b0e246412dc93b0b3a33ac4ad86550cf623944a488bd129e096c1528523062648bc49684270e7e1e443f7826d0d4214ea189c43d14110bc64ad86ff127103f648480fd12b50b0e0138a230f0e0c4c73a427f805205ea07ecceb01fa0c9413f82f1064e0b0c6758389070a3914491894909d6367431a8919125a253c49d8659084e3c4c291901911ca096c15187910f2a1cfc3f886990a750b0e675864105863914491888109d6218a192c2f119d60c941958e450df224641f08d9f0b3a49a2195c0fd19d50c96675832501f90c9e1c183870c860c4c5138450864b0bc46758e4511b622bc275892d0cb2035448c893b117a4064154818306ae2392189c383070e131451d42f199d60d6c732427f99d60d6c732811d004e09fc5119019019509fe08e8027255503e6543890881b703e406d8325023a009c0658a23018903f64ad870d127103e680c80db84fe33ac73280fd064a0bc419388f501b6009c08e83e9023233ac1c1832b1b5e22c407c8b49113a0c4c3258a28864f0e9c3bc40fd84fe33ac732827f074e243206dc27f19d6036c48689130dfa243c07e8a7504fe036c07e890d19d6244c37e890f09e20c9408e80271a6903f6675827f01b6243448986fd01fa243a06dcceb064a0bc419383830e06036c38288fb05ca2da436786d50cca34ca36ac38907060e1c35c919f0cbe2ebc4a6858912a91b3e07e8a7481b733ac381827f09e20c9406d831304f228a2189c325023a009c36740db864a047406d80270d9e1b52178c325023a09fc06d8ceb004e0bc4278870706261c0a383cceb04fe0bc42788325023a036c013890d12261bf448783138d16) (ReplayFast.packedGroup 6 0x77c0ce85a5034e2c3c11788e111b624241a48ed6863f246443688bd0b4e3c32183c0c701b61b0c1c18b9b173a284a07cc587018e036c1f583d907120e0c1c383e10b1a17ac32386c302e603e472b886314261c6c70988c5173503e606380db0d86220c2c3891910da3bbc69b8a1304ca0a0c07c88c48597161c0ef891910da0e0c2d2806707910b0e641939485530c7c484424b915e236a0e7c6b11db103f61928958818f031c06ac86d0616019c48c40c789f6073c06380fd01aa1cbc1658ea1060e19a41ec83eb058617943f38387070a2f1c76c86e708c2092c383425d8a0a4352125c389018e073c07e8ea1060e19a41c380d50e5e384c16583d907d60b0c2f287e707d20e0c01183e108a23254906824b1991035606a82cb1d42031c0e780fd060e19a41ec83eb058617941c1838707c20e14280871d04ba10f42288517123216742ff87b119e610743eb87d50f6a36dc8ad838e84bb13ec440892308de191206ac2cb1d42031c0e780fd060e19a41ec83eb058617943f383e907120e0c1c3802307c20e140a1833d09ce1cbc70985f308c2097406a88c1116a1aac45b82e7179e11449068cc884bb13ac27381cf120613ec239887881ab13ac2f984e7067a0b2c75080c7039e03f4183866907b20fac16185e507d20e0c1c380d5046e248c49c8e4908a21374268813b18f9035615484eb01aa17cc1c480c7039e03f475083070cd20e1c273872f1c2624642ce82cb0fce1bec5b48ed90cf2192c12e868b05ce0cec1af86330f5d0cee19d82c3018e073c07e86fb0f562512345c33b018e073c07e86fb0f56254a325c33b01aa0f641f582c3018e17940e780fd0df623b447784dd179a1eaa275c387070a13ac2f9c1cf018e03f4273872f02863a8418386690fce0fa41c383e1070a13dc27ac6e71d8e0a4476c44e7867a3a8406381cf01fa0c1c3348383070e0e1427384610a2e4cda273c92d018e073c07e83070e3a0fa41f0814308a613fc28082cb1d420f641f582c30bca0e1448c859d0bfe25742738d791b2a36242f9913d27a50cf619e84f50c8b031c0e780fd0a020b2c1ec83eb058617941c38385087e24b423085171ae2360ca3593d289eb0cf421e82cb1d42031c0e780fd060e19a41ec83eb058617943f383e9070e0e1439784cb087e2f2c76c86e709d71184496433d923222ec2378880859713ec0638ea1039e03f418386690fce21b41c1838707c20e1419e84611d8e0a440728ed90dce3b14228891912c613ac0ad8095059630fa275c86d0586031c2e68387070a3a840e780fd060e0cf476386690fce0a4476c84610dce0f8448c8963070603947628451013a020c993436384824c4a19ec8bd06c60cf40c283071d4213ac4a74363839e242219ec8bd018e073c07e8ea1060e19a419e8881018e3a840e780fd060e0fac1f08363045e0c7c4968473123224e42ce871d0bfe08a21b1cea10b0e031c0e780fd0df60d8a275c59d12310cf61c48387067a0cdc4ae8e1311e511c620093d321de0e8a183c0c7039e03f4183872c863f08d446d42c39d420b0c71c8307818e073c07e89190e66256445d84eb0fa10b0e75080c7039e03f471c872c84b722f443d894e8497073c0638702839f031c12d8919039e009c16188e707b20fac06381cf060e19342f2825b058600a40be886d04960c7c8e14307818e073c12d84f5060e1914395865d07d20f641c18387070a114426880bf16d23b64373846108e1191627a830704b6073c06383eb07d20f641c183870cb6190c38f894908a2134409e813116d23ba476c44f5818e256a161c3e907b209be06184d110fd096e0e780c7070e0e145168919117609bc43f82c312be221423a893109d6118428b825a8587073c5168959039e24641c3838504de21fc183851708c222ec3e8426f91ca031c0e78a2d123221b44ad82c304de092c3f842c392b20c1c37d8383070a0f042c3815484df031c0e78a2d12320e0c1c283c112b60c1c37d87790b0e0c14181826f054e46d2137c86d114a50fc46841cf839e09bc06384fb058613d418344fb917624620e7c26f018e21b4013871f060e1914123824b11ba235427d901901960c340e788f88c8b1c7c15e834d12750b0e161895e89f70d3415e871f06e913d639086d48963062c30144af895e249c45484b1127d12be34884af11290cae43683eb07b2092c2f542a5804e03241958ed684df0a94063825b0e52246445d826f12b10b0e161892688ef47f4945430b92c62462152c91910da22e436a80c7004e032432d83eb07d2098c3228ed90d2a0c2c152432b804e3852152c2bd10da00a4013932d0192191443e8313054a0dc4126824b02f1074e1c483850b1238cc39e41a9870e0e1423b89250daa24f423591bb125d03e6033824d0399031e41880c703a606a407c8cea8353031c418891910da258c03281a90d82244a0d4c9191062031c0e988f510da258c033863f06264ccc46486b103510c4e1c483830b461582150c2650d1623220e9c1d310da2464033824d013d074e0e9832310da031c418891900520a841bb8725013a027c04184fb06560dc2150c0c710620c4c675924b05410c4e4368b6912320e0c1c291c707c220c406383e909ea1c94436830f03a6031c48c83e9004e0264032831302361e1c238431390da0194392832302821ac435e83131db1)) (q (ReplayFast.packedGroup 6 0xa2e1458cad054a30ec0f18eb71e3a1f5c9098ce520ca4a2c67042b1974200ca152c28b195a0ac402582cb0562339c1fc855720ca3bc4670843d0a1e10943eb87e31cd20a945a28735197d0b2e67383f9072e3b242979319083d0ac65b2804b0cb23f7c81d8ce1087a522c674913f05531f5c3f182a5823a143c25c812d091600ca151c04b28410a2e025828b2226101c1fc9135027652c41cb8ce1197e157467382a1883e1f5c73487348517012c61d8099051633a413f829183f20fdc2ae8397037a2c22145c02d208a49b4673427f8f5a339a137c1e7197d09b6078805684cb02644ba425b82f205fc0b086510c55092e00e8e92831f063c2cd8e20844f13f406192bc83a716fc8118a90839f10d421b903914e506ae3268f0e835304ec88f80750932064a0cccebb096d064e00e80a720e20454847815701b2038c16a80c482ab35842818d6281fb1c043828a0481f30bb4175898e81b70b2401940d5803a064c0cc802a818f27ec2c789fe805345cc7108af0804f0e042428f5280470be4151401d803a246406383eb07b20e0c1c3838500460f042d185e501aa135c23080271b66351a013c0d5018e036c00e802707d61c741f0891907060e141e0859d0bfe14041be802908ae352469f895d09c245c206ac0c701b60074013891907060e141e08669070e0354228851719a9035606a891911762204237892281ab031c00e83eb12320e0c1c283c107b2008c2d185e519b200a606380db003a009c1f5871d07c224641c1838510da0f042ce85ff0cd2168c011865b07d20e1c2e6892d1d8e0a4414c8ed90d2a0d8c1258cda804f035400e80c701b63a843348029004e24b449c847308d6220406089228053007432d80c701b60e1c1c2846109ea1e42013c01d123200a42d1817a8047007448c80c701b61c9431f80230b524ccc00e8919018e036c39187170f22196c4368383070a073c45587068047007431f82a10cb6246406380db06261abc18385df123a231200ec91907d60f641c1838501fa00740e985e50b320f0200ec01d01fa03e41838023120a009c131826511c60b84477402781f2008c013893301fa031c06d86bb07d20e0c1f08a13113a198475989551256136c5d5402781f2008c4a880fd018e036c1c188e917522484509866108da24aa011c0fd018e036c1c1865f1752284a00ec0fd018e036c00e87270d82009c32f8022804f031c06d801d0e3603f4360872710da009c123824b05620c7c5094027818e036c00e80fd0d861b04393828b00470ac4509401d81fa0fac1ec85eb0bca089c00e81711d4d00760aa83d907d603f406380db0bca21f40d4834d0cba0cac48c83890046007401383850f2a15f453886e5051e3b640d5825b12c9089e0aa83d907d603f406380db0bca21f40d4834d0e421974195891907d20e241c18385175a089c3ca857d0dca3b640d584cb1aa612bc12dc5851daa0a92113c0fd02aa21f41a6832b01f20e241c3895311c6089c16f82ed1daa23bc70981ab0549089e07c8951018e036c37d80fd10fa238c84c881f0f260a9c4a9862d04d906a607e85c701f2246406380db0df60e241c385870a9a1664709895112a6238c477867f05da52fa0aac919117603f443e80fd018e036c1f583d9004e28242f2872b123e031207ec0f9123203f43ca894e81fb055407c8919035203f4113415581fa031c06d838907060e1419d85a50e7a05540e98baf258a17342be88b10dca24720e9c0f9129d03f648c8383070a0f0443680f90616019c07e827f035316644a740fd86be05d448c8383070a237c1e1865f01fa031c1c18385199d03f6200891910da019407c81a90a0210743ea87bf01fa0e7a0d4c26307d20f640d481cf04dd0556063838303a6356a07cc15504b621f412d82630ac6031c06d838302aa03e45098baf0aa20c6c0b785ac84b7055412d88fd0ac6031c06d886d07d60e0c1f086c10d761b0c1588a13113a395c5da93d10552092a158c38306410aa6123828a84b7055407c80c707063f0c66b4155818e0e0c0aa8cd881f30c9407c81710b1906ae1f583d90c9219342f241558ac60b2c4ac82b1119e05d40b8858d117a061447280c701b61bec84c88250efa207441987f7054e14bc0aa825b035608bc02583d10d2e175c404878f068a242415482e1121d0d162b180c701b61bec1ad871b0476257445783450c1a15a21e8c8e510da256c18288a1010602821afc0c70706334219ecdb71d850b2e2b182ca86772464786886c839f031c06d8383070e19240e78450864318640d4431f818e0fac1c183e11d050b2e46f89188563077c158831b05960c84063838319b10b2e158832503be0c6c2b180c701b60e241c18387063e16b41658bb117661acc66481bd07a10b2e0f281df00524be40be81bd05960ca60f48ca8864b158c2c4431f83be246406380db07120e0c0148387070a2ebc5d68d5b0d6634cc0f78d1f248e0f1218dc3eb07b217a2158c1df07d60f6415885eb05620c7c0ce81df018e036c1c183870d5e1634a058551175e198a158c31f033a077c014895923d20ac2165c1df018e036c1ec838907060e1c35983291766022c0f58b348563077c18f819d258a502c1658185018e036c37d82b1064a1dfc41386530c5e18b418d892912460304474847c8637077c0638383124e21fc88f831a864b) (q (ReplayFast.packedGroup 6 0x2642ab8b31165a51bc62081bd0b0e08bc01b8823226e267c8a487d50596158c026820b061616b44b782570dd21bcc7f091bc8663012c04c81bd0b0e08bc2008c45170e2e0c0168e6f0596077c0f3842304b22dfc664432b80a60614158828b24f2161c1178c4717162e3c1958e6f03d63442195cb910aae06f431281f915123f7c2e0844704b50c2e01b8db70f7e462c9bb929485630614889805283b31d7c6c64185851610040ec8185187220a4874811d03be079c65e90910e8a452a0c2c2b103b20c2c029828b045e0614871815b18850c6e3748c8c85630764185828b056230e418d8cd922023d2218dc05306360a2a18fc12519790c6e0de855100964fec89b42b1a6de0a2a0ecc1d91eb2014a0ecc1d905620a2a189d15519fd0ac69b78cd319b2208c3ea8db70fae39a420083810e6a42ac8588cbd0557120c2458143282200ca12fc4852302141464741d980a607fc88f81d8830b100495b91531046438c89b8deb0a4618e43ec81850e8a449c157918e83b3014c0ff828b006e10041c0804b01a60f140ec90e319a644ec56f913719b6082c2b185bd0c062ab420c81d122ce33520ecccfb26ce335a069c3ff03fe3f1c0de91dd1e49014e02980d3186a076465b926b0515034e12f80d2854b16e40f485d084bf012ca57420f8926448a029c28b1b86034c0ec820f0802097c41187db0faa1f6439c87bf0e8a455c8328c430346014c3b98ef284bf034c14581d9041e097c91180370096208c89d87d71cd20a948328cc724e24302152d0651a15097e14580d303b2083c41187d90e8a097c0d1805301d6447c225813b219e3bca12fc0d324460a2c20088230faa1efc8ab87d70f0639a489b865703b20e0412f8b7d1a16331c0f785b91dc6372485586330d3a148c98d425f81a60a2c0ec9065041d08f60f28592841f083c01b8401047a4dbc66c8b5f16b6208c2db9223226e44ec3eb87d5197a159c73487bf03de17448ab90ed0c661a7422a853e847b097c87181a319b2208c91194530fae1f6c65e80051cd21e0c74e81e51dc64564173823c84bf10041c0936f19b22d7c5ad8823226e1f5c3ea8e690f061efc0f285b91dc6372485591d722ae19f4319852308590766069828b03b2097c7f98caa84bf522461a802d006e10044118deb21ce20a495b87d70fb206740ef811d0a5e36120ecc1d901a60a2c7f9820f8616208c806936d18710766a4480d385160a940ec80d3186a0c7c65840d388020e0412f8823226e1f5c3ed87d50fb2195c78e8e690f063a743df87451ee2455c5968c3f0562001419e8b190b720c6c7718dc9213e44bc855823d00a61a9434d8523041e121c15580d31b950ac641187d71e3a3dc461f8b2d08021f5489b83811bd60cf418d425f880231142c98cfd005a097a0ecc28b054a07641fc8313196232dc200838110461f5c73490ab0e6a122c1588ca886270c4c1454325a0e200ca190c7d70faa1e0c6db8dba863742ac2438e6921563b8c6e4848906350c4e41187d51b6e00dc200882e83b30c4c20081d924fe32aa0ecc31303b20c84017925f19b10c862f88401070237ac41191370fae39a43da90cd16b633648558ee31b921224243831b8d4a205a0ecc3130702208c3eb87db0faa39a43c18e9d063600bc0ec431b90461f5c73483131bd606749b686bf19b2336c888935b01d64c1c65e41d999b2336c2db933f26b6079410981d91dc600cc65e823b058e1a5c100813306610c4e2008cfd28b232c2152c28b054a0c6c1898c35063f00b42008b4122c2440473c87d91efa077c3a2811d024a4244654431385160a94189831b0096028418f82a30b7a0fdc312854f0bca0c840168ef1166619242e184470c56143c305852113e50c8631a81df0802097c00e85bd07ee153c2f286970c6a10043128b331fbe080c21e8649186e143c8b087d70faa1f8c3df84bf24c6111c4618dd718810c7e01b8321005a0c7a190c4010642078c12f4321806e0c7e623850f0c1d0c4e14582a506360c4c14582a506360a2c1859365201a30e218dcc3f1b8632c2189cc35254232aa185c02d005e30e2154d49318710a9615482a50096522a154c2a505164774154830b000600bc81d8823288a04b43eb8cbd00661d948f5430ba3ba0aa4185936519550c2ea29936519ad0aa666990e319f50a9618583ff0516012ca1a82a9080208142a792bd087a0a9427e42a98c4a2dd4102855d1fbe0aa4544430b851600dc1858313063600bc66d913b19ad0c6e9b28cdb19561d0466b431399a633fc67d949f19610c2e145830b0626000c0178cdb195640eca22812d197a3cac0194313840a0a2c189831b19b632ac2a886f486370a2c9b2830a86270c2c1ff936519b632ac89f87d703c242ec65e848b05610c2e200938519a50bae0928f3885ab04b401942a9948e179a152c2a922c10a2e025828b199e00bc1528c3b05aa056c67381f905d60f1418585bd155a079c65f92df1d5d0c2e025828b05d60f1416a8ccf054a30ec0ad8ce703f200bc9728ce922aa44fc670915301321f5c18486c1031a1b1c3378c7e860f15540c791e885d70b541458ccf054a25dc61d42d5854a30ec1458ccf005e32b40f18e86854b0a2c66782a503ee00bc94f911f19c10a9602594a705490b2e01a84070faa1f646db87450122023c57e894b1f050a96673925f1959) (ReplayFast.packedGroup 6 0x34e108800e8113034c6fc80d3070649dc0698383262a034c08483830112101c0fb8ce12116339c65f8ccf06fe4c5c0ec408981a60e0c98a808884bf0b1c838408982120e0c23980d302120e0c12f82ab011200cc2458381080e2aa2044c473211633241c08407006612cc245825d07d6341468984f10b6a0f7458287d30112077c3b542aba1162dcc5b78cd319860fa467e425f81a604241c1825f262a034c8458ce719c2101c1508cbe84bf4c5484582ab085a32f466c825f19b510b6216847383ee357a216d08b05560e042038033085a4e3c98b8cca885b00cc24584b3073f10fc77c42aba4f233fa0eccd5f00650426069804d17ee2fec084896103b2422c0fd8c0108fa2fca0ecc39f17e104265fd810918062fd49be8bf1262a2fcc0ec842d180104266488bf10556422c2398c0081a704247ac80d2830b3cfc0c283c681a70134084809517ee2fec06982ab83f60aaca2a8bf4855749e46019445180216e420384b717fe14dc3b082ab0fc912de0de83e1027212be9e790d92859034e0848095009a2fec5f980d3180211f620382a088e72fcc12fd0971cd61cd20eccbf3162e2c6c1f440d3821202540268bfb17ee0e042038b1d00ea18940ff83ff01a613f408e81d918063f3c526825f17f9076601e913b17fe153c93390970a1e10f40ec40d3821202540268bfb17ee10b40698c02885b229c3fd8033023a122c12e83eb17fa115460243e189b253145fe40d3821202540268bf7007a44ec0698bfe82130e0c9118109195a0e0c65483e1195611cc65b840103d216e493c8cb910461f5c2168e69261a32ea239cb510cb10f860848ca9195a0e0c1f08cb7021232b45a78b4b07d110b61c087d70faa42ac6db87bf216246a40a184e30f5232ca1f4d2790b7207a401e84010702208c8a487d70faa085c73490ab0f7e17442e98de709aa46a429985390cce1a7421643e1803a171c03a80792982047409a803324f232e47918cb31d2e4852084c383244604221c2d3bf106904261c1937d07c232fc23e801d03c2084403a8f2319c60e14007c2c9091a052481a87570eca1e0c007810887c34df41f0414783c216ec10a86990f0a1e043c1875d0f3e1e2440690a11bb640d4248823b243617e40a3923f06ba477a1c2c1a900650e0e1c18385195a511465b8cb107d200cc2dc84010702208c8b387d5196636dc24f908321610fa6a228cb7196210041c0848b21561f5c5a093d2870b0e0ca22847d073e0fa21c1c473196232a41c284af196e0e0c65644af803a0ffc656803d095e16f482484cf21aa4f4c23881430faa158c6db8dbf25f644541058edb227112be6568401095e2d0420e44af997247f4656447388e6497c203885519cd11f692f8ce688e70c041c243e199d20f8465f446b8fae1f543c18db720ed0f8689f87d70faa1e0c6db8ddb00164d7a1cfc835071336dc3ea928a870b00cc1cf83e1071232b41c08cb719620e14654438987c200cc235848b071232fc67383d182461aa420383d088d70fa41f0c03307c232b46588ca90916048c1f58cbb08aa133c65991a508af3a5c3ea43e18066115c9be83e1197d115e9be8ce088ab16f427843eb8d46144c8fc91a4871300cc2458401007a08f47ba8211106a2c141c48cc887d3497c67e43e1880e107c3eb87d50eca36dc91e425d829209721eccaad0106296a1e8c41f0fae143c913439fa5ca00cc1cf937d19d232fc67082138b76084c0f08f2b0916004c9cc439fa5ca32b465c8cb1070216ec84b848b218d0e263ab87650f0647ac007c00f03a90e1ea648cb4820b1d6c082438588024c5a1c1c40105410b6e34982da86fb121428284ba86c7004c98b435f887e143c3dc43458872198a19ec6c5148506166fc8ef3223e3cfc2cc824127c6061219dc6a1246a208a198d46f19a90cae0fd94548617197c9f1428b8786217a12bd2e7187d06160fd910f07fa04ec6fc8ef31e7e112c12085530a86166430081851e62134c34287190da1061626691251ea228347984053a12e3442026c0530516095c02681850616012c74c430b90461f5c3ec8f1d0e8a0c2c195882921d2047409281df21222bb2195c40110461f5c734838121561cd4241848b186e00cc3b6941086174f3461f405384ae01340c2828b0096014c7a68c4521d220a4200841f03ce33240ef912c80a7095c0c280530516208c3ec874506164114622882921d2047474581df21210c2e12b804d030a0a2c01b804b061644eca108d108617208c3ec87450faa36dc89b86570802310c5be802d22ba439a151ccfb227633fa12bc053030a07dc1fc808b054604ec12b42a385160e042008053030a0a8c41187d707f207dc045812d223200ca12bc28b04ae0a8c20088230faa1efc8ab84530fae00dc1c087610b7242ac0a1848309c633e420c916d0563415c27f42a3830a014c12b904503ee0fe4045828b054604ec67e42a390461f5456f81f701161004185811d296204b44078033160a3e240e88aa284af0a2c029804d030a07dc1fc808b04ae0a8c01b84010702208c3eb8e69056244ec195852f0b720cc42e88cff03d2488c66543319cd21cd48558ccb0916227c019432b809a061402590c08563208c3ea83811a1a04ec0968cfb267e00ca151c0371a1644ec6884257809a0a8c0c2404d830a014c14582b106564114198926b0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c10581430ac6114c68984ff0cca1b6c38a835b05620fc4a1c84cc8563082c20c860283a310041938cfd28de4a2c68287d5083236dc3df90b12352050c22981d107da0ac474a41d18f7e46a42298db71b7e082c20c803d08020e0476e85211af645b424f81d1182a2b6a151c1db08021894a648b910546096c1938d108547532467f928b0faa1efc26a85630546161468842a3a0be3f7c2ae923b04f2030c97681c683b71004a378d0305464114685858519f6076c3ab87d72162108c0a187a91a1d0a8e01e8b810c4a343423b82a304b61eb4685425b87ea07e47ef855d088644142f686b504b50a460dd84010702310c1489045188a208c3b085b915be51b43eb87db02861e8410584530f9e120c2718c41083213dc27f85010db61ba462486650e221c54350835b27da30da25bc1fd0d6e451a148cc472992310a0e4c383020202240268bd303920a42190c09913c507262008381208a300441181eb15b61f5c08e8eff27fa00ca029c38300a6040419083bf0392503c2ab91d9073216cc1eb83dd0c86170c2008625088e18aca37876720261f5437286ef08463422190c04d02020e0c029904518020c842ab85851de62fea190c053020202240268bd3077e155c41e91d9187e0f5c1ee8df32515014e0808291077e0c84029883d096e1616200850f0adb161420e4053877e407441e8cfd0712014a25bc7ad19fd0c860448320852301340448bd31806026414883878f5a3002148c383052204021c1c1010802022425b8387013a4df41c1856d196e16268bf858583b61f5a2b6ccb507ee51bc6598455197614543328adf28fa082c43789f509f628ca1c1d37d009a2fc4044809d07060402266d0e700020e6c1fa84010c4a3bcc225855d0a962b6c5c4811d1e624e2c2b684cd09a634147c88a690a2e34621c3c4b7020201341c385851c4a0e1e9be83868b0b1eb465c438797e232dc65c901d070d007600e937281570074055457d803a17622b6c01d14cd15a600e8fb8831300740c44567803a27b22a9c01d13e108ae00e822a8a9b00745b14545803a42fa06bc01d01ad14fe00e92848a47007482444e9803a13a227dc01d1e4513d600e906289e300748cc44eb803a1a1a273c01d2281064600e819089b7007483744d9803a431225fc01d206512a600e8da287e700741f94489803a36b2243c01d1b2d00ae00e802a88e304840194383877e155c0e18383254e0e64060905887c31ba428d4383877e36f219dc203149e17b212ecaaf00ce26ba080c40104ba0404193d22103b73bfca56803282030974044804d17a630e4154810103ea06ec19081db18860c9c62483cd041651ea193c25d011230e40268bd30552040419081db188616e40dd81f50a6e208c3eb8e690f6a09e48f485cf071a009434f843d019604f461f41db837600f45998625104645243ea820b1b6e1efc9f690b123520d941b4814308a63d1c70783268203022412e8c3908020e0461b85b903d2040462185371ca6379c0028801100a201c3c0879d0f6e1f6c0ed838d08360aac2548c3e8203022412e8c39186e0c840f485b90b0e0cec6248089186e07a42f8803d28de310426c84f107ba0fb41c187a90a2e0d5c0a19471099a42c4019811d02021d5a1c1cc3703d216e45968b3108020e0461f86f9087e4584287910d071a1f5c2388489090e14cc29c87831e850cee19d8c36864349e462342ab858e0b2483980328553497c61a425d84ba0aa415587fd19b10aae15482ab06420e0c66d85bd25be16f401e840107c210743ea8db70ece42c41f184190286504466a83eb9fee00ca1f0ccd30c9e14141f54383a9922d5c66b432184ba0aa4155832103764f049e74321806207f402684db07c22a7408e8ee0855309741558401055232dc66c856d0f4e4a32154c04d01120aac12e838306420fec36684bf19560aa4270c203228d12fe53081df27610c8620084bf1956078c41183211d090cc61018fc88553100466d82a9000244ec1988cd687072fc46e38bf484bb0aac044804d17a6311425b825d03fa0fec3669147188e00f489d92411885097612e84b6866309e442c42ab880202240268625070630e45b08bf519b232f419884e119b6079c15583fb1ff646442ad85490d6a3cc456d811d19421512155ccbd03ce16f4669812500fe1d2478e87d70ece460415544e1a992335c9208cd3024a079c7f190968663007461c8cab09c2336c7f28545024a01dc6698f23066113866558c3909bb44fc267c7d707d33c743c18a2087070fa426787fd09ba07e4018838289bb13740408a9d023a161c0fc8a190376161c018840123e6454c804852f087a4d4491d83c11509137602691a12761136e0268c0329920202267c031201a32a40f393b0897f00c420081d9a926076465843e981123114044804d17a612dc12e924118860fec01e8b330c4a44ec6238ffb2322156c2a486b51e6218aca36844528550976044825c84db06ec0fc855128a24bdc1368fa684bb30fc0fc8401070211dc62385bd07d2095c62093d321aa121412e87d70faa050c0198767014e0f5c1f18115023a223a25bc08926fa30d2239c699138237fc019442d887e0e321f5ccd508aa33721f4c5bd08aa106462487670a261f549e943838b7a100441192b70faa14bc7eb87668557106466a41d9a54230d2084cf211e5d) (ReplayFast.packedGroup 6 0x16942de809d0aa20c9c333869e806f169465785a5006e175c16a8f03201e306201bc5d705aa169422a8037033e33c222ac0790142175c16a85a5073a1d0c1e38f3f08a91d0e1fd85bd0aa217947f686cd0d3f1c0c34f4721850a45120cfc5a51b4a3ff43a181df03da0c243668cc0806f00dc1fd85a50b7a171c2f885870eea33040f6819e8baf3e142d29011164e2c942eb8c188dab1b54778454f860e003c16a85a51fca04942a8869d19810e968c68cd085ab003c2d282d523ba31b216ac5a51a52169416a8c25007a10345e08bbf001e16f4807882f1a9a1d642a78b210e8a1f0c8ea92631e6e158c6c0819d0b5a106419d891b20250b562d2800f203a0b520cfd18d1ff240b472487490e9a067c31c87bf0e8a40141d2918e8dab13ac88d464789b6014a2ecc50718e511c69df8ff6801f16946768471001e411418345a7a17200ca238c5a70bb211542de85a508e233040929151207e1d24297876707ae3fea238c5bd03fa191c6db876721620f8c7eb81430a5e5044238903e8c8f00c43a487b321723deca1d8032820b052408245a7873a1b541e285d90b4a0c8403a83ff288a07fc4538fcf228e191c2d3815319de00cc6608e0b14fd1b562ec85a50bde30f234dc0811a9d176600783078b4a32ba12ec52b060d003e12e85d9001d097612e800f0e3e16945e08bbf07ee00f4206882f1fca1d643e190251b02148c652811f0e410976007825d0d36176438f469b8b4a2f0c5e285d79fca049439045a3813e390a12ec00f073a175c2d2871f0b46003c7f3839d078e1c7c7ef855d07ee169442e820321e649cc0f1833b0b322f24332825c801f003c38f900f08a9168e34d8cc088ab169466842d5a01e3532103c7a51281003e36a903b0b4a168c22a8207198216941088cef001e0b5236ac5a50b46081c36a45a3845e51142d1476d840609e48e245a38b4a330438181e10b451d96a228fc08ec31b447e08fde8ebb3884383475b8152029c2524741a9720fca39ec0770282297a39ac1410e5301dc12547198e324512390c33b19811c7e2d28c3c8e0f51fc301470399824dfc65746f9819250c42df46f582f614ac36546e783c23472370c02f1ffe0e4236bc2931c42244236ac1e119811b462de820315111b163d68c0e8d7f01dc35f45c187362da42ae8f4d0b8207e40de94331f7d1afe0538b6903ea09e416893a70a96453a083c7651e3a048408346bd83ea06f404c82528d631ae4315829f059e0cca355c1f527fd1a1e0fa86868d4b079c94742d185a2446c967433b9fbe113c223902b07ee157419d469f86ee274a34ec1c30b311a6e0928fe48d2b078c969469181d610f47b1468b8d9a23da343d1e9027a09e49a842a58a6e0a9233ec37710b50f96366813d040609e41998335068e0b72071c5bd07f601dc24c81312532029c1f9908f02ae038c06c92d52606007427a904707c9199e10192868b9f02844f145358d4a14d42e746578406473a193c3fb064d194e1cd91ab26c6440a328c537087e45ea326c50527c1192e24593828b83110c7ef459b8b82166a322c0d514e1190e93a89f48c6b106427f83ed0c1118ce2de945d25be3332317c6af0e5918662de8edc8c1f14bc1cc45a3906a1e343ae43d387a6168a306c6f30c09182e242850523f24602264d03b1fbe157410284c90bcd115e22b91808be704ec6fc85db87fa42ba2ecc39d0baf0fe481d8e03040a15747f38fdf072e019c7e945cd82724cbc13c80630199172629b838d0b5339a42d445bfa722430a2d4c5b9254a42aa216c53708590c6e20c831a8b4f115426d86d28b4b0e74026456f8832136c04486d30ade42a22d1c50f087e172226dc41909b5071e2ab8ef10b861064a5e8447038e3b9c2cdc49d07e5166610192b88b1b197405393c31db6384c9678431282116261ac90c88b0b14bc2164195803600fc0ca81768adb04e423b44e380ea04b405390711eb6423c1638f4722b2056401544db893a17141f944cda9624b3c1ed949c895f423c14f4477837a12ba211c09f2775100614e829702a23ad21f8cb851e750e0e20c84931d660ff403a84e70b8a04ec2269124864f16f47f54087812a021a17fc5db05fd0a8e11286008523064c27e427f825a076e053908f09b5071e95e94bd1f25022620c84eb00a7106472b8ddf07e50136029827f00a6071c670804d011230ec0ed8407208a0fec6678ffb006229420e3c053038e09fe6738053011230ec137c4070b11071e02981db009a022461d8407208a4a24667404d8112014c61d8ce904fe01340298bf719d2096c2c380891876076c2038b650c4a07e450c81c719c207246678031227e3a143eb83090d9a09ba0e3c04d00a62fdc0ed81bb04b6161c0448c3b080e4a24667905f1fbe157491d80c304f2071c0928cbe84b7014c0268bf719ca096c1488efd199d0a4602980891876076c3fe81db00a633940268bf7011230ec80e8081199d096e029825b19ce33842878053011230ec203856c84b7014c670804d17ee33940448c3b203a4a8466741db80a6101c0448c3b195a078c91241d184222e7a0e4c1bb04b504060fa940c80a7014c1c18101080202240e48291064e04041c1808900a6072414881bb03b60a8c0e888228563079c03f41d1a08a0744a378d05092610643ed87d50f9e36dc3df8d7b1b7e42c426a91a90a02)) (q (ReplayFast.packedGroup 6 0x1a6c63848599bea21560d58306907b4bac0744839a9460c1a418c5dd1c5e13ac414c02102ed209e32492ea904b2c0c57f8705159d208611190c90dd638a240eca2f14da29da3dbd34d0f6d1d4e20b85ff075213fa367c58903760f22095c12b082e095458681411e4216f472b8b6903f241143a988231042209440e804303762c0436788050ffe50140108f5c904b07e45b484170b7a395c12a88231cb62a4c828829908be0e9c06c92d50b12264427a8af51146225c23a88769043054c4104823803200940528e4702ee09d414f94051eb920865b4881d1602201425a851b113520765b480991086201418182751e6609623a9c41704aa04ac0a08f210b7a395c5b481f9208a3fec97b85e722520f7c40e8f95100a0a7c0a18153256603644c8843d1bea3f0430c8fbb041614044108753187e36343af91848ea73ae43a982b090433c8461b8e4f1979207605290d2900b3e543ff425583f209543f281bb01311ffe14f905101c20ec498f83c88f6f03148a7817f019606ec704830787920ec2095c12b060e01dc20b85bd1cae2da40538f950fe21ec45b484170b7a395c03b812b060e029c7ca87f10606513482281f9093e203c08e85230bba156c29781770036207440b8df5087a02fc3c8806b2786050c0a68805048e1ffc5198821104630e41c687b70fb230fc7608c48904740fc6698cdd0c9e1a8c5598ac905d22b0a402c8210c7b2014552863d157e0ba45634821904231543f58c50904340fc65e481d814e2da404c825904a620748de80c90792207e9758f6e903b127c20b86e90ffe28ac0a68fca901f029c3dc8ca11bea032a3f8c0a703f24bdc3f843078446053c18347f1a7ba00da181c1b920a212a2132c1f90132099412a897906060ba44c787ed12f504ae20b85bd1cae2da40fc944d0256146c40787f10f71203e20b81f903761f94021872900ee029c7ca85bd1cae2da440788168fcb088c3f2480fa08a06eca268b69082e16f472b81f902fe156c80387d3023a14bc40748179e4e4794767480f896a10f4406c7f70806498420e87d70f6a0e34669480586b62aec55247f7988240fc66a47d3814e5274065412b80ee029c7ca812b082e16f472b8b6903f2411404c82550fee105c0fc809904aa41143e947f784ea414427a8037079216223e9c3c90c611f464de89ab06060ba44fb87ed138d18c64d389bb06060ba44f387ed138904ae0958bf3198a18c45b487d1023a146c3e987f180ee029c7ca804316d207e420b85bd04ea02f406184f52476415440583a912224acc01b47d380861ca403b80a71f2a06ec20184170b7a395c0fc904502fe14bc20e87d70f6a1f4c21e8f2723ca03cca02829f0fcb43241a682508fa749841c68d308fa301dc0538f95082e16f472b81f9289a1ee406580c51c122fcc20b804303762c0407883b100ca36d236cc3c912fd04ae20b81f90096026412a9045198a18c403b85bd1cae2da4a2680a7025604743e880370db21ec69eb84f484ab088c864834d04a91b6603b80a71f2a18c420184170b7a395c01b852f083a1ec43eb80eb1e3a3df436c8c508fa3100c0a1841d0faa36dc78046318a0a330a2c4c4170b7a395c15382230b110a9e95990511edd04ae0538cc501ee1ee406580c50a363e1c1e4897f13be26ec4f285050c620a9c09547b9814e01dc13e8275200e423c823905109ea179a3d8c403083a39dc05380c50df2047421e92611efa31523d5cb690f551ebe0f080d28f5701d41ff9039082e13ec2de81ff228e395ca2e8f1b0af24da23d3c6c90bd9109e1ff85bd00ea10641f984db03fe395c213445588aa46023d1c1ff0f191e7e1e18ba48f2b027c28d84b513bd1e4676d924305ad109e21387908f270f247b747918bd238bc977478d825a49723c4ca591d6d1e1e80390388eff26844d182e113491b561fb86d50bc91df61e4885e8ef7124c31584591ede10ec22183c88ef300b494f4775814214744ce477398821ba46244767859223c2004c0091b711d8e3ea800110e11d0e0f181d08e3f346c6978c9b01a6350a34fc031080e4ee495792b68cfb08b414f464d88f627aa2ebd1550faa000493241278246122c21f812685ab048c16a454fa30635f225cce210c0101f60f1807c88e3142c432435f837606549fb42d5891610fc287835f05aa12e222ac7d70fc61932213c5bd0832109c1f943a58ad20a7a1cecf47015a00aa1bec20325850d5e6f1837c835b178c2758e2a81c71adc25240378bce44a4878400f806e038c0ff91dd223e003a071c71f006e16f407192df001e06f40fc8fc928a20c7412885511fae4f1c80c93972025038e2d28cc1006e07e482285bd01c60d5c00783fb09ce3fec8c885230a5e382c796903f035a231a1abc5a5006e41144bb8cd081c716946608037208a16f41ab839d01c6003a1cec5a51f8e0fec1d2874d0f6e0e721abc5a506ae3cb43ab8f1d22a233421d2c1e707490e762d28ced1f3233421abd0b105e2169467743078832127c8648edb249900de01b91dd2912003a01bc0370e3d0b563f080030ec509ce0918c32833f00f42384037860e169401b838519dd00de01b854f033e01e404e85a5073a33442de83fb09ce3f7c2ae83570cce1c0c33e419f860e00dc2a783fb00f216941ce85bd0716067c1e0809d10be139c946827319dd067e01b854f00f2) (ReplayFast.packedGroup 6 0x2236036944d0ab6105c2de8e570bc214bc2ae81df11161e1c36c88628cff274c4e489bf0cfe28023c3c0770f0d222e3128ba9167640b4592470593a627fc3828a02911326949e589b0910f3334442ca0113fe1c2c4e94883938e274417389f69103269438589b085a71e4434782d3032e38623bfc2e90efd21fe5628abd05da2b52153c129054d21f639787330dd63bb2378ccc10de21b5243dc5bd1cae1aec35790070f22500243bc42519812106289850d18ea4ee46a84805882e3e5408d8edb0f22181416982248f733b6c9218b0c8cff19fc01147759bfa212471a86fc875b0eb450540fd93b203f4a3189d488f721bc430847b10811bf665d81e119991b9e24e93548753279c4f286fd13d10a3633092e284d7105c70041658a3a02843ba89d1046e26aa08ac7b9198103361ae89d2816318bc7f7872c80db105c2de81651222033408a882700da0ea41468359289a0504053834f04d6184c3c892f526020f6c28d85e50c7e1aeca32406d882e16f4146835900865134036806f028202c403b834f090e184c894879125e9059608a8043019a16f401b86e7016e02f40b287d085d3201417491ac900b26dc17a89c28de332a4662926110091b9e08a8043019a105c2de8e57028201dc053872928923e5440b86e70de11f4604e806a8de3050403b9449014e3fa420b85bd1cae51346fa87910de11b9e0668115028201dca2484170b7a395c0538f9500861ca440b80bf087a3fa408e8037141e209c03581bf264a136497e814d0a3621dc3e884b50efe1b9c43cce4f187921de28d8cc110cb12d44f94827806e027236accc1198a100c9308adb18a9045606680370136045406180bd1fbe48ec308c3c912d50d3e1ac8e5727860b4c3c84115806e18442de841701361e9408a8e57289a05ec01086d5279109ae0a085bd06b2395c1358605069e1bc69e192f50c9245da135c5bd0dd63b6c37892f504d645da308c037022a184436c93c8818f031c4cf480583c6315208ac28f02291fce0cb82250c091fc617a82e315711ee66628ccd0a1a277a2ecc273198114b64dc87f305ce0be44db42738bb23312095c7330dca3fba08ac283110d033620b85bd1cae00dca2680cd04c609f4095891106b209cc08a80a7015202cc31586f10086027479087b920aa05bc1d485e7225213fc357851b0a5904560668263082e16f472b8273008604ac1ac891104fa00dca26811502ca1ee679087b882cb05940b7802b07be17a23dcc09d2476010c037806b075203044c1463993b6277423689e484e700dc09585bd082e0d64066827d1cae51340508273014e218a139c0a104c60454431412b819a098c20b85bd1cae00dc30882730c7204aa06cc0d9198118e613a826320a209f40b2932502de03c499385e907be02942b4883c825700dc04e812a8c23105c2de8e57289a0fdc7ef86d50bca111c27984b19cda1812139c5bd082e00dc066826304ea0604050812a83031cfc25881cc8257033413a8263082e16f472b944d0b8e17c409580a5014e02ec14f8f21130206042bd8987131218e481e9004825709d4131905101f205a43dc886281f31ca40158f211085033613985bd082e00dc095828d0fe218440218cc1013a219406680691ede03e40538f2d12fd03e606588270bca179c1ef8486819b33042de80cd097e324c6fa8f2d0c921e444bc80f912f5184620b87a5100909ce20b85bd1cae09cc7f48839036206fca0c861101c3010c0704839a66605ec012815f018a3d6c82942738256105c01b827326661fc4402c17f20b205ec0ef9351079210f441c917318e239246a7412b882e04ac1428293052a00dc31287f1100a027443288770bce05f40129351018a209c034864090ef105c01b86250fe204ac14a8293050a2014021809d10ca058c438c72910c521b620b83590de61d4a432c5bd06b205ec9a88df50f22496c431cf2113150d661ac83550c0920160e6817b004a511a3f8c4170b7a395ca2683f71fbe4a5c36a85e5088e008454784f302f6065c70244b19b5212c236cc037013517663998ccd0a1a2972279c6491c2d04ae31284170b7a395c01b944d02560fdc94b86d50142298a095c625082e16f472b812b04e6010c99280e1814a038407892d501d109ce01b80a113163c8492b80a7018a3e54702412b8c4a105c2de8e57006e41640bd802502be4d446fa87910256496c3148119079213cc7b7412b9e4209cc09587fe84e74b5414f812b9eb6028436c40d9a7ea09cc6364037882e16f472b8b6903f2513412a80d9028201dc0538f950256030c05e827d04ea401c82884f50bce00dc3f892b3202e18ac35788150a3a202a095c0d9023a04ac82285d90a5e1b3e668869ba07e30f22ecc0d9028201dc0538f9504aa2da40fc904525ee05fc36780368b7f31b42ec8c6e84ab105c12a42658132096208ad0070229036620b82550256330420b85bd1cae2da40fc9045289a208c06c82650f7209d47968b0d20a213d491c888b11120b8c446863b0e36398c2c4c1970ffd09960fc8b69082e16f472b8823018a099458091e720a509960fc8b69082e16f472b8823019603642ad812b198241146fa84510f222a64796826481b307e45b484170b7a395c411812b198241147fd8ba325ee0f7c7969051100a3e54015815302a203642c485bf074e4b5457a8165103a))) (q (q (ReplayFast.packedGroup 6 0x1b6413383ad040e43cc2ae852f013609e419a832f023a1a4c37b8153094a10d42d887f6840f00dc10182e121e61b6465d85bd1eae008403a809b10b621248f482071099099e01b8203289a16f403b903904d6128425181cd200e198c3d341cd8406099c141828f039a47a21d6c6d9006e080c17090f30b7a0eb42f68b690d921adc30886df20720116252861f086a10c47ef83c900891bc678b93f928c21c3c50340459ede453c0228f0704e21e9474d46df80421e640bc87a522890eb636c803704060b8487984170b7a1bc436f903926d2080c2de85a3075a255c142910b0fe50eb604d8705228a17f43d28231075a27ca378c55d0db200dca2280a10792279c4ef870d13991b7e1e7890a8db300dca2284170b7a395c5b482e11ff600dc25b86630152105c2de8e5716d24114101825504ca19f4723801708ba1e4a33ec4170b7a395c5b4820304aa0c0c1324611902a39640bf46098a2614340f18c748bb32bec57f84751435141e44089ae87c31e9439f81cd1b52062c30443ad875a141c2898d2a875b34b42868d2885f71b94375866320a200ac05684370cf908c64cf8231135908ce11989b4846308c44da42e1806e09e41fb8203289a105c2de8e5705c21b2435b85dd0b324be48a7862b0f2610bc50e876c85c30fdc1e480370406179c20b85bd1cae0f6c1fb82e104f204a4153897305f60c6433f91e900360ec41d68f270576037414f43ad882e00dc10185bd07b60fdc17085e7054e25cc17d867f23d2006c1d8855b25d50bee01b83db07ee0b8410185e7054e04a413c8417065e0bec39f8e911c0a0eb400c80a91fa90eb61ef84170b7a12a428d87330dee0eb42ff42fb806e09e4101832f05f60f6c1fb82e10bce0a9c09484170b7a0bcc8f4801b07620f8436f851b0e6615f637b92510c090f862ad83f707fe4bac4c842a78252156c20b85bd1cae0fdc1ff83df040609545b48823060647a400d83b104ca0da4153829f01ba20f44c842fb806e080c13c83e106660f7c1ed83f705c2513420b85bd0bce0bec2ad81971f2a02a470943e1806e09e41fb8203082e1b242ee92550f6e009408542fb882e16f472b803704f2080c96c85e7066a156c17d867f04e50bee01b820304f20cd4199834725b2105c1b481530ffd0b8620b812f2822423c1e492d7075e294c1534037806e0b8470190f707fe01d41029027228e105c021828d207213ac065866302da0bec21a80651edd0d16142867485eb1fc456642e1806e380c04f82e10ab600dc1ff8075289a105c2de919116d2395c275862b1c5e02a417a827509ea208482842f580ea156c1ff8417232213ac5b4944d0b7a395c3159039086a157418384170b7a395c1028e03003601140bb8e47048a1bac86442e1a04e00da07ccaa715360b8455040cb882e010c146944900560d1481c4089896a3302036c41700860a340388f6f02ce154c99240378112209c0368037082e010c2de831906e23b547f8406d8112010c03680cb02e605b4413806b017a02cc07c40cb811201b402180cb104e0bd48f3855b289a16f40a0841700860a3403b8729014e51240b3834f00d602fc40b42fb8086156c2ae80a9019210c4975857d07620084033817685eb05ac39a40cb80da157404480e1082e010c146855b006e0bd404e8ded192603cc29082fb07c2177471784eb1bea007c06543e1a3ce16f48a392ef1d4a1f4c14f87b906b2206451a85d885f705ac43842f5811201b42ad855d289a209c6498a1705de1774173886285df1ccc1f0872c85cf105c021828d00ee51243c34273a61e042e06583c9018a04a470281770036207a074c45d01d1022601b810b0b7a105c18c8ed505ea01b44b9867f04e60bbc0bb801b00420222139c2e705ea16f420b8037021625cc33f82f30632395c036914707be1ec417382f50b7a105c01b810b12e619fc17983191daa395c036855d289a09ca179c0b7261d09ce0bb80c900362162086cedb0fe5042e36c82e7021609d405e80c300da156c2ae86750c21042e08582f5006e25cc173944d00da156c20b85bd1cae1774179410b85ea042c31e914707be4bbc01b82e70b7a04340a0410b85ea451c1ef92ef006e1b64173806d082e16f444a810b0f72451c1ef92ef0b7a0436053810d1009042e660811d082e16f472b806d0ab600dc97a814106b2042c7ca82fb0de2146c21e8273142e1be217dce410c31022620b85bd1cae156c2ae944d0bba15f404484eb0eb6215406442f585ce105c2de8e5700da156c2ae852f289a077c2f0888b05e71e1c0a042e7806e0bd417382ef84ea16f420b831906e10b9e03682f502e6223401b8973101e1b641738e3b0df60bcc3ba82fb05de270a3bac9a305ca2692179c97b12ea0b8c4be42e780da0bd40b9888d006e25cc40786d9082e16f43dc86fb05e625ec4be82e7131d1bee37d8ca885eb223401b8973082e16f472b806d0aba513417a867f02ee006c42c93508cff1e9415c818085eb01b4446803712e61b6420b85bd1cae157417a85dd05ee198c35784eb0d0a20c41e7877485ef02a406583c90862217c2be42f580da223401b86d90cfe225417b888912fa0bd44bc48959952221c6e286fb93a626b411b899e8cff00dc44686d900da25cc40784170b7a171c37d87b90cfd203e20b85bd1cae156c2ae944d200e203a447c52d110d) (ReplayFast.packedGroup 6 0x195c285851d008a09cc4f9820325f2105c021828d264a06ec2de80671ede117404e807507fe2e8432a80e3207109ce01b806b0b3109c601b820300d6195c10341cf8b7a1adc16786e6819327d4326896c814b18240f185be80d7105c0228043051a00dc03580a5019206ec2ad841700860a34a2685bd16d209cc7ab80750197027413440a5808a01ac01b820321e6105c2de80a5019606ec0df81a586320de2065c0a5082e16f418c80ca81bb0bc466a40cb806e080c022940b00d643cc2ad80a50ce2147420b8043051a3fa40658d5906f2487c15d80212072037433184350862202a06ec6231bea465a065c037040601ac87980452816156c052944d05ce105c021828d1fd216f41b484b72322054c11f83230b11029601b820300d643cc28e8045008602940dd817302ce371406e81a50196007c03a809d10d2216c437870f1b0d069635b82cf065d03760dd8167082e16f427086b7221612c406540a5806e080c03590f30a3a5134022841700860a342de940b1bda142c05287e501ba1adc331891101c2242c81c81cf08620ec4405806513e5038617b8cba81bb00dc101806b228d0296a26855b05ce0374101940b082e010c14685bd014a1adc8858663032e0a7c22e83b10fe602b4021825902a6019407440dd84e20b12064c2030b7a502c1398f57004247a2052d44d0ab60b9c13c820302ee0cbc01082dd0d2640e2035c55b082e0114021828d006e16f41ef83db0bba3a94064806b14661484374819701ba19d4177831906da28ac0368e410ea501ae02280c90bba156c01b84170b7a037433a80a5063201ac6c8837880d716f420b8037008a032406e80a50632135c0218ea507fe0f6c1ef852f051a3fa410182df03760db403582470c0643242bd86ef053e198c05684f501c204740d28cdd207e1dca0d2c1bb045e0ffc297804b054e2a345608ab503060692052c0431d4a17741ff83db07be105c14682030b7a0af4170806b02e612a419780a9014a198c167932480d7105c021828d00de01ac43692ad08be4722170c3ff01390af620b8043051a06ec1288255280a117c9d183a681bb00dc02280431d4a17741ff8417051a3fa41018287050a06fc90f827101ba0da415d87d0854f145434d864e81bb0cbc19a8817025e4e4a064c51b0ab6037402286750b7a105c064831900863a942ee83ff07b60f7c297828d1fd20a9c1bc872b05f61b94012815f02da198c14f845d087610f4070811d057a12d436742bd901a1b3a153c0dd0b7a105c0648319008a010c752855b051a3fa401b8203037609e441191e923ce0a7c40b80f1107a4c0c0a940dd8192156c0228fe9006e080c90f8271057a0dac15d851d0a163c9c97585d88193146c2ad82a7006e011433a85dd082e080c2de8733019206ec0b981b10afa0cba064c55b054e00dc02286750bba1ccc0218ea507fe105c14682030b7a032406e827901e2479c197829f0dee490a06ec04500861f42064c037008a0a9c0218ea507fe0f7c20b828d040609641288255280a032406e80d700ca1902064c20300863a942ee8417051a3fa413c930b2606208c9c980c8854f146c02280370bba080c138832f050a0a1c14480431d4a105c14682a705c10bde5678ab1046e2a32170c045006e09c40df8ded058b03cc16242a78e5e21f4347930305b909ae2de8e570bce1b2451e41cd86b21bcc27f416592ce26bc23a89a881bf273c4ea847512d1011601b82030b7a05942f4803701be168c0228165006e037c0e6944d013609aa139c49b190909ae2ad85bd04d321ac323426785720df2103c8151bee05fa0b2c3ff01be02841fb93c8821709c40b683a481bf011401b944d082e16f48228b691cae037c25b8ffb0cc6156c22c8647002e0c1a06fc04516d2042c06f803702ca195c290416587be01145b4810b01be00dc0b2836d0a41059612a84170b7a395c5b48203104619f2085c4170b7a395c03a83ff2072136c6438ffa81bf00dc02284170b7a395c5b49045289a037c25b8ffb0cc6156c22c8647002e1e4a06fc037008a2da412a84170b7a395c8228203289a037c2f392db0d921adc828862b08b21e4a06fc037008a2da412a83df082e16f472b8203289a156c06f83690132042c0b286ef0c5609a422c8303155617f412941659cae065c9ee8892821700dc82283c9054d037e5b4825507b60f7c20b85bd1cae080c132867d02ce391c06f855309ed011601b820305c243cc28c8037288a0594022803704060b8487984170b7a073408585ed0d6e0c7411f826702fd042e01b8165039a011410182e121e6513420b85bd0aba156c08586b7063a08fc72b867f02ee17fc315801b0042073c183410b806e080c17090f3008a156c2ae8165039a105c2de8207021640e4346827904e6099e15c83e0840f059404d803704060b8487980450ab619c416f85f1061a11c481c868d0a1627e44fa89ab138e27dc2bf862d068232ea085c01f04f2042a0b2c045006e080c17090f3289a105c2de9045096e3fec8c88b691cae08fc2ad8323063a18ac302824705ed011601b820305c243cc28c82e10db2099c01b82030b7a05942f68b690d6e01142de8f57004215520b2c6d9006e080c17090f304ce0eb420b85bd040e09ac35b84a526d210e4218857b0b4632ec13c80c91c0a361c0b2426b806e511401b820305c2)) (q (ReplayFast.packedGroup 6 0x38c00b800f0b7a098c07483f70bc903a611b80e903720aec1ae82bd0d460ddc4eb42bd9ac235049dc8c6283a3330462981d110ed0aee6928c4d2662346a147cc59024a3502141c0570bcd03a64208be718c2358c69f8ed31ac1017e147805e814b31ac65d81e3046d017e65481e318a5015e0718017001e16f42ae855b04c6015c0ef82030bc205c411b82330a5e09c4022835d13a6267c3388dfb1c42149202bc26301d2038c00b82bb0cba017c1a6805704fa451a02bc299050e06c48f380571f4d017e00780170a5e15742ad86f700be16f4141827304e2141c052851d0a4d0a0e00b855d0a920a0c13e81b125c10aee007801704c615742de82551bda09cc1e083a885670d7443f42ad87820a9a13ece2104f90a9e8ba807105663c12147c1e103ce3132141c04118be09f62de83d70e0d09ee30e860084e735ac635869f1a9509c66928c4d0d3e346a131c0e3013902f621b80bc84ab16f41eb8c8c81d3038ca5380e8846f35ac6358d4b275635f2074c01701d23d341e280e30b9d03a600b83c701d104561d48d6b18d6308c6bf9213197503a608a80e88467319c6b78d771a8a3b4c69e422d982e35140d18d1a839f314c7248d2e837333046298cc5275634ba0b2cd6b1aea31ac6be8165199906966608c531a7634bc3bc8c108047279c4dd89e9139a19ec3808022822b038c2de81150caa026a0b2c12508062b6a01bcb39174e2ee45dd8037177904ae1e285ce822b038ca5380e3002e15741e2809b01d1038e00b800f0b7a41140fc91912576179c1ff83fb1cae14bc2a4855b191a1bdc08a81bb0a3a142c02f80e3023e180c295858118be05dc14c83c100ae415208fc1f9208a005c123835e81c729746b58d7518d6352c01b8d7c80bf2054338805f01c504560fc92bb002e16f42f38c8d0dae0c44311919107f641141e285191bda37d4285846115b22b8c2368adc81fb18c402240e98a3a142c4ef40e3865e011205ec55308d101ae63380811a89017e40a86710c7901166608c531a76331469780378062464a00bc5bd082e005c2b98911006e0114131828f28a22a7a022c4170ae629bc34285bd1222395c2a8944d008a0e9c3748f350b5a406431f905908fe18aa022c4170b7a15cc4888a6f1cae154480d944d228a1c64518871b272e04ac0e08f3508ba2aaa01bc0170b7a15448ee91cd066217941fd80370c4a2ea459d8ef5177d00de00b85bd0aa217941ef84170ae629bc4888e57289a00dc1d386e90dde3cd42d69019235e41641db84591f2a19aa01bc0170b7a15442f283df082e15cca508707045a387c7ca401796d200dc02284fb002e017c20b86b50d8e007c2498043051a5134315844520d1017e01b80451a72017c3d4820f1cc2186202fc037008a13ec1fd919100ea027443980171fd216f402f83cf10b621bc385862d055a32ec03587030dfa31249dc8cdc80d7129c2e382df0406199c356884910a208dc0b98846808b2da4022405f81c600da022c05f00ea011472e405f882e005c021828d006e0feca2685bd1e363d5c24b84950cc61792022c417002e010c14680371a720feca2685bd03f206ec5a68ffb2322017c12881530ab61ad478d862b003e0114a0280f101d101160108f10802f00dc02284fb01fa01d404d801707361df200bc0fd022a00dc02284fb00ea026c5b480bd082e005c1468021003e34e4a2685bd0ef61b9c58687a50efa01aca2f4115806e011427d80fd00ea026c2de86670aba1df205ec417006e011427d8017051a007ca2686c7017903f620b8037008a13ec00b828d003e0feca268ffb23222da42ad80bd8d6a1dea022cb69006e011402f944d082e16f407e83271cae02f207ec037008a017c071c5bd06ee080c919405f87f6105c2de81f914963fec72b831928ba156c1ba81b900bd01165b480e3006e513402283270d821f9c05ec09f0ab63cc4435944e808b038c01b8d3907f6513420b85bd01fa011405e8f1b00ea3a3404e8e0b108a215c0199259029238b205ec0371a7203f402280e3289a16f40b28655014202f479882db0736147c1e4811504fa14b205ecd39289e3a34439885b108a00cc71f9259023e0be44218851102a02f4061847a82cb34e4022944d0ab63cc4a2780751d1a0274422887310b6496417c82fd10a205d442440fd81c600dca2685bd0cce1b34911855d0ab6028407e8f310efa513a07ec65b0cba03f45ca40e3806e34e41fd944d082e16f40fc8a4b0f563fec8c88b691cae1ee4a2e82550ab61ad478d8099062219bc71a8259109218cc0b982e881bf08fc064c3190fe501ae0228205006e5134798944f013621aa02fd44d05060acc7988829289d011620b85bd1cad00de20b85bd006e080c022806b0cae0324103805f04ce16640dd81a480bf195c290820325f2105c021828d289a037c37981cf00be18ac22c920e80bf080c13d86c9065e0d4402f40df81c6390c32b85210b3206fc0dd820325f203d420b8043051a3fa4a26829f08be0ec403485e70d921adc315849b015a03a48348e41087a09e4649811d0c8609c465d80df04660592138c64f0a2a21e2071c2a70b31032601b806b0cae142c28e804504e2038c14a8273054e27d415d806924ea118c21780c8857700dc03586570a161474022827313be0a9e101806700c6010c2de85e907fe4152071c03700d6) (q (ReplayFast.packedGroup 6 0x5c4b880230b7a07e47fd82511fae405478383df044645143fa4063801e005c4b880230b7a15242ae855b0bba018c20c8647017a063c301818b0e0e06ec1e28914817b16f4007801712e2008c2ee85490ab6018c0ba80cb001e005c4b880230bbe15242ad806302ea1574128822107820b02031c00f002e25c401185df0aba14bc08a81d101c2386c0b38173045607b403a8e032076016403380630952095405e84c7141507b604e81ed0dee1dfc02f81b88457005c070800f12e2008c0e881150d9a1474285825500ce390c13841af8b7a45140d783e7191906be15e866281c3005c0078971004604542ef855b0b7a06bc13980e104fa1b5c1f3911f04e6177c2ad855d0a5e02740f6822b0462017c65d82ad81d20aea13ec00f002e25c4011855b0bbe04540d7827301c215742979145223e07b604e87051a96333465d81ed18d50386369851d0a161a1441280e084e71b3428e850b288a09c604e89f284d3388415141ed83da1cda0e8c55d002e0f1408a809f13c506be4ab8e23050e0a148a282a2822b003c00b89710046177c2ae81150376094411083c1037617bc2ae82c0822b003c00b8971004615741e2826904aa1ad40d785bd022a0a5414b86d70092198c1f381d084d3157400b83c5001e25c401185df0b7a09441118221228a32341f182690fda3394014881512ae4c3c02b8a53023633146088cc121f23262134ca4b04ab14742858ae082db02a43314115802e063c8a2860101f309144f1405785ea03e2011c0170b7a008c20c8057022a1ba418c8c8d04e61fca08ac0570b7a04548c8816d0bda080c1bb417198a632640908d3a82db045402b80230832005c8c885bd0bd6080c6fd875c822b005c011841900ae0f7c08a82730b7a0c642f38a8b040609240c0411587ee0f7c08a80570046005c12a85e10cba1bcc377866302e209f415e816d0ace0ab20b8c3df0046005c12a86f30cba04543778663057a015c2f0854907ee0ffc20c85bd023e180c2958c5f02ee159c1e09054822b015c0118017001e16f433b83c704e246440b886550136217c13484e9022905c6138919102e109ce0fc85e684e3005c1ff83c71fce038a134cfe713ce277c4f2870904e505c600b80230a9215742ad83c502ea173a02bc0230832005c2de80570dd21cbc3968c8d032e17fc28b923b22f217942c083df0c2a074c50b8a15236101be05d91ae80af003c00b85bd00de17941fb85e70046106402b8e5707be0fec10181710de60f040df827122e609a20b8c5e703f216f42f283db0832005c0cb85ff0fe6160414a81cd0c4e3b1a037c0170aba0f042ad854900ae008c20c80170b7a395c64686d70dde198c0ba806f02e20af41ef914682eb16f403a83ff0c8d01be0118419002e16f436b8c8d1cae015c16f809d00de080c0ba8ded1db6223a16fc0170aba003c0fc825104420b066f6802900d50ace0268cde84d335fc69e8d6f0d462bca0e8c0a90951015e00b83c70b7a074401184190b7a395c02b80170a92156c0b881671b8a05cc0c78c8d0dae451c30186ef07be0ffc2e78e47048a15a4134858d056509a676d863d110d015e2de805703a319542f381f90b9d015e2ad8549004616f402b820503f2178404d826880af37b48a383ff1fce005c00785cf00d609441108028804716f401185e507ee005c1e08056830341648d7817b0c8a057c383405780ae16f40e880230bca0f5c18c8e5707be06040df820303f22b9476a84ee856b057c40b4057801e005c0e881df040a080c02b85bd004617941fb81b907ae0c9c0c083c1056a1baca1b42b583f2081404e85bd1cae080c086852d02de416a0dfc1bf1e8e1362039c293069a0d2425c40238aba005c0e881f9040606040ba8171001e077c10281b9004602741e0807313ce26ec76a82ed068e2712011c00f002e07440ef820503f2080c2ae81b902ea171c04e852d1db60f04011410f821e10ea0c0c1d1040607e410281df00ae005c00785bd056a05c43d2816f0bca0f5c1fb867f030206e4160872d1db6028429642b583a207e410285bd056a17941fb801702550ad600b81d1040607e410281df001e14bc2ae817503720f1404d899b13ce26ec1168305207e0b7c7668c6684fb479c13e41d180ae179c8a383df0b7a4aec72b80170dae0954372866303a20ad415ec1bf02ce0e7499242b58b7a005c54483c103a20af42de92bb1cae179c00b91470dae0ffc04e806f80de0ad47a342df989a40fc68d42db80be2ab215ec0570b7a4aec72b85e7002e451c12a86e50cc61b5c1ef81d1057a0dbc08f8f470c060b160548644857b005c02b85e7228e095415e8edb0b7a4aec72b81d10dca198c36b83ff07be14bc544945d001e011431e80a904ea0b12167c2b701520b167a384f4857b015c2de85e7002e451c12a8a8928ba003c15e836d05dd0af638e83c115c2055625a815485670b7498541d18b7a005c8a383ff1512038e1e2832080af015ca4480e281d334942868d2681c703a410180e306ee0742141cd6b18d632ec1088b9f0a9d074602b83fb0b7a003c00b80e301d207442f24271902a0f046fb8df109dd098e0698c3083a3080c0ef83fb0aba05d411b827103a22f9c1ae82b315aa1bdc37f8ad683a308dc6f68b0b0dee0acc0e840e980ae0fec8a3405780ae0ffc102914680af0a0c10181df00ae) (ReplayFast.packedGroup 6 0xdc03a80170042003c4b880230aba00a435794a7008a015c1e080a480c72ee45de860b1775015e01b800f002e25c401180210d8216f418d903b023a1a5c06540458aba005c1e080170042003c4b880230d5e196c33180750bbe1aec1a2865b059e05dc33a801b1d5900de00b855d0782003c00b89710046008401486c30bbe0b6a014c00f002e25c401180210d5e16f4822802900ea03d42f783c519ca0114052853b006d01168228017005217bc1e28e03001e25c401180210d821b0c21385bd01ea01d40b3818f048a4ecc18586011c8e246c38c8062806f003c00b80290bde41144b8802300421b0436184270b7a03d467283c5207601d40fc86af04a2029464582230e461c5c33187ed191a2b841f1808900ae030c15b80a90876501407384f4805307e4007801712e2008c01085bd00521c6c01b8fd70bfe4324295824302f100de0108029001e005c4b880230e3614ec82286af0b7a323407183e701aa2d94010800f002e25c4011871b0b7a32341f3836f06ce1abc331811f1e8e0b143004029804216f40fc80291fae3fec1ef9045001e005c02286190dd217fc2959247078a01ac07c8036808b00840fc80291fae4114007801712e2008c36186c10d2e01140dd92470a5629bc48d86cb017a34f2022c0210b7a07e40148fd71cae003c00b897100463fec1ef9045078a01ac01b80450412278c29582450c0a1bac38c8e4700c7035c2a98a0a808b16f4007801712e2008c01086c30d5e1e440fc86c10e461c5c8648245134e27144e689df05c6331466085051a7500de80a8f070c8a0442014c021002e16f418d800f002e25c4011852f03f2411401086af0d861b0434b80630376094411182210fda00dc0228663017a0f0439e8029059e015a05ecd651aee35146338d6f090a00c428281250fd1018e007801712e2008c29781f9208a008436186c1078a018c0b9818f2766026407e406383f20992010c00f002e25c401180630a7600841ff8e0320760c8c1bb90450bde3fec12683c500e60dd4672828700510086010855d1de6003c00b802100c625c401190450ec21b4431086851bf6160413d4021801e005c4b8802300421b341fd806302560594007801712e2008c1e080bc8257003c00b897100460084366806307f604ac0b2cffb06ed04ae007801712e2008c01086b500c608fc3668073025637ec134412b801e005c4b8802300421ad4031823f0b7a32341f3853b01c6059406ac971078a01ac052cc8b00522bc433180a901a90086031800f002e25c401180a5025605f40d781ad035e10642de831901c22a2c0c0802102f506be20c85bd0bbe01cc64681af0dde0084717921f06f105f600780170256029420c89710046018c29d85bd078a026c4f2885f035e27840be867f133506be2de85490ab61774323412b814a1064031800f002e25c401185bd03f20c6472b812b0376047c31d86030a5605da095c0a5001e005c4b8802300c614ec1e2806b017a45cc12689e2817b16f42a4855b0bba245432340a5801e005c4b8802300c602f409581af014a06b60d882b903a2080ca3a8249069a06b430041d18b7a07447eb831d06320dca052c1af001e005c4b8802300c602f409580a50a7603840ef82031bf608cc36586f50b02188471541af801e005c4b8802300c602f4095852f00e600dc0f682b9035e1adc1b941ed801e005c4b8802300c601cc05e852f006e177c09583c11b9a0a9a0bec22d0b1e359460e8c670ef235ba05ec063001e005c4b880230b7a07e405e81bb02ca3f5c0bf83190c7505960dd81f900c6003c00b8971004601cc8a2863b02ee14ac3008b65023d038e0c782430c0102f600b80e280c702f40b283ff083201d4007801712e2008c2cd84fb0eca018c102903b143e05f4012817f1c0629040b2806307fe3feca53416582ca02f41fb85231fbe49cc007801712e2008c0f686cd09f6130c705890b19461d9c66641ed82ca003c00b8971004602f420c90450b7a1d8431086850b061fca0b2c0bd002e059427d83c1122906b671986150c421b4a0b2c017078205940c5c09d13c5060610185bd035a06020b2c063001e005c0fc81650376491c0bf852b102a1b2c0354165802e0f140fc8063001e25c4011806b02ca386c1048e330c2a188412e86d282cb05fc40a9172817b02f42de806301e902f6007801712e2008c05e8e1b00c616f40c590451fbe3f9c0b28f4d0d6a1b3426084c300ce017c14186f10cba194c2fd890b15d505960c58fe71fbe003c00b8971004602f470d81ed03be080c7e0868528420594033870483db062c2de8a888317018c0c583fb1ff6003c00b897100461b3405e822b03be08dc0dc812b046214040f6423183be08dc0b78e1b013a1bc437b8a968457018c0c583fb1f9d07b615d835d13a6019c566418b83161464285827083a33f5c2de817d0a561c1a0c5c017017a06ec1e28254819735946bb860b1add02f62de806301ea032c05e8063001e005c4b880230b7a1b4454481df01ea0a0c7ef92730c923bcc0bac6d30a32142c3428824822b35bc6b284551aed03d61ff94808197032c05e8063002e003c09580e103be080c11b81b901ea0ab41ae8ad115a6163c54140f59aca35dc6a28c67080e4bca070c5bd1fae17a480a8f0707be03d432287068197003c00b8971248a008a05ec063001e))))) (q (q (q (ReplayFast.packedGroup 6 0x18649a8419002e00842a881c30b6616f43f98705052a019476381cd093a3f0471591b080bb003c00b802123ba008c014803700be016c04e888480b735d463592d11a950156285851900aa27cc4128a5d00ca1a148a281751f820a5430b919680ab35ac63580551a9500de01085510d3a007a014c0230042154400f81c323ba16f40148037123617941eb901920b205ec0af87070b3a016604e8dbc806f008400f80230aa200dc02bc63f038640643398e67050e0a1427782250b3a1802024cc6504c6313201bc021003e008c0e185510b7a17941eb8a6f0fe61674142803728f21fe201bc02123ba008c04e40298aa2080c02d83308047003c00b802123ba161c12d8022803f00848ee80170052026c00f8037051613ea01bc021003e00dc00b83c30aa216cc0e0841900b200a400791dd0b7a017c03380ad00ad00de00f84190b7a008401b86e9032e186472b805923ba00a404d800f002e170c4b8866d0cd21fcc0338e4100921abc391805d0c550126010855123ba45e497a908f017900de02c801f0042003c00b91dd0052026c20c8037009201cc3778061110a38ac02f8edb0f3e015a039ca6f0b3e1c1201bc05900424774014809b002e154401b93e700c300848ee800f002e018448d81df1db64064296805798a634bc9688d3a806f016401091dd0052026c0078017006e1c14024cd6b18d6352c6118ae9019d00de00f8419004216f401480170aa21fcc1429253050a0a5420c83db039a1194339401f80424774014809b001e005c2a885bd00ae00dc1fd83271f9e17940ef80a50e0a451414a8293009200842e1800f002e25c42a885bd07f6179436386b50cba18ac7e7807302c60c9c8a282950786119c2d585fb2006007c48584c3021d02966b58c6b1a96308c65d8407231a00d49f2403780b200848ee800f002e069401b80a5015b008401491dd0136005c056816f0f3d02b601081b3001e005c02c91dd0052017c04d85510b7a3f5c38385a1134d022614b8225061501ae4618088806f01ac01b805700b2008400780170b8615444b880a503661abc2de87ed1db61e447058295052e02c41f38fd7015e012424340a580ae01ce0108551002e4f9a01bc06b001e005c01091dd005201640d28057013600dc38286f70d0a38ac54b406b801e005c01091dd005201640d28057013615447e48885006e1cb476d852d02de4f9a02bc021005215442de806b038206cc2cf870707ae179481b805680d7003c00b802123ba00a404d80590cb6170c2a8897100e618fc02b83270d6a3cc481b90190c560a2414291af08ce1fb421d84c300d61e7c666405780e618fc007801700424774014809b00b2196c2e189711236069402b86af0e4618ac05280ad0f3e02a40639081200e04640619016818f230c0a9814109bd02b63f6829506a2119c2d840a587861e546b140738042154400b800f23ba00a404d80590b7a17941eb83fb034a015c33680670a360554441406b93e62f9c06680e880cf04343dc829505a50186010855123ba005c0078fc91f9e3f5c1fd891b14de167402f89a680b30084014800f002e170c2a889710b7a080c19886670cae1b2435b91291fae395c13583c300b2016c51c81c1036609e42908061065a019c79a83591031019e22d8067017e282a030c31700c2324c4158f7e80cf02b4836406185ba4944306405ba032373c0e0817e80b300842a886570b7a199c8ee802900af026c022c5190a1627ca01bcd6b1aea31ac6a58779184500a601091dd03f206f4132402398c2020469f402180ae3f9c2de80210aba3f7c21e800f002e25c401186c1151200dc38d80290d2e03241f38419008a016c02c811480b716f401b800f002e25c4011802100ae00a438d80c908323f7c022860707ce3f9c54487271c62019c18581bf069616c40268d6280b314ec37a80c70176016c00e4057802e00a41e080570b7a03d40c54057801e005c1e0802112e2008c01b871b0a7600a435786c30d821a5c2de831b00e632341f38057014a35946a28d6f1aee10fc22a405785720dc201bc00f002e25c401180210d8600dc02b80450b7a03d401486c100b20fdc7ef8fe71512019c030806b0a4602f679080898282262a035c16302de10f402f886b0496382c54b81710da9016600780170b7a008401b80f5005201644b880230d761b0403584190dd21fcc2c1809d052a189c7638451078218e2035c00f002e25c401180210d82146c007801712e2008c01086c1005216f401b80f50d86017c34b81b9017a0164022805727a21cc43759325078224541048aad0a5638cc2fd85e301561d0202cc057001e005c4b8802300421aec50a405780ae16f4010803701ea00a4007801712e2008c36186c10d2e0114070806b00b23f7c7f3843d022a1b2c06386f50a56016c39480bb0186382c00e881d02e223c4172890680d7003c00b8971004600a40108037008a03842f185bd01ea1b0c360852300c73c840a0809d13150166007801712e2008c0148021006e011407081df0b7a03d402b86c30d821a5c0dc80bd078245ca022c5bd006e03d401480170089015e01b800f002e25c401180210e2e00a435d923b0cea05ec14382850a560a8a022c3c70b9d00de014800f002e25c401180210d5e1b0434b85bd063600dc03a8e03207604740228063294e01640b684a8808b) (ReplayFast.packedGroup 6 0x5e08480b900fa005c60c8d4d2966014a00bc0cb0172014c2088c25006a01647ba8dd90906097c00b40cb80a60dfc20884850b7207941088fa900162f9205cc07d19a233b405c805900a6032c6608201019e33c45778229075633d2067c411090a0dfc9c340cb890a0dfc208913119ea2bbc9c38cf0817333b4159844100a5016605c8059009903262d28c588173016402980d903e202e402c8053231a1d243df80cb14d602e602c807d00a6316c69f84090a81016608480cf008602e41de8058817301f402980b906fe03246388c6d0a6e10449a040cf80a6032406b8bd88173032462d407d80fa0134067407d81fa014c067807d210a0eec08893108157010c05c80bf015501f603e94af0092033a08ac4fd219e4af203ec0fd188a033c03e80528223141467e407d8806142403e8420821f001c8b4410d9dee4af2084c83700a503f60298837019d03e6821929881eb14145fd40e9872a1312073c50915c1038e0969007052100ae0218433085e190401540cf819e33ca070c3d705b1035e01a80d681bf04948f182ea81b3318401e80d797ca31b2067c0d5019e37e406b809e819f014c06b809f019d035e06a83f900a6035c94b852f210a146c6768411090a140c49b90a681af014c1c282b2819f146c06740d580a6032461e40cf99da140c4f940cd83be07bc09f8cc081973de46b040c988221502063c02d0e964a2a05eca5501633b9c52b40af8e8645fa056c00b27a902ae25494a481534a7c000948680bf0ee42b9841715f22eda029ccb31a0a497c6774049813e011628d8864806f0ef4a4740298c96421c25e4023813e480a010c3f7252e016ca3b401f83ce332a00bcca7091a3292007c0210b7a008c590904500523f7c00b800f12e2170c00f86af2235007e0119045003e1b441bb4023803e00842a885bd00460fec3458fed1f8e0dda011c0210b7a00dc20c801f0046032437483770dd216f420c83190aa2099c1bc4037804600848ee8551003e00dc0248017001e017c2de830f01521c6c064897100521aec2e186af0c5601141f180af00a502a601b801f004600842a8804906ed02969ba87b881372d340e440899bda081a039c85d067501ae33081aa80cf10541d34065893641a2031c405243901860f2878a80bb0a4c29440418082062202dc39325e1015e03b854480ab143c1e540498b7a080c32b86b71fae037a01bc023003e00842a891dd001e005c2de83311f9217940ef83d707b603247388edb006e070c2d68575008a01248d780539e2a046a024c1690156213a01bc01f0b7a00847e485510bca0f5c198831915ce00da022c05b0e3d00de0108023002e154400f83310b7a17941eb80c91ce24f9a011c01f004215440fc94a128a23f5c18e88210c7600842a881bd1e7a07e4a508fd7001e005c4b8871b0e4a43242d9824704da0f0a00fc0210b86003c00b89710b7a007c8228fdf1642192401184430d6a18ac014c29b0111008e01085bd003e2c847ef864923ba4074822809b001e005c36883f70716170c2a885870b8e25c42f8802309ae1064291856f1cae382c4a3885b10ae14f4223911b066e1fbc279867910661b8c43a40238042007c7ef91dd203a411404d800f002e0fdc2e18971008a18dc01181b30112446a011c00f002e00847ef83f7008a18dc2e1855112e23cf488d401f8042007c011802909f647749208e5c8053003c00b8021003e477401192410b7a1544333805f064e070c79e85c312e200a42d6804900ee400c2fd8036809325c41fd85e50d8e1ad43158f310cce017c38f80551c9210f40248311006d012614a8467202d00de04e8705046d00a601085510b7a0fec2f283272482015c3909036804700842a8801f03863cf42e191dd001e005c4b885bd004600a432b805f009210643748619032e1fcc720925100ba1cb431780b1013a1aec24d803702124bd479085e31086014a02ec619083200842a886571e7a170c007801712e216f433480610dce017401b862a80c31c8c3578ddf0dd9017601085510cae47740314049801e005c010801f23ba008c2a880290cae017c0e18f3d0b8625c42de80490b5a01743728edb0bf6019434b86bb00c218ac02d80772102401c43d80af07e610ec2f18fd280b73b9402f805b00aa4b446b085091ad9015602f805480cb00a402482ee80bb0124014851b0e61016e02f8055231a39ec3a48d63193e036474b40498042154400f81c30052008c79e85c3001e005c4b885bd0cda19a402d859d00921bac37287170c5617941eb83df00ba180a024c0210cd219b4007801723ba154432b805f03863cf42e189710b7a29bc30083d707c60f9c7eb85e50c6e0c5434b862b00c2017414a835508ce02a480b93c3087a392402481ce80bb08947a382990152064202dc029004219a43368551003e070c32b80231e7a170c8ee800f002e25c402e82950dd6119c02d86af0c56019480380af0876411c05f80c309dd019600780170042477400f81c300461544014865712e23cf4336805d0dd60a54233805b0e460274790806b0282054c27c40619a7e350462c8d2f1a860a3c1ab807e80bb3d1c02c405ba86e00a202ac04918a500de057834e8053003c00b802123ba008c2a8801f03863cf42e18971005216cc2d68575006e017c02a805b00ba24d403084f30d0a1bcc715881702f5)) (q (ReplayFast.packedGroup 6 0x10145b480d90032143c074cc0117e6037e21087d70fc603a200cc0dd16d2036406f841507f2006206fd0a326ba101425384210fae1f8c06f84b317e603a6325803281bf4d745f584bb18021aa45f940d981be2c7406c40df8ff604740ff84a7114e2fac28d935d07f210142108937191d037606f838701d2042c20a81fd00e609e42ae80dc821703a40858beb0a1e10140868421000e4082086c4210fae3c742d3410b880a40c43ea810516561afa06fcb6901d2037c5f0810b17a2122c28791e122e21f54006842a821703a458a86be81bf0fdc58a8405239a2f7c287928b0fae1f54085841501be01dc91b8bd117c651f42dd8665107e4392085cbdd020b36dc10d923120f903a65e98bf3080a049415887491b6e16ec10d81e7142200048c5401b825e006a06fc4a703fa1a2406f843d090642cc9668697033244fa06fc3f70b361a240e9911a81bb453c14640d983fe0fe403a84150b361a2422784472056151c2f440cf888e41aa063c58f1ba5006e00d8010811f031c20b83b9075e023a063c41907722edc2b983af08be11641ca85ff12221bbc0db8f4f0b5d023e1dc81c501d1017e0f980de8037006c253809900be101c01a808f188e00b4287928b236e39e43eb87d901d6077c78e87451efa014408e92ed033a4f7a047c035080e129c0078c45005a143c94591b71cf21f5c3ea87d901d6077c78e8db70e8a3df42d38f67011e014408e8e8b014e082c0a1819d018a093c089405f8036101c02f8c47172200b4287928b1cf21f5c0f98f1d19961afc2d3405f809a006c04c80c7094e2da4599805f1886071429080ce80bf2ccc5988035080e2bdc20f87d70faa39a46db85b9054208640478535186e1afc13c8033028a4394003885303423aaa00dc07516d2006c245805f009a03746888b9103fe497408e8ef908ae10f468392bd20d6036206ec04d091603dc1fc8075094e003c5c4832b0966115c77c8d05087a136c9a9405f8036122c5b4805f06560f44665405f8a1e4a2c3eb87d50fc6192c20380351b6e023c026848b01ee0fe403a832b24b22d6489a84db023a4234086843d20d63e42023c3b91b42150c8e583f900ea2edc02f84db00d5006e85180328033127c13f401197ea04bc5fa80dd16d2046c0088cdb0036013400c80470ae6127c20c805720e20f7476d85fe808f171c0fb849f00ea029c0968f7f20e2423c7ca814d05ae184c3108e190ac24bda00cc1f70b8e01d40998ba1010a011c1ee8419037a15cc2e18eb11cae0062023c49f1efe011c9814019803224442ff83b700ce1bbc22c940504ee18aa023c2bf0d55006e0268407003600cc09f8cbc803700d4203801b25161f54a588db71f623ac200dc1f70832171c57b820b29624cbc13c81390d560f741268605065a1bbc1a94019893e006400d80471e0e1f2c08c817706a2042a008c01101bb336c0078cd88023004406e8cd50b7214142538cbd03ee07a428d928b119a4de206ec13317420f6c0664011894e335420180330022265401a8105296e32f2008c03303f616e466a850502a6037425380352286004445685950d02147408e82c706da4a0a09fc1e906c504de0f4840706c504be1c48f6a825716e4833411b98722fd408d811fa90a336a08dc40717ea003c5c68cd8821309e410192cf025e04243148a91200e0b343648332821f09e409c85cd284d042613c87d2804b080409c8279265e49540bf8025249d03360669410820704b4a4e40fd893e3872070c3bb00863aa49f589cb01c1039e140913e81c716946a040d9882a1562004cb9f227d000e090810300060022067c50f13e502e62da8f4080531aa41c0848b21ca1e743e087e1005102862d28c6880d3133c2124053842a104c2dd81e307d228443ab80b8809301d40714037802e32dc01b8069002e014c0248caf0a12100c5b480cf013e10747d0909b01421f52067cb51009a0fe403a82d9252e0fbc22184490a5e3bac65c91e128261f540ef84fd2432028608e8e9700650126050805300d2013428d80490776039a034c053002e00dc0348caf00fb14246558cb106fe100c8d287d703524d5c019406980a6005c65791651955011610d947a806f005c61a80530142005c01b85090806033c5f8403780a6005c03e80a1006e142404e804d210a0eec9a74037813a0114026803700d2100c9d28cb481af460c3eb8f1d0b72043c7a440cf805a532a050c017195d01f600b8053195201f40678caf01ae02840f48eca81af32ac84285a51959034e32f83b4819f32bc61a8ca9019e32c203ec01700a632bc03e8c34819f07ac242850501bd01f60f593aa802f01f400b80d319b102b605687d680d3033c0a980dd132d005e029801700d2034c06b8509080610843ea8db70fae1e0c9118cc901b2002c41740d98b26084415581d481af142420193ad188903560d482f1011d034e92f806980d233ca067c499026e033494c406980d2027c00b8df901a9033684792b1260501a6029807d002e01a40669223198206a406980328197067c1594069813a032c04e81310196036499580432882126470680cf01ae01a425f40d9a88212640e18e0d01af294c8478157053a5022067cf7f211e0ce2065c15305e2265a02cc8911002002c99c401780fa005c66c801700b233f205cc0011bb5016602980590806175c8c0405999e6) (ReplayFast.packedGroup 6 0x206c5e9408ba1d6379a031c4990262076a02ac01500aa3d640318015002202f40024063800a00445f98bd316aa300a02ac01117f60044002806300aa003c600916517f90156002808b00aa445c0a187ea80c701540458015002200146018bf3009a101c10d87a3180207a43549359011e20047348bfd1b6e127c20a80930286018a02ac01100aa2fea05ec00f018d01560088bf3000a00445e9803100a9022e0088bfb002202f4002837f0116003c5f980331802101c1ea408b800a00441bf8c0317e600cc203848b043616ec7d1808a818f1ff45e940bd97f604145f940bb84c24842047d3592986200200acbf10023004400a809f1bf20054002808f080e30d451b92d2814b04ec17f911e811f003c00a80e8810b01d40969209010a0f6c0c94055824a0152044c591150901261bf9021227d005600a81f7002a447c00840158022001400a80490ffa101c8c48f730286022494c80b68113003ca428d06809300542038005005e01246219187188a003c08940498b0e00bc6208509165a2cc404740158022001400a80810ffa028c04c9417005e0e4475181df006a101c2c3838b0792022406389e4802b00540248c47001e311200ac00502b600bc2039187188600140178407230e00d42d280bb02b6135c1bf841f276a066c00a91490fae1f540c182af041636dc0d38f730eee03441a18771030e1e6c0a58b37167e03dc85584150ae61af405280ff159502ee00285b7080a44fc3ed88110bea1f546db802f230e00d49da819b002a45247b980d1055e087c10e8900802302ec05e8005080e003c017801119fa461c5b78b73059612d48d24011801e33f4203802f230e2dbc5b9804d19f615cc16580111d7a082c6d58d00817b00149b5810c81774dac002408f85964692045c5bb0916048c164941d1fa1020e08e8ee11e41012600284050436004601a8091223a00d40178755012211e49a48756800b00140248c07011601d40088c0b07ea2c7c5b484070b4a30241cd9223099232a460681e90b72107c3eb8e690ba6174434b86a10a5e4af42218083082e02f2041ccbb181e08a410d8037136a2a5404190de811700140248bd5180e2c7c0088c0b16d2101c2d28c09011e003c606841f0fae39a408380770115023e002804917aa301c0088c0b011e3fcc606408f80920014362404980920014655408b873616e41fa8ef30a5e152c2e88f3103d23bac1b08ca88093001405d94af000a00446584005800a2fd4002801116d20124047808b030a169459186591842047c60f408b80220014024808f0116003c08c85a517ae3bcc297917f0fae39a4095408b80220014024808f0116170408c408b811616943d68bd68233169460f408f8b4a306a024c005002201248528bfa80930014008808f0091006e2dd801a822b05242468509080e460c8b88e510fa903e610d85b7080e44fc8a487d70faa002c3c18db72646077407f8092811f023c7f98c0081c7086c9ec408f880e2f4c047813101f1023e8bf81070fad01265ed84070092003c614808f014e3e048b5408f97b6101c9498be8809301246148c2b17b645fc594821b173e01cc609404998561eb45ed4005809a004408a80e3000a3d646694005800a42940078cfc800b2da4852808f07f20cac0249135023a00cc661840703d20b2408c841f000a1f5c3c1915882330b240f484070b722dbc5b98cfb15ee107c755818d0432085c3eb87dd055e03b4734876b0e76174c2e8848f09221a9c29840e3822a004408d81191eb2038a08cd0b50231047e779911f0a5e077c401411b822a004408d8f59025d046e852811b07f2101c25a841b0faa36dc67c927b016d046e20a83f1021902ce26d80b2822b02ec08a800f19b2520c08f40bb822a004408f80bb216a169400794831ae102ee5b481450132520c00784170236079c6648157017646dc22580eb2339055e0078b8909260fd42258ef3019e04f4269854b0d71046e0168b89080e3a2473c8501017611e422580cf0926218408d4155842e08644804145801e520c67e4141a1fe3d2208fc115002230e461f90b516d230fc08f8407083e1f546db8f7302864a6471e411f819e3cfc1fa84170926101c57b841f04161f546db8f7302863ad41cd80b11dce1bbc8b184fe822b045408f412fa90a355a08dc3f520c213ac26541198b4a52146b941158022045408694851fe6344208ad4830227521462340d38cc2034a086d48519fd042e0168b7081bf0a3479840bb8a12341205bc2f11e0100460088bf101be004465540b3819e02c68308f91089e02c488d401d803a02dc05980bb0229007600e84f5044d0416091803281bf00440868105013e042c0078cb707f2101c90180de821b004407440df894e32a45a080de8217108c082c0e9186a003ca418cb681d3521465c40d984164d0a008c0110099004e090848b0025022e2d28c208037086c2074019820a512a008c01b00320042009c5bb03ce0b24009946680332da400c808b01b1037609f803281170cac203850f1806003c0748c030093105c1fc812d27763c2413f808b089e0fb424f82411cae180c2bc804881b3006406e80d901322f4c60084a7080e042c40d85b903d601fc019874903ea122c425410b963a1afa083ceff0065001e003810681bb03645f98bd31132300206cc00f1805006606e832b01ba))) (q (q (ReplayFast.packedGroup 6 0x1ed40358585279d01ae23e8c3680b730fc022c04500b601ac911925f080e031403a83fd09ce16d46548005009a2bbc0f4808b1969031692f8007195501ae154805b800a2de402280ad000a013457780050376001c62184070b72107c3eb80a11cd230dc0f48de6808b011402d925f1972497c0359223065102d609a84d0815708549f9405b988e011420285b7015a44fc3ed88110bea30d4596803a808b01145c28c47008a07d4002862500b6010c20a828d01560ef45a991ed08b2117c2bb85710d7202d414f813d04f20d9419a40b583760da40ae93ec815702ac022405b80b602ac89f813d1cfa11da055c0050376001c050c13d0d5501160028b79188e02840228005082a0ef48f6856304364fca022c0ad0156011462b40ad800e30e2050c00516f202842d28c53015707a4035406d9b6e1e049cf918a80d7086c2db913f015a452202dc007019100ae20b8ea90af2010c1dd8f6f15de01d41fc8da1239601ac01584db1c1248ac036401d87ea0cf200bc11d211e3c82003c005009a005c20b8ea90af2010c1dd8f6f0c4a001c03a83f91b42472c03584db0156387c704801d0189001e003809d000a01341dd89e2806f497c659401980ea0fe40594007800a01341dd801900f2010c82a81bb002e105c75480d31ede2bbc203805b094e00dc5b4800f019a07d4082855f142e02d4689851308421f5c35f8f1d0066001c2d340cd802e003c01b801900b6129c6648e8b0d49016e00b8037001e013402d8cfc816b15e41b683cd0bfa1cc406682ee806f09bc00cc017001e001405a8019006e311206bc7c30745033635984590a3500de2038017006e001405a801901c6013421087d90f9a1f5c02183bb1ede06eca5280eb08a6033448b8481087a183c2d440cd800a02d400c8037187d02d6002929b002e003c6228005253630dc0028037253611f461f40699dba30bca0281b501e6529201bc0370009016e8428004806f42140264021a3ce1ac200bc04d000a421400b4019812a508a00bc04d000a3fa400c8021006e005c65b4021806e008467e8021003200dc02d8cb71a22143c034405b80b6008600280cd00320274010405b800a033407184151d52158c00c80371902313c20280f48033001401b80191fd233f200cc005006e02d400c8fe90009006602d8407006e3414088801880b7016c0028037016b3fa4688405b816a016c2028005006e3fa408381df03ea16ec10d8e8b22dd016e00283bb008610541d884591d52016c01b862501a6035c63c40b5800a016c01b8fe9020e077c0fa80b51d164a3a05ac41501c602d206bd01d07ee29e4785859b1bde086c46c40b5880a0014754856308421f6c40885bb299900de05a85c7006e035c67f80d7000a016c3d68c3e81af02d407c80d7000a016c62340f98f5a001405a83bb00b64b9c988405b877602546d0805b239502d607c8cff01f202d465c810d01f2041c0ef81f525da4a3a086c005019a311c07cc7ad01f1041e00283bb0086105406681bb20aa04142ab91ef02ee030429f83df05b104161dd93db073103e620285b7000a10547548563019a038c8f08f8f0fb502d605a822f0b8e00da06bc0d71a0d03d697f91e081c7143c61f40b5800a03341dd8043082a08bc0f2809d1f7a3e2ca348399016a21ac24389ac819b0eec02184151d5201d46d091cb1b3601c405f84f102d613f2063d1830fb61f544088db71dbd016610880591b91008e1fc8022817b1a64661401185921daa002c011020e0012049c573072a041401b408f88d644fa02ac0cf07b61274058401580661a64a228cbc8023031c05e80150b4a004492f8c1e8023015404780150126101c05e8011018e30b420f87d70faa488c3c18db7199208440f0882f0016075c0ea85b505924ad45f7408f80aa005420380bd018e1a545f04055a4be005602a801501262e140474093817a2fec08380f5080e02f407c80e3083a1f5c02a809306fe42ac2418beb0266033207cc4070a1e10743eb810d01f1044e3da837f0b910436203850f083a1f5c3da8055012615b400a4107a4be03d2082c419215103e63da87e301ea024c20380bd06fe1fac1e9842d0286439488b8bec81eb02f40638c008127024c92f80bd018e2f849508c2881d3194421240d9a2ca31da068c6a106ba174c11d87130b6a0362008c01124be03a2008c01101d208bca5780d08023031c0088c29015203a602a80d1002a07ec88f80e900aa034407a813301ef086c2db837f227e4c248a487d70faa120c00587831b6e07746aa82c70286045a07ac0e9002203d407c8be881eb03a489f87d70f6a1f5402a801500220344202837f267e12ac09c847717d903a606380111801038e07a935d184d034600880c7011e03445f08b13162200ee10a947b0b4a10141bf913f290e4c249f987db000200ec40892b722a6366429c85330ad610a47ce40d1a20e023a063c0d1288a031a068c055045e529c063c00f017a300c05e8bd309ba023a008d207002102f67b08010811f015400a8011000a023c0498bd3105a2f4c36681fd17fa100c18487d71f59024e0028011002a023c04c8bd30a3612d41c5808113be161c1e4408f80aa00540088005011e031c5e986cd03fa003c18487d7227e300a047c011000a005402a80c7001e023c24f941102861fac0718c2a811f2fec019848b073e) (ReplayFast.packedGroup 6 0x85420985f11bf2002402481a902a6023a004cefd008a0dfc88f81df02762da403283fd00ea124c20a800916a647b4052845908be158c2b8804d0742072c276908f1f1a2a0401980fb07b102461de94ae8117022c035408f85e208a453e408b85663d640038ec30eae1e0c9118473010500060008702810f00044a6408580022c1a041c001198101f60008cf480f700045b3406d80022daa035c001187901960008b6c80b700046c740578002359a026c00119e501260008cee808b0004668403b800233da01cc00119d900de0008cf0803f00045dc401b80022fe200ac0011679003669087b2801700046768001187a33c46fc911f215a000488f813b07fa021c65782151bba0acc8428cd1040a3b446794009882a124c1f94007800232ba002c13d27bd000600080af0011000601b800f0002001c65c8009006200042038037001e0c4c0048031000200dc00780051a0e460c9d587d70f6a500c00f4005800a06ec0048001080e00dc00780a31a2a145473f8e7b087a079c3438cca800f001c01b800f0002336a004c009006e0814003800f0002101c66d911f288a1e3467f8ccb024e00ca004c001006e003c6234001802a00040188079080e00240ec80450001002601b81f9002a00040188079080e44fc36e87d70f6a002404192890002005401b8625000e00145ba810916aa330a004c005037600dc0fc8015000200c4954852f02f205842039153087a1b7408e913f0fae0134021862507f6002407386c70d82147c1308f5101bd00260268005008610541468493006e0fec0fc81bb002a000401886252552039c05d852f09864054032943c8003086c00a8007000232ac0f180088003001c10d8b61002a101c01b8625000a44fc3eb87d51e3a36dc0058cd3012200042d3807b02120c7a005c7d51b6e1f6c40887d7000e002c66a800d00363372006c03707f607e420386c10bd616d410d8d55012217e400684e50f41002e3ea8db70fb620443eb87831e3a005420384d70b76086c6aa8b9f012217e40f3800b000200e40ee807b0d060cfa00ac03b0092015c04e8015006e40ec08e8205073e122c3c68032802b101c28784210fae1e0c0038cab006e08143c6801480af012401d8037000e380c61a80a91871012601d8005080e00dc00385ef18724a7c8b080011a421f5201dc407006e00ec024809d00ae32c420f83010fae511401987830179015e01b94890139012601b80071c0630e461f8045808a44fa01dc037000e00142f7803b187230fc62492e9008b1f5c3ea87831b6e101c2dd821b00923554048814300164a640ee80ff006500ee002803703f217bc2038007187230fca0f852f083e086c3b192a8806f011401d8057006e164c9dc4057806e31140028045009a00dc2c9805715de023c6884057808a00dc2c984070076107c3eb87d50f0636dc02d8cc900ae01aca4b8cfc80d734140d487af0065016e0038005244608040128e07021d015e022804d082a00dc01d8407083e1f5c3c18cc900ae33f409387eb293200ca02bc0750b260ff4249805707e62c1405c4045807601143fe8045000a01b402d806a80db0014022803b006e332403590d121120ff467e812d05aa00ca035c0371889016e04a9314808b00dc65b403b806e001c66c403784de00dc022806b00b600ec002804d15de33fc3ef8d068077101c063800719aa2dec5bb803a80b701ac022805b006e01f49118005009a2bbc6658d0703ca1ebc1088b9300da00cc280880126c2021203ec05b244601ac022808b00f902161fe80848117101c063407d83ca0ff4203800719aa2dec5bb8cc506fe12b45c981471dc61404045406b808a01ac002805b006e001c0268cb319562bbc1bf8cb90b6e45a403e408b8d2e00cc042c499016901ae01b805b000a02544c9804c80b701140568037188200140268aef188e16dc1bf9169187e0454019813101ed00de022805b00d600dc042808b010a497c65a408b8116032201bc085006d022e2019187083e00043ea8db701a902160458085000a025405540859a06100c00290d1023a02541bf8085014102ae98a8cc681434d14019408b800a025484483fd0116100c0509315096a106c3eb811319850286002908907fa100c25a841b0fae39a4152408b800a0254045800521120ff404a808519f204dc019408ba62a3312035c05b080e01ac98e8c4280d730d402d8045080e01ac12b841b0fae1ed404580d900b61ed429b838d087e30fa045cc7b085a31d2035c045080e3104284841b0fae39a462180050376016c00380a1054a30da02dd25f008a001c0568cab00b600140038095096a146c43390d103ee04744d58cd300d645a42e5860a80d7001c66a405b800e32ac5bc8004808b016c02280c5011600140268043082a2bbc1de8b530766114c2b180cd0156143c03540ab815633fa066c005009a32c45978407087e45843ec8efb0f9a4b72045c08b0a1e2e4c002850f000e169468d8043082a2bbc1de83b31a46158c8f087db10220b0a062c05b018a0114064d25f19622cbc0748cb4818b031402dc05b000a025440983db07ae43440fb80751abe06ec5b484011f8a0bcc12c8253069206547aa848909ea02fc15a408b800e334a02ec22300ba4eca035c005009a10545a98efb080e114c07591f680b701140718005037602b402d91a50fae)) (q (ReplayFast.packedGroup 6 0xea006c003003600d4035800f009a00dc00580071ee2068c78f400b8006006c035802d006a026400080390012003c0268065010a3adc2dc874d0e9e1d146f08051033a36c404186bf020200cc288803a8007000c0008039001201ac00381e3013a003c0268b691c4a16e410882b31b623e2c0418015033a00cc09087688007000401c8009000601ac007804d00ca2da404285b9001a0acc1c0840d001600cc24581211eee3e6a005c0230015003620c83bb00860ec422f8129001e01ac0428039009a01945b480551d5a0a7c00b8033024201fc3a78de10a22003401d401780461ca40a780fd002e3702001c001007201ac28d80490a06104424280030132219c00d800f009a3a049e64003800200e40048049090a1044281806b001e01340328b6900be020c011803305e202140014009801e0134022843f00d6056c72481e3000d0006002807d001204ec03a83fd003a139c2da84190926136c27d8b6900ca01341c1844d0a2e44d488f81df000e084474f880924461e3c000823a803b00246fc813b003a012c2ed401d803a00240d480330036012401580ca803b007402585f30011007600e80090036012401b8aef056600f47bc87c70ebe06a41f5401d803a00240078045009a01246f487b31b6e06a405b401d8012006c0078045009a2de410680068013001403e800f001201ac00e802d009a02142dc81408013002400d401d80d600240128419092600fc200801d012e007c00d800f008a0134003802d251a078c74487510e921d3472480eb100e3a743e787bf0e8a10f423c846f15fa46748d4819d01060acc2b980670042034401d401d803a00c4035403f80d6002400e80310036011400381e31c921a4474440318102011200ec06b0b0e0072012c01f0b0e01ac0078045009a012404084110a82001a00fc06b003b003c0228037003e0132004c0251dfa00240358025001e01340188049003a001c712908505650076007804d0832124c01b8033210a0acc00e840d0076199477f87570f8220ec8588dbf235213540dd81430416114c2b1863526f61b6c38a871106b61a849f68082806300240198025210a032a004c025006210640044031804a012484282b31ef21f1c3af9406804b01ac0078045009a009401b8aef056602047128006804b0134035801f8ffa4a040034015a606008c078865f002a0384712801e8047029c03b82d104f24c0c2a581610a9a05ea010c5170f5226740a88355069626cc11a89d0803b0fd400e400987ea002200ec20f003a1ea452180e502a23b1c02e8d18801b003406783dd0b8a02c2006c3bb00863dbc22f8068801736c404140098ede018a002c00500420024005800d0122001a006cff30071002e010800900160014020801b00f2001c01c809d0019008601180210016104c00d8025288a020c1098301006500960328b690826013411e8031008a0dfc01f8033091604fc85380830a5e009201fc4a7025a00fc2668082807f4d6c898880109061e042714031809a104c1fc8031006604fca58808280630fe4026812d21ba20049ad92010105008e010805300d5008600280068027445c24f814f029a029c09681031eb61f4c982829f1e8e057c29f400d8be23bf477990850a5e3da43cb89fd00ae159402d400b8016003403c8a45001100360028013001a002c61a8021015632c2010ca450015003600680138016104c10a8f9f01460022006c00b06fe00142098cb70b6e003403c80b5001100360058005196e00bc4f78c348017002c01a804b000a104c04f800900d6001c022896103be08e401b8ebf07720acc7018023277601342db80288017001420980a5000d00160068005002602bc0224005800a004c0068045006e00fc5ab8b550105001601f800d00262da4209801b00ca01140dd837f006201bc02185bb0436001401c843f071e1eec3d987850f3a122c01980ad0e52020c0ac81e703ad001610d8031037607e45b4800b16aa0014041400b80ca03c4079800b0066186c041813d06c20f9413c86130c420082037c013008a003401881f90b0e17c415983c1143215948fd87c10f8a1ed439c8f970b2e00e4297941f011101060228085217900fe009808b0019004e009800d0826019401f804d00e6042c041403f802602840064013801a2da4209801b00ca06ec04d8087007202a404794250aae3d7c04191d900de004c1ef83db006600fc06080bf211e20e201fc07109de010401f8275018612ba054c0870072026c02685b7001a06ec2f8803701520acca5280f11b620384041837b276d02a604d840b0099026e80e8fe9006e47c4159408780ca3bf404d9085006e013420582b2801b021c00480a9006a104c0068044810f2da404383f700d607fc0328a48810f01342db808700d602a42098009008a0dfc05ad0cd0f6636dc3ce8483091600cc8499114810f013403583f9082600241958083226a04b406e40298106129c0198087005102a603580090826006c2f7809521a201340969315015200ca055cf6b16aa1d5c65486cd015502be2fb8080815b01cc084402ba1ee00aa033c29500cd02ae78e8788804f1024013400d801a4332054c13f0105029610a80a383c6234a050c02d13dd02468838044811f0efc045c7fd0089002e394929920e6057c8fa40098072002c035808b1eb252bc7ac8091000e) (q (ReplayFast.packedGroup 4 0x1f240e38048800f011400080390016006c86687b31b6e1eec3c280350006003c026800d000e027c1088f4517ca02340248143265e445c06d8082801b000c02280010072002c00d90cd0f7a1d1c3dd8785005e00d4007804d0b7200242c3807b00da08bc0fb81bd15fa013c07580ed01de4c1c04181e90d521754297817902b205540eb400b800200e4007804d0012000c57782b3081a00f40058095000e432c7ba82c70906122c192400b800200e40048aef056600f4007804d0b72009c024840d000601d40328b69265e004c01440098006002c1fc800f009a00dc004800700ea000401c806516d2003400d803503462f9403080490a5e02cc1cb400d801e0024003823d0422002c0268037000600ac159840d007a20d402c92050eb2162c06b400b801e013401b8009000e083402240098012000c1fc80010072003c026806516d244d4195812d010600cc09f840d08220acc00c80488013003c02685b9006e000c0008039008a10b429b87bb0f7a201c3a38009012a006c01a802f0dc2013c0ce80eb260e020c0f48dd4801300dc007804d0072011421687bd0b723e9408e9315025a020c01981e909160042001c0010072003c026806b0012000c00d800d0016001c7b88751100e01ac00381e3001e01340328b691c4a16e41598faf0126) (ReplayFast.packedGroup 1 0x500fa00240018075000200e4007804d00ca2da42dc800707f2011c159948d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31956 : (runProg 6 (evenMask 217) (s31956,get4 s31956 0) p31956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108 h120
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s31956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1138 82),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1959 37),(R (R Z6790 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4108 u56 56) u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1377 27),(R (R (R Z5273 u36 36) u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7034,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z639 u5 5),Z4526,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1517,(R (R Z5848 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2435,(R (R Z7478 u16 16) u80 80),Z2435,Z2435⟩,Z3268⟩,⟨⟨Z936,(R Z4759 u8 8),Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6336 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2644,(R Z7803 u104 104),Z2644,Z2644⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5065,Z1181,Z1181⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6854,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4176 u56 56) u120 120),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1394,(R Z5444 u36 36),Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z7366,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨Z680,Z4604,Z680,Z680⟩,⟨Z1541,Z5986,Z1541,Z1541⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7649,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3300⟩,⟨⟨Z999,(R Z4800 u8 8),Z999,Z999⟩,⟨(R Z1787 u36 36),Z6517,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2683,Z3577⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1230,Z5100,Z1230,Z1230⟩,⟨(R u44 Z2131 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z501 74),Z4308,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1429 91),(R (R Z5634 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2361,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2361,Z2361⟩,Z3198⟩,⟨⟨(R Z721 u80 80),Z4670,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z6233 u16 16) u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2567 u18 18),Z7735,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3351⟩,⟨⟨(R u82 Z1030 82),(R Z4836 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6608 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u101 Z2734 101),Z3644⟩⟩,⟨⟨⟨Z177,(R Z4014 u8 8),Z177,Z177⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5161 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),(R Z7001 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4428,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,(R (R (R Z5770 u36 36) u56 56) u120 120),Z1501,Z1501⟩,⟨Z2394,(R (R Z7455 u16 16) u80 80),Z2394,Z2394⟩,Z3234⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4726,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1629 u16 16),(R (R Z6312 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2588,(R Z7770 u104 104),Z2588,Z2588⟩,Z3403⟩,⟨⟨(R u21 Z1097 21),(R (R Z4862 u8 8) u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1894 101),Z6728,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2798,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1145 u85 85),(R Z4903 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z6820,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2858⟩,⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1381 91),(R (R (R Z5378 u36 36) u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),(R (R Z7298 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z644 u5 5),(R (R Z4540 u56 56) u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1524,(R (R Z5863 u56 56) u120 120),Z1524,Z1524⟩,⟨(R u44 Z2440 44),(R (R Z7482 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3276⟩,⟨⟨(R u91 Z964 91),(R Z4763 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6340 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,(R Z7809 u104 104),Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5079,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u57 Z2070 57),Z6871,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4184,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1399 27),Z5462,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2330,(R (R Z7423 u16 16) u80 80),Z2330,Z2330⟩,Z3178⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4624,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1545,Z6008,Z1545,Z1545⟩,⟨(R u121 Z2525 121),(R Z7661 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3309⟩,⟨⟨(R Z1012 u18 18),(R Z4805 u8 8),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1799,(R Z6538 u104 104),Z1799,Z1799⟩,Z2693,Z3613⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3990 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1238,Z5113,Z1238,Z1238⟩,⟨Z2160,(R (R Z6945 u16 16) u80 80),Z2160,Z2160⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4324,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u21 Z1455 21),Z5691,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,(R (R Z7441 u16 16) u80 80),Z2374,Z2374⟩,Z3202⟩,⟨⟨(R u7 Z739 7),(R (R Z4680 u56 56) u120 120),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1584 91),Z6254,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2574 82),Z7739,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3372⟩,⟨⟨Z1034,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1034,Z1034⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6628 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2758,Z3661⟩⟩,⟨⟨⟨Z187,(R Z4024 u8 8),Z187,Z187⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5177,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z7007,Z2222,Z2222⟩,Z3089⟩,⟨⟨Z560,Z4464,Z560,Z560⟩,⟨Z1505,(R (R (R Z5775 u36 36) u56 56) u120 120),Z1505,Z1505⟩,⟨Z2411,(R (R Z7459 u16 16) u80 80),Z2411,Z2411⟩,Z3245⟩,⟨⟨(R u82 Z914 82),(R Z4740 u8 8),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1643,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1643,Z1643⟩,⟨Z2616,(R Z7774 u104 104),Z2616,Z2616⟩,Z3447⟩,⟨⟨(R u21 Z1104 21),(R (R Z4867 u8 8) u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1898 101),Z6773,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2802 u120 120),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5021,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6830,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4152 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2296 37),(R (R Z7303 u16 16) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3149 121)⟩,⟨⟨Z660,Z4550,Z660,Z660⟩,⟨Z1531,Z5953,Z1531,Z1531⟩,⟨(R u44 Z2447 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z973 91),(R Z4767 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6344 u16 16) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7836,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1202,Z5085,Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z6923,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z486 74),Z4244,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1403 27),(R (R Z5490 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,(R (R Z7428 u16 16) u80 80),Z2342,Z2342⟩,Z3187⟩,⟨⟨(R u74 Z704 74),Z4644,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1550,(R (R Z6043 u16 16) u80 80),Z1550,Z1550⟩,⟨Z2542,Z7691,Z2542,Z2542⟩,(R Z3315 u120 120)⟩,⟨⟨(R u82 Z1018 82),(R Z4811 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1813,Z6558,Z1813,Z1813⟩,(R Z2698 u120 120),Z3620⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3998 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1249 u120 120),(R Z5128 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2164 u108 108),Z6982,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),Z4360,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R (R Z5739 u56 56) u120 120),Z1483,Z1483⟩,⟨Z2379,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2379,Z2379⟩,Z3206⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4700,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z6304 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2580 82),Z7754,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3378⟩,⟨⟨(R u21 Z1046 21),(R Z4852 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1883 37),Z6715,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z2776 u38 38) u56 56),Z3668⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4040 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 Z1344 82),Z5181,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 Z2229 44),(R Z7012 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3100⟩,⟨⟨(R u74 Z593 74),(R (R Z4498 u56 56) u120 120),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1509,(R (R (R Z5783 u36 36) u56 56) u120 120),Z1509,Z1509⟩,⟨Z2418,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2418,Z2418⟩,Z3252⟩,⟨⟨(R u82 Z922 82),(R Z4751 u8 8),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1653 u80 80),(R (R Z6326 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2623,Z7784,Z2623,Z2623⟩,Z3460⟩,⟨⟨Z1111,(R Z4882 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1903 101),(R (R Z6781 u16 16) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2806,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z5033,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1998 101),(R Z6840 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4160,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1390 91),Z5432,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z7344,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3160⟩,⟨⟨Z669,(R (R (R Z4576 u36 36) u56 56) u120 120),Z669,Z669⟩,⟨Z1537,(R (R Z5970 u16 16) u80 80),Z1537,Z1537⟩,⟨(R (R Z2482 u104 104) u108 108),Z7640,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3293⟩,⟨⟨(R u91 Z982 91),(R Z4783 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1762 u66 66),Z6456,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2676,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5091,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z492 74),Z4284,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1425 91),(R (R Z5594 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R Z7432 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3194⟩,⟨⟨(R u74 Z714 74),(R (R Z4660 u56 56) u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1558 27),Z6068,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,Z7696,Z2558,Z2558⟩,Z3326⟩,⟨⟨(R u82 Z1026 82),(R Z4827 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1847,(R Z6572 u104 104),Z1847,Z1847⟩,(R u37 (R u21 Z2710 21) 37),Z3637⟩⟩,⟨⟨⟨Z173,(R Z4004 u8 8),Z173,Z173⟩,⟨(R Z1253 u120 120),(R Z5151 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2207,Z6992,Z2207,Z2207⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),(R Z4382 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1496,(R Z5754 u36 36),Z1496,Z1496⟩,⟨Z2386,(R (R Z7450 u16 16) u80 80),Z2386,Z2386⟩,Z3210⟩,⟨⟨Z830,(R (R Z4712 u56 56) u120 120),Z830,Z830⟩,⟨(R u91 Z1598 91),(R (R Z6308 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,Z7758,Z2584,Z2584⟩,Z3385⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4858 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R Z6723 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2784,Z3691⟩⟩,⟨⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z5188 u56 56) u120 120),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2236 44),Z7024,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3105⟩,⟨⟨Z621,Z4508,Z621,Z621⟩,⟨Z1513,Z5799,Z1513,Z1513⟩,⟨Z2431,(R (R Z7474 u16 16) u80 80),Z2431,Z2431⟩,Z3262⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z4755 u8 8),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1657 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2632,Z7788,Z2632,Z2632⟩,Z3509⟩,⟨⟨(R u82 Z1134 82),(R Z4888 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1938 101),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2830 u56 56),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1139 82),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1960 37),(R (R Z6791 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2855 u120 120)⟩,⟨⟨Z287,Z4112,Z287,Z287⟩,⟨(R u91 Z1378 91),(R (R Z5369 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R (R Z7295 u16 16) u80 80),Z2276,Z2276⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z640 u5 5),Z4528,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1518,(R (R Z5849 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u44 Z2436 44),(R (R Z7479 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3270⟩,⟨⟨(R u27 Z941 27),(R Z4760 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6337 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2645,(R Z7805 u104 104),Z2645,Z2645⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6855,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z429 u10 10),Z4178,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1395 27),(R (R Z5450 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7369,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨Z681,(R (R Z4608 u56 56) u120 120),Z681,Z681⟩,⟨Z1542,Z5996,Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z7650,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3302⟩,⟨⟨Z1008,(R Z4801 u8 8),Z1008,Z1008⟩,⟨(R Z1788 u36 36),Z6519,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2687,Z3593⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3978 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1232,Z5103,Z1232,Z1232⟩,⟨Z2148,(R (R Z6942 u16 16) u80 80),Z2148,Z2148⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z504 74),Z4316,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1430 91),Z5636,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,(R (R Z7438 u16 16) u80 80),Z2367,Z2367⟩,Z3199⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u27 Z1570 27),(R (R Z6234 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,Z7736,Z2570,Z2570⟩,Z3352⟩,⟨⟨(R u82 Z1031 82),(R Z4838 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6614 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u101 Z2738 101),Z3645⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5165,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),Z7003,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3052⟩,⟨⟨(R u91 Z555 91),Z4452,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1502,(R Z5771 u36 36),Z1502,Z1502⟩,⟨Z2395,(R (R Z7456 u16 16) u80 80),Z2395,Z2395⟩,Z3237⟩,⟨⟨(R u82 Z910 82),Z4728,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1631 u16 16),(R (R Z6314 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2594,(R Z7771 u104 104),Z2594,Z2594⟩,Z3441⟩,⟨⟨(R u21 Z1098 21),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1895 101),Z6730,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2799,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1148,(R Z5013 u36 36),Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6823,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z298 u66 66),Z4142,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1382 91),(R Z5379 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z645,Z4542,Z645,Z645⟩,⟨Z1527,(R (R Z5869 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u44 Z2441 44),(R (R Z7483 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3277⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,(R (R Z6341 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2651,(R Z7810 u104 104),Z2651,Z2651⟩,Z3546⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3868,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5082,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u57 Z2074 57),Z6872,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),Z4192,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),(R Z5466 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2335,(R (R Z7424 u16 16) u80 80),Z2335,Z2335⟩,Z3180⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4632,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1546,Z6012,Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R Z7662 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z1013 u18 18),(R Z4806 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1801,Z6552,Z1801,Z1801⟩,(R Z2694 u120 120),Z3614⟩⟩,⟨⟨⟨Z141,(R Z3991 u8 8),Z141,Z141⟩,⟨Z1241,Z5115,Z1241,Z1241⟩,⟨(R u74 Z2161 74),Z6972,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4328,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1470,(R (R Z5698 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2376,(R (R Z7442 u16 16) u80 80),Z2376,Z2376⟩,Z3203⟩,⟨⟨(R Z747 u16 16),Z4688,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1585 91),(R (R Z6301 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2577 82),Z7740,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3373⟩,⟨⟨Z1035,(R Z4847 u8 8),Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z6662,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2762,Z3663⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z4034 u8 8) u56 56) u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5178,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 Z2224 44),Z7008,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3093⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨Z1506,(R Z5776 u36 36),Z1506,Z1506⟩,⟨Z2414,(R (R Z7460 u16 16) u80 80),Z2414,Z2414⟩,Z3246⟩,⟨⟨(R u82 Z916 82),(R (R Z4741 u8 8) u36 36),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1645,(R (R (R Z6319 u16 16) u80 80) u104 104),Z1645,Z1645⟩,⟨Z2618,(R Z7775 u104 104),Z2618,Z2618⟩,Z3449⟩,⟨⟨(R u21 Z1105 21),(R Z4869 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1899 101),Z6774,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2803 u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1152 21),Z5022,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6833,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4154,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R (R Z7304 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z665,Z4552,Z665,Z665⟩,⟨Z1533,Z5955,Z1533,Z1533⟩,⟨Z2449,(R (R Z7487 u16 16) u80 80),Z2449,Z2449⟩,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z4776 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,(R (R Z6346 u16 16) u80 80),Z1752,Z1752⟩,⟨(R (R Z2672 u36 36) u56 56),Z7839,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1203,Z5088,Z1203,Z1203⟩,⟨(R u121 Z2100 121),(R Z6924 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z488 74),Z4256,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1421 91),Z5492,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,(R (R Z7429 u16 16) u80 80),Z2345,Z2345⟩,Z3188⟩,⟨⟨Z705,Z4656,Z705,Z705⟩,⟨Z1551,(R (R Z6044 u16 16) u80 80),Z1551,Z1551⟩,⟨Z2547,Z7693,Z2547,Z2547⟩,(R Z3316 u120 120)⟩,⟨⟨(R u82 Z1019 82),(R Z4819 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1814,Z6560,Z1814,Z1814⟩,(R Z2699 u120 120),Z3632⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3999 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1250 u120 120),Z5132,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2170,Z6983,Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4362,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1489,(R (R Z5747 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2380,(R (R Z7447 u16 16) u80 80),Z2380,Z2380⟩,Z3207⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4704,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R (R Z6305 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2581,Z7755,Z2581,Z2581⟩,Z3380⟩,⟨⟨(R u21 Z1051 21),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1885 37),(R (R Z6716 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z2777 u38 38) u56 56),Z3670⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4042 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1345 74),(R (R Z5183 u56 56) u120 120),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2230 44),(R Z7015 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z605 74),(R (R Z4500 u56 56) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1510,(R (R (R Z5784 u36 36) u56 56) u120 120),Z1510,Z1510⟩,⟨Z2421,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2421,Z2421⟩,Z3257⟩,⟨⟨(R u82 Z924 82),(R Z4752 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1654,(R (R Z6327 u16 16) u80 80),Z1654,Z1654⟩,⟨Z2626,Z7785,Z2626,Z2626⟩,Z3463⟩,⟨⟨Z1115,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1115,Z1115⟩,⟨(R u101 Z1904 101),(R (R Z6782 u16 16) u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2824,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R (R Z5038 u56 56) u120 120),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6850,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4162,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1391 91),(R Z5433 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z7353,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3166⟩,⟨⟨Z670,(R Z4584 u36 36),Z670,Z670⟩,⟨Z1538,(R (R Z5971 u16 16) u80 80),Z1538,Z1538⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7643,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3294⟩,⟨⟨Z985,(R (R Z4789 u8 8) u36 36),Z985,Z985⟩,⟨(R Z1763 u66 66),Z6494,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2677,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3888,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5092 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2112,(R (R Z6937 u16 16) u80 80),Z2112,Z2112⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z495 74),Z4288,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1426 91),Z5596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z7433 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3195⟩,⟨⟨(R u74 Z715 74),Z4662,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1559 27),(R Z6070 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u18 18),Z7699,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3327⟩,⟨⟨(R u82 Z1027 82),(R (R Z4828 u8 8) u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,(R u37 (R u21 Z2716 21) 37),Z3639⟩⟩,⟨⟨⟨Z174,(R Z4006 u8 8),Z174,Z174⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,(R Z6993 u104 104),Z2209,Z2209⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4408 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1498 u85 85),(R Z5759 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2388,(R (R Z7451 u16 16) u80 80),Z2388,Z2388⟩,Z3211⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4716 u56 56) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1606,(R (R Z6309 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u82 Z2585 82),Z7763,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3386⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4859 u8 8) u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z6725,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2788,Z3694⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4088,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1351 82),(R (R Z5189 u56 56) u120 120),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2239 44),Z7027,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z622,Z4512,Z622,Z622⟩,⟨Z1514,(R (R Z5819 u56 56) u120 120),Z1514,Z1514⟩,⟨Z2432,(R (R Z7475 u16 16) u80 80),Z2432,Z2432⟩,Z3264⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z4756 u8 8),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1658 u80 80),(R (R Z6331 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2639,Z7789,Z2639,Z2639⟩,Z3510⟩,⟨⟨Z1135,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1135,Z1135⟩,⟨(R u101 Z1939 101),(R (R Z6787 u16 16) u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2849,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1140 82),(R Z4901 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1961 37),(R (R Z6792 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2856 u120 120)⟩,⟨⟨(R Z294 u66 66),Z4116,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1379 91),(R Z5376 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R (R Z7296 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z642 u5 5),Z4536,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1519,(R (R Z5853 u56 56) u120 120),Z1519,Z1519⟩,⟨Z2437,(R (R Z7480 u16 16) u80 80),Z2437,Z2437⟩,Z3271⟩,⟨⟨(R u27 Z945 27),(R Z4761 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6338 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,(R Z7806 u104 104),Z2646,Z2646⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5072,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6857 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4180,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1396 27),Z5452,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R Z7371 u104 104),Z2325,Z2325⟩,Z3175⟩,⟨⟨Z691,Z4612,Z691,Z691⟩,⟨Z1543,(R Z5998 u104 104),Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R Z7652 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨(R Z1010 u18 18),(R Z4802 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1789 u36 36),Z6534,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2688,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1233,(R Z5105 u36 36),Z1233,Z1233⟩,⟨(R u74 Z2150 74),(R (R Z6943 u16 16) u80 80),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4320,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1446,(R (R Z5659 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2368,(R (R Z7439 u16 16) u80 80),Z2368,Z2368⟩,Z3200⟩,⟨⟨(R u7 Z735 7),Z4676,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u27 Z1571 27),(R (R Z6235 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2571 82),Z7737,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3353⟩,⟨⟨Z1032,(R (R Z4839 u8 8) u36 36),Z1032,Z1032⟩,⟨(R Z1867 u104 104),(R Z6616 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u101 Z2740 101),Z3649⟩⟩,⟨⟨⟨Z185,(R Z4022 u8 8),Z185,Z185⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5171,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),Z7004,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z557 91),(R (R Z4456 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,(R Z5772 u36 36),Z1503,Z1503⟩,⟨Z2398,(R (R Z7457 u16 16) u80 80),Z2398,Z2398⟩,Z3239⟩,⟨⟨(R u82 Z911 82),Z4732,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1634,(R (R Z6316 u16 16) u80 80),Z1634,Z1634⟩,⟨Z2600,(R Z7772 u104 104),Z2600,Z2600⟩,Z3443⟩,⟨⟨(R u21 Z1099 21),(R (R Z4865 u8 8) u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1896 101),(R (R Z6764 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2800 u120 120),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1149 21),(R Z5014 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6826,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4146,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1383 91),(R (R Z5399 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R Z7301 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1529,(R (R Z5870 u56 56) u120 120),Z1529,Z1529⟩,⟨Z2443,(R (R Z7484 u16 16) u80 80),Z2443,Z2443⟩,Z3280⟩,⟨⟨(R u91 Z970 91),(R Z4765 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6342 u16 16) u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2656,(R Z7811 u104 104),Z2656,Z2656⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5083,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u57 Z2076 57),Z6881,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z447 65),Z4227,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2339,(R (R Z7425 u16 16) u80 80),Z2339,Z2339⟩,Z3184⟩,⟨⟨(R u74 Z702 74),(R (R Z4636 u56 56) u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1547,(R (R Z6041 u16 16) u80 80),Z1547,Z1547⟩,⟨Z2537,Z7673,Z2537,Z2537⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z1015 u18 18),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1811,Z6554,Z1811,Z1811⟩,(R Z2695 u120 120),Z3616⟩⟩,⟨⟨⟨Z155,(R Z3994 u8 8),Z155,Z155⟩,⟨Z1244,Z5116,Z1244,Z1244⟩,⟨(R u74 Z2162 74),Z6973,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4343,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1476,(R (R (R Z5713 u36 36) u56 56) u120 120),Z1476,Z1476⟩,⟨Z2377,(R (R Z7443 u16 16) u80 80),Z2377,Z2377⟩,Z3204⟩,⟨⟨Z763,Z4692,Z763,Z763⟩,⟨(R u91 Z1586 91),(R (R Z6302 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,(R Z7742 u104 104),Z2578,Z2578⟩,Z3375⟩,⟨⟨Z1040,(R (R Z4849 u8 8) u36 36),Z1040,Z1040⟩,⟨(R u37 Z1880 37),Z6677,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2771,Z3665⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R (R Z4036 u8 8) u56 56) u120 120),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1330 u10 10),(R (R Z5179 u56 56) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2226 44),(R Z7010 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3096⟩,⟨⟨(R u44 Z574 44),Z4488,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1507,(R (R (R Z5779 u36 36) u56 56) u120 120),Z1507,Z1507⟩,⟨Z2415,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2415,Z2415⟩,Z3247⟩,⟨⟨(R u82 Z918 82),(R Z4744 u8 8),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1647,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1647,Z1647⟩,⟨Z2620,Z7782,Z2620,Z2620⟩,Z3454⟩,⟨⟨Z1109,(R Z4874 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z6775,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2804,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1158 7),Z5026,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1995 101),Z6835,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z391,Z4156,Z391,Z391⟩,⟨(R u91 Z1388 91),(R (R Z5427 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),(R (R Z7305 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨Z666,(R (R (R Z4574 u36 36) u56 56) u120 120),Z666,Z666⟩,⟨Z1535,Z5956,Z1535,Z1535⟩,⟨(R u44 Z2452 44),(R (R Z7488 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z979 91),(R Z4777 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u66 66),(R (R Z6348 u16 16) u80 80),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7846,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1206,Z5089,Z1206,Z1206⟩,⟨(R u121 Z2102 121),(R (R Z6934 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z489 74),Z4268,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1423 91),(R (R Z5568 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R (R Z7430 u16 16) u80 80),Z2348,Z2348⟩,Z3192⟩,⟨⟨Z706,(R (R Z4658 u56 56) u120 120),Z706,Z706⟩,⟨Z1552,Z6064,Z1552,Z1552⟩,⟨Z2552,Z7694,Z2552,Z2552⟩,Z3321⟩,⟨⟨Z1021,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1021,Z1021⟩,⟨Z1815,Z6564,Z1815,Z1815⟩,Z2700,Z3633⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4000 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1251 u120 120),Z5136,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2172 44),Z6986,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4364,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1494 u85 85),(R (R Z5748 u56 56) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2381,(R (R Z7448 u16 16) u80 80),Z2381,Z2381⟩,Z3208⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4708,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z6306 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2582 82),Z7756,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3382⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4856 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6719,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2778 u38 38),Z3689⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4046 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5184,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u44 Z2233 44),Z7022,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4504,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1511,Z5789,Z1511,Z1511⟩,⟨Z2429,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2429,Z2429⟩,Z3259⟩,⟨⟨(R u82 Z927 82),(R Z4753 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1655 u80 80),(R (R Z6328 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2627,Z7786,Z2627,Z2627⟩,Z3465⟩,⟨⟨(R u82 Z1132 82),(R Z4886 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1936 101),(R (R Z6783 u16 16) u80 80),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2827 u56 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1167 7),Z5039,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6852,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4164,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1392 91),Z5441,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z7354 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3167⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨Z1539,(R (R Z5972 u16 16) u80 80),Z1539,Z1539⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7644 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3296⟩,⟨⟨Z989,(R Z4792 u8 8),Z989,Z989⟩,⟨Z1765,Z6496,Z1765,Z1765⟩,Z2681,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3891,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5096,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2117,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2117,Z2117⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z497 74),(R (R Z4300 u56 56) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1427 91),(R (R Z5604 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z7434 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3196⟩,⟨⟨(R u74 Z716 74),Z4664,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1560 27),(R Z6072 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2564 u18 18),Z7701,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3339⟩,⟨⟨(R u82 Z1028 82),(R Z4831 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1854,Z6584,Z1854,Z1854⟩,(R u101 Z2729 101),Z3641⟩⟩,⟨⟨⟨Z175,(R Z4008 u8 8),Z175,Z175⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z6998,Z2211,Z2211⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4416,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),(R Z5761 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R (R Z7452 u16 16) u80 80),Z2389,Z2389⟩,Z3219⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4720 u56 56) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1621,(R (R Z6310 u16 16) u80 80),Z1621,Z1621⟩,⟨(R u82 Z2586 82),Z7765,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3388⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4860 u8 8) u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z6726,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2796,Z3696⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4092,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5225 u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2242 44),Z7028,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z628,Z4520,Z628,Z628⟩,⟨Z1515,Z5820,Z1515,Z1515⟩,⟨Z2433,(R (R Z7476 u16 16) u80 80),Z2433,Z2433⟩,Z3265⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4757 u8 8),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1659,(R (R Z6333 u16 16) u80 80),Z1659,Z1659⟩,⟨Z2641,Z7790,Z2641,Z2641⟩,Z3512⟩,⟨⟨Z1136,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1940 101),(R (R Z6788 u16 16) u80 80),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2850,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1141,(R Z4902 u8 8),Z1141,Z1141⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6819,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z295 u66 66),Z4126,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1380 91),(R Z5377 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R (R Z7297 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4538 u56 56) u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1520,(R (R Z5857 u56 56) u120 120),Z1520,Z1520⟩,⟨Z2438,(R (R Z7481 u16 16) u80 80),Z2438,Z2438⟩,Z3274⟩,⟨⟨(R u27 Z954 27),(R Z4762 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6339 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2647,(R Z7807 u104 104),Z2647,Z2647⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),(R Z5078 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2067 57),Z6869,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4182,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1398 27),(R Z5454 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z7372 u104 104),Z2329,Z2329⟩,Z3176⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4616,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1544,(R Z6000 u104 104),Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z7655,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3306⟩,⟨⟨(R Z1011 u18 18),(R (R Z4803 u8 8) u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1797,Z6536,Z1797,Z1797⟩,Z2689,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3986 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,Z5109,Z1235,Z1235⟩,⟨(R u74 Z2152 74),(R (R Z6944 u16 16) u80 80),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4322,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨Z2371,(R (R Z7440 u16 16) u80 80),Z2371,Z2371⟩,Z3201⟩,⟨⟨(R u7 Z738 7),(R (R Z4678 u56 56) u120 120),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1580 91),(R (R Z6236 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z7738,Z2573,Z2573⟩,Z3359⟩,⟨⟨Z1033,(R Z4842 u8 8),Z1033,Z1033⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6618 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2753,Z3651⟩⟩,⟨⟨⟨Z186,(R Z4023 u8 8),Z186,Z186⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5174 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z7005,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3074⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R Z5774 u36 36),Z1504,Z1504⟩,⟨Z2401,(R (R Z7458 u16 16) u80 80),Z2401,Z2401⟩,Z3240⟩,⟨⟨(R u82 Z913 82),(R Z4736 u8 8),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1641,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1641,Z1641⟩,⟨Z2606,(R Z7773 u104 104),Z2606,Z2606⟩,Z3446⟩,⟨⟨(R u21 Z1103 21),(R (R Z4866 u8 8) u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1897 101),(R Z6771 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2801 u120 120),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1150 21),(R Z5018 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1972 37),Z6827,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4150 u36 36),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2294 37),(R (R Z7302 u16 16) u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z656,Z4548,Z656,Z656⟩,⟨Z1530,(R (R Z5871 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u44 Z2446 44),(R (R Z7485 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3283⟩,⟨⟨(R u91 Z971 91),(R Z4766 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6343 u16 16) u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,(R Z7812 u104 104),Z2662,Z2662⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,(R (R Z5084 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4240 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),(R Z5470 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R (R (R Z7426 u16 16) u80 80) u104 104),Z2341,Z2341⟩,Z3186⟩,⟨⟨(R u74 Z703 74),Z4640,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1548,(R (R Z6042 u16 16) u80 80),Z1548,Z1548⟩,⟨Z2541,Z7688,Z2541,Z2541⟩,(R Z3314 u120 120)⟩,⟨⟨(R u82 Z1016 82),(R Z4810 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1812,Z6556,Z1812,Z1812⟩,(R Z2696 u120 120),Z3619⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3996 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1248,Z5127,Z1248,Z1248⟩,⟨(R u74 Z2163 74),Z6979,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z515 27),(R (R Z4356 u56 56) u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1477,(R (R Z5734 u56 56) u120 120),Z1477,Z1477⟩,⟨Z2378,(R (R Z7444 u16 16) u80 80),Z2378,Z2378⟩,Z3205⟩,⟨⟨Z766,(R (R Z4696 u56 56) u120 120),Z766,Z766⟩,⟨(R u91 Z1590 91),(R (R Z6303 u16 16) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,(R Z7744 u104 104),Z2579,Z2579⟩,Z3376⟩,⟨⟨(R u21 Z1044 21),(R Z4851 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1882 37),Z6678,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2774 u38 38) u56 56),Z3666⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4038 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5180,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2227 44),(R Z7011 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u44 Z585 44),Z4496,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1508,(R Z5780 u36 36),Z1508,Z1508⟩,⟨Z2416,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2416,Z2416⟩,Z3251⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1650,(R (R Z6325 u16 16) u80 80),Z1650,Z1650⟩,⟨Z2621,Z7783,Z2621,Z2621⟩,Z3456⟩,⟨⟨Z1110,(R Z4876 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1902 101),Z6776,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2805 u120 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z5029,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1996 101),Z6839,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4158,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u91 Z1389 91),Z5431,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z7333,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨Z668,(R (R (R Z4575 u36 36) u56 56) u120 120),Z668,Z668⟩,⟨Z1536,(R (R Z5969 u16 16) u80 80),Z1536,Z1536⟩,⟨Z2464,Z7633,Z2464,Z2464⟩,Z3291⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u66 66),Z6454,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2675,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,Z5090,Z1212,Z1212⟩,⟨(R u121 Z2106 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z491 74),Z4280,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1424 91),Z5587,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R (R Z7431 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193⟩,⟨⟨Z707,(R (R Z4659 u56 56) u120 120),Z707,Z707⟩,⟨(R u27 Z1554 27),Z6067,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2553,Z7695,Z2553,Z2553⟩,Z3322⟩,⟨⟨Z1022,(R Z4826 u8 8),Z1022,Z1022⟩,⟨Z1817,(R Z6570 u104 104),Z1817,Z1817⟩,(R u37 Z2703 37),Z3635⟩⟩,⟨⟨⟨Z172,(R Z4002 u8 8),Z172,Z172⟩,⟨(R Z1252 u120 120),(R Z5149 u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2175 44),Z6988,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4368,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),(R (R Z5749 u56 56) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,(R (R Z7449 u16 16) u80 80),Z2382,Z2382⟩,Z3209⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R Z4710 u56 56) u120 120),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z6307 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2583 82),Z7757,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3384⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4857 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z6722,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2779 u38 38) u56 56),Z3690⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4050,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1348 82),(R (R Z5187 u56 56) u120 120),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u44 Z2235 44),Z7023,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3103 u108 108)⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨Z1512,Z5793,Z1512,Z1512⟩,⟨Z2430,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2430,Z2430⟩,Z3260⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z4754 u8 8),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1656 u80 80),(R (R Z6329 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2630,Z7787,Z2630,Z2630⟩,Z3508⟩,⟨⟨(R u82 Z1133 82),(R Z4887 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1937 101),(R (R Z6784 u16 16) u80 80),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2829 u56 56),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1168 7),(R Z5063 u36 36),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6853,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R (R Z4174 u56 56) u120 120),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1393 91),Z5443,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R Z7362 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨Z679,Z4596,Z679,Z679⟩,⟨Z1540,Z5984,Z1540,Z1540⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7648,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3297⟩,⟨⟨Z995,(R (R (R Z4795 u8 8) u56 56) u120 120),Z995,Z995⟩,⟨(R Z1786 u36 36),Z6498,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2682,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,(R (R Z5098 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u44 Z2128 44),(R (R Z6940 u16 16) u80 80),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z498 74),Z4304,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1428 91),Z5606,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R (R Z7435 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3197⟩,⟨⟨Z717,Z4668,Z717,Z717⟩,⟨(R u27 Z1565 27),Z6095,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u18 18),(R Z7733 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3341⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1860,(R Z6606 u104 104),Z1860,Z1860⟩,(R u101 Z2732 101),Z3642⟩⟩,⟨⟨⟨Z176,(R (R Z4010 u8 8) u36 36),Z176,Z176⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5155 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z7000,Z2214,Z2214⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4424,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R Z5765 u36 36),Z1500,Z1500⟩,⟨Z2392,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2392,Z2392⟩,Z3233⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4724,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1628,(R (R Z6311 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u82 Z2587 82),Z7767,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3390⟩,⟨⟨Z1095,(R (R Z4861 u8 8) u36 36),Z1095,Z1095⟩,⟨(R u101 Z1893 101),Z6727,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2797,Z3727⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4096,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1364 27),(R Z5248 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7033,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z634,Z4524,Z634,Z634⟩,⟨Z1516,(R (R Z5847 u56 56) u120 120),Z1516,Z1516⟩,⟨Z2434,(R (R Z7477 u16 16) u80 80),Z2434,Z2434⟩,Z3267⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z4758 u8 8) u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6335 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2642,Z7793,Z2642,Z2642⟩,Z3515⟩,⟨⟨Z1137,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1137,Z1137⟩,⟨(R u101 Z1941 101),(R (R Z6789 u16 16) u80 80),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2853 u120 120),Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31956 ok31956)
