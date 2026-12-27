import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s20685 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035951072684589152) (lf 57349) (lf 57349)) (node (lf 3825639449) (lf 9150548947436481200212) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 114361826410556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389599329)) (node (node (lf 9961593097067773902854) (lf 963880281621315608) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1581121) (lf 8707854069482969071624) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 8560289170271767347292) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3506487)) (node (node (lf 12684861595) (lf 1135039057962696732) (lf 12684861595) (lf 12684861595)) (node (lf 1794255) (lf 8781650055176219508748) (lf 1794255) (lf 1794255)) (lf 200119438647396) (lf 3416479)) (node (node (lf 31339370061833) (lf 116561655726164) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785989) (lf 7305703371390492999706) (lf 121510330785989) (lf 121510330785989)) (lf 16712114389) (lf 864786795295408174))) (node (node (node (lf 7158066364012550996100) (lf 136355549569144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9150449853405299277976) (lf 1117024664419237990) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 122059750096976) (lf 140202699579551) (lf 140202699579551)) (lf 3227913)) (node (node (lf 1712305) (lf 9150611964845915668504) (lf 1712305) (lf 1712305)) (node (lf 1459212463387459588) (lf 7305604284502109274124) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407143297191) (lf 3227975)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 15906480269) (lf 120955809267726) (lf 15906480269) (lf 15906480269)) (lf 61030076833839) (lf 1008889888743620632)) (node (node (lf 103365905588364) (lf 1080969475362652206) (lf 103365905588364) (lf 103365905588364)) (node (lf 122060220711062) (lf 1441840) (lf 122060220711062) (lf 122060220711062)) (lf 2056315) (lf 1008908580441292858))) (node (node (node (lf 11208302727) (lf 9150287705672744402968) (lf 11208302727) (lf 11208302727)) (node (lf 68723570810909) (lf 8707502788712033533960) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 8781532981377116962864) (lf 6510321745) (lf 6510321745)) (lf 3162395)) (node (node (lf 2080579607) (lf 9297915703657241051164) (lf 2080579607) (lf 2080579607)) (node (lf 127008023060679) (lf 108861046964236) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803303) (lf 3162463)) (node (node (lf 12953313433) (lf 6862972514117985091624) (lf 12953313433) (lf 12953313433)) (node (lf 16040714439) (lf 8560081961807954444302) (lf 16040714439) (lf 16040714439)) (lf 9372026984762097385646) (lf 1116978478823964700)) (node (node (lf 1071953480082833550) (lf 9298276004821570879540) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376087579) (lf 130853695766576) (lf 6376087579) (lf 6376087579)) (lf 2072701) (lf 1116999922857476160))) (node (node (node (lf 7379454317793297612932) (lf 8486258962213521129496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362592315) (lf 107761266884616) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264581) (lf 8191345268403510935620) (lf 57731139264581) (lf 57731139264581)) (lf 3440943)) (node (node (lf 12416393353) (lf 1080980469271134236) (lf 12416393353) (lf 12416393353)) (node (lf 8560226109437932765320) (lf 8707745985290935238668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150666052578913616040) (lf 3195245)) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 16174948553) (lf 8781650056275731136526) (lf 16174948553) (lf 16174948553)) (lf 2007267) (lf 109962438205480)) (node (node (lf 169332575764533) (lf 1117024661869101120) (lf 169332575764533) (lf 169332575764533)) (node (lf 68725718556701) (lf 129756331606096) (lf 68725718556701) (lf 68725718556701)) (lf 1139544861982818492) (lf 138551888470140)))) (node (node (node (node (lf 1106053) (lf 1117015865977405536) (lf 1106053) (lf 1106053)) (node (lf 8120705081) (lf 1117024663345496150) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 114362363281476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1729451534465302624)) (node (node (lf 9597722761) (lf 7896161310237346398232) (lf 9597722761) (lf 9597722761)) (node (lf 12953575613) (lf 78074720927756) (lf 12953575613) (lf 12953575613)) (lf 57731273482311) (lf 3506491)) (node (node (lf 14832345243) (lf 7895990176750040891422) (lf 14832345243) (lf 14832345243)) (node (lf 1925339) (lf 6493947546356924235790) (lf 1925339) (lf 1925339)) (lf 130307900350637) (lf 3277185)) (node (node (lf 10920940896786378440712) (lf 131955623821396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832804037) (lf 8117414153830718210074) (lf 14832804037) (lf 14832804037)) (lf 16980549813) (lf 131954482987054))) (node (node (node (lf 4630618117) (lf 1135043458626453624) (lf 4630618117) (lf 4630618117)) (node (lf 138001394393243) (lf 1144052859924365436) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 122060555403356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244301)) (node (node (lf 1269907) (lf 1117024659184746520) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 8781343810401557757964) (lf 117111478853765) (lf 117111478853765)) (lf 1071983720075411622) (lf 3195211)) (node (node (lf 10671579279) (lf 8265105202209998159902) (lf 10671579279) (lf 10671579279)) (node (lf 7449747535) (lf 96766553096206) (lf 7449747535) (lf 7449747535)) (lf 13503584176538181550126) (lf 1116976279800709144)) (node (node (lf 1062952877965025420) (lf 1080987067548958766) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167513) (lf 1704016) (lf 5839167513) (lf 5839167513)) (lf 8389615675) (lf 1135014320964337722))) (node (node (node (lf 13355835527) (lf 6641539518842936737816) (lf 13355835527) (lf 13355835527)) (node (lf 139100906021045) (lf 8191047997842755108872) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321425) (lf 8560181059691454447664) (lf 15101321425) (lf 15101321425)) (lf 3490077)) (node (node (lf 10268893319) (lf 8264925057125391384604) (lf 10268893319) (lf 10268893319)) (node (lf 8486466154191170060422) (lf 127552744914956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803301) (lf 3375461)) (node (node (lf 1286297) (lf 8486313014205142695976) (lf 1286297) (lf 1286297)) (node (lf 16040714383) (lf 8191237152325639897102) (lf 16040714383) (lf 16040714383)) (lf 132507192107185) (lf 864777999202385950)) (node (node (lf 35737416622121) (lf 8265105217603160948794) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 120959433146436) (lf 14832853147) (lf 14832853147)) (lf 8389369917) (lf 116561655914580))) (node (node (node (lf 1155211) (lf 6862999526919656341528) (lf 1155211) (lf 1155211)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777378) (lf 8117504250012521594950) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260721)) (node (node (lf 8043492070650799079562) (lf 9150548916650155622428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 745551) (lf 8191246158425383026700) (lf 745551) (lf 745551)) (lf 7449960547) (lf 3285391)) (node (node (lf 3154436103) (lf 8486511172588747358248) (lf 3154436103) (lf 3154436103)) (node (lf 14430150867) (lf 107762474844186) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 1008913530189774888)) (node (node (lf 134153036562613) (lf 1008923977697722454) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492372788973043740) (lf 130856648556636) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140204578824415) (lf 1008922877850550356)))) (node (node (node (node (lf 1597573) (lf 1135030264486920288) (lf 1597573) (lf 1597573)) (node (lf 12416622761) (lf 1117024664016584800) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 129755526299716) (lf 140202833862875) (lf 140202833862875)) (lf 3252619)) (node (node (lf 11879440521) (lf 1080981568514342936) (lf 11879440521) (lf 11879440521)) (node (lf 565315) (lf 8190993956846249820172) (lf 565315) (lf 565315)) (lf 13208364209916567371814) (lf 3547567)) (node (node (lf 1810589) (lf 8412526032412612132894) (lf 1810589) (lf 1810589)) (node (lf 14027432133) (lf 8707556835206096961550) (lf 14027432133) (lf 14027432133)) (lf 132507057627309) (lf 837753102903230488)) (node (node (lf 828759099802173576) (lf 8264952088618760306734) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1761367) (lf 7674737332057157451802) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908) (lf 109964250480692))) (node (node (node (lf 13221601413) (lf 6198808653873847435288) (lf 13221601413) (lf 13221601413)) (node (lf 137451705688218) (lf 7231754255613330292744) (lf 137451705688218) (lf 137451705688218)) (node (lf 6510338141) (lf 127558247841886) (lf 6510338141) (lf 6510338141)) (lf 3162383)) (node (node (lf 14295670941) (lf 8264852999531353325596) (lf 14295670941) (lf 14295670941)) (node (lf 8412634141899923931268) (lf 108861046964236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500754985) (lf 3178833)) (node (node (lf 14966579351) (lf 9150593953745941037086) (lf 14966579351) (lf 14966579351)) (node (lf 5302181903) (lf 120955809267726) (lf 5302181903) (lf 5302181903)) (lf 140203907735759) (lf 783712106397941788)) (node (node (lf 61026184060943) (lf 1135039059170656302) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967253) (lf 1933420) (lf 8120967253) (lf 8120967253)) (lf 16980599019) (lf 954870336271843392))) (node (node (node (lf 1122313) (lf 8264852997332330070040) (lf 1122313) (lf 1122313)) (node (lf 106115557073053) (lf 108860778528776) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778806307) (lf 8707854091473201627184) (lf 6778806307) (lf 6778806307)) (lf 3490079)) (node (node (lf 14429642887) (lf 8264952078723155656732) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 7305703363693911605260) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803273) (lf 3359079)) (node (node (lf 15101075613) (lf 9150422822457658785832) (lf 15101075613) (lf 15101075613)) (node (lf 22549241934) (lf 8560181040999756775438) (lf 22549241934) (lf 22549241934)) (lf 132507057856689) (lf 1035935127282958366)) (node (node (lf 132503030849705) (lf 9298167921729048674362) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569883) (lf 114362497499206) (lf 14698569883) (lf 14698569883)) (lf 139105067180221) (lf 123158725681248))) (node (node (node (lf 1206980094170578948) (lf 9297969744653746339864) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953575599) (lf 8560081958509419560968) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 8781587036667273412678) (lf 128108474425541) (lf 128108474425541)) (lf 3424565)) (node (node (lf 33537051025421) (lf 1080987066340999196) (lf 33537051025421) (lf 33537051025421)) (node (lf 745483) (lf 8707800028486463782924) (lf 745483) (lf 745483)) (lf 15906726115) (lf 3391859)) (node (node (lf 11745419427) (lf 9371954888128416448552) (lf 11745419427) (lf 11745419427)) (node (lf 8043744303020015894674) (lf 130852219371546) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566565) (lf 131954482937896)) (node (node (lf 1515671) (lf 1144037464077221984) (lf 1515671) (lf 1515671)) (node (lf 123709890928845) (lf 103365904662576) (lf 123709890928845) (lf 123709890928845)) (lf 140204511576254) (lf 1135023663659057236)))) (node (node (node (node (lf 1204363) (lf 131956831969382) (lf 1204363) (lf 1204363)) (node (lf 12953526425) (lf 1080990369707769956) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 127556637229126) (lf 140202699612375) (lf 140202699612375)) (lf 3547567)) (node (node (lf 1450125) (lf 8486511163792654336024) (lf 1450125) (lf 1450125)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (lf 131407277777095) (lf 3260741)) (node (node (lf 14832345229) (lf 7822257243650597011486) (lf 14832345229) (lf 14832345229)) (node (lf 15906480325) (lf 103363622961166) (lf 15906480325) (lf 15906480325)) (lf 8855504637150434525356) (lf 109964250251288)) (node (node (lf 1044936280432255112) (lf 8412553062806469427246) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122609976631495) (lf 8781587012478017601562) (lf 122609976631495) (lf 122609976631495)) (lf 136905574121656) (lf 1135014320561684532))) (node (node (node (lf 4764803079) (lf 7895909108658213191704) (lf 4764803079) (lf 4764803079)) (node (lf 68723570860085) (lf 78074452492296) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 130857453863016) (lf 794719) (lf 794719)) (lf 3293455)) (node (node (lf 954862087250788484) (lf 8264898035527627112476) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12027664488512300269574) (lf 129751768203276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506789404901) (lf 3342673)) (node (node (lf 105014032031887) (lf 9298194927933650157598) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027448519) (lf 130851414065166) (lf 14027448519) (lf 14027448519)) (lf 9372026984762366017742) (lf 954848892238331932)) (node (node (lf 131403519221903) (lf 8486511179185817124916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549304248956272664) (lf 114361021104176) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17114816731) (lf 1035935129564659776))) (node (node (node (lf 1188972293469052934) (lf 9297870665461944008728) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 139100905971869) (lf 129751499767816) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 7674737355146901635140) (lf 15772475619) (lf 15772475619)) (lf 3375401)) (node (node (lf 1253527) (lf 8264979100320919928860) (lf 1253527) (lf 1253527)) (node (lf 114912455598217) (lf 8707655913298387664908) (lf 114912455598217) (lf 114912455598217)) (lf 9150666052579048063176) (lf 3539303)) (node (node (lf 1843393) (lf 1135017068535447592) (lf 1843393) (lf 1843393)) (node (lf 16174948559) (lf 8560280120191559106574) (lf 16174948559) (lf 16174948559)) (lf 1085498367650955440) (lf 1134993976845107230)) (node (node (lf 132504104607913) (lf 131954818678848) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718605853) (lf 130855172161606) (lf 68725718605853) (lf 68725718605853)) (lf 1139548161054703836) (lf 16107765955))) (node (node (node (lf 11611119757) (lf 8412553050711841521688) (lf 11611119757) (lf 11611119757)) (node (lf 12819325087) (lf 7674737322161552801800) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 8707908146763358076998) (lf 134705812644037) (lf 134705812644037)) (lf 3359031)) (node (node (lf 1279055281468424204) (lf 9150611967044938924060) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1794253) (lf 8707854071681992327180) (lf 1794253) (lf 1794253)) (lf 1941613) (lf 3449251)) (node (node (lf 15503515783) (lf 9150620980841263448104) (lf 15503515783) (lf 15503515783)) (node (lf 6241820741) (lf 120956614574106) (lf 6241820741) (lf 6241820741)) (lf 7852564533) (lf 123158389948512)) (node (node (lf 104465954029718) (lf 138554572865660) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298167940976811344076) (lf 120958090969136) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8523849793) (lf 1117010368419266646))))) (node (node (node (node (node (lf 155655) (lf 131956428857440) (lf 155655) (lf 155655)) (node (lf 8120639541) (lf 9150593983432754987092) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 122058407919676) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389599297)) (node (node (lf 9961593105863866925062) (lf 1008916277895102488) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362575921) (lf 8560289124092278980616) (lf 4362575921) (lf 4362575921)) (node (lf 1099008066820260036) (lf 8781650099156684619868) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522871)) (node (node (lf 14832345243) (lf 6862945487022662680606) (lf 14832345243) (lf 14832345243)) (node (lf 1925327) (lf 8707908114877520871436) (lf 1925327) (lf 1925327)) (lf 132507057873125) (lf 3539325)) (node (node (lf 57727649128457) (lf 117661167353942) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804051) (lf 8117360110635189665818) (lf 14832804051) (lf 14832804051)) (lf 16712114357) (lf 878307492130979886))) (node (node (node (lf 1089541) (lf 138554572824700) (lf 1089541) (lf 1089541)) (node (lf 1414197357364871227) (lf 9298276032309361573990) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9371954918371161194702) (lf 127557308317776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326217)) (node (node (lf 936845489046913160) (lf 9298185917435860516888) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1459221259480481796) (lf 7674539165976971395084) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1071984270166999238) (lf 3260743)) (node (node (lf 10551816850382935736334) (lf 963880282023968798) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8707854109071898083468) (lf 122055320911886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503584176538450182222) (lf 1008913529116033048)) (node (node (lf 129754989985965) (lf 1008916279371497518) (lf 129754989985965) (lf 129754989985965)) (node (lf 999917328870719638) (lf 1540156) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849851) (lf 1008913531397734458))) (node (node (node (lf 13355786375) (lf 9297861658262689251352) (lf 13355786375) (lf 13355786375)) (node (lf 11658900736126696718364) (lf 84671522357256) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 794705) (lf 7674737344151785357360) (lf 794705) (lf 794705)) (lf 3375389)) (node (node (lf 5838675991) (lf 1135001674567352348) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489772093634) (lf 114358605185036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132506789404873) (lf 3277151)) (node (node (lf 15100797081) (lf 8264925063722461151272) (lf 15100797081) (lf 15100797081)) (node (lf 13893165199) (lf 8707655914397899292686) (lf 13893165199) (lf 13893165199)) (lf 9372022478413690945710) (lf 1116999920441557020)) (node (node (lf 1071961176731410574) (lf 1008916280176803898) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967087323) (lf 107764756545596) (lf 14967087323) (lf 14967087323)) (lf 8389615725) (lf 1135012668542779456))) (node (node (node (lf 106507) (lf 9150341748868272947224) (lf 106507) (lf 106507)) (node (lf 4362592303) (lf 108860778528776) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 8781641078763290329156) (lf 59930162520133) (lf 59930162520133)) (lf 3506479)) (node (node (lf 32437673631771) (lf 9150539909450900865052) (lf 32437673631771) (lf 32437673631771)) (node (lf 1044945627757707400) (lf 8781532961585907662860) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1925227) (lf 3260781)) (node (node (lf 3154452519) (lf 9298113868637915480104) (lf 3154452519) (lf 3154452519)) (node (lf 16175079633) (lf 8707908115977032499214) (lf 16175079633) (lf 16175079633)) (lf 2007251) (lf 109964250382376)) (node (node (lf 169332575797301) (lf 1135039060378615872) (lf 169332575797301) (lf 169332575797301)) (node (lf 12839492374438441861204) (lf 130855843250256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2089087) (lf 139651400097918)))) (node (node (node (node (lf 1138821) (lf 1135030259721961483) (lf 1138821) (lf 1138821)) (node (lf 3825541145) (lf 1080989269927690336) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 120959433146436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1729451534465302592)) (node (node (lf 1171597) (lf 8265096191712208519192) (lf 1171597) (lf 1171597)) (node (lf 12953559225) (lf 6493893502061884063756) (lf 12953559225) (lf 12953559225)) (lf 61029942616135) (lf 3309885)) (node (node (lf 121508719730843) (lf 8264925058224903012382) (lf 121508719730843) (lf 121508719730843)) (node (lf 1794187) (lf 6936669404126758780942) (lf 1794187) (lf 1794187)) (lf 139104396091621) (lf 3309953)) (node (node (lf 128104447402121) (lf 131956429127776) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482325) (lf 8560136011600552755226) (lf 16443482325) (lf 16443482325)) (lf 16443547861) (lf 1116999921649516590))) (node (node (node (lf 1122437) (lf 1144050657881211000) (lf 1122437) (lf 1122437)) (node (lf 104466222637210) (lf 76974940848136) (lf 104466222637210) (lf 104466222637210)) (node (lf 9371954918370892693662) (lf 127558113624156) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260685)) (node (node (lf 1728659) (lf 9298275989428408090648) (lf 1728659) (lf 1728659)) (node (lf 125908377247941) (lf 1146892) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3244363)) (node (node (lf 12819095707) (lf 9298122870339612098590) (lf 12819095707) (lf 12819095707)) (node (lf 5436465167) (lf 107761669537806) (lf 5436465167) (lf 5436465167)) (lf 140203907735787) (lf 1116999920173121560)) (node (node (lf 1433647) (lf 8486529190285791756334) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 1802332) (lf 8120967255) (lf 8120967255)) (lf 8523833435) (lf 1144021520219095098))) (node (node (node (lf 13355901063) (lf 6862900447727854010392) (lf 13355901063) (lf 13355901063)) (node (lf 139100906021037) (lf 1114120) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305041) (lf 8707755012281399296048) (lf 15101305041) (lf 15101305041)) (lf 3359007)) (node (node (lf 14429659287) (lf 1080959578549895196) (lf 14429659287) (lf 14429659287)) (node (lf 8486466157489704943750) (lf 129751768203276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132506789388489) (lf 3391845)) (node (node (lf 12953297049) (lf 9150395800859894513704) (lf 12953297049) (lf 12953297049)) (node (lf 1712209) (lf 8560172033800502018062) (lf 1712209) (lf 1712209)) (lf 132507192074449) (lf 878307491057238046)) (node (node (lf 167129056133160) (lf 8412724206189379584058) (lf 167129056133160) (lf 167129056133160)) (node (lf 14967070931) (lf 122058944790596) (lf 14967070931) (lf 14967070931)) (lf 68726792364093) (lf 117661167083606))) (node (node (node (lf 1171595) (lf 7896017195049270280216) (lf 1171595) (lf 1171595)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219359170628) (lf 8191291226307494019142) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3309873)) (node (node (lf 8043618172539944263818) (lf 9298122869240100470812) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 876623) (lf 8707754992490189996044) (lf 876623) (lf 876623)) (lf 8255299691) (lf 3309935)) (node (node (lf 6912598055) (lf 1080987067146305576) (lf 6912598055) (lf 6912598055)) (node (lf 14698586323) (lf 108861986488346) (lf 14698586323) (lf 14698586323)) (lf 137455329886418) (lf 1035935127954047016)) (node (node (lf 1396149973103722518) (lf 1117010368754810966) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 123709890978005) (lf 129757271130206) (lf 123709890978005) (lf 123709890978005)) (lf 140203773386943) (lf 131955624009812)))) (node (node (node (node (lf 1138823) (lf 1144037463741677664) (lf 1138823) (lf 1138823)) (node (lf 12416622745) (lf 1135039062526099552) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 130855037943876) (lf 140202833862871) (lf 140202833862871)) (lf 3318163)) (node (node (lf 1450127) (lf 9150548914451132366872) (lf 1450127) (lf 1450127)) (node (lf 581699) (lf 8559928838321111941132) (lf 581699) (lf 581699)) (lf 13208337187768711561254) (lf 3178821)) (node (node (lf 14832345229) (lf 8486313008707584557086) (lf 14832345229) (lf 14832345229)) (node (lf 14832771277) (lf 8781343811501069385742) (lf 14832771277) (lf 14832771277)) (lf 139104127590573) (lf 878304192119652376)) (node (node (lf 1044936280432255142) (lf 8486313017503677579310) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5839151175) (lf 8707755000186771390490) (lf 5839151175) (lf 5839151175)) (lf 2039929) (lf 131954483036212))) (node (node (node (lf 1613957) (lf 6420169582758764707864) (lf 1613957) (lf 1613957)) (node (lf 1548349) (lf 7305541231908302716936) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 129757271130206) (lf 53332690051153) (lf 53332690051153)) (lf 3211535)) (node (node (lf 810733705035399300) (lf 9150296715071022415900) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8412670170696942895236) (lf 114358605185036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500738601) (lf 3211601)) (node (node (lf 12819095695) (lf 9298167906335885885470) (lf 12819095695) (lf 12819095695)) (node (lf 7449862223) (lf 122055320911886) (lf 7449862223) (lf 7449862223)) (lf 140203907735727) (lf 810733704162213916)) (node (node (lf 61026049777679) (lf 7822257255745224917044) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510256153) (lf 1949806) (lf 6510256153) (lf 6510256153)) (lf 16980599003) (lf 963877535526600768))) (node (node (node (lf 22541666164741) (lf 8412426949922274918424) (lf 22541666164741) (lf 22541666164741)) (node (lf 139101174472877) (lf 114358336749576) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 8707863098672456384560) (lf 7181492323) (lf 7181492323)) (lf 3359011)) (node (node (lf 7895918115861830975622) (lf 8412526031313100505116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 128107132035271) (lf 8117360102938608271372) (lf 128107132035271) (lf 128107132035271)) (lf 136905372803241) (lf 3408231)) (node (node (lf 1581209) (lf 1008916278968844328) (lf 1581209) (lf 1581209)) (node (lf 184724396580942) (lf 8707754993589701623822) (lf 184724396580942) (lf 184724396580942)) (lf 1085498367919587504) (lf 131954482855966)) (node (node (lf 132504104607919) (lf 9150611983537613340730) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846119067) (lf 120959567364166) (lf 16846119067) (lf 16846119067)) (lf 139104664527069) (lf 125357748936804))) (node (node (node (lf 147335430619140) (lf 900822190256504856) (lf 147335430619140) (lf 147335430619140)) (node (lf 12953575583) (lf 8707655911099364409352) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 8191345269503022563398) (lf 130307497681093) (lf 130307497681093)) (lf 3473717)) (node (node (lf 51129237069837) (lf 9150593952646429409308) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175328519692063621130) (lf 8781587004781436207116) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16846266603) (lf 3424627)) (node (node (lf 15503515811) (lf 1080989266169593896) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 8389566549) (lf 1116985075893731368)) (node (node (lf 1564839) (lf 131956697792612) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 107763951239216) (lf 139103322218709) (lf 139103322218709)) (lf 140203706269886) (lf 1135023667417153620)))) (node (node (node (node (lf 1335435) (lf 1117019164512288870) (lf 1335435) (lf 1335435)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 129755660517446) (lf 122610245099679) (lf 122610245099679)) (lf 3383707)) (node (node (lf 1712269) (lf 9150593950447406153752) (lf 1712269) (lf 1712269)) (node (lf 1859779) (lf 84671790792716) (lf 1859779) (lf 1859779)) (lf 131407277777063) (lf 3342661)) (node (node (lf 14832607389) (lf 8264979101420431556638) (lf 14832607389) (lf 14832607389)) (node (lf 13758931085) (lf 107761669537806) (lf 13758931085) (lf 13758931085)) (lf 9298240007368015970476) (lf 954846693215076376)) (node (node (lf 130304812916909) (lf 8486340039101441851438) (lf 130304812916909) (lf 130304812916909)) (node (lf 122060220809414) (lf 8560289133987883630618) (lf 122060220809414) (lf 122060220809414)) (lf 16712106168) (lf 1144021519816441908))) (node (node (node (lf 1543626759) (lf 8264843990133075312664) (lf 1543626759) (lf 1543626759)) (node (lf 68723570860061) (lf 78074452492296) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 7674728336952530599984) (lf 6510338129) (lf 6510338129)) (lf 3326223)) (node (node (lf 954862087519223940) (lf 8412471988117571960860) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12027736546106338197510) (lf 130851279847436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835916005) (lf 3277145)) (node (node (lf 122606218076303) (lf 9298275992726942973982) (lf 122606218076303) (lf 122606218076303)) (node (lf 14966989007) (lf 7231916388498450808846) (lf 14966989007) (lf 14966989007)) (lf 9372026984762366017710) (lf 1008892087766876188)) (node (node (lf 131404458745999) (lf 9150593965840568942644) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 120958090969136) (lf 1794139) (lf 1794139)) (lf 17114816699) (lf 131954281373760))) (node (node (node (lf 1188972293469052932) (lf 6641584554839210524696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 139100905906333) (lf 130851011411976) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8117504248913009967172) (lf 15504007331) (lf 15504007331)) (lf 3457321)) (node (node (lf 10268893321) (lf 9150422815860589019164) (lf 10268893321) (lf 10268893321)) (node (lf 128106595131529) (lf 8781442889593360089100) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063144) (lf 3309929)) (node (node (lf 1008911880251736216) (lf 7896161319033439420456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 16174948557) (lf 8781641049076476379150) (lf 16174948557) (lf 16174948557)) (lf 1085497268139327664) (lf 1144021518340046878)) (node (node (lf 16174817457) (lf 1080987068756918336) (lf 16174817457) (lf 16174817457)) (node (lf 68725987057749) (lf 120960238452816) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703804) (lf 136352864755832))) (node (node (node (lf 13758734477) (lf 8486340027006813945880) (lf 13758734477) (lf 13758734477)) (node (lf 17114325179) (lf 8191291192222633558024) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 8191345275000580702288) (lf 134706081079493) (lf 134706081079493)) (lf 3408183)) (node (node (lf 1279072875734867994) (lf 9150620974244193681436) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1925325) (lf 8781641047976964751372) (lf 1925325) (lf 1925325)) (lf 200118431989860) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 1117024660258488360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852499029) (lf 122056126218266) (lf 7852499029) (lf 7852499029)) (lf 7852433461) (lf 16107536523)) (node (node (lf 1515577) (lf 139654084493438) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 122057602613296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8523817057) (lf 1135024766928781398))))) (node (node (node (node (node (lf 548871) (lf 131956429316192) (lf 548871) (lf 548871)) (node (lf 4362543145) (lf 1117024663211278420) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 129754989428796) (lf 1826911) (lf 1826911)) (lf 8389402689)) (node (node (lf 9961593105864873598986) (lf 1117002668952191000) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543153) (lf 8707908112678497615880) (lf 4362543153) (lf 4362543153)) (node (lf 1099008067021611204) (lf 8707908158857985982556) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359035)) (node (node (lf 10537361549) (lf 8264898036627138740254) (lf 10537361549) (lf 10537361549)) (node (lf 1794243) (lf 84671925010446) (lf 1794243) (lf 1794243)) (lf 132507057873069) (lf 3383707)) (node (node (lf 57728185999369) (lf 16107765932) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295916741) (lf 8707655920994969059354) (lf 14295916741) (lf 14295916741)) (lf 16980549861) (lf 109962840858670))) (node (node (node (lf 872488965) (lf 139654084452478) (lf 872488965) (lf 872488965)) (node (lf 11585104751533025091610) (lf 1135043461646352504) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8265145767599913156766) (lf 129756331606096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178765)) (node (node (lf 1204243) (lf 9150620972045170425880) (lf 1204243) (lf 1204243)) (node (lf 11953940565910645915652) (lf 8559982881516640485388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1071984270166999206) (lf 3342663)) (node (node (lf 10551960982613777399830) (lf 1008916278297755678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436465223) (lf 127552879132686) (lf 5436465223) (lf 5436465223)) (lf 13503516619794991923246) (lf 1035935126880305176)) (node (node (lf 129754184654988) (lf 131954818531374) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510272597) (lf 1605700) (lf 6510272597) (lf 6510272597)) (lf 8389615723) (lf 1116994971498381370))) (node (node (node (lf 10134610055) (lf 6198817661073102192664) (lf 10134610055) (lf 10134610055)) (node (lf 106115557187765) (lf 84671522357256) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 8117459201921619902512) (lf 123710025212113) (lf 123710025212113)) (lf 3391773)) (node (node (lf 2080563207) (lf 6641611578635998052380) (lf 2080563207) (lf 2080563207)) (node (lf 7896134315035445444742) (lf 120955675049996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132506789404841) (lf 3318163)) (node (node (lf 1581215) (lf 1080959579355201576) (lf 1581215) (lf 1581215)) (node (lf 16040845519) (lf 8781442890692871716878) (lf 16040845519) (lf 16040845519)) (lf 132507192107241) (lf 1134992877333479452)) (node (node (lf 8781505959783715618958) (lf 1117002671233892410) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832853203) (lf 108864805060676) (lf 14832853203) (lf 14832853203)) (lf 8389501021) (lf 1135014321366990912))) (node (node (node (lf 122891) (lf 131952939302936) (lf 122891) (lf 122891)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 8560289157077627813956) (lf 59930430971973) (lf 59930430971973)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 8265105201110486532124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044949476249747592) (lf 7674737324360576057356) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449976939) (lf 3309933)) (node (node (lf 6912548903) (lf 8265105207707556298792) (lf 6912548903) (lf 6912548903)) (node (lf 8855446076609906966728) (lf 1261594) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056419) (lf 954855489308098600)) (node (node (lf 12685090997) (lf 1144046259633373248) (lf 12685090997) (lf 12685090997)) (node (lf 12839366271999406669852) (lf 122060555403356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523735135) (lf 963886881576763476)))) (node (node (node (node (lf 1204357) (lf 1135030260728823904) (lf 1204357) (lf 1204357)) (node (lf 8120639513) (lf 9298185957018279116896) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 122058944790596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1729451534196670528)) (node (node (lf 14026924173) (lf 9150539907251877609496) (lf 14026924173) (lf 14026924173)) (node (lf 12953559217) (lf 7305550241306580729868) (lf 12953559217) (lf 12953559217)) (lf 57731273252903) (lf 3350935)) (node (node (lf 1286285) (lf 6862999530218191224862) (lf 1286285) (lf 1286285)) (node (lf 1925259) (lf 8191048001141289992206) (lf 1925259) (lf 1925259)) (lf 132507057823917) (lf 702645114081869848)) (node (node (lf 128105521225897) (lf 136355549380728) (lf 128105521225897) (lf 128105521225897)) (node (lf 16443416773) (lf 8781496940485470027802) (lf 16443416773) (lf 16443416773)) (lf 16443547829) (lf 1135014320159031342))) (node (node (node (lf 13221568645) (lf 1144052856904466556) (lf 13221568645) (lf 13221568645)) (node (lf 137451705696443) (lf 76974940848136) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371950412022486253726) (lf 129757136912476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293453)) (node (node (lf 14295441555) (lf 6641539521041959993372) (lf 14295441555) (lf 14295441555)) (node (lf 8412670172896167502018) (lf 96766418878476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500755045) (lf 3260747)) (node (node (lf 14966579355) (lf 8412724190796216795166) (lf 14966579355) (lf 14966579355)) (node (lf 6375989319) (lf 108861181181966) (lf 6375989319) (lf 6375989319)) (lf 140203907735783) (lf 1135014318682636312)) (node (node (lf 26941189316623) (lf 9150620984139798331438) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510272537) (lf 1818718) (lf 6510272537) (lf 6510272537)) (lf 8255266875) (lf 109964048818240))) (node (node (node (lf 13356032135) (lf 7822131139562495524888) (lf 13356032135) (lf 13356032135)) (node (lf 106115557138605) (lf 96766150443016) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709958095056) (lf 8191345257408394657840) (lf 123709958095056) (lf 123709958095056)) (lf 3408159)) (node (node (lf 14429642899) (lf 9150368772665060474908) (lf 14429642899) (lf 14429642899)) (node (lf 114912455614661) (lf 130851279847436) (lf 114912455614661) (lf 114912455614661)) (lf 132506789388457) (lf 3457381)) (node (node (lf 1581213) (lf 8264979106917989695528) (lf 1581213) (lf 1581213)) (node (lf 184724396580942) (lf 7674737325460087685134) (lf 184724396580942) (lf 184724396580942)) (lf 132507192074417) (lf 109964250300446)) (node (node (lf 167130062790702) (lf 8486511182484352008250) (lf 167130062790702) (lf 167130062790702)) (node (lf 16846151899) (lf 129755526299716) (lf 16846151899) (lf 16846151899)) (lf 114852565098911132447113276) (lf 117661167542358))) (node (node (node (lf 1269899) (lf 8264952076524132401176) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 129751499767816) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382426180) (lf 8560226107782356140102) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375413)) (node (node (lf 8043618171440365453450) (lf 8412724189696705167388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 647179) (lf 8117504218126684389388) (lf 647179) (lf 647179)) (lf 13355992209000642732130) (lf 3482023)) (node (node (lf 11745435815) (lf 9150593959243499175976) (lf 11745435815) (lf 11745435815)) (node (lf 14698602707) (lf 114359544709146) (lf 14698602707) (lf 14698602707)) (lf 2007157) (lf 131952669949963)) (node (node (lf 1564857) (lf 1117015866312949856) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 130856782774366) (lf 139103053766869) (lf 139103053766869)) (lf 140204511707358) (lf 1117009265149542484)))) (node (node (node (node (lf 1204359) (lf 131956697751652) (lf 1204359) (lf 1204359)) (node (lf 16711622837) (lf 1144046261780856928) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 114362497499206) (lf 123710025162911) (lf 123710025162911)) (lf 3326211)) (node (node (lf 1712271) (lf 9298122867041077215256) (lf 1712271) (lf 1712271)) (node (lf 1614019) (lf 8707502790911056789516) (lf 1614019) (lf 1614019)) (lf 131407277777123) (lf 3195205)) (node (node (lf 14832607389) (lf 9150395795362336374814) (lf 14832607389) (lf 14832607389)) (node (lf 15906513101) (lf 1163278) (lf 15906513101) (lf 15906513101)) (lf 9298240007368016167116) (lf 878307490654584856)) (node (node (lf 1044931881915957384) (lf 7822257252446690033710) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376054855) (lf 8117504225823265783834) (lf 6376054855) (lf 6376054855)) (lf 991337) (lf 1116991672963498036))) (node (node (node (lf 1105927) (lf 6641530511643681980440) (lf 1105927) (lf 1105927)) (node (lf 35738222026805) (lf 7674476113383164837896) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 130856782774366) (lf 6510338141) (lf 6510338141)) (lf 3244303)) (node (node (lf 954848893111255172) (lf 6641584557038233780252) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8412670172895966150788) (lf 120955675049996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621361843598311464) (lf 3244369)) (node (node (lf 14966579343) (lf 9150611968144450551838) (lf 14966579343) (lf 14966579343)) (node (lf 6375989263) (lf 127552879132686) (lf 6375989263) (lf 6375989263)) (lf 131407411994799) (lf 878307490923020316)) (node (node (lf 61027123585039) (lf 8264979113515059462196) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120868889) (lf 107763951239216) (lf 8120868889) (lf 8120868889)) (lf 16980598971) (lf 1008911878976176192))) (node (node (node (lf 1188963496369373188) (lf 8486213926217247342616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 139101174472861) (lf 120955406614536) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 8781650074967428808752) (lf 15504023779) (lf 15504023779)) (lf 3391779)) (node (node (lf 1253401) (lf 8486313007608072929308) (lf 1253401) (lf 1253401)) (node (lf 128106595147913) (lf 8191147079233580695564) (lf 128106595147913) (lf 128106595147913)) (lf 132506789159081) (lf 3424615)) (node (node (lf 1843353) (lf 131954818482216) (lf 1843353) (lf 1843353)) (node (lf 184724396580942) (lf 8117504219226196017166) (lf 184724396580942) (lf 184724396580942)) (lf 8892402629997261095088) (lf 1116979578335592478)) (node (node (lf 11879686313) (lf 9150620990736868098106) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956933029675162) (lf 122059079008326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527037) (lf 126457260564582))) (node (node (node (lf 147336437276682) (lf 7896044216647034552344) (lf 147336437276682) (lf 147336437276682)) (node (lf 17114341567) (lf 7231970428395444469768) (lf 17114341567) (lf 17114341567)) (node (lf 134706081112293) (lf 8707854103567829532742) (lf 134706081112293) (lf 134706081112293)) (lf 3506485)) (node (node (lf 51131384569883) (lf 9298167905236374257692) (lf 51131384569883) (lf 51131384569883)) (node (lf 1695949) (lf 8191345237617185357836) (lf 1695949) (lf 1695949)) (lf 16040943843) (lf 3473779)) (node (node (lf 11745419399) (lf 9298185926231953539112) (lf 11745419399) (lf 11745419399)) (node (lf 5704933445) (lf 108861986488346) (lf 5704933445) (lf 5704933445)) (lf 8389566517) (lf 1116999921246863400)) (node (node (lf 1564823) (lf 131956832010342) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 108863462883376) (lf 123709890928797) (lf 123709890928797)) (lf 8523849849) (lf 1008923977362178134)))) (node (node (node (node (lf 1335443) (lf 1135033563021803622) (lf 1335443) (lf 1335443)) (node (lf 16711622825) (lf 1117024664285020260) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 130855172161606) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 1450121) (lf 9298167903037351002136) (lf 1450121) (lf 1450121)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (lf 128108608413863) (lf 3162439)) (node (node (lf 121508719730829) (lf 8412553054010376405022) (lf 121508719730829) (lf 121508719730829)) (node (lf 15906611405) (lf 108861181181966) (lf 15906611405) (lf 15906611405)) (lf 9298240007367613317292) (lf 954870333587488792)) (node (node (lf 130304007577741) (lf 9150422825756193669166) (lf 130304007577741) (lf 130304007577741)) (node (lf 122060220809366) (lf 8781650062872800903194) (lf 122060220809366) (lf 122060220809366)) (lf 136905574121656) (lf 878307492936286266))) (node (node (node (lf 4764852231) (lf 8486204919017992585240) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311925) (lf 6493893499862860808200) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321745) (lf 8191237171017337569328) (lf 6510321745) (lf 6510321745)) (lf 3408153)) (node (node (lf 954862087519273092) (lf 1080956280014962716) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 98531217821735768159698950) (lf 96766418878476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108608659657) (lf 3195229)) (node (node (lf 1302685) (lf 131952939434024) (lf 1302685) (lf 1302685)) (node (lf 16040730831) (lf 7305703364793423233038) (lf 16040730831) (lf 16040730831)) (lf 8855513644349823500462) (lf 1035913685531148316)) (node (node (lf 855780697969049742) (lf 9298167918430513791028) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 122057602613296) (lf 6376104027) (lf 6376104027)) (lf 16846250171) (lf 131954483134528))) (node (node (node (lf 13490135177) (lf 6862945483724127797272) (lf 13490135177) (lf 13490135177)) (node (lf 9298023808194401697948) (lf 96766150443016) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 8191291225207982391364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522857)) (node (node (lf 1253513) (lf 8265006121918684200988) (lf 1253513) (lf 1253513)) (node (lf 1044949476249747652) (lf 7305793435686459179020) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8855486620552901755048) (lf 3441003)) (node (node (lf 159435763007523) (lf 8265096200508301541416) (lf 159435763007523) (lf 159435763007523)) (node (lf 132506252353737) (lf 8560289127390813863950) (lf 132506252353737) (lf 132506252353737)) (lf 1666398940121808978) (lf 94569275416616)) (node (node (lf 1387172460931514421) (lf 9150593972437638709312) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 53332555767837) (lf 122059750096976) (lf 53332555767837) (lf 53332555767837)) (lf 1139548161054572732) (lf 136352865214584))) (node (node (node (lf 7527046286980775231620) (lf 9150422813661565763608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 17114325167) (lf 8707800026287440527368) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611234) (lf 8781641085360360095824) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3424567)) (node (node (lf 1279072875734867980) (lf 9298194926834138529820) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1679499) (lf 8560289126291302236172) (lf 1679499) (lf 1679499)) (lf 200119438647402) (lf 3219847)) (node (node (lf 1384489) (lf 1144046258022760488) (lf 1384489) (lf 1384489)) (node (lf 7852433477) (lf 127553684439066) (lf 7852433477) (lf 7852433477)) (lf 16980582645) (lf 136352529481848)) (node (node (lf 4362543157) (lf 8265105231896812109908) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 130853695766576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523817025) (lf 1144031966183538774))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362543129) (lf 9150593984532266614870) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 108864805060676) (lf 53332690001951) (lf 53332690001951)) (lf 8120967233)) (node (node (lf 7600842271574514024582) (lf 1135017067461705752) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11806208975238779568176) (lf 78074720927756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1892455) (lf 3440955)) (node (node (lf 12684861595) (lf 9150341752166807830558) (lf 12684861595) (lf 12684861595)) (node (lf 1925315) (lf 84671925010446) (lf 1925315) (lf 1925315)) (lf 139104127639781) (lf 3441023)) (node (node (lf 10920940896786848227366) (lf 136352865026168) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 134705007206597) (lf 8781442897289941483546) (lf 134705007206597) (lf 134705007206597)) (lf 16980549845) (lf 131953073414190))) (node (node (node (lf 4630585349) (lf 1135043454868357240) (lf 4630585349) (lf 4630585349)) (node (lf 105016045559963) (lf 1144050660901109880) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 130855843250256) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195149)) (node (node (lf 1237139) (lf 9298194924635115274264) (lf 1237139) (lf 1237139)) (node (lf 125908377215173) (lf 8707556834106585333772) (lf 125908377215173) (lf 125908377215173)) (lf 1044962122311188646) (lf 3162443)) (node (node (lf 10551960982613777367054) (lf 1117002669354844190) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6376005711) (lf 129751902421006) (lf 6376005711) (lf 6376005711)) (lf 13503584176538449985582) (lf 131954482806808)) (node (node (lf 1062952877965025420) (lf 8486511175887282241582) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120885333) (lf 1622086) (lf 8120885333) (lf 8120885333)) (lf 8389615707) (lf 1116999922454822970))) (node (node (node (lf 11208351879) (lf 6420178589958019465240) (lf 11208351879) (lf 11208351879)) (node (lf 106115557187757) (lf 7674539163777948139528) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 8191246178216592326704) (lf 15101321437) (lf 15101321437)) (lf 3440925)) (node (node (lf 5838725143) (lf 7895990175650529263644) (lf 5838725143) (lf 5838725143)) (node (lf 8486430125394151096454) (lf 122055186694156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915977) (lf 3514795)) (node (node (lf 1843359) (lf 9150368779262130241576) (lf 1843359) (lf 1843359)) (node (lf 14966972559) (lf 7674728318260832927758) (lf 14966972559) (lf 14966972559)) (lf 132507192107217) (lf 1135014318951071772)) (node (node (lf 1450033) (lf 8486457139288823463994) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 114362363281476) (lf 16846135515) (lf 16846135515)) (lf 8389500989) (lf 1144021520621748288))) (node (node (node (lf 221195) (lf 6862972505321892069400) (lf 221195) (lf 221195)) (node (lf 4228341807) (lf 120955406614536) (lf 4228341807) (lf 4228341807)) (node (lf 64328477483077) (lf 8781650085962545086532) (lf 64328477483077) (lf 64328477483077)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 8412679153700431380508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1044949476249731208) (lf 8117459182130410602508) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8255283307) (lf 3342701)) (node (node (lf 3154436131) (lf 9150548923247225389096) (lf 3154436131) (lf 3154436131)) (node (lf 5839167571) (lf 96767358402586) (lf 5839167571) (lf 5839167571)) (lf 2056403) (lf 1008898684836642856)) (node (node (lf 16443220149) (lf 1117009269243183188) (lf 16443220149) (lf 16443220149)) (node (lf 12839492374438441861148) (lf 129757136912476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14093884496544365527102) (lf 1008922874092453972)))) (node (node (node (node (lf 1335429) (lf 1135030259721961539) (lf 1335429) (lf 1335429)) (node (lf 12953526453) (lf 9150621011627589025888) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424395685918) (lf 127556503011396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227907)) (node (node (lf 1171593) (lf 8265105198911463276568) (lf 1171593) (lf 1171593)) (node (lf 869299194305118384) (lf 7674485122781442850828) (lf 869299194305118384) (lf 869299194305118384)) (lf 61029808365639) (lf 3408193)) (node (node (lf 1548445) (lf 8264952079822667284510) (lf 1548445) (lf 1548445)) (node (lf 8634058124478226382986) (lf 8559982882616152113166) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 139104396091565) (lf 810731505138958360)) (node (node (lf 128105521160329) (lf 138554572636284) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269653364932) (lf 7674728324857902694426) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757) (lf 878307492533633076))) (node (node (node (lf 1155205) (lf 5829873772398985314328) (lf 1155205) (lf 1155205)) (node (lf 1126004373065261210) (lf 6493884492663606050824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1843297) (lf 130856648556636) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 14295670937) (lf 7895918118056491204636) (lf 14295670937) (lf 14295670937)) (node (lf 7822338331541218279556) (lf 107761535320076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 57731273498665) (lf 3342667)) (node (node (lf 10671546511) (lf 8486511167091189219358) (lf 10671546511) (lf 10671546511)) (node (lf 7449731143) (lf 114358739402766) (lf 7449731143) (lf 7449731143)) (lf 132507192058031) (lf 711654512359882780)) (node (node (lf 34637904994319) (lf 9298194936729743179822) (lf 34637904994319) (lf 34637904994319)) (node (lf 8120885273) (lf 1900648) (lf 8120885273) (lf 8120885273)) (lf 17114833147) (lf 109964250579008))) (node (node (node (lf 7305658333200028598407) (lf 7895918115857467949080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 139101174472885) (lf 107761266884616) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 8560280138883256778800) (lf 6913040483) (lf 6913040483)) (lf 3440927)) (node (node (lf 14429708439) (lf 7896017197248293535772) (lf 14429708439) (lf 14429708439)) (node (lf 128106595147973) (lf 7231916387398939181068) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3539301)) (node (node (lf 1843357) (lf 8486340035802906968104) (lf 1843357) (lf 1843357)) (node (lf 184724396580942) (lf 8117459183229922230286) (lf 184724396580942) (lf 184724396580942)) (lf 132507057856721) (lf 1008893187278503966)) (node (node (lf 167130062790696) (lf 9150593969139103825978) (lf 167130062790696) (lf 167130062790696)) (node (lf 14967070875) (lf 130855037943876) (lf 14967070875) (lf 14967070875)) (lf 139105067180253) (lf 123158725222496))) (node (node (node (lf 1155085) (lf 8486313005409049673752) (lf 1155085) (lf 1155085)) (node (lf 12953575611) (lf 130851011411976) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132963) (lf 8707800060372300988486) (lf 130307766132963) (lf 130307766132963)) (lf 3391797)) (node (node (lf 1286173) (lf 8486511165991677591580) (lf 1286173) (lf 1286173)) (node (lf 876635) (lf 8191291194421656813580) (lf 876635) (lf 876635)) (lf 16040960235) (lf 3359091)) (node (node (lf 15503532199) (lf 9298167911833444024360) (lf 15503532199) (lf 15503532199)) (node (lf 14430134419) (lf 129752707727386) (lf 14430134419) (lf 14430134419)) (lf 8121131061) (lf 131952670171176)) (node (node (lf 1515687) (lf 1135030264822464608) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 130857722298476) (lf 121510733455517) (lf 121510733455517)) (lf 140204511707326) (lf 1117009268907638868)))) (node (node (node (node (lf 1335431) (lf 1135032463510175844) (lf 1335431) (lf 1335431)) (node (lf 12953526441) (lf 9298276029010826690656) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 120959567364166) (lf 140202833862815) (lf 140202833862815)) (lf 3514795)) (node (node (lf 1155209) (lf 8412724187497681911832) (lf 1155209) (lf 1155209)) (node (lf 1630403) (lf 8781289767206029213708) (lf 1630403) (lf 1630403)) (lf 128108608643271) (lf 3227973)) (node (node (lf 12684861581) (lf 9297969747952281223198) (lf 12684861581) (lf 12684861581)) (node (lf 14832738501) (lf 96766553096206) (lf 14832738501) (lf 14832738501)) (lf 9298240007368016167084) (lf 109961364463640)) (node (node (lf 8560118009301034123400) (lf 8264979110216524578862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839052823) (lf 8707800036183045177370) (lf 5839052823) (lf 5839052823)) (lf 16712106216) (lf 1116999922052169780))) (node (node (node (lf 1006706695) (lf 7822122132363240767512) (lf 1006706695) (lf 1006706695)) (node (lf 33539064504349) (lf 8707493781512778776584) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 129757942218856) (lf 6510338129) (lf 6510338129)) (lf 3260687)) (node (node (lf 954862087519273106) (lf 7822176177757792567324) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1630279) (lf 122055186694156) (lf 1630279) (lf 1630279)) (lf 1621361843598295080) (lf 3293521)) (node (node (lf 14966841503) (lf 9150620975343705309214) (lf 14966841503) (lf 14966841503)) (node (lf 7449731087) (lf 129751902421006) (lf 7449731087) (lf 7449731087)) (lf 140203773452463) (lf 109964250284060)) (node (node (lf 11142328850567662002214) (lf 9150422829054728552500) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967193) (lf 108863462883376) (lf 8120967193) (lf 8120967193)) (lf 17114816747) (lf 1008913531800387648))) (node (node (node (lf 1188972292462395396) (lf 9150296712871999160344) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 139100905971885) (lf 122054918258696) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 8117459208518689669180) (lf 15369789603) (lf 15369789603)) (lf 3457315)) (node (node (lf 1261038683667218440) (lf 9150395794262824747036) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 128107132035269) (lf 8560081960708442816524) (lf 128107132035269) (lf 128107132035269)) (lf 136904835670185) (lf 3457383)) (node (node (lf 15101075609) (lf 1117002670025932840) (lf 15101075609) (lf 15101075609)) (node (lf 22549364817) (lf 8191345238716696985614) (lf 22549364817) (lf 22549364817)) (lf 1085498367919390896) (lf 1116999920575774750)) (node (node (lf 132504104607917) (lf 9298276008120105762874) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 129755660517446) (lf 1810525) (lf 1810525)) (lf 139104127525053) (lf 16107765899))) (node (node (node (lf 1206980094170578948) (lf 8264979098121896673304) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819325103) (lf 8781532959386884407304) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 8781650087062056714310) (lf 130307766132933) (lf 130307766132933)) (lf 3522869)) (node (node (lf 51131384569869) (lf 8486529180390187106332) (lf 51131384569869) (lf 51131384569869)) (node (lf 1679555) (lf 8560280119092047478796) (lf 1679555) (lf 1679555)) (lf 16846282987) (lf 3252619)) (node (node (lf 15503581351) (lf 1080990365681238056) (lf 15503581351) (lf 15503581351)) (node (lf 51132995625029) (lf 114359544709146) (lf 51132995625029) (lf 51132995625029)) (lf 7852564565) (lf 1135014319756378152)) (node (node (lf 1368215) (lf 136355549610104) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 114361021104176) (lf 139103053717661) (lf 139103053717661)) (lf 8523849825) (lf 131955758227542)))) (node (node (node (node (lf 1597587) (lf 136355549110392) (lf 1597587) (lf 1597587)) (node (lf 16711622809) (lf 9298276031209849946212) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579599) (lf 120960238452816) (lf 140202699579599) (lf 140202699579599)) (lf 3211529)) (node (node (lf 1712265) (lf 8486529178191163850776) (lf 1712265) (lf 1712265)) (node (lf 1459221260487139394) (lf 7231817308207136849932) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 131407143526599) (lf 3211591)) (node (node (lf 1302559) (lf 8486340030305348829214) (lf 1302559) (lf 1302559)) (node (lf 14832738445) (lf 114358739402766) (lf 14832738445) (lf 14832738445)) (lf 1957999) (lf 963877532842246168)) (node (node (lf 130304812884109) (lf 900825490267832366) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211594469526) (lf 8707908122574102265882) (lf 118211594469526) (lf 118211594469526)) (lf 16712007864) (lf 109964250529850))) (node (node (node (lf 10134560903) (lf 1080949682676662296) (lf 10134560903) (lf 10134560903)) (node (lf 68723839311901) (lf 8117206978352254140424) (lf 68723839311901) (lf 68723839311901)) (node (lf 794717) (lf 8707746005082144538672) (lf 794717) (lf 794717)) (lf 3490073)) (node (node (lf 1237015) (lf 9150341751067296202780) (lf 1237015) (lf 1237015)) (node (lf 127007486189767) (lf 107761535320076) (lf 127007486189767) (lf 127007486189767)) (lf 128108608659625) (lf 3277149)) (node (node (lf 1302681) (lf 6641611585233067819048) (lf 1302681) (lf 1302681)) (node (lf 14966972615) (lf 8191147080333092323342) (lf 14966972615) (lf 14966972615)) (lf 9372026984762365821102) (lf 1035935127148740636)) (node (node (lf 1071961176731410598) (lf 9150620987438333214772) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869851) (lf 129754184122416) (lf 6241869851) (lf 6241869851)) (lf 9372081034554964132026) (lf 1116998270033264704))) (node (node (node (lf 13490266249) (lf 8264898033328603856920) (lf 13490266249) (lf 13490266249)) (node (lf 9298010295745849426076) (lf 103363220307976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8781587035567761784900) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 1515673) (lf 1080969474154692636) (lf 1515673) (lf 1515673)) (node (lf 936859236700815496) (lf 8191237151226128269324) (lf 936859236700815496) (lf 936859236700815496)) (lf 9150634525732254580904) (lf 3178861)) (node (node (lf 15167963299) (lf 1080980470076440616) (lf 15167963299) (lf 15167963299)) (node (lf 15101206729) (lf 8707863079980758712334) (lf 15101206729) (lf 15101206729)) (lf 2056437) (lf 878307491728326696)) (node (node (lf 1387172460931514421) (lf 1080989267780206656) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 68725987057693) (lf 127557308317776) (lf 68725987057693) (lf 68725987057693)) (lf 1139548160517701820) (lf 138551888011388))) (node (node (node (lf 1171471) (lf 9297996766251510611992) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 8191345235418162102280) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040516) (lf 8560289163674697580624) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473719)) (node (node (lf 1286299) (lf 1117024659453181980) (lf 1286299) (lf 1286299)) (node (lf 1695939) (lf 8707863078881247084556) (lf 1695939) (lf 1695939)) (lf 1639378441399517284) (lf 3375485)) (node (node (lf 26940786663433) (lf 131953073684526) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327672045637) (lf 7231916395095520575514) (lf 64327672045637) (lf 64327672045637)) (lf 16712114405) (lf 139651064365182)) (node (node (lf 3825639465) (lf 1080981572540874836) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 108864268189756) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523620417) (lf 1026943873429831776))))))
set_option maxRecDepth 524288 in
private def p20685 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10601f80409adf121c26e4041808207e26b6cd1b00aa082c64c4d6b868a0f0c22384249ad30ea402a4d09852a3422311c68d0c45359e2ca89ec8c5f18bc34686b906a135962e583e6993b07ac2ae8c9d0cf5086610782190165358e1b583d49ac30f142b54611805218420c7c18f03f11a0e0f586910d05357e1c1856a9ab7187c313c6fd0c4d355e14c830e9a5b00946ad4d2980da34a2689c7b70f8e17ec3e046bf8d7e1ba434c45e187860fea094c1290bc132ee2dc85f095e300940c180731976073a577ccbb039928d60d3898e85db15ac6a1829b061d02360468325180202341988325165e022c17646d58df21b52176c08d065a0c94176813518410bb6046806b065a0c9404782ed01de2bbc5788a3501e217845234aef9a2631ec07b8aee9a2703bc6898aed01ea34a45514d1381de03c407b8d5695e301ac69680ef15e203c42f08b9685db023c04683251abe28d453e82ed05d6171c6894d5f811a0c945f083251a5b171c6968ab29abb0da42b54d5b8306328a378c6f10ab935660178105015202ea6abcd291729194636386509aab0a5416d8d089aa700a423286109a971af435946e18dc21bf4359408d811a2ffa693c0291a4e01ca02dc3171a95016602d800100b135461bc8ce09a970a546a583f89a9f0e1c1c08d429a9b0a5401982b49a970e1c1c08d449a93152c1b24d4782da06fa682c3c31a0935161878d4389ee13d42b5408d97ae171c0468bfe9a730de4697c43f07c531be08883fa811b023404d8d2f182931ae06a80b4969b17ac214408d9a5e02345a6809f18362b046968a62969b0bb41758c6f15ca34e45a68d1f1a2a03c419a802918d22e446358c590792350622386db862e1b6a69fc5b5045934f614d856a94f310d41f3408d811a34bc04a808f18de2b946968a789a770a5416c8d089a730bb41758c6f1a262b92046cd2f011a305269bc68d0c5d1af637e86bc9a6b0f0c2144d3388820d5a698c5870bb5178605485e09a5f0bac5eb84fd0dc21bf4695c6b31a5534b60128d1e9a57110c1ab4d2981520f3c0744d278c5e1a3435c83569a4b00940394d23839e348633586b69a3f0bac6884d1d85f60bd424c854d0a79346e01280569a3300b40304d1780860b441634d119a2201ca68ac5cb01ee344e27e8c9100e9344664884fc9a1f00940c18cbc9a1b126416782c68cd71b143354d0b8872110c21f8c7a9a1300cc18b8389055d341e0b28c868dcb1b14372442b863601f2213c42b0602109a667c30306121092413c5310a560c3a3dfc0cd07391ed613d8cce8eb30154318c6310df618723a4c7490f7e1ed441388068eab051c1ff4749828e1d243ac86030ea9341622383fe9a0700dc680c0730c4e1bf430f80548d5f1abc1794cff8d2a1aca67ec02919f701cc67cc34f19ef18bc34686b899eb08540594cf384ea0a3a3a0c5a904d2038c11286858d0a1c1432180fa8c431bdc31046778cee1d02678c21b0b3f13442cf4cef8dfa1b82676c21f194133ae2c0859d89a61672674c0e304491efe3da87be81cb0f0409080e499cf337c03946958dfa1a52670c29100e300a4670807089af135c4b34ce586d20e7a671c29100e633861508cdf8c5e1a3434d4cc58d421bdc31a46718df219c240fc7050d0918f631e81de900711bc2b5473b84d2038c10680c10e75142e2c2850b0bb11f0e13e853c8f77200c40f86070f75085e2c287c283b3085c13a81d9051d32660c381eb1932196239dc12503d6331432746778e7618043a246198c3219da66bc5af0bd9196e376865a846316ec11841d780d2075c0d041d380d6074c66b4cdd8b0a177266dc4cb19b30d842ad4cd78a6607023e1c50b0bb51ed63e1880d0c061ed23e1c6010c0e1f0a66ac5890bb91b5e37686d699a715fc66881ef0b311bbe2c182150b31186e30d86ef0ab918f6337863c99a31154253466f8e0219ba667c5bb0be119e630d867903d51b4638286d08c7f16bc2b546178c2e18fa666c5bb0ad5332e1338cc98b52088a413c605104d070e2d785ee838307040f981c28bc30f2407445df8bc2157c2ef477381961d9e1b4839c8ecb1d9c3b983b10ec912160b9845b094911fe23f8561090928964f08a250bf2289a36dc11107120fea309c6130db51a5e37b8696998f086c2cf4c8d80623232662c6f90cf90b1e14b82c692cf08742cf4199833207d42f949658a560c3c1b684190b72224e1ce81f50be122362af8567071d06661ce85670bd906560ca81ef0331167610e859c9117222c4468893074a226a4b0c21f0b3d256e10f859c911f223c4b3896d074a2582447c88f12ca0e9c4ae488f87560ec44ad488b9112223c1d3888a91130eac1d88888998705dc660c455094932fe2bf8596997b01cc0e58cbb8c4e1bf43334cb98522119401382a28c2301cc31486110d2e0a8a65bc62b196b1ba435f4cb389de0c3a658c3cb0ad532be2e9856a995b151c2778518995700f4654c1b1193d329e1e7830e80e7018c0394ca58a9e1462651c03900ad32862be859a993f01940414191843a064264ec7010de11a7637d869c993707ac3368c998e0a19e264bc03d010532563128c938df618c2320c6fb0c81324637286c50c5908be13d85bb045d323e1a48086991b0c6c15845378a6e322e0bb84a894432884257897a82df05bc2524c8981960e72643c44f0921) (ReplayFast.packedGroup 6 0x10c37d4e63852a0c5c1874e61863e044c1fd46118522184211ec23d03bd224e2af85630826224a72fc52d0be5397641385ee9cb70cac1a88e2b193d3966277851a9caf16bc2f84e558a9e394e18a836494f30ef453c4e5187860d141874e4f8a920d2429e4e4d86520d42725c48b1c9338943764e4788820d32667c303199e108c13f85ee8cb7196c3394e039c063622722c3090a31040e08183c907f5390e18483fa9c8300bc08c807c9c7f38ac1a74e3d871a364271dc1051b1138e6713834e9c6f0f2407642f385e638d665a83e29c6703fc0968d889c630c2428a4e2d8c4e38b4359834e9c5f13cc2788387070215aa716c0390c4a18a434e862100aa0eb415c4e29865638a41a74e2b8c761ae2714c6b119263432713c6230d71385e70b82ba9c4b1a8435a4e238dc21bb2710c02509f6324664880729c3f009470ec6ed1c3733dc0394e19877e19fa70bc4af19451996649866488af0a5c22b845500420b24163833f06dd385619f82c69c2700540304d93804e364a694c4ef0a7d04ee09d8d28842700c41094e118c46015a707c3cd079637fa706c17102bd382e01e833101013826350868098d7009c150805506e631aa109c0a9042635626efc2db1bbd02160d880849c0f03b46f380e899530cdc65441bf83ee06fa702c3ff07f6161c2d8856a84f716ec13d85ee9c0709e40764e0187a60f446ffc47308f615aa6fec5250dd618e26fdc17308b6057a6fcc2d11a1137de06783a0831f139427d418b8316063a6fac3330cf937ce08480a901d916f61a3830e808f0c3c07685bd04590116022804703f1122e197848a9be337541874071852601c26f7cd43194d378614b8de0992b020464a80769bdb0c742e9838b080137ae2778ca780da329a6f4c40101da379e13c8d3e9b7b36f42b544ff88be13fa37dc3410df5379621a83e29bc700bc03e44dd893213726f0c4ef1af136fe2c18dbe9bbf0c6423b87be9bb3376464b407186f201c26eec335024202126edc0b30b1e02d266fc07319be0a8a6ecc6331baf189c0394dd589e613c42b54dd3816602d42c781e89ba30aec0d584870a79373e2e083e29b9b0e5415c4caf863a0c3c1ff84f3195d372e6b0856b09e60c3a6e4c4771b09371e14a8319061d371619a89649b8705f402b4dc180660ac26a8c4ef068215146a84db1866a36c26dfc2150b3536f60558370817b0aec6628c96816f02f400680b68a0f0c64239847b054e35842008507061d36ee1e8856a8d831b4c36084689b730c7428a8d578ba6173c6b08d570ad536de13b8d3e9ab734b46ad8d249b6b18cc6d9c6271a4936c609080809b5f0db420c839c9b5b04f4043480388ea200a36bc4690d4f1b2c353467b8dae19ea6d5c4ef0a9214626ccc3371b3135ee0c180571af60a82205c40b0d861a8a6d4c69f0c4e01da6d3c5870bb9187634e861c9b4b0eec1fd8373054113fe2e084fe9b47171428044838ad2120a6d0c4990585329e1a28ca69b3f162c23e4d9d88be0dcc15a4d9b8b8a13f2109c0b50b1a084c0f44d99806e32a26cbc68d059e00241594d9581fe362215ec48707220af26c9c379054136461c2856a9b1f0bbc1f3470b81fe1c2a6c6c37307c9122e24582ba9b1700dc02a4d89815203a26c3c02500ed361618b803307120ad26c1c029054136061ca86f69adb0b3c6844d538682354624c853c9a1b00dc0404ce181b2037c0fc4b4d86820b124b2c037193d22261a18049010d1c2e05480b48e1301cc0008c9e8e0b16ec13d822c81cb06c464b40038242039400180808e03007405946fd89ca06c429346fb89320b1a37cc0490d191bde01e82b88deb00dc3128c93193d05760ae86a68de700946b646f18a622592038c06300e11bb619283508dd3018c6a846dd8522354a366c06319c11b1e1a28b4c81cb019c0724691876e2222150c29105410a9614882a4853f0a4414f42a385220a8a15ec29305790aee14982ba810b0194042408180ca020215cc293057101d6031807480ef018c03b412981fe04a2346c3411a191976348865c8abb1be42ae46578df2195a003c68d000d18ee346863a8cff1bf433f46498d8e19220aec6ed02b91b2e37686cc8d8b1c0437846158e021852360c7010d95191638086448ca71c14329465f8e0a197a325c7050c951aee362870a8d171b1434546ad8dd21c22355c6e90d75183e37b860e8d431bdc350467d8df619f2354c6fb0d811576379855c8d4f1bd42ae44ed8dba13b2179c6ad05e51a0635582f28cff1aa4179467d8d4e0bca0f5c68103d519ee33f81ea8caf19f40f546558cf607aa0aec65702b9194e329815c8c2b19540ae40078c2a001a307c60f000d325e1988065192d1efe01682b0885701a4215436f86de1efa669c4bb19a503ae03680ea81cf01b407340ed80da03b2165c29705950b0e14b82c2991f01ac647408780d6021a074c06d01d10dc614c837080fb01a403e42af852a0aba164c29705910b1614b82c488bb0a6c22e42ad852a0ab215ac29505690ace14a82b285630a541584c8d852a32326bfc37307f51b0e37486c29afb165425b4d7b8d2a187a6bcc341061d35861e38d60825301ac0944d7785ea0c041fd46eb8d8a1baa6bac47108f215aa6b9c29505ca0ac26b8c5e50a4d020e01e80650526187c319869f00aa015c04080830572030c13581631ad9)) (q (ReplayFast.packedGroup 6 0x36c05380b4954f3a8c5534f659d462a72083c10701d9034e06d80a701a53bfe1b780209bd31b946d14d599ab2041418f83c91c823bfc6f44e7d9cfa1ac27b1c3c908013d5e0338f569c0b38141874d79863e35e2727c4ef1c9d37ce1e48df29ec30efc07983e68a370be4184851a9ebf0da41c74a49877e0ef45244c8386520c9c6414f5d8336175c28b4f5b8052386e70d83509dfb066c77e4dcb863a372a7acc31d0a2a0c241fc4e17864a00e470b4f57878219f27aac37919c536ee1e98dba9ea70a8467fccff06ad33e667c80769ea3157c2b284809c9f12647274f4f863a175c08a8d049ae30ccc6b8470986561c22109c2131d753d361948e469a2b018c68a47f181de1fc26c0c3311b011a4606a869081c300ac0704e4f8372393a76fc02b1dbd100e1988402892712bc2494ed38ade3b4a441c3411105341e2578d069c830c7c7204f13849e3c4a75fc0311d7d3aee18d8eba8197032c6724f4b9e960d4277ec31d1df935e61e48d789e9733fc15142278bae089a7a4c02b01ba1c2a3e1c7c30a713d1e22a84bf02dd3d161e18f43888e0fea734c32b1cd935fe6c18d7f1cd110ae018842a8f7f0b443df4e9580723a52763c3251d8d089e1e4810b080104ae08082270256039a662c12d079e04040744cab807a0cc46628caa9e83087c2cd4f3f8d663cf61958e469e7700a47364e3b867e0c3a6b4cd69057138461b98ce29a7b0a6469e4d49867a352265cc1831c2232e26f4c31f023202a41e48de91c753ce60138e6c9e6f04140548c6a85d30ba41a74d458b02165a1f5c29507020fac6a24f358a7a0c0c13f84f71e67105c2f84d73806635ca719c3cf1c653cc618c8d4c9e5f00e46e64f2d85ae3952795c31905ae11dc1584f298072189434e8dcc9e4f00b416882ae9e4b047c7514f23866a0202708ce110d353c8616b8d089e3f0da41cd4df5877a37d26dbc033055d150616b8dc08a77092c6db43038a820c0c29d407d864201f278ec0a901cd37361968dcc9e3715e40ef4f19903e332231ec0c10c7a035a13bc27703793c5e2ba81de9e2b134c4b34f13841e3c462c481e89e1f086c6504f0d8b2a2c0a785c57d0b2d3c2633881de845701b41154f078b520892782c27d0be53bae19b8eea8f03111c0ad47318f02053439846fb85a61bea781c13d029e10a210ac2150b0607a2780c3311ba13bfe12b8400901b195c33081b68fe31fc440683e10fcd08ae13b822a9dfb175c28d47f19dfa0f741ef87f09dfb1ce41ed87448d031a5c3404efb852e0a647584cf3843633ca662ccc50915072e0e5820503993be607b80749dc30cac01b81831dc13bde03986271deb1acc7264ef387860cec7794af185062bc2779c44508513b8e6cc81b10cc9190664986409d430cd475046658cca072a291c0391dc61bb20afc15f0041103602486b7081a1bac17785229dd73bac64f4ef1807a122a6a5cd4b07cd3bbe13a83470be53bb62ca843f13d93bae31c86eb0a4d3ba600b8485058d3b9e02182c69dcb0cac01b83511dc7389c02b4ee186a2389c68d4ca38072328c30e848a9dbf029c06d80b89dbb32dc03a440d86861adc35886eb0d521034204811f0722021c16581ab090e14a276dc147010d3b6614685589daf0ca41938c669c8b0be47224ed5805a0aca769c20303c13b4613486828927059422784929d9f094c2ef4e17804e1acc35886b50d2a1a743108e1705453b3619483528def0cc437b44eb89ca13ac36b4e8f9d0e3a3a6e8c03d19261a746e88c9e9d97009c1504ec985b61efa73dc311059a0ab237bc69d192600f437b8081072239ea763c039057535fe0778d7e8d7f0a8435f83e29d8b033c1ce4ec386220b341574ec181e61ba275fc31b055d3af609f842486ab110c1aa400381e2000a75dc03105690cbe19782b89d73196c0f04eb782aa02da6bcc2971af13ad601b832b1a1a18c474a4c9d889e3272759c04906860b126d0c3411b413ac6065839e9d5f126426d4e39806e0cac71c80549a0300dc0128d009d5b0c5c15a4eab857638941a84ea989aa0652753c3310ded3a96195834e9d470f246ca4ea18242343274fc11b016d3a761f985870bb13a6e20b827f0be52c9658d8b2508ca2c9a08ec31f023a01f270ac39f1c2a0e7274cc20d0182195a74bc39d11153a067408ad09d2b009c02a4e93805201ca748c32b193d1d6619580370eb2327a320c6b106a1000e3208c93066a000a747c465054528ce2378d6093d700dc01e8a3293d300f472d40cd819a0082441c49f0595220644089e911060eac44249e9875e0eb44f6488193d222041db89ea9d1b00ac01780a29d1710dc19383549d130cac1a84e8799fe0d42742c6190e05338e0148ce29af700dc02b4a0781e201d2025c04b058d280e01b8e5a9403009c6bd488b91161a444fec9fd075a0ea450149fd94020ecc5034691876a1a441d789fc9d0701040304e81872a2b5273fc62500e539f627283290cf9103e08f8391081d39ee08f84249cf30de41f14e77877a0c9c33f4403807a0aea1fec3fd05f2100a73ac3cf025a1092739c6bf07d139c615086bf07c9038607081e583ca02ca737c039057139b621e8379069e39ae67f82a09cd300a403b4e6789f2069228ec5f30bda07b42af859a8a2f145c17d851c8b670f3c0754171804205c40fc45b18b6216cc1874e6585aa) (q (ReplayFast.packedGroup 6 0x28a62fe8a2893c717d44f14a298c0628a2332c665193d14d61c48d58894b14d40bb84a4820f0f4c08344578f7e0b4402184571f993f6e21b834f1c4a36027eccebb0856144c2004dcf9d7614541b98dce9b3f127c6cf4fd7868a156c29e4fd59dbe028a71dc3cf00da0a5c71d4d418786350208ec19f0239378e0cf8de29c5f38bc7314fd38cd607327e8c009009a330415840558c4a324c6cc80549f9f00943138fae9a9f353c7dc4d8d8c5600cc65a8d8d1d853f363df8d9f1e4d3f2e0798d868447207c111445b82e6116c253440b866a0e542058ea6814f029c1d04fc983be03ec32486749f8f086c2bf859a8cb7077432d81889f8b08040f04fc3899232fa362c44f0d893f06278845c9f7f17146884fb9852a0c5c7284fb5995238ac1ab4faf81e601da7d5c0f100ed3c8e01b8f229f4f16042cd4e499c923b1a7cdc04906860b1a7ccc32b12c93e46049811a9f0f04d44444f8183063b927b1ce4d1c5636627aec4ef063a39427acc31908ee0b3c1584d219a420d5a7a1c31908ee14521f4c2ef07d13bfe0128e1a9d6f009c7344eaf875a0d3a718c0330041340e18c82cf1a05127618e8de0837306e41a484ef0a9214f20afc04906860a5c0358f87058e0dbc24e815e9b9711d46e54e2d80920d0c14b806b1f0e3ba477f4e238bca2ada704c45f06e60aca083c0a90452041a252c459094937b67118f6c9b7b009477b4a3388ea28ca69fc30108011b867a686e11f552cce5998f2e9a0711dc1564c6f85260ef45f0ce091e5d2d3e2218a0e96671a847c04a478dc2063a270c329064e2c02222c31d18dd0afe2c5838f0ad2120213cc2a106e628fa0eac313031a111431286931afd015e02b8bb083370c941a7417182e205d40fc411b82363e9c0ea411b813a046a0c6c33b088a3aba08dc0a1023606347cd8ce2831b046c0ea8d0300523ee208dc02919be2f8408d855100520a7413c819b18021384314869705420dcc0c682be89c300a4692807701e2291a15fc55102222ccc26d84e105be125c16082bf169e0c2c1848db8969f0c746f684010b9e36f20cdcfa503a9046e18e85510336046c2eb851b1c2210020eac09d03aa2cd251fc3c302223d0a13cc31d1be63a8c13c8f5d045a34fc279851483ab02845f08b2f005201cc31486970546117c6718379053a075416f8e31147e2d3c1928e2c9c630dcc2a88b33031a1382599c55102220c7475b80df19da38c47b141d583aa338c1bc8b329d6f36fc05b4b339f2228fa0eac02900e618a434b82a308be338c1b98551166606360c681d49aef0c2420041d582223d7418e81d51c8a145c1fd8f111d6d2cce01480730c521a5c151845f0aa204447c78ce306e63d6406f8d77088e2cca6bbc31d1aed3d660888551005201cc31486970546117c7ae8f8f19c60dcc05b821509b613841608499111610bc2238cfd16c30ca45b04d779eb235dc1fd8ca106160c2426d84971b7135be22f8d6e9a07338c0148d0306563eba5f0c0a117c23ed2789cf131f312f8601480571f462f827dece4d1671178622285e09f7702a407f80b299ff33fc1514fb99cd2299a7dbc6970d6a3a227dac057166d3ece0798a429eef121c7bb4fb184ea14fa6e8c331068a37427b1cca10b3616042004de79d4637cc6f38f62827704ec5b24faf876633f202bc09300ad2e5607b80f11729385e70b86ec9f5b3e2437586b71c993e567ca8d92992332442804fab8b8a3db27d4c04305913e9e0148fa31f4d3a7e225831307fd015e02b86111cfb11945d74a539cfa3932007c01d001e02ea02bc0a100ae349c58f4057813a028425581c71f4a294c74f854d00ad3e5e17783e289bb0b4c26e4eaf87861bda74fc0291a4a01545f14057895600a401b8d251a06184467186250c52035422f83730d3a18841bc83a900aa015c5ed8ea717c605f47cb8e9f17a236fc7574cdf88be337a379c2c111151a6e17584fc810300a4151869b1a6e349202ac337006e18943148c930c42020464f86f300a932460148c909f4f02846114fa580523e8e03986270d663a22735ce6b06a13e8631a86a11b013e7e04e8a3a9f3b38cc5824f91805201cc31486971f213e6e1bc8c1e9f2f00a43148621006e015c0be80550c4e1acc312869d1f2e03541b983a902223a9c05b8bd1042a3aba7ccc11f02b51bce060826b03661bca7cbc3b31d493e567be86929f27189c34a8d7e9f23364c5984f8780920b12085c3c902160ffa6b4c0391ad13d8e0848f629f0b3e1c1ce4edf9f0a2ea20f4c4470ca5029e1cd856306d2029c76f810f03d12f7e5ef8e6517a13e167c28d278886349a7abc4e91ead3e3e1938f8d886e33f2329c11107f9114622886530d9211a2651c18319453e261948f8889d700a474744e989d213aa739c3791ce6364a7abc3331ead3e2e1a38135010d3e2627285249f0f0da405a4f8581162aaa6e6ce8b1c4a37321a6c6e106993e0e2e5850087cf172c07a83e69f031ad47454f7f84e20a3a784cf090d0d3df634e8f2e9ef7162c1c74f7984ea17ca7bbc1ab06053dd625082ca9ee70de421e8f529d2b1bb435986951d961ad431086b10d3a0c9473783a91d293dc634a8d929edf009c1928e6c9edb139427e4f6b8bd216fa7b4c31f02321002360c44f0d821242362c6c50da6341a7b3c6951d9506fe2f1854281b707d40df40a78056) (ReplayFast.packedGroup 6 0x22fc4b6860b01c60f7c834485f90aa22e442f8943113f05ac39d4861846e08e44608217117521565f88601039e199c6778501180a143c286897490a7214c4838905076e2112429c85510c2214c49889351166143410b823712760f7c44f8f1690a715bc42988b1125a08dc2868217180a24cc0ef85c5113f19d432480fd00de069a429c601076e214c10b885890c324544878911042e180448b48559a0e1b4c3378855109224541db890e90ab15e40ee8237116222cc1db882e896717bc29685f10b6610147e6887b096624dc42a83b7125d12ce259896912f20edc43044b390de12cc50d889f135641ac47b44b384d212cc4d688fb114a058c836cf1b0182326a259c4b31326226441e823701c62e2c221854b1801264e4c983b711dd264e39d8163076e269a437c993137e2354437906b82c61cea43dc87b13aa0edc4e6424d841e093414750698aea09047e444cb86ba132c16e50678a7205dc29f500986324022832c4ef0a8a14e2176c38307160bb26fecd9903620cdc6fe50638362304a1a6c441069a368a830cdcb19651afe1bc86bea0bf117c1f7505d878e16c4200505b865633ea82cca111426180c4ed5057997e35147564e059ac2381282ac0db0739414e2a7833905a6394a22ec317078a0f1c6ba82ad070e0c041848d61092e117400b82c6a0a3152472c504f9ac20e046a18e62994b0c546524dcb878a0c2c1808dcaa01b383c8064ec58002392a2e8c5d10baa34f26f2c3bd0b8a3792698c5b11a61065e0f981ed032d337e01485d719be145220dc41b1d8941361348225024a1944344504b82c607240c34fa985060732294c5e51ae214a4177848708120e447d4504986220ab21f1c4ef062a151c2cb42e98d321a5c65a86b505d20f8a823c19d00f941162f1853ea08702a4703504186da10641ea503f9c1638ac376503d8b5233a281dc33b06b60c3a81cc33b07960c3a71ac0291c693b8e0c18ee2a06f269478289fa995b0c546564cb9806e32e281ac59512f540ce0ca89548943013425082c69cff151c29f4e359e0239fa318c0371af618c465446e380663caa1f7c3bd1b46171421a8e350dc5016e1fa83ef07ee016a77ec4ef0a923bf21f5c38707d540c67618009058940be18882d7056140b6079843d069e1acc3138074a0570e1405a502984ca326c11e50278436166275cc275197508f62ba823c9a6f16047a0425984b23352068c24f051d033606880cc831315e475c81889a6b0cac1948a96854b117c15247cb87e60e3a357c4e5066e1aba38bc7cb0e2d04d61a38447026a34d2651c4af175d1bd637a8d248dcf009465145418622150236fc4e509f61b7c3738c931a6e32a4812c00100e5408e0d883370cc940861938e1aa03f1a3400482cf1b420bec27b82af05620da46ba4eaf84d6030433c4d8b806e0cac30f869f0d66362c75782b89be311ec6f84e27883232ea4b7c9cf01c624c2152c02919ce0a922dfc5bf1a79238613a85f087b7238447883db1201258e2e28ad891871714461495d8656389a45bcedf187d0f761ee895d07be0f6c45b43dd92c625bc1ee88c092bb257445c501d80523dca15ac319056933a61348ce8a037133c3774f758642145269fc2f51a7d0bf617e830b07f525764ae83e112dd35de02683411ee9288617b830507f5287617d8d76896312c45108a1c93eb255425789f4a033009467d501785820e7a80ac1211c5138963768e251d4d404e21f85c51ec129e62e28a78948f291c7264e89823e3c8a245c03d1d12122a0eac3c303a940463e18e56817b00f419880bc8b2f165c65f857d0a293c6e11b8f1aa01f16dc2f64e438a8e394a659c06b069232ca6fbc2fb1c8533265dd8d7914a931be1c68eba882b10546fb4a198ad215941ea4977865a31ba258c4b112e612b44bb44b1896612c450c4117822e332265cc027197137c614a8e0f1be1142670785091b8d066e7058e2b033536a60128da90805403627783451b8d402e29f853902ee129a804c0331bfe0ac2283c3010a0d401e08885071b093a267128e889d9b291c76650058dee0c247804de386760d92647c1bb191d33261908de2945308447884a2584d233223e5c7db075e1f2a4f1c9e3144a28a44f24457805a115a7e2c37307c5018601682d1008601826bcc183175d278e2f189e289bb152c26e49fd80da35e2348c69113f9084e08282128dfb0cdc37e4e61888e3982701c0a91c05261e2bd8fc481a700fc06943f1819e261a041c33101050fae1f883ea808f01b40234507852a141a206c3330819400e2db830ea00326a47828a149fff0e146ba440b82420f0421b840a8e170f2401983891d461b6c0a1870a9cc30f0c7304407880e300a05ec53f0a7206ac24380bc9fb70cac7ed4ffd8c4e1acc6994f3f8c4e3cfa70ec0291c39372e2378dca9eb300c47ac4ffb893e3f02713c3511c4e362a7fcc68d00123d6223ec56908f93fde3e181bc9feb14e43e18cba9ee336647b886329fe722346d34ff189ca3efa7f7ccbf1a8a35327f6c2d71a913fae1c48fe980663b0a7f3c2d31a91021619b80849fcb0b0c3b3c04b0ecd261e20a876693070cac74780011cb526064c08987074e260a7f1cfa701713f866df80b29fbf16544fb4fdd877e10c45bfc12108152cee5bf8c3d02422cea7e6c5331ab309f42f741d183a2351a4f1ca2513c6)))) (q (q (ReplayFast.packedGroup 6 0x934029823305160564060904d080a238472f8f790abe14cc0f089b9132205ac74c859b137507861008f16838b076c13a824d00a609440d38fcd0b6e07820d3c153097105de64d8f1681af15e432d40c5828a014c12982470466076c13a824d018a05dc0d389b70f4e24844eb87a50402030478b866d0cea185c06b8051038a15942dc85b703c226740ec89d50a5a397c259903b02f2155c7c5819f014507860ed85331ef240ec2ab85110b7a07020e2cfcd0bde267429681d913a9069e0bb81db04ea014c123824d02b2069c0f0856d0abe16042bf8fcd0bde147c0f581c5136a0ecc4d941c582b2014c1238233038a07ec10b866d0da2321c0b589970766265210bc20103bd07ee2558cc6838b08044cc81df02d607120f5c58112360ecc48c41e18436166a0d3c21b04ea166c2af85810bde14b44e683b3138d05de029824702a6031443e8cf110e503160ed827502a6014c1298247049a03147e685ef0a5a05643698233041a05dc0eb860a82ef05dc0d389b482ef15bc0ef866d02ee253c481894103b305ac75741778ade077c3368177123e266c0b18eae82ef15bc0ef866d0b2616440b28eaf076e265a062c053048e076c13a824d018a080c1068868818b0564029824704a605dc0ed80c5034e270c0ebc05f1d5105de3d083b70e2103162db85b90aca014c12982470466076c13a824d018a069c4e689b5123621dc259856f02c205dc0ef8997038b3abc33640c58b26014c12982470b22069c2db85b900a6094c123823303b609d412689b5129a1e8c43b89d102ca3c5c4e183af0cda0d844e48eaf132e14cc7bc8557083e1444187405383b609d41268281051e33cc0ec814d02b2054c0a281fb0e0a07842d781eb018a014c2c881a7136a23644a6887713a205941208f1713862fc433683611d5e300469081cc834f0edc3564053936e21f44a889cf1242236c4eb816501820f7c1208f1717e219b433a8eaf0c2e19240e680d701fa199c0298dd6818b07ac0f085af0b6e16e40ed8275049a07640a681d702a60514382828f03f6056467980c5038a3de42988669061e0ffc40481a71a1507162dc85af0b6e168420285e9038a12e481d41c581d6155c2ac84f90a1a144425583ff038a22fc45988f911ae21040b2844f0af21cec3678468838b085c0e2893112de226c060904c842f08ec11b89c0838b300439f844101c624d448a893b0af23c6c74285cc818b07ac0ed827503b209340eb828f03de07842dc85b70b5e16842b3814d02a605140f8815909be3de4062835b042d0316202870501d60ffc2a98359083e0d1c0e287130e4a1d445f880c510a21dae3008858818b3004071904d171a2c2c39f80c51f691d4611d823710e11cfe600844117111c9641c83ab10751c4e38983b70e491cee0608ed08e4b0ebc47247138e261cec1db83af12511c4e0b2816b076e250a2a9c425061e0a5c1cf44df8b6e16e42988669061e12e600f80110165069e2a3809b034d07ae0ed827503ae0a3c0f781e10aca16e42db84b302a6056467981eb0a6219a426f830e83d7076c13a824d19e607640a6815902a6051414781d70e0a07bc0f085650b7216dc259887b03d616bc7bc8405097214442a984df061e0d1c0e2873f0e261c945a78c008e7f244c43789488e4b1c9444c8601114d1c961db892f12d2269c83588ee8aa740ec26fc81b10020edc39244b98aae154c1b084de896714b472f84a9052e0cfc187903b042f14442ab41eb83b609d40a98705051e07bc0ac8cf303d621ec29684b9198107ae28681e10b5e16dc2dc81db04ea07640a681d702a60514382828f03de056467981eb1ef2154c2ab84050972025481d81c510361d443b589930e4907ae075852d0cd2209c1ff873f1036207411d885283c3076c13a824d03b205340a981450e0a0a3c0fd815919e60a042f88fcd0bde10142d9852d0cd2078443d84b308be143410b8d0503d6212c50789bf11f624dc51183df0e2615d40718fc89097212c429823b04722352429cc050b8a18045c4892f01c623ba425c8fd127226bc83588a68e2708dc11c88fc83d725a44a4897910c221520f0c1db04ea09340ec81d702a605143828fcd0bde19a42f8828f03f6056467981e103d6143410b8cdb138a182c369c8770d5b180443f460b876e270a2c8c92112360edc42541eb8a3e07ac2c8890d1242247468386d30cde3b4a2c8c1650a3e16444e9887d133a341c060860a8b23059428f859101820edc4e589971a0e182e135867a8b23059428f887910ce1c4c683826b104e1b6420c8683018e21d20f5c85d129a0edc4a841e183b609d412681d9029a075c0a981450e0a3f342f786690a3e17c42d98405051e07ec0f8815919e6178c14088530c16216c287850d03d634f4413841903c107ae2f885ef0cd2143c286851f10a610142c8851f03c2389c42f41e182ca078413486ad018207ac328812501c6239c1d688ec90bf3784672485b83b6068a356c8a3112e1804450469b919e0eb446841e182ca341c36c8ed10182031c0f0886a8cd301ec28881a683c3341c369866f0af20782305c2690cd2182c34d88bf128e218c0b5906c8d3712b434d8831076e22e234dc23701c62fc45c581cf0a8a152c333866b180a300467786b706ae0d44300869a8cd322d442d894b113e24fa305c86117e2073c334885f0d5a) (ReplayFast.packedGroup 6 0x14c62c387ca8a5720ac2fc88288a2309fc0e145058946180c2fc8e9b1055137e595906317e5087610e8ca08973054c259c14d0165128e30186051011021e0a28086893b14b4251441f88260e6a1fbc15904750e96257877086d716bc69e423d83fa08f21adc05d017101ee03d878286470c8c3bb435985360a542bf848085e70bcc40e43238ebe180c3ba42f39036180c3dc42678f5e1f7430187e0848f208c41086030f7908ee40288230c02208211bc8250bf2208a119c3ab0f99089638c83b70fb9088e3e68efb0e31085e3f487ef041b0a6414b83b707561c7475887e484031cd43ce823b0f8907ae18c8df0807f010c01f839e83c701b41e4849c825b040409685b283bf13bc19e8e7e83b303947158e4c83af0e7471d839e83a700dc50041c5a0ce334429c41a78d2a362a0cfcb4102362d2a0c5d00d06320ac2062c25b018905ee4fa89f282ef408c0d88001197905a61678da082cf33bc35e84410b8a048e7cb8d9a81fb05a40b3860e81f3113c2ae40c587ee369a03dc78d0c061e2a037c36b071d014e12b8a28808318bc03a401d80a609440a9814502b201ec75c8419003a048c029825100f63ae420c82750b7217bc296801d03b6054c1268fcd02b20314129823304d201044218835106620f441c81c502d6031c0bb404180821a6c2d481e10cda078c0ec88c8808323d41d688ea803b076c13a8153049a014c12880b700f616e42f78eb9080a094c20c828b02b205140628233008203f413480e301820494326864501f201bc00e40fd9d72106407e8933075a24aa07ec2751d7216e42f7852d1f9a101412680fd041a08dc7d3891481fb16a475c84190402077c0f082670cda03f4497892902d6030c33c40fd83c2186438186750c9215d41ef80fd0b9a01bc733404183b609d40a9824d00a6094405b807b0b723f3475c8405083205140628253046607ac020884710b2099c0bd8f171e3219b20bdc20303fe215c675884481a71a14783404180f63ae42028419018a054c0298253046609a4071804100de03e4321881f0c9640f409280c71129010613a815300f63ae420c85b90bde056400ec1d303b609d40a9814500f63ae420c85b90bde14b4029828b1f9a067c1288159049a3a3405180b30082034c00e81f902f6075c0c581a683d721ac42480c703d5083648789bd01c6030410641df92160eb448441c583b609d40a9805304a2093441a8203038a080c0ff884109a620c20ecc3ad118d074e1b0854b034d07166638840834f331c4404123916222bc1d6882e80f701ec0e981c480f7076c0298275049a09440a281a700f60a2c0a98123033e028c1ad835903f6400c72e419f84ea01142988eee80f7067c04d807b0aad048e0ed8275049a014c12881a702a6027c0918ed90ab614440fd88268247025c13a80530516076409181db049a094412980c5028a069c0ac815304460894179859b0466085c02881df01c6091c1ef86852079091e4558a1f040215e412342f38a1a0692123c2470c7a22aa123c0e307be3f220efc233042e24ec42b85a907be15d410081df0c321c0c73385cc842f0edc3b5824719d2168410b42478ade080c784422584ea088c1124237876e2122112c2510516094c13a824d0b36069428285110a8a377c1ff8f790bde2234445841f061e1e541db870e8447157c10bc5ef0a8a06920f5c84903d621c2106c5a9209907ae2d480e32099076609181db04ea0934029823304a2094c0628145034e0a2c0ac8153050207ac29685330a56088c2af85f1041a076438688432076209c2888fd7042e180442041d98a6614c4022856d00f6080411281d90146151c0d241d98a5614cc296809f1fae13e428888270e8a1cc4397873d0b52076437f843f0b99089610085330a5a147c2558217076e23ec46688b302d61cec36c83b3190e238c2c588f8808b011404342178a96151403d85330b02132426883fd042e209c19182b31daa00247c580a2841b14ac299852d0a3e22b441a88c50e6623540b5903b104e14447eb84ab041a1cec1db86d911ae321c26488d2841b083410588d71e2a22d2111c1db04ea0934029825104a6069c0f5807b02b2088c0ed81a4844714442a28827204e19da03dc06900f6209a10bc70d07661ce20f5c12303b609d4126805304a2069c0a98f790bde159c2af85b703d61c3481d85570ab214440cf8f4f061e107c1a388390146377c1c783a5106d07ae13a85ef0b6e157c7bc812303b609340298251034e0a2c0a981eb03f7006400580b283d740ec2ab8511061e107c1db83ad0b3623a20f1c2670445048e0ed8275049a014c119825104a603140a2815902a6048c41d88b111ea23440f0866d103e2892091c053051605640a280c503b609d40a9825304a2091c119824d016e048c3a78851121e24cc0e2820103c216a4485866d0cde099c40f82251f4e25bc1d7892906d2078c05f81f9073e222449280b706d20e7c026836103ae405c746870102f5078e32a892502c6075c482412383b609d40a9824d00a6094405b837302b20314129823304d2038c0f1889d137a203c40580c103d6191c327868701f6048c0928ce9066a0ef42d682f283d7080433881df1e3615bc5068fc3142d078e06280e303b609d40a9824d00a60564119903d0d0e19c40f5886d0aea078a0f5c671018a16a413481db04ea)) (q (ReplayFast.packedGroup 6 0x101a057c0af003a086c1478011003e038c128824d0bdd038e08780bf003a038c6df825e81c7007c3bf85db02c102be146801d04360854057814b0af102be14681db003a08542c8401d81d2180405f807b003a1f1c3db80af0f6a104c3d983af02aa1c52057c0e90c0201ec00e87b7028e01ec00e80e90c021edc0a7807b0e961e742d48735040233a407186870d1219c432480fb07c21ec40768715015e1e3c1018f1681db09a405f807b0f8e091c0768e98803b03a430081590ada08ec00e8778824f09bc1078245051d03a605f807b0f8220ac13a80e9024e09343be412780f61f040ed83f681d31e5c03d87c101d209040a040e980f61f043cb8159024e03a40f0872a828305343a140e9901201ec3e080bf10560c1400f814102961d5c074874307be05843a087a682c309d4118412780f61f0405f882b04ea0c1400f866d103e049c395814102961d5c0748743207a08c43d3412781aa01ec3e08011003e12ca05fc07b0bc602fc2b681270bea05643e041278bc602fc03d856f0f89030e183830504de16fa05fc0c3017e049c0a187eb1b7e05ac3cc857b198e3f1c25581610fc105ae05f812702861fac2b980c3198e3f1c25587d902c3135c26388230b461e4c40a8771103207fc22781611df61fdc1b3861b0cda1b240ee85c708d105861b98552824f208c2fb8804817f030c67887e1018633c42fb80bf01a71f440a187c8817f17dc0618299052e1f4466384c109a61f543b181651b7e1e440ff80d30f9a0e7c77d8415017e1c643a6898704da326a069c5f70fa20ea40ab87188187178c03d862f0f7a16f43d7407b850201ec2f185f90c5e14ac11b85bd0fc101ee14080c3105a049c123882902c2205c03d84ab095a1274179407b818620b409384a3050220a41048161102e099c123835d052a0a5c069853302d601ec36c865d05ba1354825832281a7030c416812709460a04414820902c2205c133841f0ff6091c1ae8295052e09ec3d483af074e0b7c16e872d0fe6014426184d5015e0bcc19180d30f3105ae123851f0a6614b403d82f302d6321a0b0c281024e099c09384a30502091c14a82970995049e061812703ce15d43f084cf0c85049e06181271045050e008801f1a6e3e9c0a18cf4824f030c09384d10fc1049e061882d024e20743f084d7102e328c3bb41278982127206bc4d11a89034e2578165046a035a061c60501a6049c0b080c30aba15d47e6855f0b3a07f2061c16101a6049c0e88207047a16f429787e3083e3f342af85a10b763d042ce87630f921f4c38c87cd0f3e1f5410281650ae6030c1b38261193908f6103829b052e08dc3f58815083e14dc2b987d90fee206426b8367074a113c6df8793047a19b4339861b0d96170c23442078afe3d040f382370fd61c9c20f85ac82c3034c0938161040e074411f8263046e16f43f14263860e0bfc14b841f1d3619142d0826504c6334c0f3853c84cb0bfc32185bd098e3cd2131c51f0fb21d8c3e487d30f9a14b42b983670d8a1f5211fc4d70fc619142af859d0fb1081e302823e83fb081c0fe416181a6049c3028161047f15742ba8f15047e07f60fe81e70ffd08fe2ba820789a21f420fec769093a328c40041d1852a0a642c081430b660e3a0b0c0d302c207420f3c4c906b1074609382370f121d4c20f87f7018e1f6426b87711b7e08140b190290f25058606981270b7a053c39b4143852a0a641fa85b6824f180c307874281db03b4296853305e605ac03d40ed82c2091c14d829709520bcc0b5816500f60c8c13e81d081a7180c1408011003e03bc11f8263048e128c29580ed024e02cc6ed80b503ce1e9c13080d30eae09fc20b8e5f040d034e14a829901c6034c1eb838e824f03bc13184a30a5603b41408247047e180c14b81430eae0fc413280af01961e5c30b87f903fa3c5c3d380c70cda19bc2dd87b50cf2192c3478fcd080a049c14381ad00f50fc611f80ef0022007c05d87ef03ce0f843d3826101c6034a131c0ef0022007c1318d371b7e02ea131c0ef0022007c7f0420785e6098c251852b0502091c11f860305360a641eb838b199a1e9c1308617015e1cac10380d301c61d5c28283f10a661fe403d80c302d6195c3438cca8c2f08fc0778011003e1e5c05981fd1e2e19b440f903d0c2d098e29584a30502091c301829505320e3c446858f11263f343cb87f900f607f478b826302d619b433c80c70eae191613f8f328c870a5414b835f05b918f61d487cc8c5f15743e387c50bee1eda2e6c5cd0f7917be05d8d37016515d64118605100908be2f78d1283cf0a6c14c822f03ce3332076c305003e03b42ba80e88a5714ac30185fd105918662c3829505320e3a2edccc50f6916d62c485b50492176a30bc1430ead183e0a784a28c17201430388208bdf17bc40985fd101117be30385ff1055173641285ff100916f614a829709a20d7416e441f85320a5c20f45b78b020e3a2d9c30505ee004400f87470802180c3a18d371fc116b61d487f68b2717ec41045918022007c05980bb02ae34dc11d427184e23ec22bcc011003e3f8a2bac4170f69127614d8297093915be0ac856d8ada15bc40985f5102115be2fd8601105915b6414882b0bee2022297c29b052e14bc645455d8aba20b42ff88108abb18142fc88128947128c41486071021154e008801f0171) (q (ReplayFast.packedGroup 6 0x47c6c48a69003e2912104c0c304ea08247b78a6c81872e9414b811703b2151427783211756068c086806908ee3d0c637829904323cf427786b30d621af46498f011c160c0408f8d89149210f406142198446076427785451e8600bc23b82b5022e097c10c429784ea2ec212fc5af1b4d082613a8c2c83470c9404582970116068c13a81d90a3e08242a2829d064a0d2c15b82df04be28e2104c4ab041229020d1c08b03460c9414bce471641068e58d81d904ea2c84359810d064a0a4c593811708560c6c35e8069034613bc2a284771e8631bc14c843d01860bbc17883bb20860a5a14cc2150bb909d604b8274852f39dc0338b0c851f0be417a85eb026e10b213ac29704ea0a3c14c8a61064a0d44359829b1fb629a214dc6bd1c6629141df84410b8a39e214ccf6f17490a5e147834b052e28ec76f8a60852f09d47b7828f052b022c595427584ea0a3e5d5831b005e0c941a882878d6633bc6d18d9d02cd08561a282148503022c58a427f879a08ba0ecc27f03b2025c53741d984fe025c045809903b109fe04c827e83b329740ec8a3a84ff022c5d98ba11ec62c52104c2091c9109ee27785451ba109d66058e9514cd09260138ee4842b0f3427b822e8413009c192852302ca08220d3c31d09de15140d38241042a28cc124426f823e09ba0b5c16b153509ce7518aa884df3a8c54c40bf80d202fa134c6b319de138c08c83891b0a13fc50e4239868a0f0c18f8069047213dc08c82ed1bed099e6e68bca84cb0e140838d7484c70dcc6f240478152380c02342619d7631bc6c8400d801a384a12fc6b50c4200e40138dc30d661ac434a869d054635bc15d408981122caa12ac4951f8109461a28cb1045d019e0338e188493175c28a401180224172123c0111c0909160088d3082e300440b840cd80220332120c011196508fe0088dea847b00447ae423b802216c211cc0111ca1011e0088046846f00446574235802237ba119c011194d08c600886f0845f004418740218022008210ac0110a8a0c746598dcb0429089e1c384791d7508961e08b7e84471ac479e421f8b9211046a58ea4803f048400f42059bfe35ca0dcc379087a39c20d3c55103721254102418586e6069c76540b188be280c81f826b1c92123401c8e4b0dda1ad431086b70c2602c40db81850cc2016474c84b6843709d472b42198072324c34e8e911eee3b1a10bc3af096d08560d08e44841b0a0c0e740bf9a120e2408c8d850a0e02fa104cf4b1cd615dc360420781ee3592102c01109de0d24035831d20c236e2101c56307a907fe69982831a4507f600880a91c61079e07f8f1c83c3095c78841dd82420cd40798c9483b7162c6ae415f9f36125c0af41d186e63b520cdcc3d1dbe2cfa085ce370492042a0bcc4e51bf905ce08483c90152381c751831f0ea905ae18e82271bcd052e008817302f2008206bc0111976400c2f840cf864a3aaa058d03f1c4a27a406380b081970ce418882cd058a3f4416140b184d6203203dc08f168d01767588ebc803f10cc0cd401d804e2572008c01d00f600740ac805d0022007c25c830505ee02c41ff81d080bb004400f8153029a02d200ec05d029600741af8361019e0dac065805d029600741b0835f03fe161c0a68a20819701740a5801d06be0d8406785af019607fc06b8011003e177c30c82550175052e787857d06d601740a583610039052e02e814b0b99035e02e80d702970d7c00e40d781ae16bc0ed80d700ba00741b081ff04ea1744050814d03fa0a3a06bc05d01ae00741b080ce81af017400e836102d5017614a8011003e0a5c00e814b03ba017411785cd09a2035c17086ef06b501760a6805c82d73c3c2e6405d803a004400f805d1fc2077400e805d029605aa0eec01f029e007402e801103ba02d20edc57d1a79052e0ed814a80bb0a5414b805c8297007414a829700ba16bc065855281a706c40148dd8819f079c41240cb85360a64101401d803a034c06780cb03c201ea065c0d301961f42067c7af0fa217fc3f140cb8fba08943e8829707621f240658232803b034c00e80cf02a6052c1b540cf81a61f4406787cd075a054c38c401d803a1f82069c0d3003a07743f040d381a61f743e483a7076a088a069c42f05320a5c069801d0fc233b4650871903e20e7c31e42038b1215aa100c5af0afa17720ffc60b0f79052e2c3857d029507f6008801f0431079e2c9880483c315f41b541dd852a0a6429841db8b0e0daa0e8c2950532163c1c7418997ee06c4597414b842e052c1da83b31011052e391814b0e5505ae067818902d61fd41db87f883131c8c39583ab0e3d033e182829905fe0a5c1cd839f019e10a20b5c3af075a20220b0c58d090101ee03d801d0f89055e0ff818882a30c24667414b876208320a1c2992071034613a80d0828300a415140fb867a390a076c3130bc103a61b6841a81c70d04250401d8b820072041c0250105030e1908dce80ab009402a40bf862e3f62057c34b1a15017602e82de803b01ec00e80af017e1edc3de80c3043e167c3d740c38f7a1c5406183b30f61030e06b87ae817f02bc03d801d028602fc3e3841f0f6605543d883a90e2902be00e80af02a2050c00f801102ae02d2057c01d017e0c1414c82ff052e02bc0fa827504e609bc061828910261eac3ad84290b060e8c3cd87fd0472) (ReplayFast.packedGroup 6 0xdfc14f40eb877e0f9a067c101045203aa063c4f304fd030e12083c7078a081201cc36d0735007e00f8e1f0072097c0618f3d0d621a74201848d1926325c705826b0916033c0e38325036e198c328902d04be030c79e86b11926325c705826b0d3a3a9c06381730249030e5d5803904be38941c8903f023e05cc24580cf013a030a0b9cfdb04bd033e5d080cf04ce00e437686b70d621aec649869d04be122c4f48e251c16100c0b981ab035a06bc06384871fb62ecc277843d175a0d142a185e3024a193c32b8595050a18320b9c3252059033e01c8173091600f413384ab06961bb44f480cf0d6606ac2438cef1fb608245d68fd709c6366c5d84209864a09d48168e3316e105ce1338173175a0f5c192902d041238cc0478b0484eb00e41928bed1d8a386a133c25f04ce2e8427c8fdb0072122c01e83250dda27a471280cf0d6e06ac0d681af072e121c24486130d7609d45f48be509de0d142a184430b2a178c304860d050a07247ad8683096e1b3c2b8846c84eb00e437686b11926382c08f8e2507223f6c2458bb31ad62eb2133cbab064a00e412f848b1fb61bb43588c931c16099c7128391175a047c6b5426797de2fb42758d41179d097e58a808f1495088e5b48e33179500e600f82231f2200e2111cba50446387c01c8fdb04be099c04e8209864a082452a4267813a295a12fcbaf1fb635046aa8a56844f197c0db42238072024c01c8e1f1f3d00e601c801e831f39b457d40399c3a2e845d28baf003e00e45d9818f1c9a1ac464980e51c3e292c6ef808f164d063e72686b10d3a1acc6778063064a0a4c70d8a53031e3db400085a70ae20cbc15d8393091e1a9c23542198b960fa468a42179c662a6201cc01f00722e945d782171aaa387c5254217811e05cc1928e1f14aa295c104d02d03b338cc5214173864a37340008e1a807300e458d801f007205cc0ec8d55175d076670f8a3882e70c94590843d069e1acc3138173164640b47ce4173a04a373201ccbaf007205cc6aa8ba483a30d1401e8c930d3a327c70581ab023e14f415e8d6a83470d2c05140f98bae068200fc01f155500e65d5803901f23f6c1928bbd205a019e7198b6680732ebc7ed80f902e62e946ef81a30a3e0c941498beb087a3cf435986b11c661af45b78f6100ce169401c41a3864a0b6c0b34185834a261207cc173007a007c19280f9159e2b5c5698ddf15b23f6c56a8345087a3cf435986b70d6233bc35d8c930d3a327c20181ab090e258c0d18543030a17a40bd81550ded068e27184fc830b1a7420184871d4e0e441a282db1bbe3c042a185e30bd218240bd83af0dee061474e888681f3007c5628173003e03e4564801f1fb63cf435881a315c209ec56f41a3803e377c565416788820d4c359834d02ce117c0e840f9864a0d44358869d08063a9c35b86bb0d6633bc01e8e5b035e147c21e8d81072617140b3834d1b360dec1d384e701f2182438385e6830b0b6c76a8d75099a00341b8417b85f20f2c6ba8ec882e70d2c00f811d80fe028a08ccd4f1cc1042e45b8b428187296c6b58a568163350c117403999261a7464b8403035a114c24886d509d9007e00f803901133a8c05483c902320c7c017813f028e02cc1ff810b1c0d00e6061811d0072022404c808b016205ec0b98dcd167d05ce04480c3016205ec7ed817282f7007c04c8119063e111c6828d41047217046f68c4082e7022404c8bbc8187047404480c3003e02640458b85168605cc61f8d4102f505ce00f808b0112030c04c8b4302e605ee2058c5282e7009c045809916860614730411d812e026452e8089803e0c94058811d1d46047c1a886b119261a7470580890a6a022c7198f2f1691022600f811d1d46047c19283510d62324c70585350162022400f80b1023a14d4530411d823a05cc058801f01162c6c6a08b33164505ce08e80390162007c192834b056e05cc3768e5b0d661ac40d88cef19261a747058e6f023e0e44028817b1a120e246c282e508be089c23885010b8235847b4417b96d2304c7508d6b179505ce0618bb0823b047404b808b1475047619283510d621a7475383911926382c08f803d1cb606c4058801f012e04745228db114d104766a08d6b14ed030e00f8119005e411c05880c3017e2ed2061c0b102f6007c08c802f023a05cc8238e41063e0d2c15b8097011606541728d0914c235e44aa850f1a0a030a0bdc01f023200bc08e904702e6372415b8097011602c4530803906960c7c16f8e4102f6070426f89a504ce143c682417b80d208f4061cb2b16e6102c60640b19d2a025c525401f813202c400f808b1651007e00f80c30162068c14a808b012e0adc1a5831b1ae6117c37686b50c421ac434e86b70c260c9451d8183041239ba058c0970132068c0ec80c3003e0d2c15b817b149a2ed418d80b11ae505ee01e82b70dda389406786b70d6a121c3098621069605ec18d8d7308be292c0c18209842e01620bdc19505c211fc2ad817a83b3030c00f81a3012e02640ec803d1c960c84034834b056e2ed45e08d73201a3f6c5de41d9864200bc1a582b7038e043403e8ba5149635cc0c1850d05ca40ca0d1c01f175d030e04b801f018630ac70b8a668187030c70b8a4a81873dbc535401f812e02640d181d9021a030c10484ef0a8a2eac7b7822319263c047058301068a))))) (q (q (q (ReplayFast.packedGroup 6 0x8b400b8231022e025c5f68bfb164639343588c931b3229a208bc23104c209bc58a8117064e10ec0d8827306a61adc3358fa9012e297a139ce3f1b3109be1168ba084c3005c5d9423184622eb212acaef1d2508c600b822d04622ecc193843b04aa098454381b106a61ac464980851bba09ba130cb15064e10ec1a986b119261acc31381b10e11095621d8bb5155a2c5c014905a847f07bc1b98a1c84632eb458a822d174a08fc193843b04aa0d4c3588c93195200041188aaa84ab0c9c5dd8f3b155908fe00b8abb203a2fa2116c099045908ce08f812104e508b6555822d175108c621d905a845b08b47c78bac845b02745e5843b1636293c012905a80b7016c11686070bfe289a116c05b13ca17ec4f0422b93b227dc2fe89fa83db17cc2f681ed0abe166210fc3011fe905ee1e6817a84270f8c00b420f88de09520fec06d03f9034610780d0841b0ccc29441ff863a355a0f7c31d19bd075e167845c837b019435741bb91c2030a0d3c5610aca17720cecc430876311a0c5c1ef04cd030e13880c282eb23c447f860711bd04e63798538820b237c45e81c9119503f63f38807076a1c82061d067037a14fa03cc079180101f62c3863e80f32e5415e8aec80b7285450885fd13b5005e5d48285174e030c0348079047a0c846f081390186045c0c58a4b018601a4277807913fa01f4115823d00b635e400b80fd064e04145b48b1b0c823a82082cd79004e3b9458a40fd97960924591405b977a0c9c32081e2802f030c03483211bc213bc03c807d06820f141e3823d006237fc756838700b60fac1f68d611eea127c7e0801711063224074839d0462056c0f88f7f0a8501f603483211bc20d0411e84ef0a9206748288d57093e3fd203cc0c3022e0a145d380c3064201f411f81d701fa01e40ba40fd8316292c5d5822b018601f40eb80690642378411f83bb01fa35e40ff8ba281fb2fc458b81a716cd01f603e818b149501f606181bb00f901e603483211bc2012403c821280fb030c03e8bab0186067411580fd020a34cc35b86b10cd6324c5d6820d02bb3a845b24125804e3dca07ec0c3043e2ebc07e8bc91776009c7c0808b164103f611580c3043e01a41908de1005e04342208baf06ae1adc116866b014a09ec10685a1174a0d5c3588c93006e3a4403286b30d2a1ae435a8291004e33fc7a98125000e03f4230837702b908b635986b70d6a1a543358621041a00dc6358ba4841b2c5c58c8d790419087e03483211bc206746d5823304fd075e19084ef00d20d1411782150a9206740eb41a781ea087a0bac069064237841a084ef1aa215140ba4105820a069a0ddc0690642378409cc34109de151424c8ff480f301a41908de107a20f4c1a08d510a8a126440181bb1c8a41941168079027104de09b85eb084d01f6017810d00f90906026826682eb1264109817504cd084e1a0849920ca0b2c2dc904083af146466e851a820b01a41908de109de04141098233071a14346dd81d7093e005c7e041d780620f441e983cf04c209ec4418c8905e2075a119c02f020a01f2115c08b018508a60fb839d1aed069e1a084ef00d20c8412082288187030c5d4413b86320a6c28a411b8b920a52077c6290c4235ea061c18b050a03bc08d8ab114a2030c0d383051639030e142811b1562062c52880ef063a2ebc1158bc502762edc77080c3163908ae142818b0236294455880ef053a0b8409d8bb7032a35e43b0823d1f1e2f5209dcab1060a024c58e411b955603bc09d81a70316028c7fc84ab02362e9209dc18b0276292a0f1cb671d422c5a09dc18b01de04ec051806b047a009470d8327175904ee0c58093004a3494312862719261acc0f1813b1f4608aa0f1c2330316024c2a481e316362da47cc8ea103560b9c5e542338316024c2a48d25060a18a431386970d66050422f823304573a2c591413b9dfa1524277823d078608cc1738019002611ec239822b0276173c7b542e7846608f4009801907860d04277831d1a5214f42f4849f0276174c23d858b05ce0fe42098b4c846708f400d8013003213bc18e85150ba6173c7fd813b878615ac1cc8b4d06e20e0417340ef8316292c5d58aab031608cc051802505e62eb421e83570d66189c6c38fcb01de04ea119c02505e60c1c0498025175a10f482d84ef16360c6469982330d663f3c5824307804a3dca182c0251f450bfe3da8f1c8237393c08d42f985de102217bc39108110bce219832719f506e61df80f30371062e047818a85e307c46e9418b812e2ea4178818b05e60bd66938b1a85e72a1c178caab1f4a062c5d242118342145a0c5c09d03160bc20c9c77300c2064c0f8839c83170c643df8f2705a2010c5a684730682076c1b480e3005a377c06e8061032607c4108839d0316383c2f48f0303f50bc61428ba685cb3d4410285f103890b767498bc6857b03d455142bb812e2b0a14cc03d05310a6e14d8d4c853f04dc363429b847638f2128c21504a10a667d08db0852f03cc5b64295887e3d82142c01f175109fe7a88a1907aa158c240427b815602a41ea427580da02a401040bd8bc602f2133cff70a79080e10185dc84bf28441af89f6848301b4700822e84530c8475d8f750b0e08ec2ee4139847e17c409c8c8f002a039a104c14b0a7908160f98cd10f8506de359835082e7047c7b2412588ce) (ReplayFast.packedGroup 6 0x1e1c4d480c7045e13c40a88399046e37540a685d3134218144d840d388863a943598f93159901c604b8001002e021c03d80d3011e045c5438abf00e22ad208bc08f05ea10146938bc91e9a1acc35882230c4e324c14a8fae81a7023c5e780d3152e40745ad40d39f4a2aea03dc001010e023c00b807b01a6025c7a781c1031206844bf40d3812e0216000808715662f6c7198bc706421ba203dc22d000100ee01d8bf5003e2fdc01dc26d0592000401d822d1bbe30546558c22807700ec00f80971582007c6938c068077023c5978001010e00ec7a78c010506025c11681b1010a01ec62c4085836203947e9863880f70954572403b812e00ea038c1651e9900ee01d801f011e2c7401d8001010e007c7198ac1003e2f4c5e280290656007c2208cf901e62daa01dc0970002021c047801700f638cc01d807080f72a3c5a38f5516a900ee55982dd007618943158c93196a0c040728b9101e60efc1bc843f07c901c6579831f00e100ee62d8c6901a631f2015c5e5206d00060008bb08007007c60b4001812e000c0008df9007500060158001000600ec1688bbb0b8a01ec73286e1178100ee01582e70003000c01580010076021418b87bf08be07c422b8e6508863b3456640858002091c015403b800200ac0018ab50b8a091c04782d1150e0cac72386b70dd601ec7328abb0076021419f84871dcd01ee5d7859513ee3c2c4fc405f803e2b9c047807a800300ac00181171bf2007c01684431a120b6c1ab8baf20ae1acc2ca8627142201cc047805f02b2000458e897b13c2072472d41179756000c09382d10b8a0bac06e810f022d049e001802b003e00b45e985c505d603740ab832316d504561958327152101ee00f816706562a32015c0dd0006061416d802d00560b445ed905700f604541c49057062e3ab41068f450736049c2ca88a9140a0ea45044127847e31fa03dcc010352171c432898d131e0edc1da898b07e62622015c0dd07ae00ac00185c507ae00b40ab8ab307ae01ea08bc02d130a27e47678257016602dc006838d0bb216bc10e822a80f72db41908242805730042e382ea8007025c0018bf3000600ac556400380f6000c55c8d27179901ee5d280031dbe00ac123807b150e399469a82d5022e0cfc773848706aa1adc55d86eb0109045e73282d5007501ee01580031dbe39f423f8baf150e27cc221898300be282c4b981590392277a01dc4e1156e2aec21d81b1022e0d4a015cd2700072fdc04b8c2500060a2c03d40039586000c2e285c1183e302401580dd024e073c15b8e930c4a324c31686eb0cd61b745ef803b17c5073e14d8e1103d1000e00181cf005603740938c09005232447498d111a3e189427184e51cfa2f8c732829b17c607445e8429b853630820e7c02b01ba055c0e78c5b171e0c8e07982439dba404a0e7c0291d26344431582ef196a34e460f4157821e38cc05481071a1611346ed85d91425000e5618c010b8e0bac2e3828300a200ac06e8111024e055c5c7800301e23174480883f11be111c78788f1076e23fa0abc5c7050609546488e93035a1194316866b0d16073c0ab824301e22dda093ce331be63eec3da8dbf0b6a049c4f142eb8bbe28d2145cedf165d0a26145828903f1010607b8d1505d60102190c29717b50c7e63e80f3063d01c663e8c7100e2317a18fce3317310c0662f830118b10c3e16085388593023c597419381ba0c646ef82d11e4e1efc0308043070a11cc0b782c91c2a07dc0c9430786562d82180cc3b01ca2d1a179cc8905e335dc6704089803e2cf462284371c5204840448b8085cf007c5fa415f859e057a170cd7912a90b7e33586eb192600ea001c0030c4a281a15ec32d17c10a6e60a829916ed0a560008ca8837b0a440de8d9883970b0c02581ca850b007c60d42739d76257c22f83b5096d09be7a38d1684db007c5d34247803e2b02103c0f71dba081a11fcc6d072a224450483b513fd08362b1847c83e306943bd41ed9e523492053c3a103e2029a0ebc38b0706091a0e5c36f1f09036e167849906821d9c0b44045873a07c40fa812f01b601120bbcffd1a4905963588c93195200047b9408583623e2201dc4e503620cdc36f817719521bf40728085039614940b28493007609b433d41bd8c7606f2099c5e5087204ca0e6c1d71a060d0c7174133942a3de466b81ed20b104a680785ed0b7208ba08bc6b70d621bac354820c81230d0c02485e5064e10ec3588285081a1aa40d584871112103c1654087826630841378117025204cc08b82730266045c00b823f18060244141801f181a00a4749862d0cd607340d58ef7173a31dc07880490686021c6d688de8123300c61a829514d202445fd42959c9a1acc5bd862701e2361a11fc26f0266005c08a8c0d186a0ca401485d7047e39aa137c1331842045c099826f04e7022c563426f826630a4137832902663cec606426f8266005c61a41339752045c00b826f0be63de466b8f05011e04cc444851d05be27dc4fc860313b109be137843b0bca045c50a8295011e09ca14ac43b00920d0c76d81ab06ae0a161a1804908760ccc2f286b70d62103437586a9090e35c416582ef05ed09ce16f89fa84df08b408b8017064e10ec1378cfd01162b32137c08b15c60d4c35986271a4a023c53b42318c4e3a4a08bc117175108b600b8c26822f)) (q (ReplayFast.packedGroup 6 0x1e2043c29d0696042c629803708763a9471486b30d6a048434a8621025e2e1203cc249003a343472d8163041609ac0c382270cb100f60488447007a08e4017403d812202141a580031dbe009c01e8e6b06e639847ea402f810a0d2c7ea8002802b024403c811b010a000c058834b002e0a7404385590226009c1a58017011a39ac1b9801f07ae00bc720850f07fa34fc0aa80b5002a0dbc0928089188d049616584c30589046e0458079810a02c4048800300f20d2c00b808d06a21ac4649811b15aa2a2c75081731a19046e013834b002e059203cc0850162007c001807915a20d2c00b801f011a067467e4079810a02c41a5801700f2315456d808d1f1a000a03cc0850696005c05880031c9a1acc1188078816302c4001808501220d2c00b8e6101160dcc01e8e871d9502c604880850162000a078c31d068e01ac06380171ab23e1a058cf4f17e20c741a58017147e38cc1b98ecb0d2e1ad47268adb170e03c43664091810a02445fc409386960cac193819a81230494001408d86520c9c62a408581260264001815f010a0d2c02b8017024e3d6a042ca8902be046c0018085006e045401383511cd61ac41b98c93158e36c40b540858006046c0af80b1022a009c0428e8f011a3c9404840b182be045408d800302ce029c08d800302de12642a68341004e02c40d58d1d1aa60c0c186830909ee178c08882ed02ee100421785c11d4a38e435986b70d2a1aec15083b50c1105de08882ed07f505be58082330121059e0ab808595fe0214714811f02422a9a0afc11b0006057c02b8167063a0d2c00b83c3088e3e4c3598fbc82cf0cac02b831d0786111c7c981b682bf2a2408d8003088e057a048c32b1c523ad40488d0c82bf04441958027003a39ac06a8373076602dc3298f131c51055e1948e4d0d62324c0138e8f006e092400e8e5b1a1a030410581b503663262097c02f1e6d046e04c80030696046c00b805701262b1408d80030696005c013812f1cd22a52097c43d06f2364c2e282e88237024c001811b025e30bc75b80271e72049c71981b9162504be08d8003004e34d40c7411b8652000c7ad8003158a0ca479c40b1806e327c71f8037004e1d6464f809187663d9c3194003812229740488bf30006022c05840038122000c55e8d250c4e1acc6a08351064e2ef208bd0071a11037602483431f0e01ac1e18e63094a0b2c1cc81eb1baa174c7a78559042102c604880dd00062ca41a580b1002e2efc00f8bb7065602c408b832b00d227f47dc83510d622ef464981e2816302c405f8bbe816302c45e0411784d20d42070c3170d1a0b3c0048013055e353c06d40dd8122068a001c00317f202460488a4a8163361422f8a4681230264049809101ba2caa048c0030162024206ec305012102c65d58d41060a00948108b228123000c55f80930121029e00f8ae9086e3a943588c931a1a3a8408f8ea3154102465628d41022a0d443588c93158e02447508a8881231c2c54d408d95260234552901515f9023e6de8abe811b10dc57e4085886e2bfa021c343009222246d6812f027e010a03ccadb01222b52038c03302bd017e0cb8d46808700cc1b7902b0739010670680208007000c5d0403f99261aa464f8409035606fa01ec32b02ad000e0018a4a805b0e141ce4003812600b40018099155500b604c8177151100361678c8d08e23afc18d806902d2036c10a81da80073cfc6924001822e01c46aa800100e2010c04b824705760006000800300e2010c17340039772000603880430002045c6ef808f05b60a14001801f163a0cac0b34001800201c40218bd08003023c58f800d0002307a006c11700e2377c0424001822e01c46ef8c25000201c402f83450082043c06e811705b600b40bd803d08f2133468c800d002602d41c282ab016100f608b807105b600b4159838d070a3b2417d800100be0d14198803d1c6601040878ddf012e00fc0be84c50cca06ac2a185e90bb2069414b88c2807f043c06e802d1a32003401f80e1051e3a0a02fc00100e2113408b804305b6010401680dd021e029c4408f151b7e00340594043822e377c73280848083045c02082d1008601e402f808480f301040008e6500c1017e6ef83190f7e03740c984731a320cfc0b78d16808301e403881171bbe023400f82db1bbe35540c282db1aaa377c04b801f00be010463a8e4719ee3be2020c2db1aaa377c04b801f0082017a07bcd1505de081a03cc2bb00e2045c6aa809718020b6c6ef802d035201e403a862d0c561b9465a8c1f01ee046a0d4c0dd1c663d247dd8f1f089a36fc440411b82362e5a0c4c3890ca501060208c1681ef03dc7c18e090431017e00f805f15d5061662b8167180905967d18e1b02af0ca45a24127864e0c1a08bcba5022e025c55541179a4e2ea2069c43718cd02162ab800080f700ec0394071800201862ad80170ab100ee31682df0c49000601d80610002005c043808f00e2025c18e83c3088e2fdc0428abd00f62ff2042c1c1022d01ee7c98ef480e3025c0308abd00c22fcc0308085203a2fe2030c071007700ec00083190f7e005c06e819300c20cfc13740718076000400b8087011e01ec0388097088e0704069811789be110c4d440d38786111c18e80d3022e393435986270d2a35fc54441179a4e2a5a069c33f0786111c18e80d30362) (q (ReplayFast.packedGroup 6 0x153c05181b1014e414c28f8ae90bca10e480040a7812e2ada051c0a315a90296050844b156e028c05280971561029622580a102222adc05183131ada2abc0308ab881470c4c28f804d15a20ce416980a2809b3cbc14c86a51eca18ec744402f808a0034088844b0626147c1e1833b147e34141c1804d1caa0b4c017839f03ea04c40e18ef2809b003418981111a0a35040348a2d0142112c55e804d014a029a026c00d008a04440348a2d01420c4c51f8383157a06c4225833b1a0a00dc28f82d303821e144d181d70062091411d845909c605440258e151dd6013414485ff133d029e575806115b902966cc86350d420cec1e183370a3e39bc1c8802f805e1092051c5e5013310e43e7812913e1025e7d080e48007000c6004093800629f2048c0031849023e0018c7a811b000c53d408b80062db2044c00318fd021e0018b2e810b000c5e84079800631b2038c00317b901ae0018ba880d3027c024c09d00010116022809b158a011404d804500922b22030c0271b3218cc34a8da503790126050804900be2a24030803f0306009c31840619fd62aba02fc0a11559012655e8a8719562ac2022c00d00062cbc5d78003012e02640208ee317ed01060018a64807f027c5164031867e0f0c117402f8a22108a010cab9150e05e451540158006307a006cac3000700341a580010005003604e8002800f03cc0ec4003949600340038003038e005401084f900890056038808b006200fc58a832b06a21ac40178c930a6a0052018c31b0062022c0108b1506560d441438baa807f0d2c01084f9001a001c00181c70aaa022c01f8041001a00840038003038e13e40ca8d7908fe25cc7b18b24808301ac01fc007000600346bc81c7032a00fc018834b004213e42aa8041001a2eba01fc08b000e000c01f8be91c9a1ac46498d99164100fe0038003038e0d2c006802109f215546bc8195176600843b6876f087a34cc529896b0d66053c67788bd07b23db200fc1c7032a0b82006c01f00f201a4006805f0092018408a803f01c2029c546403f80f2003400f8ab1004201a403c800d00c2045402480af06a61acc67786b100be12641a0868d02d2036c01a83911b2e407c22f8ab7150e00fc17784fa80c3007c03c800d0092017c37c8ac0809300341a580070006071c0518049001a0182024c00d00be35b40038003004201e4034800d038e0d2c02f82cf09f206947cd8487068601240428edb0aae342c4c54069869600340038003038e028c136800d00be0b3c03c8f870df23e6c0d5848700d102160d5806980423eb455d400d84da01a40068071800e2e92034c08b00d2001c046800280d7001c5e74069806209b4167831b0562117c5d98a470041018600f80791581017e0038079157d00ee01d8d248043007c02f802114c5017e00f80211836007c010834b002e2f6402f8021000e021c001405f80420224010801f1b7a2b02010c021149500be034811880432ec4017805f017e008202cc2c108450086035800700060d2c00b8061005e017c7ac802100b101860d88bb280b30d2c00b8007000601840e381951af22cc469986b70d6a184c3108059038e15641398d45206901ae1a58017005e017c7ac80070006071c1a58021032a07046bc85591289018659a81b11871017e1a580070006071c051802181160082020d05720690086017804900821a3401080070006071c022c34b00c20112020c021000e000c0e3834b00821554022c1c7034a35e40ca893c80830104038802e808300840178041000e000c7c381ab00921a3461b8d0f159501061a580070006071c7c38021034a010402f85551af224f2020c021000e000c0e381a5005e0b3c0e3834b0aae2612010c08b010a00bc010834b002e0d0c0358041022e320c77f8afa80830104047404381d2056a020c34300d6045a010c045010a00bc0038003038e06546bc834b07ae005c024834300420e140208485059641540214041871a0e1400b80331c5a0a9c02481fd012100860198049068601ac798847300420b2c1b78041008500867988033063201ac6fd8cc3004236b476d80ab1bfe08ec1ee4091863201ac1a18dd5045e005c50c855902750116042802f1a060b3c75983690696001c00181c7002e0d0c022408581160212047c3291dfe2b12042c02f010a02440478baa81230d2c00b806b000e000c0e381cd01b9023e7a686b30c4e3494555402f800e00bc608800700060d2c00b808c805f022c0038c11000e0d2c00b802f011e3b5c57180d3203100be1a58017005e001c0488d331c9a318a048c6b30c4e3494557408d96363d8c5e74007800e292a00ec49906823684025839c802b05745d64007811a0054048801d06560d443588c931a1a030435c80371cb609240c081af035a009c7db82a308c63b2c032834b038e3b7c05180d506e6009c1488e8d021a02d405280070c2a1952048c027002a02347db8ecb054615dc1b98f81006e01941a581c71dbe0a440518e8d021a110c1ab8249003a1ae40bf80d5016a02942288006811b0a0400a834b038e3f52044c01f0696005c60e40878116007c7b18b2c810b0d2c13040799a4a189c695404789d219fc29385250b56113c36b403d87920424023402f81e204d200ac003053a021400a803d01260d2c76f8027005e021c74783510d62324c594803702ae) (ReplayFast.packedGroup 6 0x5ac37d800909320b4c19e8172809b303c050809f14c203bc5da403d976a29840778c0e807725ac4b38a10804f2afc00ec06b030e00f400e803b009a009c0398ce31a023d54312837307521a747538177182d013602680551c662dbc7608be680ab1124013831307863f9c7c9861f1af235ea026c05700bd00ee035801d030e00f40268057007607545db404d80ae2efc02b803b0892013200ec187007a01ac00e802700e6338c6808f550c4a0dcc1d48c930d3a3a9c5ea8bd31d42112c189810316d500760c3803d00ae009c028806b00aa36cc30f8d7b003a35e202fc05119722ebc0c2808080ab061c01e805700d62efc02b80551eaa2eea02ac44b009b0c4c7f38e7d010100f60c3806b00aa013401e8ab90892009c19e8cb9175e2ac42a590050d26364c1508ab506e605da01ec18700aa01ac19e8ab1156e3e5414c8ab51532112c189803d020e0492026c06b009a028456c404d80d601342248055030e0cf40308ad100be2b4c1bc8d930d261a6434e8cb51d4e0e4473a8a9d077e05f202fcad10892009c19e831307861bdc3498278809b01540c3806b01422b4456a8f95009a2b4a02acacb030e009c028806b067a017c0e38cb9175e152c169817f01d2117c55a82a306f2015434c8cb502f90076169817f0302007202fc05f00d5061e0348a4a830b117c0bf41818ac6120a0bfc2d301c612642a584dd032213620bec5c51a5d05ee4f6817986c228420bbc11101d9048e2e2843f024505ae2a58fe705f605aa0b9c155029e072a0b7c10f03c903be0128d25030603ba025c54b067a126416982c30a72012c6d7416b867a126412086fa82cf03541b983b301f9059603683c9045d058e20c830e80b3016429c412f924e04bc1d7892282bf0d7c00b415d802e0c5404184ef0146096c28a41578b0a054622a84808283104420c888a8277062c2cd4135838a081472b4133838a17c406681f319a10416082836311ba23240e488b8807b0c4c19e803c825f215c42683a7109d046e1ca811a825328447858a12824f00cc18882d7205e3ffc1574125879201b4176810282430c4401982cd1fd20ac41c68385046a367c057411b85721a8c35583b8822f419c0fc4115813e29a207dcac715823f7454d40e58872165407280f186c227b2074c44b06260d92072c51f0265001e022807f000d037614982bc819f258407840af859a02ba066c309043d02fe05f90648183030472c40b181823782052c1df002d028e6568016812f03ec00b40838a8e005a03dc387209d019e050800c808f3cbc60c402f970a3ebc628402b87a6033a010c9f90fae08ec2ec8e9d08f20ab2003c06b005e01840108007008e019c041802b013e01ec7b88a4a80f706c419b809f0dea2982015c1b10a3e2f945e4802900f62f9c2a7809717a60b4c015408381462abc7b8803e80cf00bc0308021157a2fe47aa8bb4808f2e8404f80b10149001e010806100d600bc2028449000e019c04f8083008e3d545d540ab90063292023cbc9149e00940749053008d020e0518aaf1ee228aa01dc03b17f1001e010806100d600bc033809f014a03940418a4f000e1ba2052c0a3155e0de45578baf03a628aa033c02100c200bc5568bbb176a00ee37480f300cd0086030806b0076008405280cd013e1b8c0d883370dea02aa066c06b014a00bc030803b0042027c16b831117762ef452683bd086200dc01281dd16ce00cc81782af1e5609945df820717e10296035806100760084052809f016100b6066802c8163020c52540a5805e01ac030803b00420c4428f8bf9013e029419c82cd1dd2032c5fd8a4d006e00940ee803316ce0abc0368369016102965de8bf508620cdc1ca80a51de23cbc53840a5877a1a8c36185e5081100860518337155a2adc1de8431013e28ac6cc86350c6e1a843618f2f15620ce416680a500423cac00482c51c460bda010c2cd155a008424380ae814b06546bc8953003f0d8c00f403b80d6018401780a500762aac224833b1e5a027c19b80ab01ba06c437a40dd813e112419d8f2d015600947f88bbe8157293406e8a59004602ac36f410d86220d943e789ef0476142c2ec8587209100ee224833b1e5a027c01d80a2814b01ac04f8061021a045404f8449032a2ab45158d79014a0b3421f8952821b00bc05180e597762954041c02501c900ee5f38bbb00762952023c223149e2f14012804680c302840354055877e0ef410b8ab6808f0a4c19b8065077e03cc7d78da90c4a324c33e852112c900be03581171e4212ac1eb802f08960284089804720a6112c02a80611b6a3662030c313176e020c0ea8f930792043202ac025176a2f1404b80551796088c7a78fab1785011e1eb802f0142044c22581111e4212ac0128313066e01940748291174206c46cc80610c6618e434a86eb0282360c1ba837d008d046604f8a5c822f01ac1eb802f01420456089802501ca2e82089c09f149504365db8b6705322ef2085c09d0213000402040f18dde351405b409d813a0102074cbb500f62f32072cd790c610376526807b14b1034e04f800081830c5400b40bf867a005a058c0cd073902be19c82c71fca002476140ab88be40ba053c7d7025227ea052cbaf156232ac55640a3805e028c04d801481472b14017c02f008b026c035402f95120114006844b00d228b4050802f014a)))) (q (q (ReplayFast.packedGroup 6 0x127c0ab84810182163413b825d034100be05080168057058405b401f802e0cf418a808309de131c26780bf0f86395c28a40158402005200ec017067a020c27790110a71005626380be8023005c19e808309de068405181570902099c2b48228801b30a45bc8225182d0006035809b0001000e1df80f51ce5000600e8001001a11247198021003e004400a802b004a000c0178c79173e321419880f3077e00f47d7402f805e000c00a802b004a00dc00e800d00021124010801f002238cc0c18d1b0c3e189c6ad8b931f5e31d2017c003002a00ac012801d001a00042248021003e004471980a118962e14628802f066203cc1df803d8c4a18a4315869d0c4232d421f8d6907c900ae00a801d001a00042248021003e0c440508b0315b2060c7868d4115f210fc01d8fef01e1005600e800d00021124010809f003e0c4454285951a822a0421f8fef02f5004600e800d00021124010801f1c66028404f82cd00e200ac01e802500222e7c0018c8501e60efc21f8d8d1f5d004600e8001001a027c05084490042007c1668071007a005405084490b2a00444f6843f18a100f600e8001001a027c05084490042007c1668071005638cc5398a850b2a35045408fb3087e23cc0a689dd021e0a0c602402b946e2c0c00a8ad880430c447f6401f800238cc00180210056007c000800d003a000c010802b014211241a280ef0b2a2fe42e2843f021a0d84094402b801a0004001809f1c66008453380279f66171421f80750c5a18ac3728cb51b1e366a010cac9003a00041a2800d089202840018021157a060c2ca8ac50b8a10fc0868cd90075008601f800c803f34943158cb51856404c5be40158b2a060c0ca8956802311242ca80110fb627b41d98d4f13cd00462ca88850fb605246a780ec801b02440858003001a0044012808b002a3ebc3158cb5202500467198000800700046a0801c80030004619801d00220c4419e80030002007c026854b05ae3524074842f066a01945eb83951e5e1a8c35286c30c7637140d58be7077a102405e8976803f00440018001003e0084050802703da31e2013cc1b1e5e1a943118d2d177d00860008aca803f00740088003006e00041668071003e00947f58021190a07740908b9e80430b340388066803f019c581401180020242001c0010006027c5364003800201240494001975a00040108011003a000c692862519261a747508f231e5e047c013833d0622152c16b836501d210bc60b83bd040e2dd400f8bfe804f000c00880210079000e0008011003a000c19e83110a960b5c6a480e9013e10bc53383bd040e009c7d980750c5632d453c402785ae0c446a48147013e297c00fc02b024d000e001810880030044001801f17f600040778c308003000c00f81150002023200fc0210022007c0138d2501de189434e8046804f000c0088021003e044c00080411a4a03bc3128f7d00f1007e01080110006007400f802700be07b4624405f86223fbc033835f0b2a10e40bc8066804f046400f40218022000c00e80d30042013407080db1b2e117c013808d011e34946f4862c804f036c6cb845f02d20d0480f83910932038402680d3066a010469286f50c4a06ac35485430bc6388468582f88043007400180d3002200845de802700be295c692862d0c561b9465a843f0b8a368c6cd845f05de3f1473d405f81a62ef4013805f01de3fac640405f81a63fac53f4027811203bc0464021803a008401382cd062200cc7f482b108be0dcc1f74027803a0084001801100be01a4692862519263a840778c2b0682112c0138b7c80d301c40698a6b08720b3406983410b2a01a40ca8feb19920d8c4b6406981d2299a02fc071059a0d04034805f1fd6313a034c0e91fbe313a010c003003f034c08e4011801a007400f82d7067a0c442a5836500220f5c2e28020809b1264057401f958e2b2400e800300220134034807308620f5c0068311067a065451581830b8a165400f8fef06c225ea039c9eb08620cd456b8ad10b2a3604112811b0d3e2a7401980d50d7a03fc05482630169015619a8065145e2b4474080dd00aa3602034c09f00190136008843107ae0074006833d00060b3404f8a2d009a171400fc01f0219013656b89630b2a065402689591e16255a008c01d001a0cf4008854b05ae03a45624011958e00740068069158a00740068311067a000c2258d091b0a0e2408886db05fa37dc0088cd9026501a61668feb00d201c66a28cbf1cf501a657b80679fbe017e1b1805e809b060c5564003814201c4033809d000600f669286250d3a3cbc0424003807a10c41de8067013a081c0018037004a07740458101051a0f5c22680a9025634943128c931e46047c6ca815b07a20bca01ec0a1002a019c04e803d0e16007201ec08b00e236d47504027862e01b4081816509ea01ea00ec01d18220074013806900c201ac026854b0079013600e802700d201ac026844900e603dc692862b196a38cc8098b7281ef10fc2e2898b01ee284c53a825b049623c40968fb280e700740398c0b004e0074034806b009a11241898fe714c23494312818d180d01ce00e802700d2018401e404d804e0074026806900e6303205ec4e3208901ce6038d810d3e189c6928a6080bf10e46b340558d46138c36180bd08110136013801d00d601fc02680098142) (ReplayFast.packedGroup 6 0x84c0378015021e36fc67680b68023000400b8003062a13bc19e822f001a08ec0078097003e084a007c57d089611247a08dbf00de007405b400d802e0c54277833d045e020c28a800d012e133c109400d802e0c5404184ef0892165c25d80cc800700040418017067a000c0068449001e006c185820f005e00c4008888d0b0e3d7c6d38425021e04fc0fd82570ef500460418010805f003c1858001002e0034050800309de11240418315067a030428a847503423d3c0178f5f084a047c0a28748805f003c0008017001a020c224801180a600aa007c001002e00342248083062a0cf4277822f047a0044020800f029205340a0805a801f000400b831509de0cf4117800d047a004402080c7001e054c05b824f19a9003e0008017062a13bc19e822f001a08f400880410286031c001844920a6020c02180d901be3ac409b800f19ba07e424d853d02da136a007c001002e13bc006831502860cf406380030156000400885d50006003400b8315089213bc19e822f047a010402180df03c2003c107825080230004006801709de0c540a1833d018e020c00188030a2900360008017010613bc19e807f001a0044050802f0047008c3dd40318222174c2e78d5f05f900be0008011012e005c19e80a1000600341858315010613bc03f80c10a2a12f40d080bf0f86099c08785f103ee3a7c2b3888d00a63a5a015c0fd00561fb41db871a8057059c1d887288047086c06140118002005c001800d00261bec005801906be053c0aa80b51e3e1c5a006c001002e0c54001833d010613bc11783bb009600e400885c1047600ac0508097005e010413d888b0292033425e80a3007e02ec011800d006210fc35f4031801a00040158017062a13bc19e822f0006012c01c8011005e0104445813f047609ec0a480970106033425e80a30062039c0a98691013e05d401b8d011f6500de54f8adf1fba2b72006c001002e0c5400184ef067a08bc02580110056025c01780410072222c0a4823b04f604fc04180cd097a028c01880e7001a10e46398af51c6a3182018c53b0f6a0292017c001002e0c54277833d045e020c066849503fd00ae0008017067a0c54008823b09de08bc001804b0072112c020801d06be055405b8cd504ae260200ec0ff021e080a008c001002e0c54277833d045e000c0258039010614540088097097a0332008c001002e0c54277833d045e007400180010106005c18a84ef0a2a11d4237833d045e03340a7844b1b76056425f842f08be012c00880d704fa041400680fb0c2203cc5b9401d800600040418017062a13bc28a847508de033425e844b00de05546dd8147085e000400b80a1000613bc02583bb013e0cf4041807f025e2cec00e8f5500aa2b5200ecc45189a08945c140118002020c4f140038002020c2778017067a0c5403f80030892378c04f82e300220064005830b00b217a400e802b0062044401740318b0e0a7c7af8da7084a35dc09f813102de07e2017c017067a112404183151bc613bc1858059002602841c1802f03f6034403e87810842220a017c0170892020c029402b803a005c2248083062a378c04f82e3067a13bc18580590bd2002c00c84450056052412c80b88057020c02f401d802e11240418315013e0cf4277830b0142030428a801d0b1600ac088813d1ebe1092015c083002e0c5427785151a0a0afa00ec30b088a00f40264011802e112404183151bc6027c17184ef067a08bc0188011008200740b1813705e1004600b84ef062a050c22480831bc6027c1718031067a08bc28a801102923dec00ec141027100462778083002e0c5419e84490182378c04f82e30062145411782bf002e020c0508449067a13bc0088043016e09c41264011802e112404183151bc6027c17180a102a600dc2f58e2705e1000e017802b002200740238065021e05247f9800280cb011c0008011005e005c19e80a1010613bc03f805f111a06ec3dd405f8016006405a805382a61eea001c06d0016006400080a30b82025c00b809f05c6020c44580fd01720b0402984b1185610c46018c651736000c541404780020044015802f012e005c04f82e3067a0c5404184ef045e0334160804111160524000801d0146005c05081a1002200ac0008017067a0c5411d84ef045e09ec00e80a3005e025c04f82e301060334160888b01be078405d8023014206544478cc9027e054c1dd85c10496079c0ba843f0d7e2ed46bc8fb31461010e021888a803b00ac0008157003900460158001005e01fc2e985d7012e005c04f82e301420042015c001005e005c050808300fe0304015803d821e0682015c4ef0106005c18a8515007a011c0a9802a808f13bc0418017062a145401e809f0142011c15f804d832a1d94024ccc90fe20f6a023c03d0106005c18a84ef0a2a0cf41178047010613bc00b833d062a145401e822f012e027c17180cd05820284445813f04fe0bfc01b40478b1601ba01ec083002e0c5427785150222194c74f838b02a20332017c14f005d00ae0418017067a13bc7a882bf11c214e422a802a805f000400b844b067a0c5404184ef00fe00bc01e80a30a2a055401f81fb016e08bc020c58700dd00fe12b81a0807b00bc00b844b067a020c277835f02aa0b9415f80e3016e099c2c6849f090100de04184ef002e0cf405290670a72)) (q (ReplayFast.packedGroup 6 0x18ac372869d196a00d4010803300320c4400682cd1fd2036c158837320be00da010cf2f0075003600c802b0042003201acd250c521884316861300320cf401a807c804f0eec1de83bf045e01b402a4011813e0062005c015000b00ec008804100f6011c2728023001601ac0088041004e01ec02384e50046349431686e509f6117c03186251bea001431486210a8235e468d401180f6011c00880259eaa013a005c333077a002c027401180c2008c020807b008e009401e805300d6018401180410076009401e8405019606640ca8011007d014e00f86e7007d00460c18010804b01ac00e86e3004601ec0238025009e339c6c9403b8006006a010c3730245003618882d71b6d001e03c825e8007000c043804f010e01ec023808b1c661ba403d804701e6017a001c06b010e0234035809f010e0214010803b0006001c3738040800f01ac0068007175d000e035809f001a021401d8061010e001c18884490676000c01582cd032a35e472980731b81000e043801f00d600340308021013e021401d8183000500ee043802780c200fa010c061010e00fc045806b001a001c04f80850892020c5d78183087e165401d400d80d6112402e8021013e018404580871c6600340798fb300b60164692862d0c52184c3108070801b01ac02e8e3300de11240108311013e01840458087004e019402d802500a610fc2ca800d17e23fbc047402780de022c0358e33013e009c037808b00ea18ac65a86290c4218b4309806b00ba38cc2248021010e01c4809805880e3021c03e806b067600d616681831a3600d416384870b2a12d2037c06b08920174010808b013e0184043806700de0224007802500ee18a43108d2d00d20b340388eec8113022c04380f31c66013202ec089030e022c04380911a4a18ac65a8e3320260172048c187011613940128fbe8047021c011408f821e23ca045c08701160052046c09b008d022e043808b008b0114023408b810e01ac1898d41147e0dcc671804e81130074043c09500d5010e02185e50071021604a802280ff020c1098a1080fb356c00f407b8136006203cc36106c627b2039ce0f0a1a140c3ae8dc6800300040cf406f80022902034c00116a5019e0008b4280cb000451e405f80022c1a02ec0011625016e0008b0880b30004587405580022c32029c0011681013e0008b2a809b0004588404980022d62023c0011511010e0008b448083000459c403f80022ca201ec001166900e60008b3e806f00045ae403180022d5a017c00116bd00b60008b3c805700045a84023800228ea00fc001163900760008b368037000459140198002021a00bc2a50a2900560008b308023179421a897d06c625c2003c54f062a0b5c003400f80022d8a006c077196e03aa005c06305221a046c94009801211240b540078892378a001c6e300660c5416683391fd20ac41c281951bfe1d840638002800300040038bb2800700cc16683391fd2032c774802c8003000400680010022005c19e800300fe002c79682128017005c18a808309de165c7958f430016003a008c0030002005c19e808309de004400a80971e5a0b34011801d003e002c00d80a3056a03140058083002e0cf404b8f2d00360ad4051830b003213bc16680231a82369c12b838500ba02ca00fc4ef0106005c19e8f2d012e0b34011900d0146007c0628f30803f025c00b809f201a028c2778fb9067a371c0418f2d059a008c050801f0552369c1298257032a00ac0fa8ce5026d00ae015815b044210740988116805702b406c80df19c205c4104401fa01a3cc200ec00109de020c00b833d0022000c00a8f2d012e0b340118135003a007c0518149018a00aa011c5650b5e402a00fc001002a00740a480170006025c1668011067a0c542778dc7047600bc00f401d8002005c19e8083002a004427780a100fe008c0008011002e0cf40418003002a025c1668f2d09de04d4051809f062a01fc6e3823b019a116c017801d1e6100be0008017067a000c00a8f2d012e0b3404184ef002204d405180a101f1007e01c888b01fe358a00ac0110006000400b8315010601fc007800b002a0ac400dc5130ef5003e00b844908960cf418a84ef1b8e08ec00d801f1b82005c19e8315010613bc23b800e803f020c0668017067a0c5424f8dc108f636ec6ff8d6306da40c200dc01701061124277833d1b8e033422582cd05ae04d400d815d034e402c25381f31cad006e2778083002e0cf422584491b8e0b3416b81350146033422d82d9062a08ec00d801d9b4e358c154827b04ae09d40a580b30192013a00dc01708920cf404182cd09de0b5c09a8f308023000c000808309de005c19e8315018214547a180110142025c04f82cd054e06540e2820500360c2c015876507f20524024401b9b8e16e428485f08023004400a81590fb61f7c30187ac802b057c0004011800213bc00b8083067a000c2248dc7062a14547a1800f02b23fa41c282cd201216e44f1400f838a081406b40038002000c006c09b002d000e0008017067a020c277807f0006003400c800b002215f400780a1012e084c263813a8023003400580190006000400b8315010613bc28a857f001e025c267901b12b607ec05c8111057d003e7a08dbf029e02ca006c0030002005c19e831509de08bc006857d0476003c04b8011047a) (q (ReplayFast.packedGroup 4 0x1ec02380090022008c001844b014207bc006807b008e10e401c8af11805003625580010b2a01fa004c0090082001c027801506f2000403d8047005213bc00c833d062a000c013800d0b821afc218801a801b000404184ef003201ec0238315002d001e0058019000e0b3400f4007803200042558315012e10bc7f780190b2a001a005c04100130084004851f01a6002a004c1110032112c001801b0956006406784ab01c900060008019001a3fac00480691e42003c69d8023008a000c050802f00ce3cbc30e8d2c801300040068d8508be006469d8023008a349431686e50a0217042258188800300640468019013e013c012800d003a000402b80190626000c2258039005600b419c82d30012010c04c402b800600e40f68022804b013c00c809f003a003402281c700463494312869d004a008c00e803b1e5e2ebc00c8009003d009602280231a4a18b4372862519c60dd41be837301020a4400c80030082112c01286530b823db40178f570099009600c844b06263844081400d801a005200ec04f003a006404d86dd008d003600c808d001a00860508018801b009400c8113001a019c02880051a4a000c017803300320c4431686250c261a747978069059a3fa406d82b1001e117c0c18d7c801b00440118005007e000c692862d0c4a) (ReplayFast.packedGroup 2 0x6b012a00440118003003601ec02381ed0002001c01e4001803e000400284ef0032012c37d80130161001600f8009000e006400083150672000c04f800500820124018854f05a617940534009800e007c00080190896414c01e40078012001c02740098002002c04184ef0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20685 : (runProg 6 (evenMask 217) (s20685,get4 s20685 0) p20685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h56 h72 h74 h80 h82 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6349 u18 18) u21 21) u82 82) u85 85)
  have u89 := (R (R (R (R Z6350 u18 18) u21 21) u82 82) u85 85)
  have u59 := (R (R (R (R Z6351 u18 18) u21 21) u82 82) u85 85)
  have u123 := (R (R (R (R Z6352 u18 18) u21 21) u82 82) u85 85)
  have u64 := (R (R (R (R (R Z7500 u18 18) u21 21) u82 82) u85 85) u128 128)
  have good : Claims4 f s20685 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1397 27),Z5793,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,(R (R Z7580 u21 21) u85 85),Z2380,Z2380⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z322 u8 8),(R Z5013 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1606,Z6871,Z1606,Z1606⟩,⟨(R Z2591 u82 82),Z7833,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3578⟩,⟨⟨(R u80 Z700 80),(R Z5188 u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u101 Z1895 101),Z7029,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3875⟩,⟨⟨Z1006,(R (R Z5464 u22 22) u36 36),Z1006,Z1006⟩,⟨Z2148,Z7334,Z2148,Z2148⟩,(R u121 Z2975 121),Z4378⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4712 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1446,(R Z5863 u56 56),Z1446,Z1446⟩,⟨Z2427,(R (R Z7607 u21 21) u85 85),Z2427,Z2427⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z5044,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6923,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2639,Z3645⟩,⟨⟨Z739,Z5255,Z739,Z739⟩,⟨(R u101 Z1941 101),(R (R Z7089 u18 18) u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2819,Z4094⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5538 u56 56),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R (R (R Z7489 u18 18) u21 21) u82 82) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3105,Z4486⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4918,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1519,Z6745,Z1519,Z1519⟩,⟨(R u64 Z2449 64),Z7650,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3441⟩,⟨⟨(R u27 Z518 27),Z5086,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1799,(R (R Z6962 u21 21) u85 85),Z1799,Z1799⟩,Z2678,Z3750⟩,⟨⟨(R u80 Z809 80),Z5328,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1996 101),Z7114,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2857,Z4178⟩,⟨⟨(R Z1197 u85 85),Z5650,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2291 37),(R (R Z7510 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3158,Z4544⟩⟩,⟨⟨⟨Z191,Z4947,Z191,Z191⟩,⟨(R u27 Z1554 27),(R (R Z6808 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2544,Z7754,Z2544,Z2544⟩,Z3539⟩,⟨⟨(R u74 Z605 74),(R Z5161 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1867,Z6998,Z1867,Z1867⟩,Z2699,Z3811⟩,⟨⟨Z936,Z5387,Z936,Z936⟩,⟨(R u72 Z2056 72),Z7165,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z2932 121),(R Z4274 u36 36)⟩,⟨⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R Z5747 u56 56),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨Z2348,(R (R Z7543 u18 18) u82 82),Z2348,Z2348⟩,(R Z3210 u128 128),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4664,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1401 27),(R Z5832 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,(R (R Z7589 u21 21) u85 85),Z2403,Z2403⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R u72 Z380 72),Z5021,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u80 Z1635 80),(R (R Z6888 u21 21) u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2597,Z3595⟩,⟨⟨(R u74 Z704 74),Z5227,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u101 Z1901 101),Z7056,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2786,Z3890⟩,⟨⟨(R Z1013 u18 18),(R (R Z5477 u22 22) u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u74 Z2161 74),Z7347,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2979 121),(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1483,(R Z5871 u56 56),Z1483,Z1483⟩,⟨Z2432,(R (R Z7618 u21 21) u85 85),Z2432,Z2432⟩,Z3375⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5051 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1753,Z6930,Z1753,Z1753⟩,(R Z2646 u123 123),Z3663⟩,⟨⟨(R u80 Z752 80),Z5285,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 Z1961 37),(R (R Z7095 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2831 u56 56),Z4110⟩,⟨⟨(R Z1147 u82 82),(R Z5568 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u44 Z2227 44),(R (R (R (R Z7493 u18 18) u21 21) u82 82) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57),Z4508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4924,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1533,Z6774,Z1533,Z1533⟩,⟨(R u80 Z2470 80),Z7656,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3456⟩,⟨⟨(R u91 Z546 91),Z5108,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1815,(R (R Z6967 u21 21) u85 85),Z1815,Z1815⟩,Z2684,Z3775⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5347,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z2000 101),Z7132,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2889,Z4210⟩,⟨⟨Z1206,Z5680,Z1206,Z1206⟩,⟨(R u101 Z2311 101),(R (R Z7525 u18 18) u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u64 Z3174 64),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4979,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1565 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u18 18),Z7770,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3548⟩,⟨⟨Z666,Z5169,Z666,Z666⟩,⟨(R u37 Z1879 37),Z7004,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u37 Z2712 37),Z3823⟩,⟨⟨(R u27 Z953 27),Z5398,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u121 Z2093 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121),Z4288⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z5761 u36 36),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2354 u38 38),(R (R Z7555 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3251,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1422 91),(R Z5847 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,(R (R Z7594 u21 21) u85 85),Z2411,Z2411⟩,Z3322⟩,⟨⟨(R u72 Z385 72),(R Z5032 u56 56),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6896,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2616 u59 59),Z3620⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5241,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u101 Z1932 101),Z7065,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2795,Z4074⟩,⟨⟨(R Z1036 u82 82),Z5514,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2170,Z7362,Z2170,Z2170⟩,Z2998,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4905,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6721,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u44 Z2436 44),(R (R Z7623 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3382⟩,⟨⟨(R u74 Z504 74),Z5066,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1761,(R (R Z6950 u18 18) u82 82),Z1761,Z1761⟩,Z2656,Z3689⟩,⟨⟨(R u80 Z757 80),Z5295,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 Z1971 37),(R (R Z7101 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2840,Z4134⟩,⟨⟨Z1158,(R Z5582 u56 56),Z1158,Z1158⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7498 u18 18) u21 21) u82 82) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3136 121),Z4520⟩⟩,⟨⟨⟨Z141,Z4930,Z141,Z141⟩,⟨Z1540,(R (R Z6797 u18 18) u82 82),Z1540,Z1540⟩,⟨(R u57 Z2497 57),Z7675,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3465⟩,⟨⟨(R u91 Z558 91),Z5120,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1848,Z6973,Z1848,Z1848⟩,Z2690,Z3784⟩,⟨⟨(R u80 Z819 80),Z5360,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7141,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2898,Z4236⟩,⟨⟨Z1234,Z5691,Z1234,Z1234⟩,⟨(R u101 Z2320 101),(R (R Z7531 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4989,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1584 91),Z6825,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2570,Z7774,Z2570,Z2570⟩,Z3566⟩,⟨⟨Z679,(R Z5174 u56 56),Z679,Z679⟩,⟨(R u37 Z1886 37),Z7013,(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R u101 Z2732 101),Z3835⟩,⟨⟨(R u91 Z973 91),Z5402,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2112,(R (R Z7318 u18 18) u82 82),Z2112,Z2112⟩,(R u57 Z2951 57),(R Z4300 u56 56)⟩,⟨⟨(R u91 Z1381 91),(R Z5773 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2366,(R (R Z7567 u21 21) u85 85),Z2366,Z2366⟩,(R (R Z3260 u123 123) u128 128),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4696 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1426 91),(R Z5853 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,(R (R Z7601 u21 21) u85 85),Z2420,Z2420⟩,Z3339⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z5037,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6918 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2626,Z3637⟩,⟨⟨(R u74 Z715 74),Z5249,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u101 Z1937 101),(R (R Z7084 u18 18) u82 82),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2802,(R Z4084 u36 36)⟩,⟨⟨(R Z1041 u82 82),Z5526,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2207,Z7375,Z2207,Z2207⟩,(R (R Z3100 u123 123) u128 128),Z4464⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4913,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1507,(R (R Z6734 u18 18) u82 82),Z1507,Z1507⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z7628 u21 21) u85 85),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3388⟩,⟨⟨(R u74 Z509 74),Z5081,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1787 u36 36),(R (R Z6956 u18 18) u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2674,Z3696⟩,⟨⟨Z764,Z5305,Z764,Z764⟩,⟨(R u101 Z1985 101),(R (R Z7105 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2853,Z4154⟩,⟨⟨Z1184,Z5633,Z1184,Z1184⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7504 u18 18) u82 82),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3143 121),Z4536⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4935,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1545,(R (R Z6803 u18 18) u82 82),Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z7733,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3508⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z5131,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1857,Z6979,Z1857,Z1857⟩,Z2694,Z3792⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5380 u36 36),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u72 Z2047 72),Z7159,(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R Z2910 u128 128),Z4246⟩,⟨⟨Z1245,(R (R Z5713 u36 36) u56 56),Z1245,Z1245⟩,⟨Z2339,(R (R Z7537 u18 18) u82 82),Z2339,Z2339⟩,(R Z3205 u128 128),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4996,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1591 91),Z6848,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2581,Z7791,Z2581,Z2581⟩,Z3572⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z5180,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u101 Z1891 101),Z7024,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2753,Z3861⟩,⟨⟨(R u91 Z982 91),Z5409,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z2128 44),(R (R Z7326 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2955 57),(R Z4344 u22 22)⟩,⟨⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5784 u36 36) u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2376,(R (R Z7572 u21 21) u85 85),Z2376,Z2376⟩,(R u64 Z3268 64),Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4658 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1398 27),Z5799,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,(R (R Z7583 u21 21) u85 85),Z2381,Z2381⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z323 u8 8),(R Z5014 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u64 Z1621 64),Z6874,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2592 u82 82),Z7835,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3579⟩,⟨⟨(R u80 Z701 80),Z5196,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 Z1896 101),Z7031,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2780,Z3879⟩,⟨⟨Z1008,(R (R Z5465 u22 22) u36 36),Z1008,Z1008⟩,⟨(R u74 Z2150 74),Z7337,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2976 121),Z4380⟩⟩,⟨⟨⟨Z35,(R Z4716 u56 56),Z35,Z35⟩,⟨(R (R Z1469 u21 21) u25 25),Z5866,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2429,(R (R Z7608 u21 21) u85 85),Z2429,Z2429⟩,Z3359⟩,⟨⟨(R u72 Z402 72),Z5045,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6924,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2641 u123 123),Z3647⟩,⟨⟨(R Z745 u16 16),(R Z5269 u36 36),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1957,(R (R Z7090 u18 18) u82 82),Z1957,Z1957⟩,(R Z2827 u56 56),Z4096⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5544 u36 36),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z7490 u18 18) u21 21) u82 82) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3106 57),Z4488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4919,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1526 u22 22),(R (R Z6765 u18 18) u82 82),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7652,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3451⟩,⟨⟨(R u27 Z522 27),(R Z5100 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1812,(R (R Z6963 u21 21) u85 85),Z1812,Z1812⟩,Z2679,Z3754⟩,⟨⟨(R u80 Z810 80),Z5333,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1997 101),Z7115,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2858,Z4180⟩,⟨⟨(R Z1198 u85 85),(R Z5665 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z7512 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u64 Z3160 64),Z4546⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4949,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1558 27),(R (R Z6809 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z7757,Z2547,Z2547⟩,Z3542⟩,⟨⟨Z621,Z5162,Z621,Z621⟩,⟨(R Z1868 u108 108),Z6999,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2700,Z3814⟩,⟨⟨(R u27 Z941 27),Z5388,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u72 Z2057 72),Z7167,(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z2933 121),(R Z4276 u36 36)⟩,⟨⟨(R (R (R Z1332 u10 10) u18 18) u25 25),(R Z5748 u56 56),(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R (R Z1332 u10 10) u18 18) u25 25)⟩,⟨(R Z2350 u38 38),(R (R Z7544 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3211,(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1402 27),(R Z5839 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,(R (R Z7591 u21 21) u85 85),Z2404,Z2404⟩,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5022,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u80 Z1644 80),Z6889,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2600,Z3603⟩,⟨⟨Z707,Z5228,Z707,Z707⟩,⟨(R u101 Z1902 101),Z7057,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2790,Z3891⟩,⟨⟨Z1025,(R (R Z5490 u22 22) u56 56),Z1025,Z1025⟩,⟨(R u74 Z2162 74),Z7349,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2980 121),Z4412⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4728,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6717 u18 18) u82 82),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2433,(R (R Z7619 u21 21) u85 85),Z2433,Z2433⟩,Z3376⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5054,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1755,(R (R (R (R Z6946 u18 18) u21 21) u82 82) u85 85),Z1755,Z1755⟩,Z2647,Z3665⟩,⟨⟨(R u80 Z753 80),Z5290,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1962 37),(R (R Z7097 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2834,Z4112⟩,⟨⟨Z1148,Z5572,Z1148,Z1148⟩,⟨(R u44 Z2229 44),(R (R (R (R Z7495 u18 18) u21 21) u82 82) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3117 57),Z4512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4925,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1535,(R (R (R (R Z6793 u18 18) u21 21) u82 82) u85 85),Z1535,Z1535⟩,⟨(R u80 Z2476 80),Z7657,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3460⟩,⟨⟨(R u91 Z548 91),(R Z5111 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1817,(R (R Z6968 u21 21) u85 85),Z1817,Z1817⟩,Z2685,Z3776⟩,⟨⟨(R u80 Z815 80),Z5349,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z2011,Z7133,Z2011,Z2011⟩,Z2891,Z4212⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5687,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2313 101),(R (R Z7526 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3178,(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4983,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1570 27),(R (R Z6814 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u18 18),Z7771,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3550⟩,⟨⟨Z668,Z5170,Z668,Z668⟩,⟨(R u37 Z1880 37),Z7006,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u37 Z2714 37),Z3824⟩,⟨⟨(R u27 Z954 27),(R Z5399 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2096 121),(R (R Z7311 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4296⟩,⟨⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5765 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2356,(R (R Z7558 u18 18) u82 82),Z2356,Z2356⟩,Z3257,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1423 91),(R Z5848 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7595 u21 21) u85 85),Z2414,Z2414⟩,Z3326⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5033,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6897,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2618 u59 59),Z3632⟩,⟨⟨(R u80 Z712 80),Z5242,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u101 Z1933 101),Z7066,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2797,Z4076⟩,⟨⟨(R Z1037 u82 82),Z5516,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u44 Z2172 44),Z7367,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3052,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4907,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1500,Z6722,Z1500,Z1500⟩,⟨Z2437,(R (R Z7624 u21 21) u85 85),Z2437,Z2437⟩,Z3384⟩,⟨⟨(R u74 Z506 74),Z5070,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1762,(R (R Z6951 u18 18) u82 82),Z1762,Z1762⟩,Z2662,Z3690⟩,⟨⟨(R u80 Z758 80),Z5296,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 Z1972 37),(R (R Z7102 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2841,Z4138⟩,⟨⟨Z1167,Z5589,Z1167,Z1167⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7499 u18 18) u21 21) u82 82) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3137 121),Z4524⟩⟩,⟨⟨⟨Z155,Z4931,Z155,Z155⟩,⟨Z1541,(R (R Z6798 u18 18) u82 82),Z1541,Z1541⟩,⟨(R u57 Z2499 57),Z7679,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3477⟩,⟨⟨Z560,Z5121,Z560,Z560⟩,⟨Z1850,Z6976,Z1850,Z1850⟩,Z2691,Z3786⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5375 u36 36),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7142,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R Z2907 u128 128),(R Z4240 u56 56)⟩,⟨⟨Z1236,Z5695,Z1236,Z1236⟩,⟨(R u101 Z2322 101),(R (R Z7533 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3201,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4992 u36 36),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1585 91),Z6826,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z7782,Z2573,Z2573⟩,Z3568⟩,⟨⟨Z680,Z5175,Z680,Z680⟩,⟨(R (R u37 Z1888 37) u38 38),Z7014,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u101 Z2734 101),Z3837⟩,⟨⟨(R u91 Z977 91),(R Z5404 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R (R Z7322 u21 21) u85 85),Z2117,Z2117⟩,(R u57 Z2952 57),Z4302⟩,⟨⟨(R u91 Z1387 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R (R Z7568 u21 21) u85 85),Z2367,Z2367⟩,(R (R Z3262 u123 123) u128 128),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,(R (R Z7602 u21 21) u85 85),Z2421,Z2421⟩,Z3341⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5039,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6919 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2627,Z3641⟩,⟨⟨(R u74 Z716 74),Z5251,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 Z1938 101),(R (R Z7085 u18 18) u82 82),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2803,Z4086⟩,⟨⟨Z1136,Z5527,Z1136,Z1136⟩,⟨(R (R Z2217 u108 108) u123 123),Z7388,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128),Z4468⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4914,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1510,(R (R Z6735 u21 21) u85 85),Z1510,Z1510⟩,⟨(R u64 Z2443 64),Z7644,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3390⟩,⟨⟨(R u74 Z510 74),Z5082,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1788 u36 36),(R (R Z6957 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2675,Z3729⟩,⟨⟨Z765,Z5310,Z765,Z765⟩,⟨(R u101 Z1986 101),Z7108,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2854,Z4162⟩,⟨⟨Z1194,Z5635,Z1194,Z1194⟩,⟨Z2276,(R (R Z7506 u18 18) u82 82),Z2276,Z2276⟩,(R u121 Z3144 121),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4939,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1546,(R (R Z6804 u18 18) u82 82),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z7742,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3512⟩,⟨⟨(R u74 Z593 74),Z5135,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1860,Z6980,Z1860,Z1860⟩,Z2695,Z3799⟩,⟨⟨(R u80 Z826 80),Z5382,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u72 Z2053 72),Z7161,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R Z2911 u128 128),Z4252⟩,⟨⟨(R u72 Z1247 72),(R Z5734 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2341,(R (R Z7540 u18 18) u82 82),Z2341,Z2341⟩,(R Z3206 u128 128),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4997,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1592 91),Z6858,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,Z7803,Z2584,Z2584⟩,Z3574⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5184,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u101 Z1892 101),Z7025,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3866⟩,⟨⟨Z985,(R Z5412 u56 56),Z985,Z985⟩,⟨(R u44 Z2129 44),(R (R Z7327 u21 21) u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2956 57),(R (R Z4354 u22 22) u56 56)⟩,⟨⟨Z1394,(R (R Z5785 u36 36) u56 56),Z1394,Z1394⟩,⟨Z2377,(R (R Z7573 u21 21) u85 85),Z2377,Z2377⟩,(R u64 Z3270 64),Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4660 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1399 27),(R Z5811 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z7585 u21 21) u85 85),Z2382,Z2382⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z324 u8 8),(R Z5018 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u64 Z1624 64),Z6878,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2593 u82 82),Z7837,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3589⟩,⟨⟨(R u74 Z702 74),Z5201,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u101 Z1898 101),(R (R Z7054 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2783,Z3881⟩,⟨⟨Z1009,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1009,Z1009⟩,⟨(R u74 Z2152 74),Z7340,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2977 121),(R Z4382 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4720 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1470 u25 25),(R Z5869 u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2430,(R (R Z7609 u21 21) u85 85),Z2430,Z2430⟩,Z3372⟩,⟨⟨Z406,Z5048,Z406,Z406⟩,⟨(R Z1737 u38 38),Z6928,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2642 u123 123),Z3651⟩,⟨⟨(R Z747 u16 16),(R Z5270 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 Z1959 37),(R (R Z7091 u18 18) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2829 u56 56),Z4104⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z5547 u36 36) u56 56),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2224 44),(R (R (R (R Z7491 u18 18) u21 21) u82 82) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3110 57),Z4502⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4921,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1527,(R (R Z6766 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2463,Z7654,Z2463,Z2463⟩,Z3452⟩,⟨⟨(R u27 Z529 27),Z5102,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1813,(R (R Z6965 u21 21) u85 85),Z1813,Z1813⟩,Z2680,Z3756⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5336 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1998 101),Z7116,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2886,Z4182⟩,⟨⟨Z1199,(R Z5669 u36 36),Z1199,Z1199⟩,⟨(R u101 Z2307 101),(R (R Z7522 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u64 Z3172 64),Z4548⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4962 u22 22) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1559 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,Z7759,Z2553,Z2553⟩,Z3545⟩,⟨⟨Z640,Z5165,Z640,Z640⟩,⟨(R Z1869 u108 108),Z7001,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨(R u27 Z945 27),Z5390,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2058,(R (R (R (R Z7307 u18 18) u21 21) u82 82) u85 85),Z2058,Z2058⟩,(R u121 Z2939 121),Z4278⟩,⟨⟨(R u74 Z1345 74),(R Z5749 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2351 u38 38),(R (R Z7552 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u64 Z3219 64),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1404 27),Z5841,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,(R (R Z7592 u21 21) u85 85),Z2406,Z2406⟩,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨(R u72 Z383 72),Z5026,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u80 Z1646 80),Z6892,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2604,Z3613⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z5235,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u101 Z1903 101),Z7063,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2792,Z4050⟩,⟨⟨Z1033,(R (R Z5503 u22 22) u56 56),Z1033,Z1033⟩,⟨(R u74 Z2163 74),Z7351,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2981 121),Z4416⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4732,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6718 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2434,(R (R Z7620 u21 21) u85 85),Z2434,Z2434⟩,Z3378⟩,⟨⟨(R u74 Z489 74),Z5060,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1759,(R (R Z6947 u18 18) u82 82),Z1759,Z1759⟩,Z2649,Z3666⟩,⟨⟨(R u80 Z754 80),Z5292,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1969 37),(R (R Z7098 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2837,Z4116⟩,⟨⟨Z1154,Z5578,Z1154,Z1154⟩,⟨(R u44 Z2230 44),(R (R (R (R Z7496 u18 18) u21 21) u82 82) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3123 57),(R Z4514 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4928,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1537,(R (R Z6794 u18 18) u82 82),Z1537,Z1537⟩,⟨(R (R Z2482 u108 108) u128 128),Z7673,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3462⟩,⟨⟨(R u91 Z554 91),Z5112,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1845,(R (R Z6969 u21 21) u85 85),Z1845,Z1845⟩,Z2686,Z3780⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5356,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7137,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2892,(R Z4216 u36 36)⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5688,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2316 101),(R (R Z7528 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3183,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4984,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1572 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2566 u18 18),Z7772,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3563⟩,⟨⟨Z669,Z5172,Z669,Z669⟩,⟨(R u37 Z1881 37),Z7010,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2722 u21 21),Z3830⟩,⟨⟨(R u91 Z967 91),Z5400,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2102 121),(R (R Z7312 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2946,(R Z4297 u56 56)⟩,⟨⟨(R u91 Z1379 91),(R Z5771 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R (R Z7559 u18 18) u82 82),Z2361,Z2361⟩,(R (R Z3258 u123 123) u128 128),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4680 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1424 91),(R Z5849 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R (R Z7597 u21 21) u85 85),Z2415,Z2415⟩,Z3327⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5034,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6898,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2621,Z3633⟩,⟨⟨(R u80 Z713 80),Z5244,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 Z1934 101),(R (R (R (R Z7082 u18 18) u21 21) u82 82) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2800,Z4080⟩,⟨⟨(R Z1038 u82 82),Z5523,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u44 Z2175 44),Z7371,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u64 (R u44 Z3069 44) 64),Z4458⟩⟩,⟨⟨⟨Z88,Z4908,Z88,Z88⟩,⟨Z1501,Z6723,Z1501,Z1501⟩,⟨(R u64 Z2438 64),(R (R Z7625 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3385⟩,⟨⟨(R u74 Z507 74),Z5075,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1763,(R (R Z6953 u18 18) u82 82),Z1763,Z1763⟩,(R (R Z2672 u36 36) u56 56),Z3691⟩,⟨⟨(R u80 Z759 80),Z5300,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u37 Z1973 37),(R (R Z7103 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2845,Z4148⟩,⟨⟨Z1168,Z5591,Z1168,Z1168⟩,⟨(R u44 Z2239 44),(R (R Z7502 u18 18) u82 82),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121),Z4526⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4932,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1542,(R (R Z6800 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z7680,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3479⟩,⟨⟨Z565,Z5122,Z565,Z565⟩,⟨Z1854,Z6977,Z1854,Z1854⟩,Z2692,Z3787⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5378 u36 36) u56 56),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7146,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2908,Z4242⟩,⟨⟨(R u72 Z1239 72),Z5699,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2325,(R (R Z7534 u18 18) u82 82),Z2325,Z2325⟩,Z3202,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4994,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1586 91),Z6829,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2578,Z7784,Z2578,Z2578⟩,Z3569⟩,⟨⟨Z681,Z5176,Z681,Z681⟩,⟨(R u101 Z1889 101),Z7022,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u101 Z2738 101),Z3839⟩,⟨⟨(R u91 Z979 91),Z5406,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2119 44),(R (R Z7323 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2953 57),Z4304⟩,⟨⟨(R u91 Z1388 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R (R Z7569 u21 21) u85 85),Z2368,Z2368⟩,(R u64 Z3265 64),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1429 91),(R Z5857 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R (R Z7603 u21 21) u85 85),Z2424,Z2424⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z5040,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,Z2630,Z3642⟩,⟨⟨Z717,Z5252,Z717,Z717⟩,⟨(R u101 Z1939 101),(R (R Z7086 u18 18) u82 82),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2805,Z4088⟩,⟨⟨Z1137,Z5529,Z1137,Z1137⟩,⟨(R (R Z2219 u108 108) u123 123),Z7390,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123),Z4472⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4916,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1513,Z6736,Z1513,Z1513⟩,⟨(R u44 Z2446 44),Z7647,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3433⟩,⟨⟨(R u74 Z511 74),(R Z5084 u56 56),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1791,(R (R Z6959 u21 21) u85 85),Z1791,Z1791⟩,Z2676,Z3743⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5323 u22 22) u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1987 101),Z7109,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2855,Z4170⟩,⟨⟨(R Z1195 u85 85),Z5636,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7507 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3149 121),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4940,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1549,(R (R Z6806 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2537,Z7743,Z2537,Z2537⟩,Z3515⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z5141,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R Z1865 u108 108),Z6992,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2696,Z3805⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),Z5383,(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨Z2054,Z7163,Z2054,Z2054⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4254 u22 22)⟩,⟨⟨(R (R Z1329 u18 18) u25 25),Z5735,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2342,(R (R Z7541 u18 18) u82 82),Z2342,Z2342⟩,(R Z3207 u128 128),(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z298,Z4999,Z298,Z298⟩,⟨(R u91 Z1597 91),Z6860,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2589 u82 82),Z7806,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3575⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5185,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u101 Z1893 101),Z7027,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3868⟩,⟨⟨Z989,(R Z5414 u56 56),Z989,Z989⟩,⟨(R u44 Z2131 44),(R (R Z7328 u21 21) u85 85),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2973 121),(R Z4360 u22 22)⟩,⟨⟨(R u27 Z1395 27),Z5789,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,(R (R Z7576 u21 21) u85 85),Z2378,Z2378⟩,(R u64 Z3271 64),Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4662,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1400 27),Z5820,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,(R (R Z7588 u21 21) u85 85),Z2389,Z2389⟩,(R u64 Z3283 64)⟩,⟨⟨Z352,(R Z5019 u36 36),Z352,Z352⟩,⟨(R Z1627 u16 16),(R (R Z6887 u18 18) u82 82),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2594,Z3593⟩,⟨⟨(R u74 Z703 74),Z5205,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u101 Z1899 101),(R (R Z7055 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2784,Z3883⟩,⟨⟨(R Z1011 u18 18),(R (R Z5470 u22 22) u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2160,Z7341,Z2160,Z2160⟩,(R u121 Z2978 121),(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1476,(R Z5870 u56 56),Z1476,Z1476⟩,⟨Z2431,(R (R Z7610 u21 21) u85 85),Z2431,Z2431⟩,Z3373⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5049,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1752,Z6929,Z1752,Z1752⟩,(R Z2644 u123 123),Z3661⟩,⟨⟨(R Z749 u16 16),(R Z5274 u36 36),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1960 37),(R (R Z7092 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2830 u56 56),(R Z4108 u56 56)⟩,⟨⟨(R Z1145 u85 85),Z5567,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2226 44),(R (R (R (R Z7492 u18 18) u21 21) u82 82) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3111 57),Z4504⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4923,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1528,Z6771,Z1528,Z1528⟩,⟨(R u80 Z2465 80),Z7655,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3454⟩,⟨⟨(R u27 Z531 27),Z5107,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1814,(R (R Z6966 u21 21) u85 85),Z1814,Z1814⟩,Z2681,Z3763⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5337,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1999 101),Z7129,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2888,Z4184⟩,⟨⟨Z1201,Z5675,Z1201,Z1201⟩,⟨(R u101 Z2310 101),(R (R Z7523 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u64 Z3173 64),Z4552⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4967,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1564 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2555,Z7761,Z2555,Z2555⟩,Z3546⟩,⟨⟨Z665,Z5166,Z665,Z665⟩,⟨(R Z1870 u108 108),Z7003,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u37 Z2708 37),Z3817⟩,⟨⟨(R u27 Z947 27),Z5394,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u57 Z2067 57),(R (R Z7308 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2940 121),Z4286⟩,⟨⟨(R u74 Z1352 74),(R Z5758 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2353 u38 38),(R (R Z7554 u18 18) u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3237 u59 59),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4667,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1421 91),Z5844,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2407,(R (R Z7593 u21 21) u85 85),Z2407,Z2407⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5029,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1654 u128 128),Z6893,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2606,Z3615⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5240,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u101 Z1904 101),Z7064,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2794,Z4070⟩,⟨⟨Z1035,(R (R Z5504 u22 22) u56 56),Z1035,Z1035⟩,⟨(R Z2164 u108 108),Z7354,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2982 121),Z4428⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4904,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1496 u89 89),Z6719,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2435,(R (R Z7621 u21 21) u85 85),Z2435,Z2435⟩,Z3380⟩,⟨⟨(R u74 Z501 74),Z5065,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1760,(R (R Z6949 u18 18) u82 82),Z1760,Z1760⟩,Z2651,Z3670⟩,⟨⟨(R u80 Z755 80),Z5293,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 Z1970 37),(R (R Z7099 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2839,Z4122⟩,⟨⟨Z1156,Z5579,Z1156,Z1156⟩,⟨(R u44 Z2233 44),(R (R (R (R Z7497 u18 18) u21 21) u82 82) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z139,Z4929,Z139,Z139⟩,⟨Z1539,(R (R Z6796 u18 18) u82 82),Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z7674,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3463⟩,⟨⟨(R u91 Z557 91),Z5119,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1847,Z6972,Z1847,Z1847⟩,Z2687,Z3783⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5358,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7139,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2897,Z4226⟩,⟨⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5690,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2317 101),(R (R Z7529 u18 18) u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192,(R Z4562 u36 36)⟩⟩,⟨⟨⟨Z247,Z4986,Z247,Z247⟩,⟨(R u91 Z1580 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2568,Z7773,Z2568,Z2568⟩,Z3564⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u37 Z1885 37),Z7011,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2729 101),Z3833⟩,⟨⟨(R u91 Z971 91),Z5401,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2106 121),(R (R Z7317 u18 18) u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57),(R Z4299 u56 56)⟩,⟨⟨(R u91 Z1380 91),(R Z5772 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R (R Z7564 u18 18) u82 82),Z2362,Z2362⟩,(R (R Z3259 u123 123) u128 128),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1425 91),Z5850,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R Z7599 u21 21) u85 85),Z2418,Z2418⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5036,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6899,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2623,Z3635⟩,⟨⟨(R u74 Z714 74),Z5245,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u101 Z1936 101),(R (R Z7083 u18 18) u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2801,(R Z4082 u36 36)⟩,⟨⟨Z1040,Z5525,Z1040,Z1040⟩,⟨(R u44 Z2179 44),Z7374,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128),Z4460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4912,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1506,Z6728,Z1506,Z1506⟩,⟨(R u44 Z2440 44),(R (R Z7627 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3386⟩,⟨⟨(R u74 Z508 74),Z5079,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1765,(R (R Z6954 u18 18) u82 82),Z1765,Z1765⟩,(R (R Z2673 u36 36) u56 56),Z3694⟩,⟨⟨(R u80 Z760 80),Z5304,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 Z1974 37),(R (R Z7104 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2850,(R Z4152 u36 36)⟩,⟨⟨(R Z1170 u21 21),Z5595,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2242 44),(R (R Z7503 u18 18) u82 82),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3142 121),Z4528⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4934,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1544,(R (R Z6801 u18 18) u82 82),Z1544,Z1544⟩,⟨(R u121 Z2523 121),Z7699,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3483⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5124,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1856,Z6978,Z1856,Z1856⟩,Z2693,Z3789⟩,⟨⟨(R u80 Z822 80),(R Z5379 u36 36),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7158,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2909 u128 128),Z4244⟩,⟨⟨Z1242,Z5705,Z1242,Z1242⟩,⟨Z2329,(R (R Z7536 u18 18) u82 82),Z2329,Z2329⟩,Z3204,(R (R Z4574 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4995,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1590 91),Z6846,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2579,Z7789,Z2579,Z2579⟩,Z3570⟩,⟨⟨Z691,Z5178,Z691,Z691⟩,⟨(R u101 Z1890 101),Z7023,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u101 Z2740 101),Z3854⟩,⟨⟨(R u91 Z980 91),(R Z5408 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2122,(R (R Z7324 u21 21) u85 85),Z2122,Z2122⟩,(R u57 Z2954 57),Z4308⟩,⟨⟨(R u91 Z1390 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R Z7570 u21 21) u85 85),Z2374,Z2374⟩,(R u64 Z3267 64),(R Z4636 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4710 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1430 91),Z5860,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2425,(R (R Z7606 u21 21) u85 85),Z2425,Z2425⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5042,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6922,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2632,Z3644⟩,⟨⟨Z724,Z5253,Z724,Z724⟩,⟨(R u101 Z1940 101),(R (R Z7087 u18 18) u82 82),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2806,Z4092⟩,⟨⟨Z1141,(R Z5532 u36 36),Z1141,Z1141⟩,⟨(R (R Z2220 u108 108) u123 123),Z7392,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4917 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1516,Z6742,Z1516,Z1516⟩,⟨(R u64 (R u44 Z2447 44) 64),Z7649,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3437⟩,⟨⟨Z512,Z5085,Z512,Z512⟩,⟨Z1797,(R (R Z6961 u21 21) u85 85),Z1797,Z1797⟩,Z2677,Z3746⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5327,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1995 101),Z7113,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2856,Z4172⟩,⟨⟨(R Z1196 u85 85),Z5644,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2285 37),(R (R Z7509 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3155,Z4542⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4945,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1551,(R (R Z6807 u21 21) u85 85),Z1551,Z1551⟩,⟨Z2541,Z7746,Z2541,Z2541⟩,Z3536⟩,⟨⟨(R u80 (R u74 Z603 74) 80),(R Z5144 u56 56),(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R Z1866 u108 108),Z6996,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2697,Z3810⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R Z5386 u56 56),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u72 Z2055 72),Z7164,(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2931 121),Z4272⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R Z5739 u56 56),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2345,(R (R Z7542 u18 18) u82 82),Z2345,Z2345⟩,(R Z3208 u128 128),(R Z4582 u36 36)⟩⟩,⟨⟨⟨Z300,Z5000,Z300,Z300⟩,⟨(R u91 Z1598 91),Z6869,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u82 82),Z7808,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3577⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R Z5187 u56 56),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u101 Z1894 101),Z7028,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z2778 u22 22) u38 38),Z3873⟩,⟨⟨Z995,(R (R Z5427 u22 22) u56 56),Z995,Z995⟩,⟨Z2134,Z7333,Z2134,Z2134⟩,(R u121 Z2974 121),(R Z4368 u22 22)⟩,⟨⟨(R u27 Z1396 27),(R Z5792 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R (R Z7579 u21 21) u85 85),Z2379,Z2379⟩,(R u64 Z3274 64),Z4652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20685 ok20685)
