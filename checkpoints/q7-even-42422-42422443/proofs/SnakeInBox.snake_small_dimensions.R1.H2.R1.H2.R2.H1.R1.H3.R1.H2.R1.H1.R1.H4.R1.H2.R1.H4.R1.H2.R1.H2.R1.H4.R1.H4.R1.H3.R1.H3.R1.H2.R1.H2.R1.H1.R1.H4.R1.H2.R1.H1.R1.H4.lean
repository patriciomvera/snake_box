import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34620 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 1324080283297005574) (lf 8043744281021662281772) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124497688531386380) (lf 12617277454) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 6789122479731647971354) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 1026915282100977708) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 9371954894725486215220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610110881991) (lf 1022424878559035428) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443580601) (lf 140750106181670) (lf 16443580601) (lf 16443580601))) (node (node (lf 83418980840614172431630340) (lf 123154228576332) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 1008923970718318668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827035) (lf 1044959921273897028) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 140752388063326) (lf 3178761) (lf 3178761))) (node (node (lf 10805747853) (lf 1080987063388209159) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 9298185951520720978006) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 140748628738062) (lf 61029808136231) (lf 61029808136231)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 8486529189186280128556) (lf 3825541157) (lf 3825541157)) (node (lf 12396644407632368042000) (lf 124807187431444) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314385) (lf 1153011675298037792) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9887797105876965343236) (lf 98961684070407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 1080966172667117626) (lf 7583703057) (lf 7583703057)) (node (lf 53332287332425) (lf 1022418282294476848) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 140750106263600) (lf 2072827) (lf 2072827))) (node (node (lf 14429642899) (lf 119855693643860) (lf 14429642899) (lf 14429642899)) (node (lf 1515701) (lf 1035953265466703948) (lf 1515701) (lf 1515701)) (node (lf 141302345490653) (lf 1044959922616074328) (lf 141302345490653) (lf 141302345490653)) (node (lf 3293455) (lf 999920076709412932) (lf 3293455) (lf 3293455))) (node (node (lf 10805797015) (lf 1144039658134208519) (lf 10805797015) (lf 10805797015)) (node (lf 1630279) (lf 9371972930014716657754) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 140752387293198) (lf 62129454227497) (lf 62129454227497)) (lf 3440961))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9297996781644673400884) (lf 3959791659) (lf 3959791659)) (node (lf 6107586579) (lf 1022439171270885398) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 990899680899006496) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 9298122885732774887482) (lf 1482931) (lf 1482931)) (node (lf 12765696389844702937114) (lf 1022431476971077688) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345000124) (lf 140750106329144) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877015) (lf 139647037456468) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486450842) (lf 1008926169741606996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9445746397716005191840) (lf 1153003977374351372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244315)) (node (node (lf 1843361) (lf 1144052852273938439) (lf 1843361) (lf 1843361)) (node (lf 7047028807) (lf 9372081019704308629600) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 7674674278363839266836) (lf 892971) (lf 892971)) (lf 3342663))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 8043744285419708792884) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48934106587207) (lf 124807187529760) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1153018272636338212) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 1008908580172857402) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741415444) (lf 9371972912422530613306) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1826911) (lf 15235514556) (lf 1826911) (lf 1826911)) (node (lf 17249067233) (lf 14765490238) (lf 17249067233) (lf 17249067233))) (node (node (lf 12550627475) (lf 1035947769988956250) (lf 12550627475) (lf 12550627475)) (node (lf 4228325409) (lf 1135039055815114836) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 990899679556829196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)) (node (node (lf 88253503491431971867082756) (lf 94563637755948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 1022418279878557708) (lf 15638143177) (lf 15638143177)) (node (lf 1126029664382959786) (lf 1153009475603660822) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 1384615) (lf 8855401020266358947884) (lf 1384615) (lf 1384615)) (node (lf 14966989003) (lf 124808529051662) (lf 14966989003) (lf 14966989003)) (node (lf 8523751535) (lf 990888685379911706) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033271307) (lf 1135001673023848492) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488437388) (lf 8855473082258443518004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609976631447) (lf 1044959919126413348) (lf 122609976631447) (lf 122609976631447)) (node (lf 17248755897) (lf 846777896827027504) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147957909) (lf 126452763508812) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 1135024762163740748) (lf 12416508055) (lf 12416508055)) (node (lf 17114587351) (lf 124809335324742) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 140751447654462) (lf 3293449) (lf 3293449))) (node (node (lf 14832377997) (lf 1135030259721961479) (lf 14832377997) (lf 14832377997)) (node (lf 55530505183301) (lf 9371981935014948159574) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 140749299908622) (lf 128108608413863) (lf 128108608413863)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 8855473077860397006892) (lf 7046897705) (lf 7046897705)) (node (lf 16174948553) (lf 124809334915092) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597586640) (lf 1153018272367902752) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11610988683) (lf 1008905281503756340) (lf 11610988683) (lf 11610988683)) (node (lf 16174686381) (lf 981886979388637242) (lf 16174686381) (lf 16174686381)) (node (lf 12691792317210304249880) (lf 124806381420592) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072701) (lf 990899681972748336) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 123154362794068) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 1080990361923141708) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 138003609256030) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 8560226107782356140102) (lf 3227925) (lf 3227925))) (node (node (lf 10738679958) (lf 1135033558861054054) (lf 10738679958) (lf 10738679958)) (node (lf 98531217821732469624815622) (lf 9298239996915272777818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 1153003977911222292) (lf 132506789404901) (lf 132506789404901)) (lf 3490115))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 1008905279020564532) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1022418280818081818) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1153035864554209312) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 1144013269854748679) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 8486484160886587736122) (lf 1532083) (lf 1532083)) (node (lf 121510733439179) (lf 140752723574840) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902529118) (lf 990906279579484216) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942553) (lf 1026938371710943318) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1135026961187029076) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 87650737709102135901454371) (lf 8043591158634331406380) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973352521) (lf 9298240002412830916708) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 936852086518841364) (lf 811051) (lf 811051)) (lf 3490125))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 9298122882434240004148) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 1022435873407041568) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 140750106165284) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 9298239979323086733370) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364451415) (lf 17181409379) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224686305) (lf 120959433932868) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12550627467) (lf 1135026961187028997) (lf 12550627467) (lf 12550627467)) (node (lf 175926021652512) (lf 8412697199984778100822) (lf 175926021652512) (lf 175926021652512)) (node (lf 134705812644005) (lf 1153040261258608652) (lf 134705812644005) (lf 134705812644005)) (lf 3375405)) (node (node (lf 125905692565667) (lf 1026915279751970860) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521091) (lf 1022431474018287628) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 990893083158052886) (lf 7584194637) (lf 7584194637)) (lf 3227993)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 8412697176895033917484) (lf 15503515811) (lf 15503515811)) (node (lf 14899871946) (lf 127558583386126) (lf 14899871946) (lf 14899871946)) (node (lf 62129454063665) (lf 1153029267081691162) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 1144008871808172039) (lf 10403029131) (lf 10403029131)) (node (lf 1441962) (lf 9372026952319524274228) (lf 1441962) (lf 1441962)) (node (lf 999917878962176150) (lf 124807187578918) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140753864687800) (lf 103365904678960) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10256777027746147745798) (lf 138546787221511) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101167016493206) (lf 1035947767908483148) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332690018337) (lf 1022435876628267088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 140752387293246) (lf 3244301) (lf 3244301))) (node (node (lf 14832607381) (lf 1144037459110920199) (lf 14832607381) (lf 14832607381)) (node (lf 97926681079912863791333380) (lf 8412724223781565628506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008761233574) (lf 14765490190) (lf 127008761233574) (lf 127008761233574)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 9372026947921477763116) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353737) (lf 1022405086409916438) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011328954544) (lf 103364830937120) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 148435143614470) (lf 1026919677798285319) (lf 148435143614470) (lf 148435143614470)) (node (lf 132503030833297) (lf 1080966172667183162) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384921) (lf 124809335144496) (lf 14564384921) (lf 14564384921)) (node (lf 208915598884972) (lf 999920075367235632) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3825410069) (lf 131948912214021) (lf 3825410069) (lf 3825410069)) (node (lf 34638576050203) (lf 1144046255204073548) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345474265) (lf 17181925596) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 1153040265822011472) (lf 3162391) (lf 3162391))) (node (node (lf 14899478678) (lf 1144040758250029158) (lf 14899478678) (lf 14899478678)) (node (lf 15503777987) (lf 8855464099248444571744) (lf 15503777987) (lf 15503777987)) (node (lf 16175145189) (lf 7674566191972782178324) (lf 16175145189) (lf 16175145189)) (lf 3260741))) (node (node (node (lf 204807) (lf 3375485) (lf 204807) (lf 204807)) (node (lf 1532075) (lf 1144013269854945332) (lf 1532075) (lf 1532075)) (node (lf 46734814781461) (lf 1022431474957811738) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 140752253616160) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 102259682131975) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8412724206189379584058) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 107764756799556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 1044956072177893432) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738707987) (lf 1080981567239487574) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 1080987063388209236) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 846773496364531724) (lf 811043) (lf 811043)) (lf 3424547)) (node (node (lf 12013854883) (lf 9371756731943835041836) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 9372026979807314968678) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 990899680093700116) (lf 2056429) (lf 2056429)) (lf 3244369))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 140752723378208) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1153030367264423972) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 1144016568860000314) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 119852807913548) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321431) (lf 16846127166) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 120960239239248) (lf 3187075) (lf 3187075))) (node (node (lf 12684894363) (lf 1144034161046044762) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 9371927891819419615318) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 140747420631054) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506477)) (node (node (lf 125906229469349) (lf 1144008871808434220) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 140754333827084) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 990900779739562006) (lf 7315693613) (lf 7315693613)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 8412724198492798189612) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418185) (lf 1022408384810631188) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 1044956070164627482) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 909820593553113227) (lf 98964972601396) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 3288703017) (lf 981886979388571706) (lf 3288703017) (lf 3288703017)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 972880885416919088) (lf 1024123) (lf 1024123))) (node (node (lf 1253527) (lf 139646433067015) (lf 1253527) (lf 1253527)) (node (lf 3825639465) (lf 1035951066443415628) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457315872) (lf 140752723771472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 990906280384790596) (lf 3162383) (lf 3162383))) (node (node (lf 990895282853200020) (lf 1080989263820882020) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026930679425286276) (lf 9371954915616207143002) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498665) (lf 140750776483854) (lf 57731273498665) (lf 57731273498665)) (lf 3522875))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 7896044232040197341236) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 1022424877619511318) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1044938478381236256) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 1035926879402246196) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 8265105217603160948794) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 103366441852984) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 103366441549880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5973155865) (lf 138547391594580) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 1026938369496236116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345441489) (lf 140746883710988) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293463) (lf 140752254074968) (lf 3293463) (lf 3293463))) (node (node (lf 6509830161) (lf 1144046255204073479) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 9298194964217533874272) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 1153011674492731412) (lf 16175145129) (lf 16175145129)) (lf 3211591))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 1026919677798547508) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 1022407286104293408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1126034062429536434) (lf 7231916400593078714404) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1204243) (lf 963872583899070522) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9371954898024021098554) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305051) (lf 124808529936464) (lf 15101305051) (lf 15101305051)) (node (lf 17249067261) (lf 107764756545598) (lf 17249067261) (lf 17249067261))) (node (node (lf 1269907) (lf 1144031962157006934) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 1080989262411497556) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 103363488759820) (lf 1859747) (lf 1859747)) (lf 3227941)) (node (node (lf 29140078370853) (lf 8412553061706957799468) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 124803965108236) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1153040261795479572) (lf 1859755) (lf 1859755)) (lf 3424597))) (node (node (node (lf 1384601) (lf 981879285692973100) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 8412724202890844700724) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511405016791359471638) (lf 1022418281489170468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248985321) (lf 140752253648932) (lf 17248985321) (lf 17248985321))) (node (node (lf 46732801122323) (lf 5637767175) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322458773) (lf 131948912214092) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070935) (lf 1022425980218163268) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 140751985410136) (lf 3416479) (lf 3416479))) (node (node (lf 14832328853) (lf 1026943869403299936) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 9298167937122211463254) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 103364830691342) (lf 61029942616103) (lf 61029942616103)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 1026915279752036396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 124805575901198) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177957) (lf 999920073622405142) (lf 16175177957) (lf 16175177957)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 10847144904496058220550) (lf 8265105209906579554348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 15235252238) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 1153009475872096282) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739467) (lf 1035922481221517356) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 8855464075059188760628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 1022431475628900388) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443449529) (lf 1153029267886997542) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981059645284720644) (lf 123151745384455) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 1026938369496236108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587355) (lf 140752723673156) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 140753059151976) (lf 3211529) (lf 3211529))) (node (node (lf 12684894357) (lf 1080987064931844192) (lf 12684894357) (lf 12684894357)) (node (lf 55530505150531) (lf 9371972927815693402198) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 103365904564238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 8855464070661142249516) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226405969936) (lf 1022424877485293588) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314353) (lf 846773497706709024) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 81000834017446539126980612) (lf 98965106884660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 1135009369000869946) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103971162662587912732344344) (lf 103365904982064) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 120958090723376) (lf 2089211) (lf 2089211))) (node (node (lf 14429642899) (lf 119852807913479) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 1080989262411497548) (lf 1515689) (lf 1515689)) (node (lf 123710025212065) (lf 140752723837016) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 140752253911108) (lf 3326223) (lf 3326223))) (node (node (lf 14966595739) (lf 1144039658738401380) (lf 14966595739) (lf 14966595739)) (node (lf 56630687883331) (lf 8855473103149164445786) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282128667113555558440) (lf 140753058463758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 98961684267060) (lf 3959775267) (lf 3959775267)) (node (lf 14698602707) (lf 140752723296278) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1153029267484344352) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 9371909862027747311674) (lf 12550840499) (lf 12550840499)) (node (lf 12765696388194831515674) (lf 1022435875017654328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513899808129212) (lf 120958627594296) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416393365) (lf 981902375437156438) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486385306) (lf 1026940568519524436) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9445746397716005126304) (lf 1153006176397639692) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277083)) (node (node (lf 15100813457) (lf 1144052852877934716) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 8855473108646722584676) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 990893083023835156) (lf 909411) (lf 909411)) (lf 3375437))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 8265105214304626065460) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106587159) (lf 124805307678752) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 990893084097576996) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 8855473085556978401338) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690034775) (lf 122058407960670) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358904033) (lf 122058407919678) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 4228259873) (lf 1144046255204073556) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 1153029266142167052) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 963864884029259820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 103363489062924) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153011674626949142) (lf 1941613) (lf 1941613)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 9298122878036193493036) (lf 15503532199) (lf 15503532199)) (node (lf 14966988999) (lf 124809065988110) (lf 14966988999) (lf 14966988999)) (node (lf 8523735143) (lf 1153018271965249562) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 1135001673158066220) (lf 1812062219) (lf 1812062219)) (node (lf 11879669927) (lf 9298194940028278063156) (lf 11879669927) (lf 11879669927)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 990893084902883376) (lf 15638143161) (lf 15638143161))) (node (node (lf 810731505810817156) (lf 131950321729612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 1144031961552699468) (lf 12013854871) (lf 12013854871)) (node (lf 2089183) (lf 1022439174492110918) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 120960775290942) (lf 3326217) (lf 3326217))) (node (node (lf 14832607393) (lf 1135030260460388448) (lf 14832607393) (lf 14832607393)) (node (lf 55531042054213) (lf 9298239994716249522262) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558852821190) (lf 140749836845070) (lf 127558852821190) (lf 127558852821190)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9298194935630231552044) (lf 11342766245) (lf 11342766245)) (node (lf 16175079633) (lf 1044959918052671508) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011597586608) (lf 846777895753285664) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11611021453) (lf 1008905279020367879) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 1008908577555513402) (lf 16174686377) (lf 16174686377)) (node (lf 15101272279) (lf 1022424879364341808) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756268) (lf 1153029268558086192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 125353251864660) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 1135033558256894028) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 127558584336488) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277077) (lf 1153040265150922822) (lf 3277077) (lf 3277077))) (node (node (lf 122056529363094) (lf 1135033558256893959) (lf 122056529363094) (lf 122056529363094)) (node (lf 12027736550504451858438) (lf 9372026973210245202010) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257893) (lf 6493974571253223391252) (lf 15638257893) (lf 15638257893)) (lf 3178821))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 1035926877187440692) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 103364428587034) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 990910676015448096) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1144013270459334708) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 8855419042361449857082) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 140754334187576) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529086) (lf 8191291218610912624696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 1026938371845161046) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1144034160575987796) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 990879888347234316) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 11208532131) (lf 8264952087519248678956) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 9372026978707803340900) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 972880883537870868) (lf 614443) (lf 614443)) (lf 3539277))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 9371909858729212428340) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 124809335013408) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 7674728330355460833316) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 1135009369605242938) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 9372026955618059157562) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576329145255452758) (lf 17181728956) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17248952545) (lf 140750643232836) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 1135026961791287386) (lf 14698111115) (lf 14698111115)) (node (lf 175926021586976) (lf 8486484176279750525014) (lf 175926021586976) (lf 175926021586976)) (node (lf 128108474179749) (lf 140752253452300) (lf 128108474179749) (lf 128108474179749)) (lf 3391789)) (node (node (lf 125906229436579) (lf 1035922479140929580) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521035) (lf 1022435872064864268) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 103364159848470) (lf 7584194605) (lf 7584194605)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1892519) (lf 8855419034664868462636) (lf 1892519) (lf 1892519)) (node (lf 14899871942) (lf 17181728782) (lf 14899871942) (lf 14899871942)) (node (lf 13577312605488510992464) (lf 990906277566218266) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476770955) (lf 1144008872412823596) (lf 11476770955) (lf 11476770955)) (node (lf 1441958) (lf 9372080995515052818484) (lf 1441958) (lf 1441958)) (node (lf 972895731106496662) (lf 1022424878693253158) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 134155989614776) (lf 882808892869345328) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1252047977019793414) (lf 138547525812300) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12349390998) (lf 1080983764853276748) (lf 12349390998) (lf 12349390998)) (node (lf 53332689952801) (lf 124809335406672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685))) (node (node (lf 14832607373) (lf 1144037459715145824) (lf 14832607373) (lf 14832607373)) (node (lf 97926681115941660810297348) (lf 8486511200076538052698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 122058407919630) (lf 1908841) (lf 1908841)) (lf 3440955))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9372080991117006307372) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353681) (lf 1022408384944848918) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 936852087324147744) (lf 974965) (lf 974965))) (node (node (lf 148435076464646) (lf 1026919680147488820) (lf 148435076464646) (lf 148435076464646)) (node (lf 1080961228892078224) (lf 1135009369000935482) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 1044959919931719728) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 1044956071641022512) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 131950321729620) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 1144052852273938508) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890961569) (lf 140752723886174) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 140752254009424) (lf 3211543) (lf 3211543))) (node (node (lf 14899429526) (lf 1135039056419192944) (lf 14899429526) (lf 14899429526)) (node (lf 127008023044291) (lf 9298185957018279116896) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 990879888884105236) (lf 15638241481) (lf 15638241481)) (lf 3293509))) (node (node (node (lf 204805) (lf 3391869) (lf 204805) (lf 204805)) (node (lf 1400971) (lf 963869282075836468) (lf 1400971) (lf 1400971)) (node (lf 48933972254741) (lf 1022435873004388378) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 1153043561135718432) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 102263641702458) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 8486511182484352008250) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 124807724630084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754603163870) (lf 140752253812792) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 50031738707979) (lf 1080981565829988359) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 1135030259721961556) (lf 12685058221) (lf 12685058221)) (node (lf 1876195) (lf 7674638245168773726220) (lf 1876195) (lf 1876195)) (lf 3457315)) (node (node (lf 8338730055520019054755) (lf 837764093791649836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 9372081023002843512934) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1153029266679037972) (lf 1941707) (lf 1941707)) (lf 3260753))) (node (node (node (lf 1253521) (lf 94566926090284) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 8855419039062914973748) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 140754333990944) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 1153035864822644772) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1144016568389681159) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 123151745450060) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101321431) (lf 127558583386174) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 140751448539216) (lf 3195139) (lf 3195139))) (node (node (lf 14832378011) (lf 1144034161180262490) (lf 14832378011) (lf 14832378011)) (node (lf 97322144410151951708749891) (lf 8412724221582542372950) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 140747554865166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)) (node (node (lf 125906229502117) (lf 963864884029325356) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 124804502028302) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1153030366324899862) (lf 8389501005) (lf 8389501005)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 8855446056262632734764) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 1022413882368851988) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 140752253567002) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1155085) (lf 98961147199495) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1008908577555447866) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 1044959919260631078) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 120958896963632) (lf 1040507) (lf 1040507))) (node (node (lf 14429659287) (lf 139647037456460) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1080987063388209228) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401054597152) (lf 140754334384208) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))) (node (node (lf 990895282853200012) (lf 1135032459349426276) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026930679425286276) (lf 8486529214475047567450) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 140751447654414) (lf 62129454243913) (lf 62129454243913)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3539313) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 8043618184630142189620) (lf 15637815465) (lf 15637815465)) (node (lf 6107603027) (lf 1022425977131155478) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 140750106132512) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 1080962874132037637) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 8412679170193105797178) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 124807187726392) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304224522429) (lf 936852088934760504) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268893333) (lf 139646433132549) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 1080981565829988436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 1153043564893814872) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455625232) (lf 1144046255808168048) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 9371981940512506298464) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 6789194534027151147028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227975))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 1080962874132299828) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 1022413883174158368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 7969786163542802956324) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 981886982274367546) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 8486529196882861523002) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16980353243) (lf 118759873077336) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 108864268189758) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1269899) (lf 1008926172224684122) (lf 1269899) (lf 1269899)) (node (lf 1135011022429913260) (lf 1144039658134208596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 936852085981970444) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 55528357437477) (lf 8855274919476792344620) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1044956069761974292) (lf 2056395) (lf 2056395)) (lf 3473749))) (node (node (node (lf 1646745) (lf 1008900880973791237) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 8486511179185817124916) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110882003) (lf 103365099675684) (lf 122610110882003) (lf 122610110882003)) (node (lf 17248985305) (lf 1153043561404153892) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801155093) (lf 117656670355532) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 138546787287116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202699612375) (lf 1022431477776384068) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 122060556173406) (lf 3514795) (lf 3514795))) (node (node (lf 12684845197) (lf 1035951068658057312) (lf 12684845197) (lf 12684845197)) (node (lf 14161600707) (lf 9371954913417183887446) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127239) (lf 936836688792256526) (lf 65427989127239) (lf 65427989127239)) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 1080958476085788716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 124805710135310) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 140752253534230) (lf 16980517101) (lf 16980517101)) (lf 3162463))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 1324114368224616454) (lf 8412679162496524402732) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12249124497688531337228) (lf 124807723646990) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1135039063399366828) (lf 1153011674895384602) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812045835) (lf 1080958477495304236) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 9298185932829023305780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441649815) (lf 1022435873675477028) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248887001) (lf 1153030367398641702) (lf 17248887001) (lf 17248887001))) (node (node (lf 10268876947) (lf 123154362794060) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1035945568885194828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114587351) (lf 140754334285892) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 120959432949822) (lf 3227913) (lf 3227913))) (node (node (lf 14832378005) (lf 1135030259721961477) (lf 14832378005) (lf 14832378005)) (node (lf 55531042021443) (lf 8855473100950141190230) (lf 55531042021443) (lf 55531042021443)) (node (lf 108202919607636519910162470) (lf 936845484885409806) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 9298185928430976794668) (lf 3825606697) (lf 3825606697)) (node (lf 12396716473473078722576) (lf 1022431474555158548) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132506789224625) (lf 7674638256163890004000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887797121270329483268) (lf 981883683739484212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 1144016568389828666) (lf 11879686313) (lf 11879686313)) (node (lf 12691760790363645214744) (lf 124807187660848) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056411) (lf 140749300023344) (lf 2056411) (lf 2056411))) (node (node (lf 1761431) (lf 119855827861588) (lf 1761431) (lf 1761431)) (node (lf 1515673) (lf 1135032458745249868) (lf 1515673) (lf 1515673)) (node (lf 123710025179345) (lf 140754334449752) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 1153043563551637572) (lf 3178773) (lf 3178773))) (node (node (lf 14966595735) (lf 1080990363332509798) (lf 14966595735) (lf 14966595735)) (node (lf 12027664485213765386246) (lf 9298194960918998990938) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960348811304) (lf 5903633724897170210836) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3547567))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 963869282075770932) (lf 3959775243) (lf 3959775243)) (node (lf 14430134467) (lf 1022405086678351898) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1153030366995988512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8265123232001670463546) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 124809335210040) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9335178535360133824700) (lf 140749836894264) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877013) (lf 1008923970718318597) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 1035947767908483156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397715736690848) (lf 6493974566855176880140) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178785)) (node (node (lf 2617548835) (lf 810742496027377708) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 9298194966416557129828) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 8560117993903508357140) (lf 909387) (lf 909387)) (lf 3440973))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 11068532857727317475340) (lf 8412679166894570913844) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775721031) (lf 1022424878290599968) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 103365099372580) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094675) (lf 1035930177802911802) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 9298194943326812946490) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 127555966140515) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249050865) (lf 127555966140478) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 1080983766262743130) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 1144052852273938516) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 990906276626694156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863)) (node (node (lf 88255274414891845003001860) (lf 981879282807177260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 124807187365900) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 846773497035620374) (lf 7584194661) (lf 7584194661)) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 9371909854331165917228) (lf 1368227) (lf 1368227)) (node (lf 122059750981830) (lf 15235514382) (lf 122059750981830) (lf 122059750981830)) (node (lf 1974385) (lf 936852086921494554) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 1144008871808172037) (lf 2885902347) (lf 2885902347)) (node (lf 11812552870) (lf 9371981916323250487348) (lf 11812552870) (lf 11812552870)) (node (lf 122609976533143) (lf 140754334023716) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753864818904) (lf 8191183127821809025072) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1237015) (lf 138546787221509) (lf 1237015) (lf 1237015)) (node (lf 12349489318) (lf 1008926169741606988) (lf 12349489318) (lf 12349489318)) (node (lf 1843297) (lf 1044959921408114758) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 127558113624126) (lf 3178765) (lf 3178765))) (node (node (lf 12684796045) (lf 1144037459110920197) (lf 12684796045) (lf 12684796045)) (node (lf 55531042086981) (lf 9372026971011221946454) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558852821158) (lf 12616974350) (lf 127558852821158) (lf 127558852821158)) (lf 3326265))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 9371981911925203976236) (lf 11879653543) (lf 11879653543)) (node (lf 15101206673) (lf 140752723279892) (lf 15101206673) (lf 15101206673)) (node (lf 1085497268139327664) (lf 990893083829141536) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 774698310208405636) (lf 1008905281637974068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 1026922976333430842) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509721) (lf 1022431476434206768) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065756268) (lf 990906279042613296) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 125351037140999) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 1144040757645852748) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490593) (lf 17181671523) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293461) (lf 140752253927494) (lf 3293461) (lf 3293461))) (node (node (lf 122056529363094) (lf 1135033558995271782) (lf 122056529363094) (lf 122056529363094)) (node (lf 14430052551) (lf 9372081016405773746266) (lf 14430052551) (lf 14430052551)) (node (lf 16175145191) (lf 6789122476433113088020) (lf 16175145191) (lf 16175145191)) (lf 3195205))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 1080962874132234292) (lf 11611234443) (lf 11611234443)) (node (lf 981902380672499858) (lf 124807187480602) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 1153040262600785952) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 102259682131973) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 9298140900131284402234) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 12617277502) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 1153035866164822072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7969822190145161576596) (lf 1035945570965700694) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 1026943867054456916) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 1153009474932572172) (lf 843875) (lf 843875)) (lf 3326241)) (node (node (lf 11476967587) (lf 8412526040109193527340) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 9372081021903331885156) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 120958896734228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178833))) (node (node (node (lf 1253509) (lf 139646903238663) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 8265123228703135580212) (lf 103915460059277) (lf 103915460059277)) (node (lf 47834326425623) (lf 1022439171941974048) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 990899681167441956) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 1135009369739460666) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 9372080998813587701818) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101321435) (lf 17181925564) (lf 15101321435) (lf 15101321435)) (node (lf 1157564759124345056) (lf 140750777450566) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14698373275) (lf 1135026961187028999) (lf 14698373275) (lf 14698373275)) (node (lf 175925618933792) (lf 8855419057754612645974) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229124) (lf 1153043559793541132) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440941)) (node (node (lf 99517413531813) (lf 1080958476085723180) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 124809334849548) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 936852086653059094) (lf 8389501029) (lf 8389501029)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9298140892434703007788) (lf 1384489) (lf 1384489)) (node (lf 14899822790) (lf 17181925390) (lf 14899822790) (lf 14899822790)) (node (lf 13577312605488510992432) (lf 1153035864151556122) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624254603) (lf 837768495663366196) (lf 13624254603) (lf 13624254603)) (node (lf 1392806) (lf 102260219150394) (lf 1392806) (lf 1392806)) (node (lf 999917878962077846) (lf 1022425978204897318) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140753059381432) (lf 891816092124102704) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1252047976952643590) (lf 139646433067013) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11946737814) (lf 1135026961187029068) (lf 11946737814) (lf 11946737814)) (node (lf 53332287299617) (lf 1022439175163199568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 8560181070686570725444) (lf 3293453) (lf 3293453))) (node (node (lf 846764701211852940) (lf 1035953267547095140) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125907571876035) (lf 8855446081551400173658) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 17181409294) (lf 62129454243941) (lf 62129454243941)) (lf 3473723))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 837768491838160948) (lf 12416524453) (lf 12416524453)) (node (lf 1080987069898621072) (lf 103364160151574) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958547) (lf 972880884343177248) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 1035926879268028468) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1144016568389894202) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 140752723509296) (lf 15101272217) (lf 15101272217)) (node (lf 208915598835820) (lf 140752253747248) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3825475609) (lf 131948912214023) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 981902372551442516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474257) (lf 140753059471464) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227927) (lf 1153043564356943952) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1144046255204073477) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 9371972933313251541088) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 1153009475469443092) (lf 15638241449) (lf 15638241449)) (lf 3342661))) (node (node (node (lf 335877) (lf 3416479) (lf 335877) (lf 335877)) (node (lf 12550758563) (lf 981883680853753908) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623812) (lf 124809334964250) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 1153049058693939232) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 102263507550266) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 8855446063959214129210) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224362949183415074970) (lf 108864268427334) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17181958394) (lf 8560289150480558047288) (lf 17181958394) (lf 17181958394))) (node (node (lf 1270046982567772170) (lf 1135024762902249558) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 139100905971885) (lf 1144037459110920276) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1153018271025725452) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 1351717) (lf 7896044227642150830124) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 9372081028500401651824) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 990906277163565076) (lf 1941675) (lf 1941675)) (lf 3342673))) (node (node (node (lf 1384593) (lf 94566926155820) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 9298140896832749518900) (lf 103915728511117) (lf 103915728511117)) (node (lf 103366625961301253300994070) (lf 1022408385884373028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800663) (lf 1153040262869221412) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1144016568994218042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 125351037141068) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114603743) (lf 17181728830) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 120960776110168) (lf 3227907) (lf 3227907))) (node (node (lf 10403094669) (lf 1026943869269082208) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 8486511197877514797142) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 140747823333390) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 6641602578041397330052) (lf 981879282807242796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 124804636262414) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1153035863883120662) (lf 8389500973) (lf 8389500973)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 9298167914032467279916) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418129) (lf 1022418280415428628) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347153) (lf 1153049058291286042) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 42334217707533) (lf 98965106819124) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 1026922976333365306) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348809) (lf 140752723427366) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 999902483181191216) (lf 1007707) (lf 1007707))) (node (node (lf 14429659287) (lf 117656670355540) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423310975000) (lf 1135030259721961548) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025212121) (lf 124809335472216) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 1153035866970128452) (lf 3244303) (lf 3244303))) (node (node (lf 990895282450497676) (lf 1135032459483644004) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125357547602052) (lf 8855464095949909688410) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454243881) (lf 140751984590862) (lf 62129454243881) (lf 62129454243881)) (lf 3375425))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 8264979113515059462196) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 1022435872735952918) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 120957016981536) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 1080962875541815348) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 8486466146488078221370) (lf 3959840803) (lf 3959840803)) (node (lf 12765696389844703002698) (lf 124806918291512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513900345131228) (lf 972880885953790008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805780631) (lf 139646903238740) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1135024762163740756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9445746397716005191888) (lf 7674512144379207122956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162395) (lf 140752388325470) (lf 3162395) (lf 3162395))) (node (node (lf 1319065) (lf 1144052852273938437) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 9298240000213807661152) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 846773496901402644) (lf 909421) (lf 909421)) (lf 3260743))) (node (node (node (lf 335897) (lf 3539325) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 1135006070466052148) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486509076) (lf 1022418281220735008) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566549) (lf 990888686051000356) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 8855464078357723643962) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16980386013) (lf 124809066807384) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 114361826410558) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1532059) (lf 1026940570734198874) (lf 1532059) (lf 1532059)) (node (lf 8523341883) (lf 1080990361923141716) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 140750105968652) (lf 59930430971941) (lf 59930430971941)) (lf 3309861)) (node (node (lf 55528894308389) (lf 9297996777246626889772) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 140752253517844) (lf 2056363) (lf 2056363)) (lf 3490133))) (node (node (node (lf 1646761) (lf 1008900883457245228) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 8855446060660679245876) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441748167) (lf 124807187562532) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248985273) (lf 846773498109362214) (lf 17248985273) (lf 17248985273))) (node (node (lf 10182836929063844724740) (lf 117656804573260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 139646433132620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070935) (lf 1022435875822960708) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 17181671612) (lf 3547567) (lf 3547567))) (node (node (lf 14832328845) (lf 1080987063388209157) (lf 14832328845) (lf 14832328845)) (node (lf 14161633475) (lf 8486529212276024311894) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127207) (lf 140748226035726) (lf 65427989127207) (lf 65427989127207)) (lf 3473717)) (node (node (lf 8412526040113757855876) (lf 1135001672419541036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 124806381305870) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177901) (lf 1153049058022850582) (lf 16175177901) (lf 16175177901)) (lf 3211615))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 1324114368157466630) (lf 8486466138791496826924) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027415751) (lf 124807857881102) (lf 14027415751) (lf 14027415751)) (node (lf 7584211047) (lf 846773497304055834) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 1080958476085460999) (lf 2885787659) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 9371972909123995729972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609976631495) (lf 124809335046180) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248886969) (lf 140752253665318) (lf 17248886969) (lf 17248886969))) (node (node (lf 12147925139) (lf 125353251864652) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 1080981565829988428) (lf 12416606359) (lf 12416606359)) (node (lf 1827031) (lf 1022435875957178438) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 120960238354494) (lf 3260681) (lf 3260681))) (node (node (lf 12684894349) (lf 1135030260326170720) (lf 12684894349) (lf 12684894349)) (node (lf 46734412161093) (lf 9298194958719975735382) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 120958090608654) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 9371972904725949218860) (lf 7046832169) (lf 7046832169)) (node (lf 15101206729) (lf 1022435872601735188) (lf 15101206729) (lf 15101206729)) (node (lf 141303419117745) (lf 990888685782564896) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 95117487743115) (lf 1008905279020367877) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 963872580610719802) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 138001327194160) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 7674728336952530599984) (lf 2056379) (lf 2056379))) (node (node (lf 1677910037) (lf 123154228576340) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 1144039658134208588) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490649) (lf 124809469722718) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195157) (lf 1153049061109858372) (lf 3195157) (lf 3195157))) (node (node (lf 14966546583) (lf 1080990363466727526) (lf 14966546583) (lf 14966546583)) (node (lf 12027736542807803314182) (lf 9371981937213971415130) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960214593576) (lf 6789077440436839301140) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359043))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 1417387) (lf 981883680853688372) (lf 1417387) (lf 1417387)) (node (lf 14430134419) (lf 1022413882771505178) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 990906277968871456) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 8412697184591615311930) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 1044959920468590648) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 990899682509619256) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 1008923973201428566) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 1080983764853276756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9445746396616225063072) (lf 846764700271378444) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211553)) (node (node (lf 2885984291) (lf 7896017206044386557996) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 103364025630740) (lf 909355) (lf 909355)) (lf 3457357))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 8855401024664405458996) (lf 97318390292645) (lf 97318390292645)) (node (lf 65427317923927) (lf 1022431475360464928) (lf 65427317923927) (lf 65427317923927)) (node (lf 2072821) (lf 936852087592583204) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 9371981919621785370682) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701911) (lf 127558584074344) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050849) (lf 17181409342) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111123) (lf 1080983766396960858) (lf 14698111123) (lf 14698111123)) (node (lf 175926021652528) (lf 8265123247394833252438) (lf 175926021652528) (lf 175926021652528)) (node (lf 130307766132901) (lf 1153035863212032012) (lf 130307766132901) (lf 130307766132901)) (lf 3326247)) (node (node (lf 99517413499043) (lf 1008900880974053420) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996939) (lf 1022424876948422668) (lf 5167996939) (lf 5167996939)) (node (lf 8389533805) (lf 1153018271696814102) (lf 8389533805) (lf 8389533805)) (lf 3211609)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 8265123224305089069100) (lf 15503515811) (lf 15503515811)) (node (lf 13960298694) (lf 124809468690446) (lf 13960298694) (lf 13960298694)) (node (lf 62129856913489) (lf 140750106083354) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5033385995) (lf 1144008872278605868) (lf 5033385995) (lf 5033385995)) (node (lf 11812552870) (lf 9298239976024551850036) (lf 11812552870) (lf 11812552870)) (node (lf 999917878962176198) (lf 103365233893414) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140753864818872) (lf 1153022671488221232) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1252013892092182534) (lf 138547391594572) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12349489302) (lf 1026940568519524428) (lf 12349489302) (lf 12349489302)) (node (lf 53332690018385) (lf 140754334302278) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 17181671486) (lf 3195149) (lf 3195149))) (node (node (lf 14832279693) (lf 1144037459580928096) (lf 14832279693) (lf 14832279693)) (node (lf 97926090784102505085681668) (lf 9372081014206750490710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 114361826410510) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 9298239971626505338924) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 140754333892628) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011597390000) (lf 1153022670414479392) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1215980696489771014) (lf 1026919680013271092) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030833321) (lf 1035930175722389562) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384969) (lf 1022435874480783408) (lf 14564384969) (lf 14564384969)) (node (lf 208915598884980) (lf 1153035865627951152) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 2214797333) (lf 126452763508820) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 1135039055815114828) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709890961617) (lf 17181728988) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326229) (lf 990910679236673616) (lf 3326229) (lf 3326229))) (node (node (lf 14899478682) (lf 1144040758115811430) (lf 14899478682) (lf 14899478682)) (node (lf 14430036163) (lf 8486529217773582450784) (lf 14430036163) (lf 14430036163)) (node (lf 15638257833) (lf 846764700808249364) (lf 15638257833) (lf 15638257833)) (lf 3227973))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 1135006070465986612) (lf 1400995) (lf 1400995)) (node (lf 48933972369429) (lf 1022424877887946778) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 1044956070567280672) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 102263507484730) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 9371927876426256826426) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 15235252286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544365527102) (lf 999920075904106552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 1035951066443415636) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 1153011673955860492) (lf 811075) (lf 811075)) (lf 3359011)) (node (node (lf 12013838499) (lf 8855247897879028072492) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 9298240003512342544486) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 140750106034196) (lf 1941731) (lf 1941731)) (lf 3211601))) (node (node (node (lf 1384581) (lf 810742499852582956) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 8412697181293080428596) (lf 103915728511141) (lf 103915728511141)) (node (lf 65427317907527) (lf 1044959918857977888) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980549813) (lf 1153029267752779812) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 1144016568389681157) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 117653516222540) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101321435) (lf 124807723647038) (lf 15101321435) (lf 15101321435)) (node (lf 3162371) (lf 972891881338503248) (lf 3162371) (lf 3162371))) (node (node (lf 10805797013) (lf 1135026961925505114) (lf 10805797013) (lf 10805797013)) (node (lf 1597507) (lf 9298140915524447191126) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1153049057351761932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 125905692598437) (lf 1135001672419475500) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794251) (lf 140752723214348) (lf 1794251) (lf 1794251)) (node (lf 7315693645) (lf 140750106050582) (lf 7315693645) (lf 7315693645)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 9371927868729675431980) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1153040262198132762) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 837768495797583924) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 963872580610654266) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 1022431475763118118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 936852088397889584) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 139646903238732) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 1144034160575987788) (lf 1515577) (lf 1515577)) (node (lf 1585320401457315920) (lf 1044959922079203408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 1153030369411907652) (lf 3326221) (lf 3326221))) (node (node (lf 990879889287708812) (lf 1035953265466703879) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 109964384813188) (lf 9298167939321234718810) (lf 109964384813188) (lf 109964384813188)) (node (lf 57731273498697) (lf 140750642249742) (lf 57731273498697) (lf 57731273498697)) (lf 3506491))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 837768492375031860) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 124807187447830) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 120958896832544) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 1035926877187244039) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 1008925627905540248) (lf 140754334122032) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224719037) (lf 1153043562209460272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5972959257) (lf 131950455947348) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 1008923970718318676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474209) (lf 140754334580840) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277079) (lf 1153049061915164752) (lf 3277079) (lf 3277079))) (node (node (lf 6509830169) (lf 1144046255673950320) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 8855473106447699329120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 6493992585651732906004) (lf 16175145161) (lf 16175145161)) (lf 3162439))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1008905279020630068) (lf 12550758539) (lf 12550758539)) (node (lf 12544182333624451366932) (lf 140752723329050) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 846773497975144484) (lf 1728691) (lf 1728691))) (node (node (lf 936845490254913676) (lf 102263641767994) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 29140480991253) (lf 9298167921729048674362) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 114361826566224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114808542) (lf 1153043562746331192) (lf 17114808542) (lf 17114808542))) (node (node (lf 1270064574753816586) (lf 1144031962022789206) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091061) (lf 1035953265466703956) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 990893082486964236) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 55528894275619) (lf 8043618180232095678508) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399365) (lf 16845865059) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1153035863748902932) (lf 1859787) (lf 1859787)) (lf 3375445))) (node (node (node (lf 1646737) (lf 963864887183458348) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 9371927873127721943092) (lf 130304812916909) (lf 130304812916909)) (node (lf 103367511432038939215151126) (lf 1022413883442593828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1044956070835716132) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 8926167116) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 126450682986572) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843423) (lf 17181925438) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 999917877149286488) (lf 3260675) (lf 3260675))) (node (node (lf 12684845205) (lf 1026943867054456839) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 65428391796839) (lf 792721498568917006) (lf 65428391796839) (lf 65428391796839)) (lf 3309873)) (node (node (lf 8412490009117514285188) (lf 1008900880974118956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 124805307432974) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1153040261929697302) (lf 7315497005) (lf 7315497005)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 9371954890327439704108) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192721) (lf 103364025933844) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 846766900636844064) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 98964972666932) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703081) (lf 1035930175722324026) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348761) (lf 140754334040102) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 1044938479454978096) (lf 1007675) (lf 1007675))) (node (node (lf 1237139) (lf 117656804573268) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 1144037459110920268) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212113) (lf 1022439175700070488) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 1153040265016705092) (lf 3260687) (lf 3260687))) (node (node (lf 990895282853150860) (lf 1144039658604183652) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125357748953220) (lf 9298185953719744233562) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454227529) (lf 17181671438) (lf 62129454227529) (lf 62129454227529)) (lf 3408193))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 8855274923874838855732) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 124809334931478) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 140748226281504) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1080962874132037639) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8855401027962940342330) (lf 3959840787) (lf 3959840787)) (node (lf 12765696389844703002650) (lf 1022424879901212728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445872513900345131196) (lf 120958897029176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393367) (lf 139646433132551) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450858) (lf 1144031961552699476) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8302034753247350751392) (lf 1153002877862707212) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 140753059414120) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 1144052852743716988) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 9372026976508780085344) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 990888684977258516) (lf 893003) (lf 893003)) (lf 3293511))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 11068532859376786292772) (lf 1144013269855010868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761367) (lf 103364831240224) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 8560081973902582349860) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570207763) (lf 1008908577555300357) (lf 5570207763) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 9298185936127558189114) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 138553499295962) (lf 14765490275) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249067249) (lf 118759872987198) (lf 17249067249) (lf 17249067249))) (node (node (lf 1794203) (lf 1026940570868416602) (lf 1794203) (lf 1794203)) (node (lf 4228325425) (lf 1144040757645852756) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 120955674804236) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 55528894341157) (lf 9371783753541599313964) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 6789122477532624715798) (lf 1663147) (lf 1663147)) (lf 3539285))) (node (node (node (lf 7379454317793767374980) (lf 1026915281966759980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 9298167918430513791028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441748119) (lf 124805576114212) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443580633) (lf 103365233590310) (lf 16443580633) (lf 16443580633))) (node (node (lf 10182981044251920580612) (lf 119855693643852) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 981902372551442508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114587355) (lf 124809335308356) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 1044957171957956702) (lf 3383707) (lf 3383707))) (node (node (lf 14832607387) (lf 1080987064797626464) (lf 14832607387) (lf 14832607387)) (node (lf 8338874188302428700867) (lf 8855464093750886432854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 140748494503950) (lf 57731273252903) (lf 57731273252903)) (lf 3506485)) (node (node (lf 1368103) (lf 1144008871808499756) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 124806918242318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484325) (lf 6493974574551758274586) (lf 16980484325) (lf 16980484325)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p34620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c36450278bae194c26a502587b601fa39ec84d0e79408e3a590219f7e01823c3c1bb063a1d2442487868f171ffc3c5501f887a11da37fc6ff0ed1407630486c8a03720ac2e64ff587de1782167c6a70cae0b3c1688ff509ad0d1e35384d902ca134c26885df0cae0d1a37cc6f910a53f8e34e83e50be63f8a80cc2510bc1405e0ae900ea02b21843f750138d361b3a7cbc3b51e850d0e3538342900b214c42a879e8fe31a6442f88630dfe1be442887f11f2d1bee37d8804a023126c23b500f8d4e0b241a04ffd8bea3ff4364500d8d4e0d1a805c6a702da3faa804c1250629401e3b48262a00b0fc41f6802e8d571a6c3558fd520071a6c339860b0d95161e2a68586a00315541da85909fff17cc35ac65d0d693ff67ea86b0904b1bfc41285cc8d671acc7fdc5cd10a221844124ff98df61fda7fbc8550fe13fd61f9802e9fe71b247a5cf4b0fe13fc614e86149fdf16542c14817902e21927f6c5570ab200ba7f5c44309fa135a3e3c8390f8d3fa630a8fe790a6215441946f18de21c640574fe59e9e20c27f1c8630df21fc442f86ff10a21aac31a84bc9fc318247efc69b0d953f7614e86169fb7154c33685ff0add3f6612882909faf04941874fd59f86217a7e9c657092d205e4258816904f209c2e64fd18b9a1fd441c882a9f9f10e42394fcd888613f409284968d931a6c3644fcb897a10047e4c7ef10c21f0a7e3c15d068d3f163f78fc390c221427e0c0e302153efe4178706860b00fc11581cb03f10bee17d864d06093ef63938fbb909e1d1a7dcc44309a1039e07480e70cb1015602c8055010a027a7dbc2c3067d3ed6160830e85ab372c16a8ebc9f6711ec32c4fb1839607dc0fa867105fd3ebe0e581f69f5b19ac17f43998aa6155c1cc4fab8d4e092c2f04fa982960f847d24fa7807609ec0564fa5809a08bc03f4487890e19627d1c62108693e8602783d500fd3e7e72a86111c913e7613a82b29f3719ac1814757909e1d5a3dbc84d0f6d3e6642886b29f2f12fc26086351f2b16fc3594f9384960a1c0be83449f1f1a842ff866d0d7d3e161ef807e9efb01cc25b4f798872126c2394f6782ce05ac0174f6590c21e3a7adcf7d0a2d3d2e37c88629e8b3d1426b4f49875e00ba3c8c85f10c61bfc37c88510f221abc31b8f769787152c33185f11ec92a260928490820b2f4408288510dfe1fbc42f8b5d16523d6c5e18f5715112f0e1f28a899746057c7a54105820a2f3c5e8869b1ef21aac2f98b28820b199c08249a78fde10ec1c686ff0fae1152082cf6706b2180c3508bd11eb61a6c3628f490fe21be443181050b7a1b3c1ae8f84820b180c35083590d7e1b147a482470fde1bfc40487d70f86136c5d18b2907ca2d7421d89a7134a3e3c5e1855315120e042b9856d03d207bc34386850b6617841f683f1005e0414055818f031201fc08b814c820b056412383590c060a14153807f037a04140ca4f918a0e06aa544c553048e269c4d2840301360a1c0f981e91512178433283ed07e21154017849909362e142838121088e12427c7c54b071a198420185651f13026c0ea82869ef71a8430183590cce1afa7b3ca291ece2f3c7bd8f8317453d6e2708f5a9f07136c0af86a10a020fbc2694f818936145a7bdca291ece2f3c5e884e51f023e247a486a11f062b8c12087f70df61e5c3f886f910c63dea7c6c5530ad93e265e88a291ece2f3c2728f810d423e24571815d06870d041a1864d0baa1b127c5c73510921c727c4cbd114520d745e88f67179e13947c08ee09f0b2b8c7c1c2c91f153dee1ae8f7a9f031a6c1a8835715c62a24120835d056e0cd43c887970df21bec43187f70d9a1b3c31d8f809ecf17d45e88f670dfe214434d8f790d593d9e2868bd10fde217c7b38f831eb63e147c44f8b82ba0d027c4c6ed1e013d2e7c18f5b134e3e245c286751e962e8c35283ef09ae104420a844907a20eda7c4cf831f0f04940d94f5b89ca139c5d18b850d4a057c7ad4f8597a23e0c34d8f850c7619d45c281250366053c0af84bf17453e167c18f4b17461a940af83ef035e062c2694f4b8d361b242e28f4a9f071a6c27085011746141c5c28675087a3e0a7bdc69b066a0ce431e814f0d9a138427284e717462e143528f5a9ecf1e3c5e8869b1ef60d441ab8ae3151209041ae8f669ef72f443f78f490d423dec5d1815f1f0a1a842e9850109a53dee5e88f7b16513e1633386c49f071b247c0c5c509793dee27287ef0d360f9425e843d170a141c77d4f498d36136c5d184e51e923dea3d1c86b06d61bf637e87a29eff0f643464f7d9e9e20027bdc4db17462ca41f284bc9ef319745ae4f778d62170419a41ed83da01fa7bac6a5088613e41f784ce9ee71a9422184f907de135a7b8c65f0bea1ab27b7c69b1edd3da634d8f690dfe21447b187910df2218c7b7c6cd0d9e18cc2de86ac9ec70cdc31b8f629edb218c7b5c8550f213da634d878f10be0cdc31e86cc9ecf0adc19a4f6583be15927b1c3390b821ab27b0c69b0fde1fc437f86f910a2218c35585bd0d913d7e12583429ebb1c6442687cc9eb70fbc22184d69eb31734431882790aa209a7abc69d1eab10ec25e4f5386ea0f3c334839a9ea31e747a7c86110bd3d362fa86b09e9712f47a4c43b16b93d1e26a865706893d16224844b005d3d0e2aa82130b213d0603980790565) (ReplayFast.packedGroup 6 0x15b284cc64b0d21418601383f120c1425e1f88098a0bf12cc82f5095828204fc348509389621252848c32300fd423e2dc83230d1d4236033801f03f141c6025804d062940ae1928119061d1e663cc87a520e1217e18b82da90a740ac429478f8d32217a37fc6ff0f1d41f62a588090ef2158c16d8593062e1a3a7ccc65b0bda1a647cc4fc78cb617b4356c6990d5922562aa907e8dab341436a8f551f8e41f444a835b21151b5683e86471a0a1b54463507d85a63d543238fc706b63d5402086970daa41f44cf88e321170d74773507d807e41f47348ee703be0d7443850898efa1dbe41c876ea0fb00fc83e888ea10f39a46e782d91d813f1e12886471f8d42166108c7d05b232ea841c42b0825420639e81548d5f1a64357507f8b5a1632134c2690bc141f60ef8e68a0f710ac31750798b5a18aa7e1c43d09d212fa42fc6ad1f86217a83bc4e90d913eee2298fbaa0eb11f432c507383fe0a32838c86b20053ff63b4825e9f930b6c407c80f10721df27e3c2c91f8d34163358d049eab00ec01f82a9048e0a0a68dc80d10961db2682c03d007e0b04190830099970e3467f4c9b842e326a5f8cccb00c102960308ccb01492d5e2158628919f094414a482b871a39ba3f7cf650f391b3e3f788611002145a359cfc907f91a5e2a986690b6215b2323c5dd0d9e2d5c323803f00761a5c359803b00822fc448746978c8e00ec0208b570b5a164c36786a30d2e1a9c2f6865b105634145f88909119e0d743554d058cb617b42a589171a0a24f2415c6cf0c8e00ec01f8b570bba1ace31282830b5a152c35286a30d2e1a9c7fe85ef0d6625ac4df88eb135222241f282410c16173441588390fea10ac1f2898709ca3d5449c46b38bde164c2a586a50d461a5c353865b1a361aca835c839101d3ff648b8909121e21cc47f86730c163ff421589009ffb13947fe46b391aa21d447b893d125e2484120860b07ca1aca68dc65b0bda152c34b8d05871a41ac2b04bf19a3634141fd8bf08de3010c37840b1808602c2382c8490e0a01823a6c7d503761e6c3a6506f884a3d467a88060933b01844ce81e0a0db196c2f6854b060207542b1906b8d5a41a6406884b10ad419e09f807e8fd31fa425350659a1e327c34850638fca1cc64268730a0bf12d403f4c9f828e327a41fc855107e191282bc32500fd1c1e3838060a09b06ec82687349f773eec07f87e70e4f213c3934fbb878a12a2692c061013e332e69b8702985f036c088464796ae16e466585dd0c8e349431790570d22416c82f8c2e8e1f3eec3875061876e105282fc4b520bb10cc03f505b809a0a3a82bcd251996416c1929056a0b7349482cc42f0c5d415e2ee8fa5051d415633188419096210432250538e8a1c6642687188fd31fa4826c8490e9134965ab86471a4a1a4419285b90c4a176c156904c9a4b30bc5ab86251a4934de427870e9a1f052464fc0d100fd32362ed840e96af1b3c665864f0c8e18ac314868f16ae08e406a8d0f191a01fc7d2804f0b1a327c4d64d0f9a1e323601f80411a6e32342af8d049a1f0354323868f04720a5c5ab807f1f4a193c2c6804f0cb617b4323868f062e1a8c34b86a7193e239c4d8835d06ce20143564c9f9a6e327c2bf8d0e9997191c2db8629196f0f743464c7381a601fa367c6cf19d92d5e323868d02961a3a367cb570c8e1b3c34785b70d22332c6398cb720a612ac61750539a4a12da826cfa1081d34962ed8d310a3a104267bc70f109e1cca65bc62506ca32da5b4c4e516d131ce32386cf20aa1a42617cd310d4a137a4afc95f12ba01fa590c06103c626763ab87028f230aa41ad46cf99ee1a2c2d685b7133a1b3c590879116af31cc0c58d308f2334943c88d31032230bc2298d05073f01041cf4791996e1a8c34b86a7155a2d6c5ab83630f22400a383c70701fe20bc3954fbf80c23efc3f54b21a09a267467b862520a60a5c2d685b7062e0e7c5904f518e0a21243e84b2197e2346c35186a71a0a0fec5908a9d164e0d747a89002a0a7346c020803b1a0a2fc41fd890699ef2674323862b0c521a3406a83dd02961a8c11c8bc50d4e33dc829835d11c5414e2ee8fa5052941360c98d308eb321243ac4bc5933e268c03f499d8c9e1a9c32385b1209a18ac2b7826f06b51b3e34b86a3179a1a945cf86a715be0d7432386cf0d221a3c2dc85b70b5a2f14829862f133a266c82a82ad00fd415635284b509be34c2829c6730c1626744cd842b085e2ecc592807f09ca0f9425886d11702218c7fb902e8d9f26744cd86cf0c5e18ac11e85b7064a10bc03f46cf933a266c323829704721b3c31280d50d1a0f7482746cf862e1a8c5e686a715be0d743528b9f0c5216b43458bc50c16414c5d986cf1ea33d441b350538382414627b8544a09f052c03f47f78cea13a421e84bf0fee201c3cb88690672171c368504d8c9e19ac2d8868f05da15ba825c241067141261548290a08f04ac09c84769f2b3d5c32e8f94a08b05747afc34d1ebd410e35186d4a0831e643d287f8a07f090412181e08d9f1a7427286ce8fc3212c3f0503d829608e481dc0d500fd40e63d28798903320e440c46cf86ba1b3a81bc3b50b15217e42f878f0d971a6c365863d066940d64018518a0673d9442850318c2a0a5c146502f887a138c25e502d81aa10d403e82b2a057215440150298ce6)) (q (ReplayFast.packedGroup 6 0xd028a7d0050bc1435633890d4a29b19c47c6514ba01a05fc19f51498be640fa8a3c1f30add45162fa89ec86830b0c1a051438ea621428a0c7050e3944fe084807ea02310e4808513d8bbe0a1289dc43d08762cea89cc5930add44de0398434a26b0b0c17f50e1869a4382899c2b5066d44c60f9912f8c0215ca896c65d20c23f147a6512b8c060d64362512988721152893c24b067d449616186589ea33d4421151239ff221a436651218cb61ab21a1c3510685443e21d910ea23f051c03f511d8cbe3d8288dc65922330de41cb4f619ec212f42df85c5222f1ab47ea86c8a22b1994420510f8cba21347b084bd10c6443a889c80310021be47a786ad0b7a1b22888cf4f097a443e2e286c8a21b164c346510b8b56162a884cff9097d441e7ea86aca20b073c0fa51038fba216a880c6ad20660cda87fc5ef0936198421c90fd871a43ee22a83fd21f31f1c3ed50f789ba1af287acff910d240a2879cff7097914f626e853ca1e30e3c3cd8060a1df17fc33686bca1db16cc2b650eb907e218a874cff90f5143262ff90c8a1cf0e347ce50e58cce3f0c1f08690a1c708f42dd50e184960d1286fc49b206b213481a50dd8eca080286dc21d0e09436681f84c0a1af0adc19b4ed79dae3ada7bbc5ef1eed3e767ce8f4ca1ab07cc17e50d390c63fdc7a650d18bea1ab2426cff70df22132867c38d093610e43308454a19b1bcc38d50cb82221cc437b50c98cda3e32863c351218b137436050c38ba61af2860c3e5105142a62b0909d88aa41f63ee8810a0db136c35e50618be61ab2825cfc50d5d40fe7e286aca05f10f480dc3e5097913d627a86d29f9708cc0fe4fc38cce1a3a7d8c23b0b753e7622a8f958fb21fca7c9c443099d3dde1c685609ec70dd41db4f4d87ca3d5a7a3c66320f9029601980a49e8b1a648364c9f8d3a3f2a617c6a71f25218634c8f7690ab154c84e484f803641823fbc69f0fed213634c8f9490971a947a24849807e3ec2423c6991ec515b62a9856c908b1a9c7a348438a9a42a241ec045185d20e611c8c9e906f1a6c7e1482f806e40fa416c69f209520a634e902e903f1a647a64815819a3e722c2c54d0b090ce634f83388ac3152c2b040fd806a03f20f1c03703c5079601b81e483c300dc0f0439180720e421c7c039071d0e4e01c8392814700cc051409f8066027a050c033014104460228110822b011408a4113808a044a087c045021d040601a8100815f010c05740b3808602ca101c047040508060238200840f011c1034103806a040a102c047040903fe01a80fe874f01241d343a980920ea21d2c04907490eae02483aa8d9b1a6c36645838a9a160a3b5c8550ed5202e42a880a8ea721843a9474f90c21d3a384c8610e11201e4308814802720bc00947b1905e1ec23adc82f0eb51c4e41787128e3f20bc38f47d3905e1f4a3dec82f0f791bd642486f48f77212440f47af90921eba3b1c8490ec51cd642487348e53212439447a590921eea3c0c7a50f011dce3d2877286e7201c1b947e3900e1f8a3eec8070fb91f2640387c8904720e480d41c990720722406c839106d1c2e425870a8ef7212c3bd47d990961f623dac84b10191e6e3cd87b490431e6c41147ed8f361fb23eac79b0fa91f063cd87c08fff1ffc41047778ffe1dda3b2c7ff0ec91d763ff875c8de7213c37947ad909e1eb239fc84f0e7d1bbe42686ee8ff721343fd475f909a1d7a322c8470c891ea642286448f4f210c3224753907a19122e6c82d0b991d4641485cc86e71ea41b9474f8f4e0dca0e4c75303911c2e3a881c88e131d3c0e440618e160182381c70900c11c0638180608def1c0403040138dee004a37ac6f500251bce3798012a17f0e342f786610806026c14381d50ac93fbe303854d1fdd0cd634f8334867b1a7c19e43378d3e0cda19dc69f06751ac634c86b08da31a6c36844c18d3a1302262c69d098912f634e84bc897f1a7425f44c38d3a130a2b1c54b0ac515962a585648c8f1a843234f5f8d4e3d7a822c6a72089412612390489f8300f47e04feb8d4a3faa7dcc6a51f713ede3538fb69f5f08ac7d74fa7819e3e9a1dbc04f076d1b4e35186d28daf1a8c36b41f7807e07da269c6a509a5134635284d089af1a9426b44cf8d4a133a26ac6a509a91b0635086c083a715640e9437f8aae0dfa2c8c5550b2102b601d80ac821700f4085456f8aa615ba2b8c5530ae1163e2aa858e8b1b15542c6458b8aaa162a0fac03f03e907f601f81fc83f300fc0fc41fb807e07ea1cbc041072d0e76020839c873701041cd433f8d4e0cfa1a0c6a706810d1635383449ee31a647b845738aa615ca362c6a10d891b0e35086c28d7f1a8435f46bd8d421af2850c6992141423601f908c8d2f17e434b4f558bfa3d52813c6a5204d0e6602083989ea701047a946ef8dde004a85ec529096d42ee03080fd0e4e1c0a85cc3b70aae0dec32c50b78cb203d485850b5888a111c01750b39c763bcc28a8ef8a16317648584fbb826600e47dd50b18bae02647f650af9c7642b676083651d4142ae0cf8199012202b2854c60b0b05429e324868ca0ff1554109907ea14b19a42d8868ca14717c40ef825ea1431a7434d8baca06f15542d69036a13f013c24a509d8ab217640fc82829daf3b5c1b28e52a13719cc33a8b86951313cc5445091864a42422b6c6691efe) (q (ReplayFast.packedGroup 6 0x4bd606e8fbaa5e7208c3ca833aa5e3344c977c61119614abe03592aea5db02fc042809f0e1f1c3c0dd52b58aa6156495a52eb9eca1de2660ccc1197e0fec5f052e98abe3192973c12902214b963d88736a5c701240228c3aa5c3194c249840b09214b7e63592dd9a26145468e52db8aa6156411b81f8a15317bc1c690a8a5b3106c1c68cfaa5af340c2298d22a5ab31942298c68897f138c21e84bea5a70ac431752d180d601d406780d510a94b3e2a9855521c63ec468552cd8ffe1c0a965c5550aae12041db52c99a46346428a8c70a58f165469a52c58caa0c3a961c5530aaa2d6c5b1859516bd4b062a9855500d2019c2dd52bf998e0d9465952bd98f2157c65f52bb98d633141b28cb0a573033c21a52b7860a0a3265bc5b70c5105ae32483df196d059e0b581671fd94ad611a81f8a567198c2af82da9a1731c46648365196931066858d1f08d63102958c5530aaa01ec03c85baa55f01d406880cb10a94ab633686c4a557142c36b51478ce2451a954c4e909ca2ae2950cab709ce2b12831d0630221228602288a11ae53efe7df84a2916318047c648a1a54219ac0238d810612362c95080491b323f046b888a11b3a3d4c334867f1b2e0c144588da291433f046b880471b020c246c592a11142114c9548d969143011c6c088a105b235fc3348304a5534a840248f531b314a9e1ba839a916335fc16c855f11614a860238d810092366460a92a1090a0f4c025830b06121a3c2c490b8a54b0fbc20852a38e8e1c9c07e52a1808e36041848690a53f16243464fc182763f0294ec1cb03e94a6e2b982371f19187e30f85e0859f012c0d9425582da095c0b682552019095e32b82ce84ab177c12a825710954a661c69278a52f08d40fe5295805207e28c3c667230d4a4e2d68628a52319d421e8f60a51f3f14261528da1a23f9c7f8528b90b2203430942cf89ae0fd41675289876a123a83bc67520ed402e805816d0bbe40328b9c6a722e54a1e7a79028a50b16543038ff08eeb141c09284948547089c060809f054634dc3ba52839fbe171c19a5281853a097a7f8c5eb1fe149fe41187a6a4fb44641cb8375091d49ee83587f4a4f315841fe92778f9220427bfc39f07b63dfa93ac23703f949ce1ed839ea4e318241ae91daa4df0d7412091d6a4db3fe442d86b08fdf1fbc1b3526b8d4649a61608658a4cf0a741b352658c1217a420d8612a4c7090419a52618b260a5c30a525f83e61804140480b901620ca92ec2c7020e0bfa92dc289050a079c126802ea4b30c847da52578afe3cfa92ac145096d451e3009146a4a704145db52518b721b5403f524f81da03bc926c67f0cb1492e16c81e0a49303bc0768658a48f0e94922c7c10e45490e91d86f6a483114c06d8100a47f16442dd474d818e1d34210523d8afe080a91dc731021d48e601980c30ded48de178810aa46b19c42b952338f821cea918c0f705b2114c1808a588eef1c0c3bb82a29e77145479d4717871e1e6c38b522f81aa10d2916c07d00f212da915c10f001a0802914c0dd23bd3fa62f38fe8a44f0f0438252258bce488e32f86aca4430b041864fd3824a3f4c804521f8426163290ec603243719bc3625219844200dc022812b2041485e09980db242b11ac0885213890212da908c0f10cb1483e06d80fea41b073c0fc520b8a5e12da17cc2370052039c17c92098ad207e2903c0fd000e027a902d1eb03c1480e334856e860f0c1c32c52018e3a02ba8ffc75923fb1c4404f51fb8ad60e6a8fcc0dd01fd47de39991f58e4e03fa8f9c0db23e303fc3928731107947be10191ed8ebe1d528f5c75d0e5947a60e28202a3cf0dd47b185ab0735478604191e0a3cb34dc38d519d81fa467408851e3810602ba8f0c0af23c21c6a3a0c0e102ae044439a8740a3c334dc05051df810a027c0ab873d0e191b2e7a78f650d951e7e3cf879d1ed63d3c36551dd8caa0c428edc69f23b2208c3ca88670d95476631c864123af3f7c8eacf6d0669474e1f7850109ad3d2685a91b1091e04847a451d1846607e27f4cfe90d59473e11a81f6a39b04a48e5d1b901c21c7439a8110a04b010481251c987921454063906ea38f15ac1cf51c5889a19628e1c43d08722d228e0c4e709d22e428dfc63d066946f6070810ea37702ec05c8e24a373022c05751b7818e02f46bb51b58e061ffc2d351b3887a10e45a551b1a16a12428d7c657092146b607a802e9ec70f3c7b151ab838a07828d4c27103ed2da65c18b6916e5469e32d86aaa34b21943f09010a3470b248c851a1887211628cfc0fd233b1c9c399519b8ef60b728ccc2511f6d465e1119020a32b197486851938bde454a8c8c2512019463e2a58661108146361bd844ca3170f942015189a0424622831d063094946263f584a4a30f180c1a786bea30b0b248a551838cea1b328c0c213062945fe2f986b0a2fb18ec2e284bca2f70c84547514b84a2452a8bcc32122d50cfe125834d067d45de31986aca2eb180c35f517385921962886c4992219458e3359162a2e30ed42c5516f83be198c2b1516d8b960cf28b5c2c11f5945a632e86aea2cf19bc35f51658cce1a428b1c3210d214586160832105f9457e1238284a2bb091c148515b8ce219628acc2470bc1455e0ef82daa28b17cc8a25155887612fa8a9c38d0ac945460f983029f6f0d247db43418692) (ReplayFast.packedGroup 6 0x3e840a392e48ad34d8c2b48dbd05f23a542438e93024e011401a80e90046005c16982c703e6490417f872b204202d47d080ad028e354405f8e22a6c70be474a84871d2636f40938045006a03a401481f905a60b1c920872b20423eb400b80b51f4200a419481f885f3482417c534582924b9671192a38172360a904c3bb090e3a4a17ccdbd024e00d417c8e9907c2121c749868b24124a8c2388e9d1d36147425b814926894a8e1b880d902221cdc3de83a4a4130f8402280e901b2007400b845f02221cdc81080b5096201fa8fac11124660ea2243c02b23f50be6014802b26ce485c3998727024e4b94920855b05a607e2074c0e91d1208a474f82211cae329465382f901d23a241148e9f0442395c10a8029005632946538dbd23f63a4c8fa81f92412156c95182cd090e49349b18de500ba016406c80f31c0e4dde6c19375a3724dce7c5810e890f03a47448029059a08a474f93631bca017c011801d002e00ac6528ca71d324b9474a82e3216a121c24852e588a60dc490b92e507254a8e0748e890442395c1148e9f005208548fa85ab03f147d607482c71f59418e25291f50fcd1a0695181ba81d3008c00e8017005200ac6528ca7059a03a472b8217044639f474f90630b120b8c85a86810cb1418e0748e5704463a7c9b18de500be017406c8ca5194e3a54340868b01ce3a646de846b20c6114c749802b26e30f6c1cb536f87b60e6a9b3d1fb1d250b8e1ea83b681d3329c65282cd26ce03a432c8029042a0b8c33481f8a6c3063c14240e98c9603a40798dbd1c0e4d849b5d36b1d314db60fa88b103f14dae3448ea0a6c301749b18de501b2043c399872726c20b4c07e536180ba4d8c6f280d9021e1cc43a287331a6e016410a802903ea07e412c86011f1a3a6c9b58e23037614542888e971d3a0f5c9b0536b80aa06246a853678642329465382f91b7a0b3410a802903f215a42b586591d26111c9b18de500be017406c802b0b561a2c2d98e99076e114c74a846b20c54d8e10a8ca5194e4d9c74483091cfa087410b8e9f26c6395a9b3d367194a329c10d8221045239f472b936b1d3d4c9e3359326a6d74c9c92453698d0649229b3cca5194e19ac92453658a2a4c029b1c0ef005249241719208a6c304cc015935f01b203fc39280592602016428a8e970e621c6406c840b1b063a548dc92151bca03ac703535f88a64d761cb8e92a6b70dd41e78396a6b30f6425b5357830a3a6a9aac0c307f602829a9c08501414136094904d02214c6611e807ea3ef049c8fb9318a6a3174c20a534f816e0fec8f0534d81064d2e05b80aea69316c42fc862aa68f1b7c82153458d0a42ba9a1c47107494d0611b8fa0a44f012491342f3802e007403f4015802a006c03f42e385e60b8c32c4fa386ee0e6a17ac3df0a6a3e8a172c10b05ca0bd432c533f885a417a8fcc12f23f1025604980950bc14cf61ee8141090612da8fdc3db23f54a76115929ca67701d403e80ad004e0e5a383c0350e0d4ce601a813307921c1a99bc3710afe0e9a051c08307f6028a969c5fd25a54cd601d80cb00fd4cce1ee853908694cc61ae82410d95141628286d2a43b0d5490e532f86f20e725abc5f916ad4cb626f817f1f1d4cae067809501594ca606e82d901f94c9e2b48304a64300dc0968045079a465a98ec12901c241340874f7d80ee3df298ac217038a07928f9c12723e500063de902100020e92980c1bb1f7a03fa7c2c0d51f094b6601c83c5204147361eb839698a70d846674c5186c632925f5cca506ca32ea5f4cbe90a2a2faa590c0b923992306629851518a122b62ec932091470c8495a4303a63a180c32483590d7e1b9437385d926221b142a98557073a4c54181828723a222b40bc8107114522ce025804d23b9228e2eb85d90132228c7f648ad836a0654451889d82b22272451c5d700d2013c0318435081d22760ad8fec8607154c2ab839d262a176498886530caa19240be80a9031e09c41818b21264e154c2ab839d00d2228c45988c1115a227498592d8964309c42ec93110ca619548428687164201341849300964309c42ec931104b219543298b21261601a4993cfed2647047c07a53158bb24c4432986550aa615643248285050205f4054818f262a4ad496d81f9211a1a4c03e80791fda12dc09080f4981302e460453158caa192417f83170d0e4c5298ed31d0c060d6432486c5264606148bc53259e9e1b32991c5d903124c8614391d105094c7e60b813318d14c761ac8c60a637049c98cc0db021d4c5e32a831520e2047c8585305901a1fd2980c0f51fd94bee9808d010786345a64dd30519363222590d2fb19ce31f46108cd3192233649829301025e157c02381c5018e2c82613c137025e309a98ad2fb19ce329465d8c4d1842334c11380c5256a04bc06e83c705a603f43959021008e01146488309186d4c4e39580fea62300fc01d8286a61f02fc986c085013d47462a9855923a14c2e29a92b8a613336428a8cdca60f0e3466953058446087463a5303807200dc640530187960f1c67d499d838a267297fd2fd0e01481e38287010e221c9c90352fd8e4e040a97dc0350072308a97cc2f125694b2e023804317f5347e30887769a2b0f4c9654c6d9a2a31a4636850f18cd345668f8d110a22345268fc5150a26347a612cc270a2a309297bc62521c5)))) (q (q (ReplayFast.packedGroup 6 0x1e0a078c0f108be005c03e802b1d3e14a4908822b1cae4a8c078845f24823a649278e9f0a52005c015807d242208ac972805b2696381c72b83b70aea3a240748ca5194e168c40e872726ae039c9948dbca6af493c9208e99021a192c326867b01ea4d5c857534b994a329c079867b1d414d1696685a2a5cb00ac00b807d1d3e4b9499ac3c726b94b9600b802b00fa03c422f8529242208ac72b8037076e15d474f804501d21c0c3ff85a32547156c2af814c8a53493c078845f002e01f403c92411d323a542388e9d254603c42388e9d249e117c00b807d00f2490474c867b096e14a485752a38d1e149c25b524fa4824daa908c58d076d03ce0799210a1bb020c86e524181e211a474e846b1d2a102c74b83c901d201140e1924f1c0e03946de80352481493e07884691d3a11ac74a8d83038603649ba4739802e159e03e924e81e3159c744812b01e2388c06c81591c0e044439b871f0e71437605b80a08e73360c0458e9b03124d2c6a84567802e08bc73e82351cae0714074856721ba1ce22b3c0d9022909ae13585e081e3159c70380e51b7a03c407980d925ce04a439b8035008a005c03e80e9005632946538d8301720e5c8108e93078a0f1c90bce99249a3a7a2b3cb211b05121e0e2820080e700e41e19020802f121c711807301ca381c90b8e970ace3a640a292a31b06038c6f2801d002e2c8422f933f096d159e2438e231b0602e490b8e9700e6038c6f2812901ca381c02280e9005647347498039078a159a951c4871c46360c05c92171d2e01cc0718de50252011407480d907a20f741eb8e951d323a4c90a92d90e6d485e03984871c46031c0718de50252039470380d926ed47c61e9807ea283410480d470f8d06039a243d35700e5101e38780a080e7047c03941179b0602e40d28e2280e7045c74f80731d320f342438dbd01d203646f28045080e3a4c229870723e211a42358e9d03863a52203cde5022e3a7c0398e99079a121c6de80d92282101c71191f1079a493c8a08045006a03a41eb8e97018e485a927c02b26bd485e28a91e3a0421fac2535141808a03a406c802b08d211ac74e8e95079e070c8f14407880e045c74f80731d32121c8a08dbca3c74d7c38351419d2a0f3c1e680d900564d7c83144079bca011408b8e9f00e63a641e684871b7a03a406c802b242e1ccc398872701fe3a6c0c48d5124723a5c1eb935e8387102c74b80bd1b0501ce08b8e9f00e63a5c1e581c31c46031c2438dbd006a03a42038de501d6381c6c180430acf45048dc4407818e00d407480d9008a490a17cd0210e9606ea039cdbd0386388c2038e9500560f4c24381171d3e00d407480d9003a005c6c18043017201cc03f81411bca0e5c74983c7248501ce039852f1d3501ce0398de5019e354404180b9015e1c7439a8f7d08be20f2039c07307a6121417c4407890e045c74f8dbd006a03a42038e9707ba478c6f280eb0282381c17980b5244e159c6c151e38386388c9518dbd022e3a7c1e08049090e00d40749240880f329465384071bca456e75090bd8cf64922203c049022e3a7c1e08dbd006a121c07481c31c46031c92041c3890e045c74f8dbd01d2007400b8149080e3a5c1e581c31bca01148f18e95217a0f64749915b006a03a491387111d3606240b98d511c0e02149aa51e38386379402281171d3e101c74b83cb0292121c074801d002e0f4c85ed33500fe354405a92391b061c648f1472d87a6052424090bc8387052400e80170e5a3a541e9848500fe070c25b472d822e3a7c2038e97090e36f4015872d1d2648261ec83968e5b01240758e07079600d407493791aa215a604280c317e24d522b3c71d2371121e6de8127026604c46f28e9907123a22203c3dd0ad10e266528ca726d10e1e1238280822f045c33c8ea0822f36f42438116851302dc6c141179b7a045c06c80ff0e4a1cc46528ca72492159c6f2427f8772156c1c4814d87363a4a08bcdbd0056045c74c845326e23a4a08bc1171cae36f46528ca7029a493c6f2414d81d20364093868b1d120b6407e872d0f160c72091c27f0baa0a2208bcdbd029a379408b802b194a329c8fd84071d25045e6de814d1bca121c09181171c4604f41c380e901b2007400b8707016a01fc1ef8e9722b7030c9bc8d50890f04cc0988e990d163a22091c02b0092011c74a8e7d02460f542c483b6822f00ac9b3814d1bca007400b848722b63a5c1ef811700fd456e6de920922b63a62904c0c7025e036490444879b7a05346f28387090d48262299364a2b705347d3cde5194a329c9274487816a04bc07480d9194a329c6c180430e0e101e229924f1d310e1e0a68de50772482474a84871d260f141e18e991d2e050424282f305f310b425b414d9b7a0be474a84871d2605346c1812701b20f0c74b85670e6e1c7c399805b004600a46528ca7070e35447d3840723721784703826b01e603c40fa915b03ed0e1e041805b1a6e1c9c050838701fd15a60a480d305e5053617c8e951b7a049c022803501d205342b480b524831bdc39885668ad3049c022803501d2005c7d085670e6e4d14810456781b2043a0a6c2f91d2a121c7498dbd021a005c0148e9908a64d8c2b3856903ea49049728fa1029a457c9bcc1891d354b962298127008a03a406c80b50e0d4906093804501d203643838017016a) (ReplayFast.packedGroup 6 0x4e7606a82b286fb0df4226539ba53601f41ed81f50add098e2f58262a7331a7421d883ea72f05749cac1c1272713dc0d7529b8ae64a6c0fa539182ba468a9c7c2c9201943ce83b843d09d243cc431538d9fe22094418538b8bfa18ba9c4c1c103354e1e15485fd0c560a042c981d52709074e127820d03a54e162f6865b0ac54e0e9c08f6709a2134c22583f5005d4e0622483f3099d4dfe32985e0a6fb057416190e0a6f74dec32b84cea6f7134c267864b08920bf40f38f66a5e71a7c97953798bca4dd437f9300a6ef1b84821537583be09049405031a43e084c2c99030a6e7091c15485fd26d70a341828280a6bf21442e3935ea6d3091c9b2c5fd0bc14d761da92890b221054223820f200943661f290d8a68717bc2f28af8a20f1dcc42e505da20e3f7a218c43120b94c0615b9262a4a316dc9284f498a0e3d222b6c69b0ad9471e1ee91c6a0c704cc83142e582860b92000c04900014a860979300a39304dc8e450b9809e42e264fc3e5193d44a632e91288f07179c3c1504d81c241328ecd2a92541170e2e191d8a1bf138c86f4f9d88763e72873c66121cd21562e78854909308ac424439b87ae0e6a639c04b18e54ca60989328a67b02f48dc5337817a02ba972c3c7266d48560969214814702f405152d1825e03fa8f0c0b723c148f610e923ca497088492551e787b6479a3a7c54f0e9d1c2e2a8870a839315440e447098aa21c221b9c54f06e54abe06692e4a41f08dc90752a78a4a4cf291bc5cf255d48862e792d0915b173c45651bb828648da8dbc321244146a611991a8a30f02f48dd5145819246da898c5e72289210e3398842907b049c41e481584722052450c04311413f9e1e792a69f5f0f641cc4f598ce244c2323c5d10c8d1b6e01f8fae8adb15347ac9002858f0b1c7f34387870e2d442f48af2870f4d0c1c38aab230e4d921c3d3430bc624a4493838714ae0adc36d835916a617b45a6935d0dbe15b29b3c2a922bd15b62d88669269215b434782b121211b6e36d9365a6ca2d4a36dc38714ae0adc57985ef169a3e3c36d935c870f4d0c2f1835326ca2d4c3378af30d7e17bc5a6914703e6188c1c353658be62bca9aed35d16a94d8e1ac86c2837f06fc0de807ea6bf3d9419a516786aa459a9aec35d23ae19cc9abd07f169d4d2e9ad858aa30f1b948c3534393ee17dc5795335a0820cea985cf4b0da1475e2de85c123ad413e11c904ea5cb08cc13882b2a55b08cc0fa52a38792032437b524f808a04b4382514d83ea45340fb5247838a078a920c507092948ee1d2800b015d485e31685d30821483e2b581f8a40b17f431651f780721ebc3828005071d3d7605b80830a2602bc7ae8420a357177c20a46f18e8a001c378439b8082033c03f80210735456e06780ac9f0b08ec7c2512581a610d27f3c2c5005d3eae01681f69f4f0dd48e64f938be60f941fe4c73827a31ca74ac6df0da53a4e35391249b7b0b1416390049b0743847d58ca782c629960b08fec8f070a7486885679fce185a294d1b901c24dca144c54d0c0e209213fcbd3179a070e2d5921e829b199c36041178bfe4ab2080c4fd1f2503c60ab873d0e4903b606d91f681d30f0c1b89342802f049c9074011994a329c0788de50022456c74c401181e237940718dbd002e01f4015814d26be004429480f11bca038c6de80e901b203b474a804908ca3a7408b870681db00ac00b807d0022117c6c1810101da08ac90840ed81e2379408080eb1c0e022c00b852901c636f406c8e57038608bc07641c3802e01f4015801108be4842080c0f11bca03ac703808b002e14a40718dbd01b208dc11e8e5701db3a2416c81010e4a1c6405940118a5203c46f280e31b7a00d400b807d01d203640088e95029a09fc74f8231046e08f40768e7d1cae3a2474c804705b2159c080872b0e5e40843f681c309463a742878ea11d2e3a6c310930b051235422b3c01704fe3a7c0768e9901e2379407185671b790e2669b935284ff09fc74c80f11bca038c6de801700fa00ac9af827f1d32053429480f11bca038c1c48dbc8e7317e42b7438981b2418a13fc59300223a540788de501c636f400b807d005632946538389090a3a241db92490b1a3d4c334866b04563a4c72b855f05b229920a6c01700fa00ac0a693351d3d053601580f11bca016c29480e31b7a03ac703801700ea03a406c8023046208dc11e8e7d1cae3a2416c80ed1d321ce4080872b0e261d6c8d5931504b209fc9a980ad1aa103b60788fa6802303c46f280ed01de32946538011077e0f0490b401181e237940718dbd002e1e0c73e822f1d1208ac72b82d90a5203ac703807d01d200ac99487250e561edc3ad83a500220dc40a681e48f071e0c6c1414d8ab605323c1c0f11bca03ac703808b0f0602cc0089246a4031c149004783809214a40788de501c636f401a80eb1c0e005c0748783075615fc74f8237047a395c74482d9240a40843959328a40b14a40788de501c636f400b807501d2036401180b71aa202b407e825924091e0e0788de501d6381c045804901c636f401a801700fa036401587b90de60dc49ae452981e237940718dbd194a329c09981311d324da474440f1994a329c0788127025604b46de8e890e1e3a62078d24f1d12005c9208e9901d203646528ca701e208dc33f8e5701ce36f416c831d2476)) (q (ReplayFast.packedGroup 6 0x9fc32e85e70d5a21440e090150dc24efc50b93f9a2c24f029dfc2c10cba1ab4428901510b241ac1a993bf0d024f023acc7c720d6179c32e86991eee0e343ac91fd87fa183c411482f8b5645c23acc24522a63ddc1c685a1105e100c1fe8759083a47f29fbc2c70cb14fd632e869927e14fce32e869916162cb49f8c439083119062e4864106691c5618e871501414fbe377870ca5db0b041a993bf162d1a0628682d306a63b8429885370a6a3b7c7188edd018e04dc34092ed1b8e063c6ac478ba7aa4e5c3708acf04fe19742f386ad10a240549cb86e1038245843c553eb8cd60c8434953e99d463a2a9f2c55f07214f6e334929aa7a70f2c38253c982be134a9e1c16d271d4efe190913f21aa07548a98ba08f174f0455247158f161c529bdca270b2a28b2933c38d26f51e0e20b8782a33f0d9c1b583cb0452031c09a82f8a0a7466453b50418b26487a7e8c04d009e164239fc73f02a93ef61f284009d474f947514f0d829e130a402d0d1100a499a75fc41d017e185c2e284009c7b02bc700d053037526f604280bf080d1fee1af83651c791f368cf810e8f43037407e468181ba04bc340477f9f7a06ea2cfc0350072116a2b7c7d10f5e0e42266c39108a90a7e27587fb0f9909fe37586e104fe0a7a20cc54d27a50a7e3738bd484ff1b9c26693970dc24fa454982b70cca2ccc2f4869f1e1a1484298853709b22eb421d83e5053e10645e6827f0a9a181c2cf856f0c0228cc1208fd124fe053c33b81ad171d167e2f485930c2a1dfc4198ff7278115be33482b70cca15bc34981d5062e0b6c3bd93db0f420d9a20cc59f1eee4dfc40485c71eca1dfc19d429f8dc213645d683e5087614dc2988521272e4fa415b89bd13821a7c286829d053e0a8451993bf179a09fc30084190d0e1dfc820836306be3afc0bf8e008eff053c0d744198a9a19a433285e90ade1a4c7c681d5062e0e0416d877d0ef21dfc3e387530fba0ff433b845508b610649e153bf87ca10ec33285e9137a27042a5838d0b3e3ddc4048811202a1d4c3e487dd1e9a0ff422a845b0832119c9e14f0d8dc23c349ea8bac83a70b2c0e94f0da72e1b849f48b3315260adc33285e90d3e0f949df8f0d14660d6c120829d19be09fc303828925e61da441893eb04c60fec30b4f0d8dc24e5c9f48b3315264efc5e685e90c0209fc2a686071e1a4f242c9861510663fdc9f6d3c11e9a053c27081c1035d4f263008669056e19944e189bf1f1a15bc1c081d503de4f240e093db05b60c5c1b086931c4e0a9c82f53db87ca1a7c3be87791046405419893c0a793199482093eb04de3a8a786c6e1272e4fa49df827f179a19a41f2843b056e26f44e0869f0a1a0a7c15093c91e1a1a1c9ed836306be070471653db9d860d940e08e3c9e1b3c341b181c11c9d41069e0904121ad4f262a686650bd2164c308859b1f1a0e041fe87c50fb2210422a845b0cee4f0a9dfc3e50cca17a41c6859f1eee202440890150f921f749ed938d882e0ff22cfc5930b2a4f22266d3970dc24fa434f84cd0a62136426e8bad16660f9433585e90b3e28cc12093bf064209fc349854d0c0e164c9c653bf94660904335843b0d3e156c330838d0a5a1f6c22d80f706420b0418086db236d167e3708b330bd210ec4e189bf06a6167c5e6838d0cc245e489f80f703aa116c83ed07d0ac94dfe33085e9277e3dda9bdc45b231603dc04d8194899b1b9c26644ed841a46da266c6e1166613349bd89c3137e4dfc5e682c109da4e0c0f581d2a6ff1a944e189bf0ab618149bf537ba72e1b849f48a33048217a434f8bad038246dc1098bd30a9a181c7e89161829e4e4a296c38d0cc2152c1f285e920d61f1c4118f770c1e0ff2266c6e1166614b4266459f848e0d4c2cf513f8cd64582296c35304b2270c4df82d3048e14b45e6859fa28e07cc92f86870b6616d4153913f05f514b61f2843b0bd226f44e08661071a4fac9e087f50fe641ac3e387d91eee462c1fe845b08aa16842cf841d0266481a266cbad099a1a944e189bf26fd133635283530cd6270c4df85cf0ba60c84160937b05fa1964296827b099a066a9f5c43b029e07040cd8199013603dc8c590f908b54fa63738aeca7cf03dc22c53e586c2389a725c4531c9549de93b918aa7c71fec27553db88763d3422a84e127b54f8622a87a98fba1ea29efc15f09de13429eec4430cb14f6e24c81c10a7d06b6279812503590b36166802ea6ff0fbc2769383049e4dfa9ecc4c30b960ce29ebc38101ee116a99ad33527814f560e084ef02be06ba3f7c7ef26014f4e33b8840a7a31ed43a853cf81ca042a7e8c3e51fa10dde2a986011eb20ddc9e543f787ee185a9e6d23526e215ba9e5cf5926e2451a8a8c67122a14f2690f8bd29aaf3b241fd8d569d7f3afc29b8e2aa78f03340564fd19fa24f029e2c1e7050d4f0e07d91e2a77719841c693bb278310ec9e050bfa0d61f1c85f53c187ca130a8f2c09f23ca4d329dfc80b0c294ef63a98808a77749ec2b253b990163fc21bbc3770bc14ede1bb839ca76b16ac2c653b3833e033485553b183d600ba9cdd29b27360e5a9d7c377072d442e33485ab22164d6c2b8534587964d129d6c14502154eae02783b3005d4ea62ca8bd2a74f17942ca9285101645ba9d2c38d16654e8e109828ca74308ec159537fa6fe133a9cfc43b0985) (q (ReplayFast.packedGroup 6 0x7542c98fdaa8e32fc4987546f81b61c1a92fc24705520d4c92f546d87ca208aa2fcfdb253a163280cc6a72031454e3309152a7cb0f1c9f24ff58d4a3fd2948c4e525214f7e26c93dea32719848c945878ce6161a0b4c5d902d13dde3308f76a2df140495248458be245ba0b2c4db06a205941a2864d28be2112918c31724613f262f8916f03be3f22a35c12f0e0d09ce26e815f09de09ca9b1c60326c521063f987f9108240e42e4833aa8d310643f9546586ae5192a33c4dd21dd519626e866ea1f343e420144798092011423c5463887610e45b854618bfe299237fc6ff0669517e2e986c4a8bb181c309545b81161d02a2cc3810b264322a2bc3fd082e151249bc127126d46760af81aa926f036c8ce46c389ba1b0a196c4e1168e2d7449b893309d20cb459d5455968e13945a8545389b63dd2a28cbbd09ca2ea2a27d0690d5913167b58ff70989513631f901aa4c3106c2f48616a2db182430946c1a28e498492f44c5a2da1312337c66f0d814a262839288a2031a84880544b885613dc2a150d3a1a61b42a24c04b0355459e3019166851b091c154828ca88f40e443587971ff210f427486d10b8a1312a22c4e52035430e0ac802e950743bc35e85fb1505134e1da849689a30fec4de427389a2134c32590c284cf099c13985e0a8873f040d553e18a960e349f0480582b606ba338c671100951068eb905c96332ebc1c68b18a87b0074a1e543f8bce1ab2a1ec0650215450e2a591431f8d50ee1d7837ea873012c0d4519ba336215aa1bc43b08722d9aa1ac15f280150ce0af8f72a017091c92f425782da13f412b900aa86320dc7a59076a85f182483b542d8db60c42a15cd1b214550a60ef916f101e0b7a975c2b70482077c19d92eb05bd509e01580292735486e1ab921aa84b17ac2f489e6a8471fcc25e54218822177c148527f8d361534305927ea83f3d94404541d8cde0d5c35f5033a0664652a0dc501035d50662fe82828b0f182c2c35417856e4fd2a0ac23f2061504e15b9143244550467e29154a81f042417d540d8886049427e8490a81702ec8dc42cd85960b32a04c0b903753da61ae8f68a70f091c9c3540788521032a02c4db2439500e9988768a8030fbc28084d29f7313f47dc5033a06620b2402ca651009133e267817f09ad4ffe7b29300a7fb182c2b653fba1a61b329fcc34b202d4fce0b981b09fe73fcc7a643398c020ce29f6c5a926974d2c7c653e7a4e60e7c1eb8628a7af3fe47a653cd9bba3ce42298f228b871a6c2e14fdd8bd63f72320c69f1ed619029dfc4e9221d448e2749123106d4ec60b291a2a50718242f3905c8c8b1e4c94145c38b86191442090392507219494145c38b92170a9aecef91dd6114c6e752ed87aa125291ace511da60d9475a483f8a061b5a320c641107d47f61eb839ea2b30e3456847cd81b6049c3e6515186a2405a18fc2c102120c7c17f51018c060c0c8ac50e787b20e7a86bc4170825408e21b93e69fdf19b42ff857294cb010401f8572900b4ec49e6478b8a121b5a3c3c43b21cd09fe375827e8f07050c085434182ca0d02266c24705524e8a19cc1f3246a4f5c8a8416985924e3c0b4907114c90cc60dd8047204509fe9ea827e857f175c32c427f857e1b8459882bf0dc209fc5d5865d0be61ab4428901527d90cb6255935c857f4f5415f83310b961e2c19681c104fe19742f386ad10a23d94370916106760adc52842bf86621e2c19681c104fe19742f386ad10a23d9442b87d910b2206437084cd22c210ec2e5833b0c7a0af415f8338899b1b841968b16867346dc0ff85c50cba0fa41f5859f04262cb42c385831fde01241e085930dde4fac3d5849909990cc63c58339065a09fc32e85e70d5a214480a86e10f060cc49cf8b168f071e2c0e0827f0cba179c35688511eca4054370869905121e0c8b0833b0c860adc3c34783838246dc340843b22c2130a340c213174d0ce613f85e70f161974356868110a23d942e583388d030cb40e0827f0cba179c3c586ad10ae216440686e10f0608fc2e38681100a053c19981ad20624fca402c65d0d5a21447b290152202435c3218787898629da340c2410b8e08fc0e0865d0bce1ab4428901510b2203483588570f0e10ec261814f066606b43409031141a4fd45164787a5da285a3c1c5e70d5a21447b283398382458419c475981ee065a196c1c104fe19742f3878b0d5a21447b286e10eb20cb42e583e523fa29da196c78b04fe1b843ac8787038219742f386ad10a2216440688570f06070480a85e7047e171c19893c112e625c48188ba7065a12ac0d68a8902b6195c85a820d20111e0e7b285e70d320a24402878323fb0adc8b0833a8f0f070432e85e70d5a21447b290150f0e458486b478783824fe453b4783951a070c543475984fe19742f3878b0d5a216483586e10f0e1d641f185c507ca4bb427b84110f06285a3acc2c106423f5c8db866b038219742f386ad10b21dbc4288857065a1d64120928103aa44fc1808177272520163e3906b0bce197434c854b1eee0e348fe475985a61d64402432da02a179c34c828906620cb49e093f516e1201616088051d7e084c5164ebf86a64352402c213178d1d662a587588f0f0b4c13f865d0f1614349df85e70d5a217437e8859101a1dbc3e38241053a2014940836b1d7e04d41108786a77f) (ReplayFast.packedGroup 6 0xa3aa74c27f0dd9205e2ea862a8b0f40a440b8586a9bf394479985131e79522e7288f390a2a3cca8cdca5f16be27fc5b193a716b5435e3308f770d5a243a470d19b0d59235e166865891a716dc2dc807e89a7234c26988e129be013c3738667082614bc9a886bc91a723b426988e129be013c46990d711ea104c29c852f1e7a134c47094df009e104c29d852f0a72012ca4588dd09d2367c6fd8e5116424c2c46b548b809e012c7ba88d9291637ea86bc4d311c2537c02784130a721b4a269d4df09a623d474a850d00c6013c03484350825134e286806500d212dc46994df00961264a7488dd09ca435c40188011fee3d3c80d9029086e134c1d650d7809e435c28b54e9a9be539e027804b0886125aa72c04f196d538e81483aca9c301a403284b6a9bf13dc03280690a0e12daa6ec5d3081218a2a6dc3d307ba1032a6bc41129961052a6ac5ad0b154d068608acb291a2b3a4bfc03f26810d1e1a384e709d22e521a3cb7709ca2db212ac04b009e125a0b6d4d709c25354a6d816d09c20b3c12a83471ee625421a3c4e102da0b3c12a84e7068e25fa866d0cd015d536ea6b8aeb27aa2b542739433157d53660af8feaa9af138436b54d595d626ec4db82549c7b020c71e51f1809e47c2a69c6030d894f8633093e0a9a3084c14a4dcd9dd237342298ef4a99f218c7b5944786ba4c023acc675288d1b460a781ac8adb182c12085f70ad9131604d8758867b13a421e9447098a0cf443185c70da1533680188171085528ea518866a9970f441db53f78c6e1ab21fac66b0d4a175c1fa93f6857f1a9415f84d6a99310e433a85c2a98f19cc36854ab8892112c2e994aa8cdf0d5c337511588764452a62c12509a53fee1f88414880b152c2f68ffb1f8d0bd606782f487ff10142df83fea98717cc7de54c19ffe41a48c954bf90b252f68358844a97709041ae878f8f1e52ec31b91d4a9773f7c319878e95cb10545728294a24317bc89054b98bf65072a5bcff910d21fe481c949ea96b08dc0fb54b384ba2f6a89cc6b922721852a58c091005d469e2f691a6a7bb1a949ee54af8c8618ec31a944186ba4d7e8eb944126be1ab2a56c66b007e00f418054ab87ea19c24cec04713394d9e2fe9366a9530d9428d54a7a94e3dda82ec35d20b9529e8348ffea94b0994060825ea223405488854a3a0d63ddaa50c35d1059527e1ae91bea343126c8d0425b8b96096a8dfd0130d9a171c8df549d88a6371aa4dc5df052952667e388570fb221643e3843b071a44b47c9850f08a91b8e37184f4a92b10e4a4a4715817e06dc38a549788760e3422d5495893611522d2c3e5087617bc1c6869b0a962b247a687870fea1fcc83587c710461f647bb840307fa182c22d82230796030c09985a4a4ef0e3493b91928d6717941c683e51e9a106c35953dfa7be11529dfc675277d5246304901290a7214c7c0548f8b2a3ddaa08d4110d69515ea278f76a80f1654a2e53df8382515a933c43b24cd4ede32593dea693458498553198bce1ad2985d3c11f8a3ffa966c049008e161a840c3af092d41b68408724a07b0d747ef8ae79faa45a2572c3a103fe161a41bc4e9261620da571cadf0f0e2a8a54fc669153d096e12d84028b4b4b342d24adb8cce43da569c1df1d6a3f2c73c4ac99e9a49ec8c94abd881a2abe1e983b6953f17e42d89349214a43b4314903d0d1d239e06882b291cb0f7c98c43ad955e2a7c4728ad315ca0eb455e86e711ce2b241f2906d291e2b6c1c6949115ce13a48798f250c123d8c1cf93b7280e2b8aa48d49115c9523e57288e515a6519e3739466a0db239427b8ad2a03f18248794cb787de1052473c8e515a609cc57248e595ca0eb455e88e511ce2a7ca4a85fb20da1384285850115ce2b2433a843d21821fcc80a87e11002523c239901f0a2e0e840868417081e177c1f683f105220ab43728cb7059a4244187548f875a523c55e506d95ca2a7c1d68abd29222b9c273867520da2b2421e90c10fe640543f08801291e11cc28b83a121ad41b657294950bf61b94333906ca92b2a7c57283ad157a2b8ca4a880310023fdc7a790c1291a2b2457385012921525654f8ae308362b941d68abd292a2b242808aaf0936145c273949115cd525654f8ae5075a2af48608ff910d2523457394938a16524636c86d2a91f126c557548d89ce48ae33a901ca2270fa41f5947895cb0eb455e8ae524562b4c9558ae709ce19d4557865d0936444c28b8417291a21448308a9ea91b2b949158ad325562b9c1d68abd0cea139c80a8f4f0d921714414916f15914e060af91d2a4574e04915938109ea2b9aa45c4711e594e061d68abd0cea2abc9c093bf15914e0626c83ad07de13bc9c08411082a109c1db54218b2621122a2c507038215127e9c4e51fe51dd62729013109a218a2a2c42b0dd612ac2a243ad91ce239404bc1250a0e3e1c0d894211fa60834104948923621dd42488097075a195c1488839061d52260a4807f07a60f742094fd38a0e3f4c8048295075e094c166542181a60344a10548783aa3f6a915c27f155d267610b899c8e6b1cd43b1922aa90b1c3c08554838cce1af2a40ce431c9a114c6da4ec586c63b12a3fc0cd056551f67bb838d24ed515e24c845328ad43a634e90c1087a43a2a3dc10b032951e6009874302a951de42b86aca8eb4e148348fc6a8e7))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c28685d70caa15242e78d8315da2ccc34f82b7071a3ddc20e8c81184620240ee8133089e1d4c33b91e29a2f160c1a585530aaa438c1ed86870d16154c5ad8d231a0633ac2298d2f032230b267ac5cf0c9243da2c1c34b11460c84052850d062e0d143248cf51a2e1a34373827f0bca17642aa92c316ca297c49f8b5f12763224690865b244a181c0ee885910ae41ac40c880d0ef6158430a83c5052e0a8486190730b05430e31e867705ba04cc7df4d178d1253fc69a4cf58646175c32a864f0aa61554324899f13462d6c13f90a7096612ac82f90b9085a103a659c2b705b50bce15b8752814b0d2c05283210dda0c0c1a285530aaa0bcc5da8bbb15024e9c50f42f38696029434383210dda0d142ec85590aae0bcc035806319660a5418481a902b6430a659c06300d601dc181883901a6345c20d89f10b37154c2aa8b2d164e4e9c52842f3868a0d2c05286ed06061a1c19182b3064a0c8418b85530aaa15642ab91510b362f141798015246e48840178cb30b2a26c22cdc345014a1bb4181834b0d0e166c6598cf526f533ce60d8453195532ce6598c6f06c633ca67ac29d194a1aec658459b868a0294376830306961a243438cf5258e166a67acd2119ea32ba963c5cf0c92061c0c486c4a46f154c2aa8bc5244206fc4658893274e26c2910c8f1111e231c14e89b48b370d2c05286870d120c84376834500e2166c18481a1262d166e18186530aa615542cd8d1707a2124c8cd849b141a2e245c193a714d5345e68b8cad19eb0a749bd459b8b364bbc695459b80e201a432986550c9e19240c28173216d02961a586530caa193c2a985550c92029496090e30d1601c41ef859b2592348c68c850f1a6634bc0b981a50312061485b459b869615542a980a511460c842c983450bb2173c5da8bbb1502179430393a7143e0c0c5e0922519d621644068615052e0a0c2cd818718e1166e1b18cf481570acc14e81df18ed02961a285530aaa02945da92c7177502961a583451a6a0c8c85380a526f60a7465a8ceb102a0acc5f780d51826346420d91e0814b0d142aa855329fe2f1c2cd8321150e268c4cf88a31916088c24c8303179a489432f88570fb2029484884af17064b0c21c93f505ae1162052c2590aa6268405a9237244231c468c81b7083602940558beea9ff228c645855f1f5e340aa7ecc8b196a09745f7434b869615542a9865529fa16ec118830ca9fb0d2c1ea83df29f3175c20754f38aa6155403ac07700ea16eaa78c41b143d44d6303928c998f061c95d452784fe2d921a5c6490d1e44d429386490d261b9c1a581b5198e2fac35d92baa04f3d9c8134cc78caa3f5c1868f7d045a0aca1a5c345226a1924349834b0a4e1b9c6638faf0caa154ca7b94f318b231942af8bb5061a08b415980d529e2319a9bdc5530aaa4dea663d135198e31bca7b94f38caa034415982090619331e663836119e553c620d8b26a647138c5d05307831a42c2978c6111969149e2eb86550c9e15543248526a26b175c32a864f0aaa192418185278d1e1a4c89a86ed096614e429390b908194b3e2ca937e869715642a9834b03f24744a7551358c921a3c34984ab0dd90d2e01f88b30caa154c2ac864906960bfc89a91a9258a038c7f6815b216144d632a864906960bfc2ec85530b9e156489a81f7050a060465e51358caa08ae115830c997b2fac6304ca98aa6156413789b9846607da2cbd2f11a550d2e2ec86550aa60c3436d826f05210d162cb8aeb19522a444dc8cbd259e176432a85cf0c924c1c1a58345226a05e436252cf8aa6155432492cf046e53c265ec9b919522a442cb8aeb0caa19241a482fc937326e4654c9b70b2e2bac4dd85d70caa173c1698ca9256a32f46c18553179628c40ef8c8a9953165c5758ca9260e0b4c2a98bcb0ab20c0c51881fb03be0d4463e4ca98caa4c8a2cbc6550b2e32a4991d2cf29e60c32654cca9197b4c1c1698553179615641818a3103f6077c63e86bb190d1bfe12082b706ca0d8437f90a29953165c5488ca9197a4b3c1ab9306a3bb1b6c8ee52cf8c921a3a65eca911952165c32a8649197a0c0499183e10d0a060c9675323952232a41ab85970c921a44983c6ed1e8b09fc5b14cbd8aa6164c5e586550ab2192417b94b506063d145ea4ca98b2e154c5e586550c920bf40ea8ca90b2632f4181947517a932a62a98bcb0c92165c3498b631f5e4c1c59845978b2e26e61908a908b2f154c5e5831729ee0a5c4da8a3106062f541698597115a26ec4db85590aae02a40178ce102fa154c5e582b70cc6194c32a89b905ba03dc99149b98aa62f2c2f6877b28ed165ea7b8297062e154c5e5832111462a444da8a310606165a4dac2b70cc609040ef90a321120b6a2cbc553179615545e894f90b2e166454882b7102a0c5c19589b513722f541ad8259195251c4a7dcc870abe33faa38c5530aae0e72654c5ed0b26198c0c5817f0d5a238442b877b256651c47d78ca9214d51c66328be7189e02fc0979470a9f32a4415b85531796198c18b8fc914620c0c5ea85ed1662515c5b154f78bb20a42a7ad25d01523fb2a79c5530aaa192411894f18d2253be1f085ba997b164c2a98bcb0ab228c4a5a85f1227e2a443319085056e03dca144ca98dda09fc9614c63997a32a41b28c62a9db154c2aa8075085e16eaa75c5d90412) (ReplayFast.packedGroup 6 0x1b542a480a7014a154c2ab832306420c941cd8c2b04564dbc6314c2b8b9e18b4343862e8dab152401d80a7006202942e78c59185634046318321045618ac3168689019e348422989410da908ae13a817b0455318e0188ce698b3152401d8169014e08f42a4803b062e02942a98321064a16dc3438c59052e03348488bc50552232c44988f5936a23d262cc0a70a9200ec05285d90b9e18bc067905b21212fae5f28cd307f63362436d2d7185915265f580a7006202942a985cf11460c8c190832518b2152412c835b19ce31f42db886d178a077c4654549814a00c40538beb11460c8462c85d90b9e15240538321006202942e7889306b621b46734c598bb2173c156828306b6339c3438cea97d7029432a91a320e22fac6538c499eaa223a5f5c65520e2468c05385d90aa646147db8ca7256a231c4cf81df190d21b6192868724a116666238c4906ca3112053c86d0b3232f40538193257508ae8d1835a814f029c32a864910da166462c8301197a17642e7828306b631bc1158beb18b60d846314c6f911e05a262ccccb19792fae1b294b318b12f8632985d90caa173c2ac855705060634054817b2359166601880a50b32029415480a7116619543248be106b652b41808177020e4c1a5f0c8b3006217642a991a31f6e329c4df88c7133e245c32f85ed28ae24f2436c0a7014a53dc154886d17c205c48d14be18caa19241ad8183060121b605294f700621666673862319d5160e0699250883b32c4643825d17d908ae6508c7904ba2f820f6c221044a31da053c5530ab219240f6869325b652d405383530c920c7a053c0a50c9207b434886930c46154c2ac94b50b6e4b6c01f88b30caa0d4c17f8107014d07b60f6803f116602942e7822b0c5a4744654841c845700fc45985530ab219242db85b9296a1a14969807f212a4b120f6c0a5073a07b4115439d8c921a4c310869084570294018839d0c9208ac3478627257d0e76637822b8c4a188468541ed807e0f74459865501a60524115807e80630294324859300621a3c0f6862729ed07b6324859300621a4c96281ed29f20b862aa8557090a0eda0f6c5930062192434981ed00fa0f642e78593014a18b42a98559055207dc95e839d0abe33fc67782e119a50e7663e8c7f190e0b860c583610b0507b6324859300621a4c2eb81ed07ba0f4c20741ed8062029432485930d2619542e782e10c5a4b140a0830d0aa608b40f642e1873a00c42a980a50c92164c34786eb176a1a4c24c84170c4e166443682e10a3521b627085d70ca606d45f592bb099e137a2ccc4990a2e154c170c8030df245a45ad41ed855a2f12053cfed0b9e155c92d80a703d900c62c985cf014a00c431586890642228c1ce85990cb617b418b85d91f8e216442b906b0ef621b401d88c70506223c49e81df190a159422982e090db00c443685d920b521b643685930b9e0294018862d085e4242436c0a50b9e164c01884290c5916662c985cf014a00c43168553133e268c2cc86d5885242422ccc42f014900c614b8317073a029430685530b9e15546c18d17008200c443686d5133e26bc34486270b323f1c42e893d122e1bf41c6836d19fa472467d4d838caa41c268bc321114602942c9839d18a61bac344862705520a5c18b8d171f8e195442e86fd1b062a04813836c9b07217437e865b0bda19541b68d83143e409e98492dd22960d6a6c1c8570ef6216483581df190a320c2b282db05c2145415d8fba9a2f154c5da8a87144e197c868885d0dfa0db4984816906b5314e2e7862902d60354848439d8b2602942e78649138626fc1ce86290c56423c347816b01aa415a1cec0a5137e270c2eb85d9073a2a4c190841d18a6345c6c18fed204e4aec0ad81930131409e2eb85d9030e05c404c4d8395260c8432a86490602154c1a9811f23b9345e0c18ccb83224aea629c0a5138626fc324839d15261074190865519520c0496280e3031a0294324839d1526270c4df841d06421954654830102ee42c22c1d2e918b1107619086490caa154c2ac82fd083a08cc15481f6883b195432482ff197a49740c0816f21610e762a985930bb2173c169839d0b060c5c95a8c5305021072629c9bf0aa62f34052829702d22bb44da82a91465166e9848c608b071924349858305a64744842859b1976314c630459b85a647442a98181115a107620e8c7c8b0726fc4e180a50b9e18b41ee8cbd0292034ca75807e873b154c16980a50dd619242c986550ab20e74349858303f20c1403e80790b360c42663c67721d1166e09284b68b070b4c052859b06b6160c13a8193198d160e2ec85cf0a910e762a98bcd014a155c2cd858303262ccc1ce8ccb16c9166e4df81688b070b4c95a85d90b9e0d6c2a4c2a90505113e9d48bcc883b2f340ef8a32869708dc4bf83e1247d0d162ac8557204d02aea278560814b0d142a985550696160c2c990e30d161a1c19088a307be0f6c68b80a51a46340c68c80ab15fa33ac1fd8d2f03262fba055c5d90b9e529c2298d2f185a063c0c8859b050e27c2052c345069602942aa85530b061a2c11e94f30d0e0c8487183b907be0f6c68b807111464b042c9831719ea2d9405593a519f902ae2eb86550b9e2d9454986610156360c5768b33056e0e347bb88130f0233ec16e80f7083902ae0558a32883b19842aa8bd31382)) (q (ReplayFast.packedGroup 6 0x325664a830925c51c1e06e87069a6b18341594d178aa6155468b4d1f847a409268bc39d0b7534062ec8fa501aa0a4267fc663285133f61b28cc2987b04dc0948c3c992b01240238c9499f704d46614cf99c0246e2604c0c7181133be1698fc099a70bdc96d4cbf8c921a4a655c12728dd32063b2872098cb154c2aa86251f61316621c845a814f51c40534c419a6a4bc468c40ab8cb617b40554c3b988231642328469187531666838471187903ae02580eb1809313e1e982e09873044439d87ed094d308e05f904c97cf0f7425b45498c4e48ba053c0a719fd0bfe2aa85572995029e0538c230322334a115cd372619029e11580a7197e03dc112822119564254640422b8a92029c65f8131045630e406d8c4f17ce316407e923705fd31660538cbf0aa6156416982d91902334c13c81fa989f08ac61c80db008a152467d80a7197e04c407b80350aa6156406182ff01fa0b4c16c8c81212a4b6c0fd8cab1a024bec67742ff81b6011467d80a7197e04c401a85550aae1c94395873120420ee41de8cf9076e117c088422b814e32fc632872b05fe3204994822b189d30162ac8557007652c217fc54919f6452c62c80a7197e04c46028c650e5603dc32a864919fa0b4c17f80fd01ba49446274cfd814e03dc84a8cab008632fc09880350aa6156496d81fb1a0233be12c8d1e98cb152491b80350a9233ec62c80a7197e04c48108043180931661dc83c9077a42ec67e4549814e32fc09880f70caa192462c8c4f01ba1524169830101fa42543928cab0e32502c6024549980a33bc6328c59189e03740538cbf0262152407e87250e32340e05c91b899df029c2eb85550aae4b140d2812529ad324e04280c1013d152662c8c4f014e32fc2a4813101ee00d432986550c9e154c2ac864905b23204669803f212a4b6c84681fb060a09e46558d0104b2324c5f380c1008e4c343888705218642da62ccc592402319262cc0a7197e0d8467745498aa6155410a8229044a3404655862507be16ea1cdc5ef24f108ae9288cd281630a0c1ad40a799a6494405890e91a6e313c1158be70a9232ac62c80a70736340262cd0e9189e037405887270bae03f4099812719fa30e495383dd05c210521cdd0e91a6e313c1158be70a9232ac2ec839b024e30e43bbc3090529152606091cf26190e6e16992b519020e6c0588c4f04562f9c87b90e91a6e00d42a480b718091526111930d04b2077c623860d23690e6e058854918ca034c627822b17ce43a469b805b261a09648e78cab04720e6a2a4cc4f04562f9c05890e91a6e4c3c12c91cf195608e406a839b8566189c681422b989e037487b80b121d21c9c8138c65025e03f416992b519020e6c115821f044632ac0538d00873702c402d839b0d16340486192210e6e1c7c91f439b819e00ec67e8c591a2e0efc680813f19f208f47d0422b8162313c06e90e90e4e319409780fd05a6334c1cd8cab102a189c2a4822a873731940978c4f006a0314382871d247d02c601a80b11926011c91b839b1956086482b8c65025e33ec8d691c90e0a1c743bb91cf19a62f9c0bd8c4f247f46e460251ada35a340a82bc39b195643a491b8d3720ae473c9868c4f240305cc67f51cf8aa6156412c825d239e32021cdc39b247e31921cdcc0524b62f9c04190e90162324c91b8047239234dc01a812f0736320410b9200a4b730140588c93246e011c8e480350aa615648d48c81042e334c0bd8c4f0116061c632812f2401348606e8d20a4a305fc67f523f99a6062c67f5237a29633ea058ccfb0162452e05e8c048163452c39b871f01623012874c733229643a2910cc390aaa155c1dc91c91a2e1a2c68083c119f20edc8eec45f1079345e1dc86550c9e15543248cfd077e4b8468b51c9a39233ea8e8c71b269947261e492fb0d1633f28d6c6110d0e3402874cc93235a08748748d00a35b1d8445184871901452e184931b187143de023804519260c2461c50e98d0e340a39ac0b10e6a1c72861c3b918b20f0485dc2e119f1425632a864919520bfc8e8506581b642ea82bcbe7204f061c6694d21825e03f21cdc39b04b2027a68bd0b919f11e8e3d1900297fb02e40628bfc945318243058a2899e7188c6374ccb8c0e3fa22c1c5cf0b0618ba63fd4bf1f8d31de372862a98df53cc9d04c638caa52b432494f498b30f1c1e68cfc98a717641474c4784724e72615d2d5182d26e669a8d030abe322a47accf3195d23c661692f518ad1b5697a8c46814f154c2aa83df25ed0296422941f260100c62ac855300620c0c05286490dca423c0fb86d511e222cc96290e50d1e1a440a083990c4a029c15688d2814f19542a9803b295a267c44788c703be029c48b48f18daa00c405286490dca173c35f8c2b06a20c9405280310dca173c314816b0aa6192484780d5178a26e41908317052e23d462988f1136a231a47ac8f5119530ae36a89b906420c5c14b86490062173c05286e50d7e1af42a986250d1633d40c5835125922b645da89b5150126e6052864900621b948478303111e224c62986250b6e1a2c83292c919ea287a36ac5590aa600c418180a50c921b9484781f70b9e1af435f862b0b6e0e642a481910316342c34594fd10da27fa2a4c5cf0c921afc0c986bc8737154c2ac89b8814f320c5ee83fb190100c62a48031014e31640c78d2a814f) (q (ReplayFast.packedGroup 6 0x3aac1fd8d54925720ac01f8041181219a42b88a650b262472421c03f00823dc442c8819101a24ac4978669108615ca497c92b1ee221447a78859101a20ac036806b00de01c44cc891d0b262582495cf7110a23d3c415806d00d6010403780710d2e006483f895a908717543548259105601ac01f804100de0acc30286690ae216ac2c9891d134a41cc421491d8c123fc247fc03f0082247247bcf7120d22f0a2d2c6610b49227e2c98595243e26a243bc06f00da01ac0388019105640a436489a90c1241fc4d9487580de01b40358071003220ac42c8851101a3d3c8148875113e1824915887711ab091c818489fa0fe01bc036806b00e2006441589510cea1b341ae898711d121d64158883129a3d5491589a4869f0d3c682806f00da01ac03880191056227c49c88d510ea3dc442c885120d63d3c814892f0386487ca10892a91ab0d3c49c8d05113e197c037806d00d601c400c882b048e3d5449986090bce1ab488b88590ce62034818892e869f01bc036806b00e20064415803b007e2df447b85ef17ee21d41238f550c060d3c141893311aa0a5c304835d2026219c40686150b26165447f4bf796fa341444f882b17ee24bc83f921f1266164c30493b910892fde682889f00de01b40358071003220ac81494cf22a223525becc0912552996020899b0d2e26ca4dfc045195526de00c921f2052269249ec93d10fd26be123860305050b5e16b845a933f0f94879498f9ade3c9c1fd8f36930f0944a68497197fe26ca4b5d2b31785259631d901c92c3006490f895ba05226524abd17124a5250e2a59054927b3d544cc49278bce1ac248bc5f321b124061fd90dc90574aac41548c782fe3dca447ce411c9636ca415c9011812267c68288c7127a2ffc44781df1056223c035803f00de1b9415989b7122e248614e8e5c905730244cf88c703be20aa48bc9b71812267c035803f008201c426e8917086a263c1c6841b1cd520ae604899f007e0104415891682cb09440b24901927a341446389bf120224844cf81df0bea24f433286ad10b241ac8a989169243231c4808665007e010434b86690ae226dc2c985ab226a26ba480c06d00d600fc020806f00e2223c4808bc5123b19a4897490198922404a5389169203164c90f895691ff487c497434f869e2ff246dc3e32201040604180b723c9006627086d717ee01fc080893d02022fdc03f88db00322484274891c91f70a4414985df0426535a00cc01909c245bc65b83b7243e084c853829491b704045fb807f09c204947c381b102be070449084e5124d21f633090a8820323ec09284e10362070447d84e11f0e053c09281b117ee01fc9c880410dae34144a18f550d2e25944b589710202258447f88db12ea21f44ad85ef03be4eea46dc04109ca257446d838d06ba3c1247fc90109ca23fa4b8c4e11f0e04949f9496b807e010448b899f1892231c1c681df02e639b24b2cf55029e174c1f78173128e259448b8971261626fa4b2c96511b625ac43c835d2065259627289012616261a4b0c8c71152139445249478dca520a4a1c4350822174c2ef817105224c4415948fb97ee01fc4a1894711f6006427086d7122e241c27488ff196e0edc90f82130b260a541498d05047e091c14b8899129221ca4abc9b70b2a26ba4a4d42b1089251e5fb807f09c2255c4a3494397ee01fc4a4894292af487c10985a9052a0a4c12382b2929313840e189478032535c2e9866914c9250e5fb807f0032138436b90bb076e255c5be841523560a441f182971286139c274895b12ba2584841860b259e25924a1c4e10826105c4a18949129a13941c685ef0cc249e44a38595210625425bec4e117ee01fc85d8019076e32da4abc019076e13844ab89af133e2df465b897096fb19842f7838d09c20f94271898f082610ac20b8b7d136d42ee270921f0426526c14a8411214f0a4c1238625056530463739482981f19ac16093dc98170e345e14c098cda5182601c79926012ffe1ac8bfd848e180c9884bfb809a012c32b831497f30134a4d4bf7809e01342708bf5a3560a525f9d24b23d64ca25ecc0bd00e52df62ca927890db164ca5e47bf8bde4a62214c0a7070221b2170c2e100b610a43df819318c11efe02d8c6a88530b840c4818719c10b8617080b70852300c0c58c0c88530b8405b805b17ed0b865f6805b17b6062c5f2405b817e02e45ec8c0901720b845fe85590aa646a45fc803b0bae10543df92a7007615645fe8553235202e45fc82e10f7e012c60380a718ca30442af805b016a19543248c0b08522df45fd822d061201fc5ff813b24622fca5bec0a706e2157c97287b90eae1eb498a839305a6114c7e08bf288532ff405c842916fa20546014b7d97fa319465f47bf8172301c0da87bf00d222740d447bf81722fd4053837117fa3194608855f00b602d42a985550f7e302c970846b074a2df44a587b90afe1eb45fd8393045a114c962807f02862fca3dfc0b9014e2ff402c80b5181e2fec972857f0f7e1d948f44c0f809a413c96242e197fa02e432982ff07a2102c60682e1092214bc95c862718250b8605c8bfd014e319460885590aa646a45fc855f07a2102c6068c0f05c2302c2888c0b014e429c229818f17e5429e2a98b4d0a6a429a632c3df18c9415e1b883a4a09b0ef48105027878240821c4c3890e01) (ReplayFast.packedGroup 6 0x359a45ac0190d1a426411e911e915f00647c286251e8115261ee8548915302fc9a948a587860f2c78a489f806a00cc69d489996b60adc442824116b6077c2f882590b26226444f877d0ede097c9ba829716c617ec63b489f856e2d6c33182d305b60c5c333921f0d1e1b948cd489996b617c45b2893f2446222612082b703be198c2f8885910ae2144835876f0ef63d945e1825f294a32cc16f833b078e08940988706910b198c12089491f920d7c05240978032025a441c8831c7e0d7c717488386ca3b1243fc037232d117609681108133094c04c445788ba18d422b485d8f2e40e47fc885d098621e62df86b090ef006403f904f04761a3a43ac01901aa3e14827868e90e7060c0bb81a890e34ed494e910a90df17e42d892029057006402590668fd33c1c6af83fb1e0916ee32e903f273d15c601c83fb078643c2228c17f1d690d3e21e84c284a34c040ef8f651e8d0596331915680e3199c37390c480df1fa40dd406d86a201ae2fd86670dca1afa020c67509ce1b2201fc38d11ed0066682801880771b94a5c40198ae20944437882b00da01ac0378071003200fc15988850b7621c41ae82b72922218c7b58335047e00ec9d18882807701bc036806b00e200642b88251007e221441585bb10e20d74a48886302ca0104444803b069e19842a5867308a116ee128857100824544444403f8ae20104128888900760d3c0b286610a9620ac01f907f10c6220c3398451230a21c2228c86f056e4e6426d887884a301040b28f5512e22ffc415806f00da01ac038801904a21144a48425190ce218c83586f90bca0d3c44f90d6808315c40b28fc710a23d3c01f8041048e21447a78859101a17b41a7882b00da01ac0378071003240a412889a5243e164ca53890a84a320ac037806d00d601c400c90290c1252441ae903127220eb2020c1650ae23f1c4288f4f007e20ac036806b00de01c41598885003240a4a48888306ba0944438403f9eaa20ac036806b00de01c4020403b8ae20d3c415806d00d601bc038803b007e3d542dd8fff10a23d3c020c01920fe40a4441403f82ca00ec2b8803f00761aa40b2834f10561b1c020838d1e461bb41a7803b1ffe05941c685710bda01b4035804100de01c400c887509e23c8201fc873007e242c2ca921f121121ce01f85ed069e1984415806d00d601bc03894a70d5a21447a78019243e21fa2ddcf5510e500fe2f6834f0cc2156c2c994a70d5a21644068873105601bc03882471eaa16ec4858609206100f63048614807700ec2b8887702ca0d3c415806d00d601bc038803d1366182400c921f0b2600fc433901308a30d749c888ea807f41ac44c403d97fe00f42c9803b0ae221dc1a78165105601b4035806f00e20acc442801904a221c41ae9491294621ca01ed21f007715c443b81650ab601bc03885bb0076220c5ff89a8807715c401d886f17fe230a01dc8a5105619cc2b88877069e0594330803d007626cc47585e50b2a0d7415b85c30c8a1ed42b084511bb500ee415860b0ae205941a7806d00d600ec01f806f00e20064814886720d6203445485e50b2a3ddc30a8297135e21ca454cbff110922962b88877105605941a7806d00d601bc03880192052219c83591511366165444ccf77121d21de7aa8889108717ec4a3457182ca0d3c415806d00d601bc03885f10ae2077c421801920fe21dc44c89a92052219c8359193121d226683f81df00de01b4035807100320d3c4158f71298221447a7887fa052242243bc34f105601b401e803f008201c435086670dca17ec4a38e6f1b72322c73d838b070a114c07d80f91cea147425b845f0902120c7d98e711bc60ad48fa92871e8d210e2b8816503be210c12c806d00d601bc03882b300320d3c43b9195136620ac43f89a52052533c8a888e890ff20ac90f8593108a20247b2944711d2094612893a290ef20ac036806b00de01c442c885120d63d3c4228593136d210e12c834f10561b1c035803d007e0104037860d053a0acc7308e591cae36dc2298e5d1cb61aec29886ec8ae309640b2806b00de15c44618843056622f414e8899117a0d3c035804100e20e3475586e7115210d420d8ea6908715c4461834f00da01ac03780710dca17eca4180191086218c7fb88991e9a136c452457182ca0d3c33090d110a23d3c2b888bd108720ac036806b00de01c400c907f205222d22b8c34f0cc2434442c880d10561824942928d208222d20b2c34f105600fc0208165115e302434b86690ae223fc46188bd0b2621bc32e8609251905960b2884310fe24f4123887717fe266a43bc82b0c1201b4035806f00e248942f3885910a220347a78019205240c44ca4843869e1994415806d00d600fc020806f00e2302434b86690ae215cc2d588ff0bc6220c4448a290ce6006488b4165905600fc0208843125620c47a78165181219a42b885ab135219cc43b4165905624ac4198f6b288e210c4cd866711c605944ba86e7218d0596421899b105624ac4198f6b288e238c483816512b9241e49588331fee0d3c415843b288a241a495c8431256241c421892b133624cc333834f105601b4035806f00e217dc49786e5128e1afc1a884db11c6257c21d893909ba25d249cc4e5296e5112499c5e30bf6241c497c259105601ac01d804100de0acc4cc8609053a185c20d89750dce)))) (q (q (ReplayFast.packedGroup 6 0x27e433294c9012e281231cc9e913f24aac513806b00e2288c50c86090bd23e0c50884e51fa63d3431c86730fea3d9c510880d282943de16281f6a1e319ac190868ea1d30adc19a43f587e60fd286ec2c106420c02442c2b71109436651894f113e1435e2f4841b0c35431e21d83e5071a464c564909d1022143c3e483fca13b0e3484e919287ef1824120829d06ba4cc47d991db10620fda862c665056e5322861c07b226d42ee6fa83fb1a8134fe69f83fb1bad42e66a68e4307f6392285bc237047a0c0285ac5e908365172858c5f324da4302855d4d70bbe42a66f1820d0529429e3058860a1331dd41d65091856e250a844c4e709d22e5a841cb9720362c723bac2130ee941e617681f4a0e7097498750698066030481050678bd220341fb8822987304b461c505f89b644aa82bc6d90a091c5e9aa83fb0e2d415637390eea09f154c3348658a09b1ad42729108a07f1ad427293d6a077139435a86cd20263fe48be5033925644343c350098c02480a802c2c105f93dbe01a812f018a1bda39ac2190e6938f60a29358930f02dc71e47758b220ec414a8253049e0b34017811f23011ad627288690d9a139443490130c7613942e284bd0a1a21a47e494910d8e1dd435a92530cea261c8198fec8eeb21a442d84e51edd1ad683f87750d6a1394434909b0d991dd635a84e510d23f2481b90088d6b210c35a90050ee92e1e33385ad20f24a4c7e88fc30d1a0f740a588748d6b1ad42728869170d40ce27294b6970f14347e494910d8e494c36686751f2e2cea19bc643066d1dd627288692922216c5c390330d9a404c31985bd0d5a41fc3ba503389ca21a48c14473893211ca5c3c4e510d2460c2728869202621a442d84e50b7a2e1c8bb86cc970f13944348fc9170e13944348fc9201326b404b46b58a1a12e426f86b5200b402403546b590d2402442d86b520661394a48850d1f921b1c929843b0d9a404c33a85c5097a405ca5b9004a06714342728fc929221b1c92986cd0cea1dd67cb8b8a8d6b1dd42de86b4a01313944348fc90f2e46fc366867520661394a488fc90a1a1b1c92990091fd940ce804907f0759402628684b906a2137a802c06b1fdb3e5c55f4fd580d6137a7e4c60b298d3ece1208609053a500c131448f9fce4cbc873848e8e7f1cfc38d4fa987ca4a3c8304fa58136065a47dc4e10dae23ea7d0c42f08213e2e7c5934c9f0f02540564cb3849a02a40adc15b212d26d61ef843491f7139427184e1136a3f4490f8f4304263e5c1d888fb052a526c2088247115d26d65c489b1012d1bfe33181df0dfe26d4659836327fe1de27c2c5f90b6218b27b3c69d28d93d86305907690c30d747ef88631ed61be4357863710c13c1e42b91689dd319747834dd1807237447744f55806600e41f285e921f23c1a56dc6e715b53d2626e88429e8f10cc15886309e6f039c9d64b578b622d5a655c2b719553c9e30189489e2b090415b8033006e00d4a23835d0f2a1e4c3b7877b04ca0b7c31991d69ba300cc01c80351ac206346e84f078876167a680c2df21120992649c5ed1f8e41a401b80390cb615925f8c0c104322fc464940198032340244ec019113905a600c8168994f00646534be180322f821a2c0190689234e00c88d287eb00641fa41bf803206fa782c01923e1235e00c88d6953f006454f4ec580325222755c019229d0b3600c82cc84af006412b4ea780324eaa751c01927653a4e00c9382886300642184c73803231ca6dec0191b790b1e00c82c69cf700648274e7580324cfa738c0191ecd39ae00c8f8482cf00640b34e6180323d2272ec0192361396e00c90b490ab006442a4e4b803242aa720c019216d38fe00c90b09c5f00648484e018032417a687c0191a1d20e600c88389bc700648024ddb80323fb2425c019109536e600c8fa49b6f00647d44d5f80323e82017c019005d01fe00c807e9a971a8c32c4d17839609c48d4914d0bf24aba682c01907ba40ea67fc07d267607bc1cf4cf98cc252624afc04912bd32de34e911498c70d4c63144058d32101219ec6750679267601b899c84b7170412d48378cea20da4d4c65b135132ae2f88cfe921301244844bd980862f6263bc3df1a2d312632f8cb298131984a4b4bff8bde51f25fec5ef24ed2fde2f793ba8017049c0054bf38776415a5bec3f10131121e10b848694cb140465b407780ee53b2514c44528750c7e335831e936f19ac74949b38cd649724d7c66b24d50bf633582fc865b0cb4a2a49a98d32450a4d2c67324fd266e33192ea933317e49f649958bd64a02296c69d0a591fee3fd8ea292eb13947b0497180320f8411d8d0e8ae34cdc2898e008017036c07e400387f647dc38880a10006002c2b8496186f24dba2c4c5892171257e063904c8127033c9e3932b0566024c30f495d87f622a24adce3b06c23b024a8c6f91ed60adc91185c10669253633a94408b93172c2e4869d08764454a1149498cce1b124a3c5d3081d24f632584929267352c72383fb1c8124be2ff921a92573d3493d8f76921f4c647ea948c838b07145f943018cd60c02485c019059a4022472c01911c924261e0887e871300cc1c44907817233e247fc71f0f7a48ea47bc03301861c0a475c23505e24a548dd48e9878600e406381350e01238e01980b70ded230e1ec839706f20b9245ec0bf018e) (ReplayFast.packedGroup 6 0x38fc75251e18a0e104c24281aaa23344648e0cd9f1d6a47e46b54cf799ee22a288ccead2232141c2098485036544668e0860d250107c60f8835a892f44649ad8496a3833ab40cb510d9ad637746cf8dfb1f1620f2747c8831d1d3ab60b88eaca0eb104c83a844d8bae104213bc27708993ace28384129d5b141c09281b09d4f44ac3764e8b9afa47846a64dbf86ae1bb26c3ce8b1b0e36fc7568eb3008646e401a8ea6a0130d7c7874d6d9b4247846b64dc1a21a453c50f4dbb9b7637025b4cb6923824c8c5da4fe59fc23f9401e4abd8aae15542eb8abc9c272c7c58684e9160138267048e129c330a9c152807e83a346ac7c681d1051d37a609a81291bd1382670486111c31370e0978dc283df07bc8044a25a01207bc13c8a24a503034c999527f8bca17ac31c527b87c212da427c84f015949e633386bea27b07a42b948b1a27a22c293bc5e70ace50fa6d4c12f025236a2936c2f1252d399e0a584b69bfb0f7495c4dad817202fc69c444d914a0be47338dac86f30de42264df58c9219543298e409b0b37f46f386111be935ee6c28d7a8e6b02ec39a526b8cce45d292ec4df2169496e6cf91e11ad5494603388769adf033443b4d559aaa35bc3088d66a48b0514904839f223200ac82782e9021542d685a8f32a47f199c91dc3571e6d42d675a86111e7d3e1e0668f869f3f42d47574e299f3e38a2173c2e7220948de1ee84349cef460c7be8e769d4b0ba432c427784ee3a92048c091015948ce26384de9be301146f8520d86be388a87bcfad21ee0bea07ac6550ca603d28e2c249109544f676191c49e53057c26f4e67914a399c17c4ec387b24eba746c3d9223109de1b28e8d04ee3b22723ce091d4a241c6c34e33a7d21fec1b18ec284ef144c452426984ee09a2713ce271c8d345668a94f892bf257c7194f1b8b9e17641434f1384664834182830c9d77173c2ec82849b4f174c89e4da59b4e369274bc24125e509ee6f1840e84d709ec1354e7780fa01a47624e67878e0f047894dbb825e04d46dd4dc1825e04d46e04e639d76372416c8e669bbf065c13a81989b8b179c94592249a934db49068dc49a8b35146a44dad9e520eec78d4da59bbe36940958dac9a8b03146a24d499a8a03240608d489c9f398c11082291ced03d607a8dda9c4f389c3088e4e92bf3a5c75d43b78822104c1f683b6914b031c0dd87490e961c144af88a49b0b03146c24d7b9af636126d3c12f1b4d35ee0648d7aa3f30a7408051f7816a10d46a2512fa25e07ec6e2c5590cb136ee6dd86111b893a5e1b28e9691c747dc4714e639cc6088c76851878eae07928a2c04d045a01fa7cac0dd267128165028f94a1bb00d497f4e259d9a0d847844d9b818e366a6efc131025e049c6ef4015802a02b26a9d2ab0dd935166a280bf018e354a6a2cd45018638927c6cde308293a9e76a871c9b4f04d40948da69d4b3ac42898eac9b3702e46cd4d85a30e45146c2461b87ae3a9a30cc61b0b7a1862747ce8f1c520d847524ea7819e3e321bfcea706fd42d676683651c91409e85a9305218135ee05d8d7a944b035c03f477f84ba2892081c12f0efe040a7c6c01522b523a602490268f631c9c47447078c020e3e3348f8c800b04bc8fc87070e5600143d8838e94c7298c86e51dd808a00d437b873123ba12da918c60d0dd9488635185d10d421bb4342862c8ad30f0c2b4520787a612da900d33d248a2fca8fbc71926990bae33582eb0cb147d613893c6a09b05047824ed584524f4a765c46b242a48cc1d54e8d9d1a3b2c3088ed48e2f10ec826400f805a4a6a003cfbb08a6001c0078716a3e33ccc6b583fb1e4547ae6b483fb1e3d000e1e18002a3cb0f5c21a51e3848217d49fb83348c2717a440687c707fa516430951d78dbe2a7a8e7c14701a623928e4c247238b154c30085e0a3630d7c85148278d3a106c1f2861710663fdca268826a35b19d427386cca3530f3411491e2839b07340fa519b845200d40989226a32f4cf492283a69f5700d4903456f8ad63eac8fd4421878615bc2104fa387b615ac36d8fa304cd460e0a484b6a08f1a64a09494d856e197c4a64369a08e0da4094813708ed46062a9857327b600a40e791c49a37077c8518d1b232545f624d948d09ce3d6a8bbc3ef14ca474c1bd94d6a2af13a47a651538b9e1af2886c6c7229e4434507514fa29e13942738a00a29f285c2718a0c9b63145470a4d3d9586138c5674d3b9b6234f40638d3a9b63030c05f8db0a297200428c5143809a08c403f49a78cc2269c9e051378c1219d4869512f839e07ea88fc2b704a1445621e843b13e544362748a02a21710b4213807ea213174c87cc04f0829298e53184e509ce2982531ca6d09d2298a86eca8114ee138c5354fd38cc219945434f959e763cd270ec6610ac5203e0b2880f1785289e7ca8f4c944b157c31c4a239c1638543088e1c944318244cf4a1994be27fc44c8ab49423366c9a68d66940b144c2888f3093f34bb434649d988362baa22bc38108ad25ae2d5945e814b0adc05293010b261e543c9869520d61dec18b896a916f22dc96688c89103157c1e391b48c6b16fc31a84bc8c7318e49c889d88c7318e451289f90cba4aac513835d0d5e21447a79003144222044f4c213236d27368db86db21b918e631c835106ae2764440c9cd056e4aac513835d1102)) (q (ReplayFast.packedGroup 6 0x1a2420b842f0a3601fc51281ef10dd289658a90e7173e0e3475483651d8d1ade342905911a50b9e24c84e505ce45a4887884d206a21443398863036a405481d915506ba053ca1c909885cf1394257849905ce0d7435a86fb0a0e0c9e28c8f3d1d621a241b28ece85cf1adc34b8507024a125a0f8c3af093236d419383af096212bc0f8886f0d2e07bc904802100fe10bc43781ef095e1a5c9048021037e12c43429221144a0b9a0f8c499075e0c9c34284df0d12439c46f841703e22eb458b8ba122d20e3442d8ea91d8e1beca5448df8a0e485a0f8c43b082e07c432e916910b2215c42d87c70fb21bec22c851b01ee06d446f891b012d237e2f9930b1f7a053c7d241f188762f34599866107ca0e342f790fa83df07bc0f84327875e12c425785071b7e237c31585fd22120d6c03f866b064e1a3a6dfcfa10ba6416246fc8df1386234a6dacbc11732197421d8b1f0be61ab442b87d908aa0e041c68697176936ae193807e9b4b12c428390590c565124469425789fa539c12b4d89a22220026b6c5ab0e0d350e0929258875f3f641d7867b0d0a1bb46df86890d763a9ca298d42875f07141d7945306b20d5c0e28d551ada2d445588b4714b627ec1ae8d85a88e35de7b6903a9adb07141ab83591aaa199c2838d6d15962c4c5098a7306ba17dca2382b704a240e45ce886b200635da6b6c66706b20d5c21d8d6d15aa2c6c53e8a1b06ba0f9415b86650bee090412889a5176235de4b592529adb139479e8eb70326062c7298363207e35b26bac87124a50ebe1d784df0a0e355479e88a706ba3c3a6a1c1c51a862d8c5a88ab113f635d452d4d43838a35546a18ad5172a29f41ae843b056e19942e1867312ad350e0e28d431596284c5398d7586ba511c81c886b200645c40824d43893213942838eb11d9e0d941af85190df61ad24c1cd431306025a6a1c4e51a8535564dd80969a9b52dc25e4d43909a218c81d48a795aa229c5754bc597aa2ef45b08ae9175251441ae843b296e40ec35a84bd10c61bec2e58f6b0a32141c19a81b5056e45ec76b4ae39532275c563803f1475263658f94a71769237e2d885b90b26234c5e294a71235229e2728aca913f17c488f488990b22224a5e46b7959a13945718acc875f227c7ba42e790de19a434b82e7223507161d781c508990ebe28386b70d42199c0e284130822013c23e83af07e2235a43dc98d11be21ec78a88a69a733e1c0cb4cf78a0e10448f085d302fe520a64ecf4101a249444734c419c4a392235bcc4102f605fc0bb81c50d6d31060e291e10316061c0e291e103061ade75984850c1a117c886878b0dd9159e22184ce838b18340e283dd245d09de258887483a3179c2b38926838b183413b81d10ca6175c0e286bb0dda137c27d84ce8697012c0908e3e838b09dc0e881c518820f7430692b903160d2c0bf845f18ae2fbc6388cf718850d2e0e885d70906313c20a41c584ee05fc306827703a24ac41f094f32286154c1a5868b0322064c6648c9d1916315c61694fd0389074613b818b03a1176e1de919683a334e40908485090611fc02586b70cfe176c0e886589a830dc41dd83a89a7309dc681c17f1f21288e28981ba918f1b6c1a983048d6f09dc0c586b6907b20f447f87368d6f369413b86b708fe120c24285db113e199c1838fc2913f231c26f46b784ee05fc13b8da5032212c4257845f0d6e37843068e292572227c6ff8dab107a1cdc38f91f7237235da44fcd4d0182227c6da8e55107a049c113873723ba23a41e38e4526b6390a35bcda50c1a12bc35b92b914451ade13b86b703263552511c45f1446340a67bccf71b11340e6a08d4301c24b9c39b871f1a0634e2511c45f144635d46c48e0a9aeb117c67b829d020235d267bc0e125ce1ccc69b829d261d288e6f3829d020235ca35bce2908be288c67b8d850252038408887331a6e1adc9874cf79b0a04a461180e10222106c67b4da58f1636926dec0e125cd36ee7b984de9b4b09dc35d92309b132c846c440038186000a2b8c0c70ae1230e7d788c29b0f04bc4c34d7b8a263cea5c3c5fb170d0fde2f483f69a2b085c8f4444d9a2a11322b7c2370add16d610b92468a9308d483c45398a7215220f7c5b503dd28a61f68a289a9717bc9334d458cda44e243ac3dd10e934c628394c480f701eca424389817e0e22470c65f11c11ade14e8eae8a13104c83a8411009e36f213bc2770d121a2c28490b48d47183489245098c1a0f7495c82770d12470213bc277030e48d413b818d0a1209dc0c38ead0d0a1adc7138dbb0d46391a35bc277031a1a14241850904ee061c7568da51af6389c7048d870d470d9476886111d9114263068dfd04ef44640c182771a5e3ab47dc86b704ee1a8c7288d4524ba44641f091f91bd2142424b94df03761d1c69b8d6b1c3647c49a9450988f634c47524277a232060c88c86850d6e1a8c7138d450b2e183491086ed0cf612bc2848f37248a0bdc1748dd11c9e352c23f847d04ee01246f842779bd209da35bc6b72232454c92646b78d6e446434286a30b2e1a8491d51538c92454a926c6a1247d3a9633f8ea48d474464756860d07ba449491b80630a0e06ac0718e3f0d45176e2ed84148d4718347e0866b06ae1a8c8fccfc108fe19ac1748d310cb13a9692682e91e6d1a8e37686a30352012c0718fc108fe) (q (ReplayFast.packedGroup 6 0x19d47f9496786ba20b481c886b12ce0fdc709949092cf2ddc3ac8b94904f0c8489f86db06191fde2a5869f056e4ef45e14635a02e18d2362c66722e518d625881170c6a1b143fb8acf1a7a2b0c5708ab509361e1c55247f78d8a045c8ec87f700d6209c55d8aa7157e1acc54b482792ce2ac45108a948fef2adc4b38aa88d8b045c27d898d134e19ac90e86c500d6178c4138b83167e2e3458586b309c21fda413c4e312ce27fc5b18afd0482106c14e87f7104e3bc474d8607081622bc2c58b5e934f13ec08b89a7170629ac71b86ff1292180c50649a789f6259c08b8f27143126365a5896716e1262e33087cd2341190615b864093071a7c848497989361e1a4b3c49b1de9255e3049430924b106c8be407580ea26d2482c2c1064250b489f48b38bce1824a5d48a783d221ba258d4350961220630588798bea52ea3fdc3291b551fde77a8e370a223bea3d1c8d30d1918d677a8e370a22140477d462b844622022c1ce511e72144479e4567844e4082258d017096114268608ff90d6912c62588efd1dea38dc37685151de2189c74d83631dc112c677a8e37026e12c45bc8ad7172e2f041ae87f7120e3642258c4b115722b6456283990cea443c55544b189623bf437684fb16aa4fac2c985b1131912c62588ab915b22b5c51e8ac5073219d421e911c8963428477e86ed09622de45cb8bc1087a13a4a5b9082896312c427d8b7b150210f415b865f0d5e215c20c907f177513ee1ae8ee0896329b45b3894d17310e668ec8ad886970b6412e89c4868b1fec7198e2c84ef2b541ae8bbe84ab18742f041ef87c20f743164121814e0f1c1dd8d0c806307bc01886530a0e0952018c1ef04ee2274018915306060d5c34286890ca6154c3278649225e029c22f8d2b1c9e331462a83c7024109de0c9817f032207bc32986550c9e19241a58e40806300c40f780a70aa609dc156c92912f20e34482427783de0ab4053845f113a09dc342868918aa34ac66283c704520486157848302410abe053803905c230fc02284fa84ef07bc156834504ee120425842ad83de175c32986550c9e19240c8817f0326137c2b384831c8100c60f785d7055e0ab443c81ef08be00c4241848107321a1434484df11664b8c17080a70072227461f8d091a56331462a83bb045213ee09580e121950e660f784df1a5d09de0f780a70c92117c44e839904ee30346898c5524023422018c1ef0062194c22f8255113a12c434484df0242349c62a8cc509ca30fc095945b1819048662781211ff6376a258c1ef0ca609540538649096212bc26f839904ee35bc6068d13269e2fb21ccc1ef055a173c258862b0d16160c68542ad855a05a40f742ad83de0ab42eb82af89fa159a156c4af03de0e642a98555038a0ab47d8878b1952154c2aa80310dda494c4dc86730c162b745ac903d17910ab60f781c509321e2c2aa80310dda494c5e286730c16141c6999455207a229a0f7c1ef28a60ab212bc4fb1d2907be15681ef096212bc27e94e704ae18d2156d3910a0e1e8c157884302fe07bc0c584b1095e199c37282ad03550abe0f787a30a12189c157804f08250abe25784b103de1e8c28482af0d120d6c46fc1251f691ade108802e8a1307bc3d186b71d2a40dc284898b1326134c4bd88778ce6429a284c647096212bc157835b0cd609dc28447a3838a1adc5a88ad503de0a5c3d1878b06ae0d645df8a7d14360d7412094470f2a40e43b7886b2146400c6ba8bb08f472e5456a8bbd0f162efc1ae89828d6f4e4435b46b99e5a495c74346b78f161ada2b6c3e50ad91ade0f786b70d7212c425786670dca1e8c156c04b05591e8e35b86b91086062c68142ad855a21da155c2ab055a01fa35cc1ef0d6e1ae431384b105560ab47828eb28d7312bc25881ef0d6e1e4433582ad10ee0ac60259258855f0abc158807e8d6f24941ac86b711be259c34281ef052e071435c81b506ba1e8c4ab46b98d6e237c49289670d721aec34286a1247e199c0f781c506ba45c4929900310c63dac28384af245e34e483a814f2265259e49281ef095e199c1ac8c9d245e33da492c6ed03de249425784fd29ce12c431ace19088618d41ad4925838a24944b38096924b141c46f84e509be3cf246fc1c51aa921e636f85048c6b0fd42b341ef8f1607ba1d7c6b10c6a1aba173c65f14ad07be7ec81ee83e31a6c33990eb205107be1d781ef10861b942fd817f031636920f7c3af03de50cc0f882e70a3724a404b432786a627d2173c2e7064e0ccc4928096866752bc1ae84e5207652dc43184bd0df221e2193caa909ca40dc1d68a951fc640a2173c49915662d241ae84e50a0e1ad426f86fb064d07c64a0809683df50cc85083af096212bc24c81f105ce07bc5868b97158a17cc32e903706ba1aac5c941ef887607bc32e916910ae21443ec8f4f08aa0e0434b833306ba400c81b8b188667456454d41ef963a2b5c4c5903717721534305867306662ecc43785f90b6207bc316842f00fd0cce21d8661071a17bc4d393e108aa0ccc7b387da85cf126426f82e70a3619748b4885710a21f647a786b706ba52bc801845507021a5c81b8b11071a2e6a35bc4d3012d146e26f82e7096212bc566896f162a0d7481b8507174a400c43486fb0a36174c2fc8fa121ce2e7c469838d1e46187446f451b92de126435b862b0c5a) (ReplayFast.packedGroup 6 0x54295853518d2066c177944298d30054054853511e231160c68ce0802b02a447881430aa61554324868d02d608f48718433086220ac00a81ab0a3e066c4fcc2ef28790056324868d047a319497c81430bb2173c0c68281002923c605488f1197e31dc1188c6518a50056067816b002923c605485530b9e155432489f9032e14d447849f98152176432489f90dd614d40cc8d0b188a0bfc9708c6386120a3a622c9f9015214ac2eb841493f302a42a985cf0aaa1924478c68d02d6319483d90e2861f27e405340a98152192447886910dd60c3a60bcf1b19e632f2187ccbf25822272054c64911e21a4465f86eb258202a432a85530ab20c3c17e94b518c626cc71f430f91e2305c32a8fc1061d23c64788143188a03960728321021531160548c4511e2143419089bd9f8230c4053838118c22fac5f289bd18993116478817506423f040d44c3798c204dc66e48f181521434478800782d2029c66e8cd917ca001c61048f19146305c07588f1015205a40be89be98373eec61449bf85c2029c1c08ce7184231f461b8dcd044626fa60bc0a90a1a21ca603cc69182e4bd462248f18d0e151c0be850d0d0e029c4788d2290e7029c66e8c2125ea313236accaf0daa306a054c0a902ee02a44398cbf19a6391c3758c0718de06441a982af9f820aba603c0a910e632fc6698e470dd64b042e78c070dce176414191a306b630f60838e3e83db32840f6821f18f121ce05482ef1f8221ca618cc3d18613176053803905f231aa603c18d0151080662e8cfb18d102a672386eb040232fc960889d0152080472386eb180d2f760b480a718d2319c5ee8c16980f32fc96092c5023e38fa5f0c0490086301a42ac5530ab24b6c1a994b48153391c3758201197e4b0437386491a1602a20b4c0a707860f1468840a98caa154c2ac855702d22154463830106b602a45f0811f005d215632a830c8403309c05383811c8e143434392fb10aa32640cb8c1911460804026889c9a7719548388ca69933156413c8e470dd6192468586e7064205a41ad8c99009a0c245f04c999c8e1bac3248d0b18a5215672386e70a1a05fc0c98855192e029c1c0868725f630646548c270401325e327804d061237d2100c0a707024bec64d820117bd309e613931e9833029c02d8d3b18d2319c5eec00717b5080602380a700721c043818d370eca0804243800919064d545ee4bdf814e2f7c64c8c97000e306242ac19306460c8442a918506b539260538d1d1a2630a40038bec9c8f151c0c885470a1a385e0c98d0d814e348c1e280a71a463464616800717dd30ae053838118550b8e35d84de855f0b8405385550aae347462a8c87198a30fc1e282212432038439b82af242a117c1718d0898bb04e409b8c5c994307b46504c3198d204b46184c33808e0114619427984f21522644c227043e228c6444c75843e086463a443580d2018c21a4d07879a493a012c5f90db5008e6868e168037009400d8023049a3aaa4fcc3bb078a341a0facfdb219207d40168396916b0fec1a54491892a38cc248804f13f222d2722c21d11d138b625591649b87199c93c80310d2136ce2ea862e84fb09f409a8dc284fb38b40988db284db09b413e85e09c8300bc72d90809c6f12540278e5c9c67192c2484dd59e5e37542298f189c57029c6148c5525ea3472685c275102a342ca3f4e2984fe297a6e5c125235e3f5a6d7cdcb1b5e04cc71a4dcb826e04bc6e54e278792129a369c3d12249142e2858d530da5359e888914a970f1b945c34d659ace1aec6b24e2584fe2d2a35bd10b08210ec62c5858d07621ada007c669001d384e13f8afc9c131dd41d649b98cea13a44dc4e038eea2cb26ffc5ab269507c62a681f090bb0d7486246e98dd23d12423c67509d2434a107c24f041d16be077837c8417082c2d7858c8eeb3f443ba4337a95e0d7442e88471f8a0cda6fec59321e10cde19b93d8922f197c48b4df19df237bc2348f009bd319843df4641887219026f3c7752155210634f88409bc3091c85491009bb7197c82342e78cba0b9a320c6650c813746154938a9b7f38648ae4db59ff2216c4934db192b63b9a0b3c6530caa059c15f4dab85fe10526d2c5d30c513646325868e9aab53742074c9d993a0a4269ccebb05d6048a693c23503e934869ce8c471a1708ec3494b19963238d2502ca051a15003e00791809a1b36c47014c59a392091c95b4a05940a3162685ca051c99340e1eb93ae92cf4a744b34cf792921bb24dac0d50c4a26d264ec5d50c593166729850f1c91313e8fa8271004a4ab25e2ce31241a38aa5e1c6270dd903c606e80f11a412c6676f83611d792c4635283ef238a4d9252cc465077e129a512c6950d2219a49394a218c0244f24d3c3df2571263679c8dfb08d63cb24c0d1d91a79073694e81cd052925f638381f892cf073414746358cd649a2165c2cb0621135606780908963197432d865f14b10fd617e865707ea13521ccc5f513c1083e107828e868712c431a9435073205741a14399822e3c9c035839916f62b645cc8bbf16aa2ed458f8a1f04820a742968661071a3a6c3ed8c5901ee3a8a1ccc9a7073209044b3814f12fa066c04d8fb292fb2e544be898116362ec45a883470b490e665628ab915360e6456a898d155526e63048ff2934f286c5078a0313ee37044f3898d8c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ac689827d1c9e229203bc005000601d434492ba80eb34bc002c191000900c62558030800b000c002852f0062064c0bf83dd0a5e01e2002c0050006175c329864900ea1a3c29886bb02fe02c403a80030c920014347853100ee140c1714077800a01dc32480750d1e000c29886bb0dda05fc32a909506021764806879080ef154c03b88c718a502c626b84de80ef192400280750d1e173c0c9817f0d76176432a83010506006203ac00500061a1403b817f00e901de2a985cf0aaa425411b862f29dd01d600280030d0a15542ab807500622abc5f0807680f3193c25b94e1028237d203bc0a718e234646458c2d18ae332411087b1265101d600186850a3a064c0538c711a3234cc6098bef07860fec7ae400582fe000c002852f07ba001e0188e66800b000c34582ed0d1215542ab800500622abc64a8193192e326c00340159efa0aca003c0a7007231c468c8c2d18ae2fbc0978568800b000c255851d1579000e0028ce1000e05e40014007800e32fc03a8005002a4b7c6328cbc802b001c0028cbf0caa3eb496d80030c921a440be8c16800b01d40018007197e00540bf800525bd01d60018015014e154c156889c800700540038cbf000600162aa85530009000e0018ce100ea000c96f8007040209e203ac00325be06347154005873a01d2001c077000e32fc324869119e6001c001800500ee063c65f86490d22188c9608c3d115901de0028007197900160c88003800e32fc32486910006001417a8194800b001c65e8007197e19243488cf30c92001c3488cbf0c460a5c32a8fad25b642142c980150606166c2a9855514f229ec52b8a7d14fe19846654003800e32fc32486910bb2173c35d800318ee319417a82370506001200cc5d90caa40341ad4005800e32fc32a90b723220d6a001c649000e1a4435d8cbf002a194c32a84df057e064c42a800309fe01da001c0070402029c03c81ed000a039400c8c671856000a00cc0a70702006461288c101d633041fd9329195a1cac3899072800b001c058833100f205a405383810b320d9460e8cc31982114c00240778c461bb200cc1ed02d2029c1c08c25118200142298cfd11e9001e003801902ee33840038179003300640b5819b003201dc00392f902860bbc7e0810b25c2036417f8c95033e1a1c1878c3105c234746438d2b187e342443f87372429067e00c8d2e82d7006462280068033001c03b8191031e4be478d80190d0e0aba00cc00700ee063c97c819102861924346816b18ca00640cf42af885208e4313939c833f029c01c8cdd189a30dc5f28c7d194a32441e2825d008e2fc203bc00700ee05dc670800702f201de0038077033e4b7c0cd82ef1f8230c413cc0a718d6344c62a84d117d9067e003819f0322166a0cfc01500ee067c00380a70aa60ab461e89bc833f0644003407780ee067c635407782d2001c97c8015014e00e42a9805b00ee1a1c0cf92df1a3a321c69581370446157c4bb82f8833f063c00340eb990a14546414077800e063c6974007855e09e403b8007184e0054219819f11460054003807704f20abc613843301d64b8417f830f0d0e26fa219c433108610d444e44338d0e05ec21982ed814e0e04329864f0aa6192411a82ed1a9110ce69d868706421354313922f07720f4464a8c8717da34ac606822311c50abe697827980ee001c0be82790d0e0abc18186bb0dca02a46238429994a029c2a98be518fa1dfc67342af802a01dc2eb85590aae137c91990f91ce109e6478807780ee066403b8d2f000e0abc13c8c6a855f19243138d0b032d09e603b8d2f0d0e15640cb827900b6029c1c085531a3a30a462a8cb11a560f1422980dd191253ec496946a80ef01dc63082af0606192403b800700d634846288cce80ef0abc00386490d761a3411e816b085201dc41581aa88530abc35d83030ab215240c980070c921a346328cb5086608f4616816b184e193c03b840b10560c3c6fa804d014e00e463a92cb0e021c9c2148017188510ce02d8c5b01822f6a157c015055d0cc636a80a68163301c0534007802a05a400392df016239240538553055a301406c8c1b1a3902c671580078162005400392c918da131c171859a800f02c4198817d000d0cc60bf80b18162166c05892c9002a1aec157c4df0ca64e02072cbe917b502c643980e50d0e02c40b48c27014e00e4654819318322f7464b8bdf19360cc2072ce1710e502c60d485d918c502a605383810b9e156411a914c80f3016c63380c918b5005632a80a9002a039465f8c7700f208dc05893cf02ee0bf2058c0e5197e02a463b823700ce319432486910a6a1b9c00a85d90caa173c85b8ca7055e03ac058819e855f039465f80a918ee192434885350462085428682e125c230cc17f830f123d0396157801502860392157c5d90eee10cc05480150a560aba48fcc2718b90abe97082ff18760abc44e44d58bb2173c95a80b08867176405486490d1a31942e784d5123e067c42a828302d6154c2aa90e3086633d400a8d3b12960d6a26ac0a90c921a340b585530aaa438c2198c650b9e00542ec84d502f60a0496d894ba0b61fea48fc015015214d4478c17f19d50abe053855311fa247c1c6894a802b02a42ac85570c9223c400a8691197e31dc29a806719c20634157810716fa00ba157cc77046e0aba00ac8f10152) (ReplayFast.packedGroup 6 0x190481884d114ea2e9431b82b506a60ce4a478b9e89a310e43208a7506a61b048c78b9e840313fc0d684dd09a22f545978b6115d20d74100852b1715080642387750401134627f81ad09ba154c304852b09a215645518b0906ba458441b45598a5626e456083f706ba282c226824709c20a549c981b1041208340ac81191bc61ada2abc1e705f9154e27f81ad09ba2bb45b28b330a4e14ac5c783e50876458c5498665056e1dd49c98bd3029e19dc420834e89a32bec4cf8b3c835b13640d684d117562c4c5a385f30cba13fc565835d0d5613563ba8ba289a306b426c918509a21354295c4f31512195c09288050a55135630484d5287e21447a78859101a179c2a9855706ba400c3c7941516d5155e304867510c1154e2a9860909aa50fc4288f4f10b2206455b922b09c206c43ba811f075a10a46f38ae5082a0dec2ea85dd048e4d6c187800f15c5154e30484d5287e21447a78859101a179c554854986ba400c3c79415168913465678b1716963894268809716e1134632e943f10ae458c2688a77282e2e9a0d6d185035a15242a98af9154219749df835d160e1abc279812510a212547a783b520062ca22a9c5530aae1b4498545579ffe4efc4288abf1e9e0d7480187751709154e2a98ab08a932d8c9a48b30835b46140d685490aae4efc2ac84f3151204944028657062a083471b45598aa62a5a2abc553152915260d69185269215222aac12f05f115260a184e10c12267c4028549154e154e8b08336835b46140d68afd1c262a944938857012e2c2c2a982b722c629422a9d3f51c0506b69a483e5124e214480a8553167e2a240d684371e19154e1f29161069d152654481250cae14ae72d820d062913fe0ae939289af207c4fa44d58c6619744308aa889a3070c90f8ba10b26529a263d4a7174111367a68ff910d25242219c92b179910ae2159050885313dc1f68de6883b077c03a43f38d4217fc007439d8bd217dc518434b8bd217bc5ac401ba0d6302a001c003003509b6001826c8663000c58842eb80060baa12ac00304a90c3e0018634860f000c3624269800609a2135c00304d50c0e0018fa285ff000c79b40938006024a133c00304cd0bee001830685eb000c60742ef8006235a176c00327b901ee001807a85cb000c80c42e380063fd2170c00326d10afe00189b6812b000c04a40f3800603ca157c00321790ab600182e4853f000c38742838006187a13ec003249109e600189ae84a3000c8b940e78006039a11dc0030bc108de0018658840318243058bce83f70a7c21241ed8baa18a20cfd14703e61a1c17d4177804e00b41f9884a82e34c943eb416b9aaa104a0b4c6630fed051e0a38dc282cf1b7437441478dce38b20a1cfe3203a18cc1f2863b229212f2090c6611a9503d62f8825080df04dc03740eb806e18aa072c661218d02c61168d168153091ca6840a7877e3b2a03ac6612139016e57a91a715ed006606a83dd1cf5001612085a48007360c053800300b6034c2ec801902920f7400291450529001603a8003030a00142ac86551f5a154c0c488ad03f600640548685085102a60028cea80eb001403a80198006016c0b981850312006202dc05b014f0014670405b800a000c05485d90caa19240b981850312029c0588fad115a016c0b380e500d6239c116829481cb000c29984de8163000c29980050b9e192434486bf01c9029e0018189030a176432a85530b9e156414280751f5a07ec05340a9800a33840548cbf0c921a4400280030caa06140c48fad115a33cc00286550152000c0c28fad031232fc96d80a78caa3eb445680a7070232946108c7d17ca2fac1a58cba815300146708003000a1924058853702e606140c480a90472016c0b384df060601ac47340a9800602c40c480050d0e17642e78285015210a2058c003000a173c32486bf016205cc0c2818901cb016c0b384de8163000c286818503123432002c003000a052401880b10a762f9a058c0050062000c0c3817103062af402dc64f01d500160018005030e22740c180198bae17642ac909701ea39840d28daa800b000c0c180050032000c0c580a7070232a42a981871a3a34ac6898bed185253ec1fd845315e900660018183000a192400c86910006188c685823b01a20394058864f00b61bb436b889d01d706946fa40198006060c00280030c921a1c06881470f4620542ec8171192e0a52002c0030306001400186490d26173c31682ed031600642ec8283014e05c468e8cb11a26165c62a8c2917da10740608c89110e114c7ca405b8382000a002c0030306016c002865510aa0c02072c18b0005016e002800325b6062c0c180190bb2173c14180a7196233146438d1317da22d46144019830e000a002c68722c61a1c00185d90b9e4ad40b8818703160a0ca4180188007000c02d80050a72113400140778a5e36ea03ac68919d50016001805b000a1a2465e405b99d6001602d85550aae000c0188aaf00ee2f846548005031a01d434486850a7204840bb80a718d6344c6628e4f17da315409a83fb071101e691682b280b700142aa8557000600c4557807717c232a4053803900ea1a2434280791efa48b40588c6b190e09f4695805b0c5618346a940b18606210c159407980ee01d400185390d0a1a2400285550aae00c45578be11952143405380390702)) (q (ReplayFast.packedGroup 6 0x14ae304835d070e2164428880d1e9e1b2c801823f20622d3a27fc1910601136621b823688f317ac14e876f101a13621d8c5a90b1a4a7439c43779f1e45d431c43698956070429541178b16013c1d8408fa2a2023c27f8357022e03d433a837706d2501426d921b125e174c2fd84790c921b3223cc9ed0482218c7b585d906690da627f835700d611e427f8357022e03d433a8b1309d21b34433886320d63dac1b4921b125e48742f18b2313da090419a86370ac617860ea913e86d3045c07a8675162613a436688690df6218c7fb88650fc210f426e84bd15f22c6c1f1849b1ef2145c1d0836888f313fc1ab82d3022e03d42c984790c5a193c90e914709ba01ac5898b231636178481d464f86ae01ac1698675162627b427482410d9a219443187d90fc23dac19a86370aae18d458d462d88f213fc1ab8117280a136c90d892f0bf618b2324c4e1279118b607a84390cea2c8c33085c30bb30ad4413447989fe0e8e1ab806b15f10dde04784ff022e03d433a86091fc2219c431886b0ede20347b586fd0c5a0ddc47c838913c250142ec8af086ef13fc08b80f5074611e4a02837688f319d47f0886b0dfa218c7b58867101a1dbc23c86358dce519223cc9e712060e221bbc6751fc2487426e8376874703d421c8675022e3f8443586fd10c63dac43287e110ce20343b784ff0a1a139c24d8f7908f20e841c4863506ee03d433a84e71fc221943f08f790742218c7fb83a28c6b164ca0284db125e18e42c5859513d518b607a8675022e3f844318ff710ca1f84433880d011e13fc1ab891d0c5a278403889e709ce40447bc810d074218d426d892f120918d648e89e701ea0e8e4f28829074645f2316c6751fc2218c7fb921d280a13741bb8af30c5a2bc21bbc8631fee10e41bb8b0d09d218be46d84bc86ef218c7fb82d30d421784316824706ee2c3a2f0c8650fc2139c33a90110fb2262a27fc11701ea19d427f85e1149a3f844338863101a3fdc3338635123a18ba31ac4ff01ea045c2f08a4d0cce19d47f0886b0dfa218c7b58ff710ce20343b7889b071218be4e2835920be01c45238a490c5b236c41443898c1217ac1208fb3053a20b44ca83670c2e0dac11083cb026a0e222f0c4ff022e03d433a8843170e01ac26e84db14960d645218a49148e400c4e286b510c609043ee87e31ed6155c31b833489ff045c07a8667218a19d415b85e10b8610f457884db20be210c4f084ff15f24de457a45e1a18a199c3318af509fe0d6482f806b15e22be430485d991b643ca27fc9e110e2511c3cc8af6811f045c07a8675011e137433386e720aa210c895866f153a2a844e9927f146a0a749d384ff1fc90e8e1f18369882e103a047c11701ea19d454d84e70d9a21943f085d90bc228d43728aa10c122a5433a84e70d9a21ac37e88650fc223344688439093619948088fcf06d20e847a183ad074607c415d82b914ca043c54c87330e2e1bcc04790f28bc32a6c07a8a952022043492c45d9822e3b9c2f080f4822f03d41ae9151022e0d5c1ac85d90bc30d644e98357146a1dd41d685e1153613740e090ef28962a749d38aa08bc3182c1ac89d30cea139c3648867101a17848778843153a4a1455045e182fe17822ecc35d0bb20d744e986e71536523430485eb053a219c4068ff10b26487c1d69285153a35140e6c1cd253a08cc149411781ea0d748a8811702be2a640a7895700d62a8208bc35d22a203d408b8071153617840a6411780e20d748a880f51536045c2f0c4e70cea136c54a8a990936166c0da877503520eb408691a51ec1045e1ae915101ea045c2ecc6e51541045e08b8a9d15361b1c306948d0c12179467b88670baa180c406903113a64a141d640f58bb22c242cc86e70bc203d2315c35100e103d62ec8b090b3218ac54b82b70c5a2c2c2ec8b0906ba199c2cc84dd26c643bc07a89e28c5b4ddc2cc462ba8ca291230fc6eb0d2e413c74690a48bb3187c52285e1152e16649bb8b0b0bb218ac5838609207a2bba315c61f148a178454b859926ee2c2c1ae907f160a182c8d388791606497c4f145d98ce6176230fc5e1152e16649bb8b0b295e0d7432f82b70b8619cc3ba8b048bc34e5c2cc45d993d22c122e7c1a724b103d607a8b028b33176458092ab1616166458483570b9e01ac8bc91b7160e07fc1098b05299a164c2ca93eb160638f486445998b32466454b4599866616622ecc5d925562c2a2ecca450bb22c2432f8b0127222a5c19982b706ba2bfc9af89510ce620cc58281c3243e41fc5818593160e17b48b685dd882e45ba2ecca45160217642ccc59915fd17668a88a9729262c2c1ae85d71b0a278a2ebd151152e0adc333835922ea2bbc36c866508762c2c27280a903e22c122e7c35d27f22a5a2cdc43b09ca359a2ccc50111fa057c8e981770896379a2cbd02924a515a6160916321e240ac93d4115822a37e22acd04b0979155e271843d2022126c3e684588aa70d7458b42c5858a155a27fd041075913664ca81d51a89134605e88fe8857035c100851d0a5e12cc2558775076d035e19c84b301ae12d415540d78dd60ce429784b50c62234c34590af0326035a19cc2010dd610aa100d377035b136426e90a1035a13fc1008bad17522d2458a8acd0c1217a41ae83f7142a14ac1238b6f087219d47f0886710ca218c835880d0fb2) (q (ReplayFast.packedGroup 6 0x19c4b984351236188437289c32162256424b8941071e33e44d14067a9ca019600e80630f321b944e1899312361404283870f12e5018e00e86df003f018c328401d803a13d400f4063809a019c1498295048e4e7200fc01d003e1374a3290ef26c6232c4d1908d1126077c7a4889300c6019c4dd82b31241007e328801d00ca149428f84f3003e2562032c9c300ca250400e804b081a06ac4b9814f2616246a032c1c1003900862f786be803b410c00e401f809e012c4c6401d932600844a0801d0f2a256200ec941132600744b9801f138601944d18cf91235019600f89c3004201942c989410cba013c796804b1bf601347438093072e3ce434584ad0b623b4c2c089bb02561cd47f443978932141c2364065809e01342c786b91361008600e84df003f00744b989930ca2105c027804d004201a448d8435072e25041f285fb283a007c4d18fd3071a43fc3df8e831e2e25642bf900113610076032801d004201a4a7284f90f321ec44e185fb09b650741cb894129c2042c9e647b18ca2246ca7284f912b213844c984171282214c7ff4799886a19423cac49b29c23ce23c8c35d11d91dfe27084128eef141c4aa401fa83a007c0108f8f0cda0d649cd4487a62a47b42434739859241c2387d0b112b1194602786508dc33da481487f111b919465fc840e8b2320c493042fd8dc20bf2256c04f009a16444d8447fa66220c448e440d809607048ce42fd84fe25020a3c4ad1a6245c41f0900104623f44a19870f00fe1a14417868b006211fc32b86510c96117c20680d5019e4d448d58285028e1b6c26f82fd05fe4432387c47f21251036325840c895b45c480082311fa212b488584128a174ddc28546e98d0a22c236ec66b058e08da36ace9d1d32144471146d18b2a37a227fc4ff05f90cc633293f0800717f4352800306611b161f7815f0a02212a360d327046d1afe21d83e521f91aee1a886c28d6f1e5443391be8cdf13943fa886712ca12f229fc2010a7d19662288fcb1c41195611282290c29025604a8b7c800f1b9403585fb0b62429487680071f850f6e7ac914707b61a1493e452b8c120d742958ff085d725f4693427587a6147490940ed8ad6258417540939b2a024c0c58d9e8127365432c8d8b182a35f404980ed13f235c2049c0671b5a03146cd845104ea024a076c04b1ae6036c01a812901da1f3408782d30e6e012c6b981270cb2362c0278d99009a360400f8e451b46195434582171b3a35fc229866e8cab01346c0804f1b32012c6b981271c8a368c32c8d8b114240841df86548cdf483c6cb46598096013418b83128cab1a2c6ce465385e24a721b8c3710072012411180610f364f9420d80ea8c3f011c86d44518c3e382c2288ea085d30ba411b464f806212da30fc14f0c3e06a4149861f06123a3a324c129237918b609b83cd0a220be230fcea103163ad2091c1231b4e31622ecc3df22850b4611488e882c30b440b090e08963092c9e142d785ae176425845e38fb251da2ecc86f0b621a5c33486eb0c8e4294904861f211e00847008f47220912c637186eb0962246c2ec44b18dc6197437585f3225a3ffc42c88570f8e12c44d185d98382035ca2544b18fb213841f2843b071a4f7c60442d78dc6197434c85450dd6191c5b89463162e29dc2f986ad10b2215c83587d909622b3c2ec8ba708320ad430f8ba1071a0b5c8c945d98cba2c5c2f986ad10ae1f644b98a7729aa225454f8fe7060a2e841c6803f2252116c50b849901ee17f41a682c9185e3732258c2b727ea41fc5d3443388662d9223ec5f309621ab2206c47d088611ec01884ab081a174c35f84df00623bf22e6c3390a7d16a62fa90d1220e097a236c04b213d118623684611bed118e79584631be5158e1f2852d0a3708fc85f4495a6b6125c2578494870f12ac01242e799ee4d8a012c02527222aaa012d2ab0ac6164c0128b5105ce2d342ca851a85cf00942b1859305ce295c87886ed16a22d5430483871fb6451c0ea89f704820a749988ffc8ac74aac1738a57064200945a8838716aa0d742b185a91fca19d446f8b368b5300945a882e714ae0a741a989f68ac72d541738a5706420b040128b511f5a158c14b829d13ee091c46f85a90dda15a22d4d21d0c064d822b1c2e714ae0b0417e81d5004a2d441ae8609070e00f47f28835106218cc3da93310ac627dc86a8b4c8a570fdc1c44025804a2d5436f852a8b1743c48bc91630b6e4952295c5a9004b14ac01282a90b990096295835d0b160b9c52b802506a617364fb88790c164d5a2c5c5ad0b622d3c8d38b4c804b0b9c52b858b227e4fac0f791b70bfa00922c5c58b05ce0c8452b458b85ce295c18f93eb11be12da295c2e714ae00ec5a9451ba43e2d3a173c51b0b1627dc9558b5505ce3dec5a942e785ce2d4429592248b17146c2c585a9a0862d522c5c2e716a20fdc57942e78a361a7c1c382e7292617ec5aa858b13ee511c120903929062e1c5a7854d0c16136c2e68af307ca2d022c5c2e7099b0d6403542e796a60e1c91188511eca0b4c173851b070e410c5aa835d288e1aac4fb84cd169d146e169838725562d542c5851b06ba2d4c17386ab26ad162e95586ed0a371b949558b5506ba24a45a8851b21d240e44358fe10cea025c59b451ba556199c5aa8b510c12172c12089f720be2d04879851b166d) (ReplayFast.packedGroup 6 0xd0415fd199012a2a5412b8afd065a023c57d4257a68e2be204acaf909260b4c01d8afb04ae09e404a8a9508121e2a04acaf90a8a00ec57d80250d4e0afc21b8447088a1b8c57c878315ee19cc27289752052196c3f88af5029e17e404a846284af00ec57d866b04ae0bb457e82c30a922a52249c4930f171e2c57e449394862be49c88a950a92124c02d8afb15ea133444289e08dc74d1c57e454986ba1524431900315ee1b8c3c1d07f15f11b8e1ae854910c6400c57b88330c12179ca0a878e8a930d747b586f912a2478c7e38a4313c22bd492f892715f114de304835d10623d3c8018fdf15ee19d47cb80f48a67180c56d447f8c1211fa1c4c60315b6023c012866720be09e4272835900b6141c77f405b86ba23e42c9904115ee19cc02d8af90b2a3f8457a886710c621ac3b7880d1ed61be437e838913c2451c521922515f6135e04b808e80b74104249805b15f6135c820849300b62bec3728af50a66164c1ae90f1113e290a02dc35d00b514ce333849306ba2bec83f805a892719a4249899915ed124e1ae860b2006218c2998afb12a221e4249453390c63dac01d8a43288e135e26689e08927290c92f89e088f70f9420d8612881309e41968a430812296c3048333004a267c1b48a52865b09e4a57847b09ae124c4fd88790b8a182c1968d4c89270ccc01288b306d2124a26bc279066600941ae8353038210ac770449393e6278427494b7205d11ee13c84098666009406bc6eb0382035ca254279a7222aa42048b4904f24aac5a5832714aa1e5429989f4864f102413c92ab16962d249c88aa906ba00944a888630f061e8c809427984f24ddc5a5427988122d2423d8b470bce4e44554860904f22164428880d1e9e152213cc409169211ec5a3827927222aa4304922514aa21e4193447b8dc62d2c2a28b3508122d249c887b1155110269c88aa929262d2c1ae827906ae0d6452a89f5260240e44359003168a2e1c23d4279881209e45a484931e4e27d2249c279169210242498b4b0db20532249d3911552124c23dc47b168d124e13c806b169109e69c88aa904f2135c24989f50dc62d2c299c7a310f1124e249827889af09e426b849389262d2c3fb879914a9135e5a39391155227d44598b4b09274ddc13cc6a90f2214cc5a3827913ea216483584d716961b7c24993871685135e29b886327222aa41ae900320fe2d1213cc533168e14dc431802527222aa426b88511eca09e45a5835d0f0646fa13cc6df04f114de35486f90f2114ce299939115520d7440245338c1a1aa428586ed1dcd10269c88aa925562d2c204853316921b9c9358af113ea0fdc40a4533885614dc29991630fee2952204d2ab16963f54204939121162aa2204d2ab0dda4aac5a58b47004a207c4fa87fb27222aa41ae87831dc63b742049100903f4e44554847b87ee2bc213cc49316863a549c88aa91246222452a82790b1611ec8b148179b661ce440b481580d62d1a402d2ab16951ec6354894d0f622952319c6370c6649ba26bcaf120c2448432f8b4314aa497c26b47fb88362bc23fbc7f713ea4114554894d06d22cd23fbcf7110a23d94a23939115511ec65a487a30f3221e44fa4799a6fa2aa41ae87b11686469c3cc47b186a63d649e5839520160c7c35c47a38c161e663ba8b448f2b41141a98aa909be13ea3c8cb4922fe2bc23c1c4e7012e2cd23bbc4f1028f0ed40a34535828215fa298c1d51329148629085350a6e14c429f46dd81ce1e0a00ec01d0db9000e00e80028d8b0074362453f803a14fa2e6c01d0b990da600e8368885300742144201803a080219cc01d067106b600e81ac81af007406b442b803a10aa0bbc01d02ed006600e80188e7300748e7427b803a09ea39ac01d1c811c3e00e8de08dc300746df46cf803a1e8a35fc01d0ff50d0e00e834287eb00741fa42ab803a0aaa35cc01d1c3119c600e8d6e8ca300747c64621803a442a2cbc01d1a3d163e00e8de68b030074485457f803a341228fc01d12e113e600e887489a7007445744ad803a239224fc01d11a506fe00e81be892f0074a5542ef803a0bba04bc01d012d124e00e91d688db007476242cd803a0b32231c01d0ce1118600e8e928863007421842c7803a0b1a21ac01d1ce9103600e8e70872f00747354337803a409217ec01d1cc10b3e00e8e5a8567007471742b1803a343a0dbc01d1071024e00e8de2805f0074017407f803a01fa034d0c108361b3a032c49f036e1462031c4e70d8e52342cb404f8bca501a026cd890a2d007600e804d00c60704a24404d89ee0072025cf5b0d9100760319439003a194421a801f9086062c035401d80963f444d6801f003a244c027804d119e299403288ed0f2225bc2b6888a80970ac4034804b0e72225a025c65f0ca23f440348093003a018c363804f009a012c39c84d317f641c41678493056a138414988d903e22f0c230846281271ce41d640699fa20ac4031801d012601a44bd894d0666253c7b9896280d300741588fd101260adc32f8068812721dc45c40698ce65102032c2470552416a031c06509ee05740af806509c2053c00e806900c623747b4896e80c7138403188ed0dc23f441d6406386ba0cdc031877680d3194421a8067908605fc0354065809e01345fa40638cea448a00ec01d05fa01940318993003a194402580692212)))) (q (q (ReplayFast.packedGroup 6 0x148c28e83388053180c1ac80292436067c0c781e9020e012a0f4c249278906f629687db1811067e014835922f10426330907d08a903ce0478b1e80e3063c7cd404b81264402014d04506b207cc014807106b2012c26e936329a64edc712404b805201c4025860d057e136c53b810917420d647c7866d0096183415f84db17322c5c123841b04f21a8488082cd04ae07a404980f316e2126c3748eee81e7117c079827d01ce38346f68dc901f6516c6c74109848e012c30682bf09b609e453b866517322c5c20d83590c060cb43ed90cf16e244041f187bf0212164c8b88ba68053067c1ac8603048e4dac30183591292067c1238029050e06240be81bc83f33e5c59641bd8cce1a84387827d035100a615281f900521c3a0cfc35903e649ac3738071058606f40cf8a8106b249ac37381f3163e012c2f483e50cca0adc21d869d0386025c387811f17762dec0ac81b30a9a181c20c867709c217243a841bd858610ec1ac81f300e206f45528a51056e199488083e306b207cc34e81c3012e2cb42eb9469105106f6025841b0bd20b0c21d83590c0625241239101049a0a1c0de81e90125093604d818902fa327c27081ae837b0d6493586e70cce4404166804b083617a41f286030d42457c0de90c907024d6c1fe87c3202a1dfc7a641bd8b661ae40de824c859b012c30683590c060b32161c3590c06091c0f9926b0dce01c4025860d14be44041f882c3059b340c86489b5134e457a161c35903e649ac3738b550096016c20d85e907ca180c4a4860d04b2095c6c781e9020210046ad87c3255e062480a895f21821a2417e8b3e84af0d64301894924d63f6c1438687031e398a126c0e701e606520cfc3590c0607cc55a8ad904fe1b0a084c5950f7d01c6038825702120d6493586e7009644041f883ed012e0d7433386a1011e093422684e1033d093601282cd09b224e2115c22b0fcd067e2c7811f02b206ca084c4d704f20d64301804b0c1217a4084841b22fa067c43387c7101a498414b915f0136236c200419f86ba400c0b8c775012e2daa084c35924d61b9c3338a6d04f20d748628b67056e1994350910107e20fb47cb82ef172610dc33985c280e3095c038827906b249ac3738ac500962a6420d917d020b025c55b407186b2180c93586e700961824038805b004a0f942f4841b0cde1f1c406840124c2026c14b915e80e301c4084804b0c1204147cb83ac82130d64301926b0dce012c304808f07ca3d3487987f51572158c23d8aba820b10ec2a6867320523fcc4328863119a234451a8cb71fee0ae415d9155222612f2038c35924d61b9c04b92a880970d640388603009613341ac949324d60b0c8228b9516360f945df8b5115aa09dc0828a7d021213841a383db17623e5c2f7925320064ff428d886682134fec3398675176e3e5c5bb41058876199415b90c50b862ddc3398f97176d02ce0c793668097133402540a98d420c3c811916a80970d640f983590d420b8c1a081710152016c5b180b30d6a40ec7fc8863288a3dac21b913b0c7e012c2e0834b1f1e411455890e914b6067c7ac93cb031e042469c83950d7102ce1ae90451561012e1f28b63126a24c434e850d288a130421b863b087e11040a7804b0932141c94492532052182c4338823011a403c55882431b261bcc38d80b28097012c7cb8b5c8097141c0a78b632052182c434804b0df6105c28c81b50356104c2428ef6815305c41a0843b0c5e0414054817106820d647fc824d16620d5435a424d8fea180c1f28787217e1264126824905f90416054817106820d6430182e707ca3d343c38ac90fea126c01b90bf171a254c11f85a4815305c41a0810508be02a451382e6820b041404b8b8c820b05c416a843b068204141aa86b51ff218ba1aac35d208a2a82082cf4d1ff221a481481c302090b565e58b23207e0d748228adc815305c41a0835908be0b9c7a68ff910d2143416a80a917950b569358f4d1ff221a424d850d0c060e6416a8a91015302a403142d59e9a1fcc24d869d0a1a19947ce91a1070203dc6b6838f24a61a1434382d5066105c61a0850d05860d6413c8bab071205c45ce8f8f012e2db424d86750d9a219443187d9073229cc32083548733067c7ac80f708ad05c628682c317560e2458982790682025c5b6867502e2433a1c4c35d06ab411456543418a1a0b0c04b82ec865b0e3483587c723263e241ff42ed8a1a0d1c5d584e317190b9e0478b3085c7143415f42c389b60afe1ac860305cd095e333905e83e71b64935405b85862bec04a825715fa183415f805b0b824d0c2f58af513c20b8c54a835d071216ac2d98af72006218c7b590e91486459c1aa900b03e61a1ca0786b885c7025415f805b0bd641144f042bf85862bec04a825715fa14dc8a88a9480b7016c43586fd10c63dac7fb88670ede0b0c57d86a1012a095c57e88f927222a54295866713c2180c1238533004a440417183e307e20fb413c82cd09ca08dc21b84bc80b70afc04a825715fa18241ae805b200611fc57b88d513c10b0e12b8afd0a920afe9c88a9484af095ca498afa84af1aa404a860d0a15025604a82bf15f6095c17642bf857e290c32f878315ee0254577867704ae2bf43058549152a0b249d8827909d2445c19f8398857f0b0c54a83a315f6152457e883f057d0bb60478afc8587) (ReplayFast.packedGroup 6 0x1c4416f899b0ec61df43bc815120d61d4c2b283850dea07cc3844169856e077c2f885930cc61db43b8876f0f6a1dec37d88590aca0b7c16d8453062e3dc45998fc30dca09fc37f8b31163e14642ca88fa81f3090415b81df0be210ec33187050dee1c443af816901f207a4132876d0ed21ed44c18f650676054c0f985650e160e1437741f38afa08120f4c09d014105a612082b703be17c4331899b1a02054c050415588760f341e38108813b02141f581f2807f156c9c88a19087602340e386630a961a741f285ef071a0924286815503be00fc6058bfd159201d440488110066027427084990f921f741fe82bf082e05a413081e9082e23cc0fe82410c1e2092130c5a103f907a660588110fba302407c8663057e17bc1f2838d0f920ff421d81df00ea0f345fe809d17ee0214019923900c21cf43ea84250c2207a468d416995da270415b8169101e119c8d441558ab64e4450c838d0bde0f9404681c70cc62234448826102aa28ca130d391038e02342ad8a190492198c33386e709ba070412b84e1206509261308a1f049209b425c8a0d229e25e2136c6670b2645c45168595146201ac372826980621a32130c5ef03be03941268ad8849327fc5198cf9143d076e1c685ef07ca198c0aac6ad2616216442b906b0f8e1f648c984031f260afc0ee80850796030c692408d811a05542f281c70cc6076c4048851108a27c40fcc0290d5a2cca0edc08d038e05540fc8aa503b60f8c306855b05924544172833f0c0907e60ed83eb07d217142e58f65100e2bf421d891512321794331854b0d3a0adc3a98261166631fc4f886ad067632cc42c815120d64e142b081d70de61ee4124838116162fcc51481f90b0a07fc2c041f983f22c2a0edd01515fa10ec0ed8aa504d22ccc014862b13e22c7c25e93a711f509a663f904513e1076e57e81db202a245448c85e50cc60adc1308b33273e3d5c0a881530d5a2164835880d270a15840eb81dd07160e1437987fd04d21c041508619083e13aa134c31b01f62382130c029110a27c20edd0150876198c2a5869d03b62a9415b8753049319dc70141db90522c7c3158b3318fe4e7c4f8814f1ebd02360aa81c70cc6152c34e83e5011a10ec7aa838d17fe24ac7bb87bf10fa2024408841b202a1f749e08c09010a03e4a5381db08ca119c1b98753056e0ae4a3c8991138218ac47941db811a071c0aa843b125621f433183e50f7e106c1e48f7710221f7415f80ab894e4f8c3f2408d82aa071c2ad81670eea2d7c0468b3f0c0e2d943068dc5082e106c5aa838709e2070429f408d8c0e2d9449d893f07ca1794331854b087a19dca3a80ab1f5226a46ed840503ae0e0c15d808d28f105560e3866302aa016c2f781db16ca31fc356885920d64e140ea805b0d5a21643e38b6313fe17f4154824728320a0404d81870326530c20b92051ba21a1c1a241db82aa156c0b3d151005228620aac1db02aa2cc40e384b902ce0b5c5994167966217ec0b384cd0d7609220edc1551662071c58f82610932126c58581db08a602ac599802900da09264f888851549076e0e381db0cc612e413e8b3309be31fc4f885ed0d5a2164428906b202a141c6598e1d1eae3bec69482fd03aa0f8c134826d0492506213ec02900da27c46558aa484c305540ed8b1f122a246421d81c70cc609845998fc728ea02ac81a884d10ae07741c588030fb2145c22c80c701f63d42130c915123210ec331802913e217c40ef884502122024408881307160e1480a86fb0fba1dcc25e84590b960fac07d80f90a32145c06384231ea21f443e786f51a6e0ae43849355043209820edcb1f09c6025c585401f8dca210c035801f032252020aac43b038e198c2a5869d07ca2ffc4958f7710fa1efc40488110792143c80a87dd2782302415f808501f2076c3f58743094e119c179815483fb059c29e41e9848205520edc0c30fa610920e3c55b14a223244628a5f07ca0e347e9843b03d2143415284e1038e2ffc7bb887d0f7e030c404881109320f2420b90150fba4f0460482bf010a1e8439587d30e26408404f821504b2076c0fe842504b20854306829b0a7e239c72f92731cb1071e52881e914be071c2ad8fd310b217bc7ff827d1525071e2c98a5f0bde0e341f2906b0f8e464c1fe918b0446030c1e58287010e096c8ff81c6850f297c1c685ef0f8e462c1f283fd0186105c286855b1fa62314464852d152241bc1438a930bc60afe21d838d181204cc22a42a58bde297c1c683e5118a23247a6892b0f0e2b243fa87f31ff2164c11183cd0f8e1f6442d83fd2316302420b80c302661c043ab81c70a5a2a441438fc715250a1e0b385fb0c51071e0e3825b03c107a652f8a51150207a424c828709c224ac3598593152244b454986670dca1a320f4ca51150210ec2ad8fd3004221f420b81e90b2633e45488a930bf61b94314428794a2297c540855b1fa60e341f28499093629ac143850f19f20e6c54985930cce45c43468a8d0dca165454842878ab62a0452f849b14d6123c528838d09723c8435984df15221b94792427d94be0e341f284dd1c52070412b84e11e9a1e1c3fa84990f8e4e342a342578a82150c24c84170041093612082b7071a302c68d880f10120d7c9ff41f38876090415b833b0f2e3fe426141e99502106c528419f8c120f9423d866e8097)) (q (ReplayFast.packedGroup 6 0x8dc18793271f8231ec60f82d903ca1d5c3c2831c81df0c2c5eb864b01de00dc66a83d50b1103be0778cd7026302f460040ef84620f7c6398c5f0172300201bc0f919b60efc0248059061232e40288bd70aa2152c0778cd10606401463d8fc1006e307c38082d9230d03be07c8cdb077e0124028854f0a9600e496c80610f121e6c1c98453063a33bc60f4059861232e41108c7b026203bc5eb822519460c0c66881cb00b20c2c07c8cdb0276024c133413b839608c442481f7027616cc2a7854b072e01fc66b80d1019a317c5f1851507f6108207cc14101be03e40d68c8f061232e48b58229044208946728c7b19460f848a182a7253906b607c821b043a05a665c81398d16339207cc0df183e00d40a080510aa2153409c8c8f008e080c3af874501f2317c0928c0101721bdc1dc84b70a1a0144a04416387ba482a07cc5510a9a04e464782030ec2011c06f8c1f006a153c0d08c4b01ba03e43794139861232e4666813918be068462581410a9e15341af8ca301a208b4782857f19aa335c2ed8c0082c30d7c6514139999a0c241b08cb882632f5c10d82290442323c6728c7b06161b02095d20f005a47ea084c219043a328c28f8ce481bf042406f8c5e8213017465c8361199903ee0638a2280bb0c248db8fc080a315442a6805d00a2317c09781350252307c65c8c3506123f0464791ef00a503e60458c0080af15342a585a280a715442a5805280a3014466d813301f1014e16982f10211014607d8c35025632e40938c1f00a601442a8854f00ae323c11781bf02de06041ec83dd18962f8c6688cd701c202149f7935480af01742a8854d04061d8c38e8c01024e307c02b808b02de312a084c1e518f5015e02b80ae81f7015c02e85510a9a06846258c01011603ec6478203190202ba07dc309197204c407ccc1f01bf061466f40aba93a3b6204fc6bd21de180c31c409d895614fa000c0c700010236225802e810f2b848778aec80eb0aa41239419060a0a3201fc35f04bd008601f802100ea411455a4075807e02740b0834d049600a403a83e5011a164c2ad82c921c2053c0b193c10fea021c85f85fd022e113c5ea409d80ea071c01f802900422bb404688ef04b223cc0ed40878ab63fe442d847c80eb008401f90451549008601f808d038e198c03a855d004221440fc802110a21f5c3e1808d00ea157c0e381dd0aba00dc15b803f04b2198c2ad83e508fa055421d918b057e11541fe80c3079a02743808d37261a027c0439334813b00a44e04021811a01d42af81c703ae157401b803f04b2156c80a809d07ca008449f80ab02aa11f448b901b10b205440a9843f01f102ae010893f038e023401f8075013a3d942af81d70aba00dc15b82590cc6156c2a5869d0156037c3a9843f088212ec0aa83e5056e11f419d8859048a03e63e386f507fa100c38880c3013d037e49f83e5202a18ec0aa847d098621640a881530f8e0ff420183cb018603e498640ab804224fc0e3808d007e01d404e83e5202a157c0eb855d006e0adc12c86630ab6152c34e843d02aa1d4c23e846f098621643a7815102a61f1c37a83fd08061c44061930c8043071c046803f00ea02741f290150abe075c2ae8037056e0964331855b0a961a7421d8f4d27821d4c0a8815301be02ac23784670e9e008422a87db0fb21f1c42b918b08fa030c98689c127dd02ae06f81c7011a00fc03a809d202a4f040a98151056e198c2a5869d08761d4c1f2855f03ae157401b82590ab602ac010845507961f6c3ec87c710ae462c23e80c3261a270407cc7110f4a1bd43a7857b075502ae0e3808d00ea15742af803f013a40547a6866301be4f040a984e107ca09642c9855b0972126405583fd0f8a1f2c3e387d90dfa2164604847d01ee0b645c7848f01f2137c5e08dcd0a22223c8b8818706da113c1518d6081f307042a281ad0a4e095a055c08d079a071c15b8663015603ec15f81390fbe1e0416e40ab8a1e02aa06fc029007d01d60e382b7007e02342c986630ab6152c34e80750b82172c07c901501be2bf421d875300522ccc7ab86ad09c2215c3bd82db062e487c59685950cee2cc458593730062372a06fc0f9202a01d412182450b9617040e382b7007e0964331855b021224fc49d815508fa216442b906b0ef6159416f82db070604c40b480df01ba130a0b4c013262504262a5869d08760e340728bf723262ff456487530212204423387c90fba0ff415f80c30456389a03ac55b00ea10ec02d81c910a205a20e4c0750876016c2f783e5127624fc220843f038e0adc04686630ab6152c34e8f65104a0554356833b10ae054c3bd8c4905be08a409880ff0e4a1d7c37787090af2081203ac1c7056e198c2a5869d01f201d43a940f9807e156c404885101f2464c0b4c47d02a903e67cc8029166501d601f808d013a02342ad854b0d3a0f942f788250aee03e40aa838d01ca464c5fe8ac900ea20441e684670f920ff4061860f03f505560b38b6481f317bc1f281c7202a0adc04685930cc6156c23e84c31926216442b815102a641ac3bd91930aca0b7c16d893f16be0e0c09880ff0b1a1c940ff81c90ddd02762c9921f165a16548248b30807f02340e386630ab6152c34e9391143210ec01f8919122a27c455285f103be0adc120815502d2428ca528265044e03e404e80a101f6) (q (ReplayFast.packedGroup 6 0x334404583d70aa2152c03b814501be01445f180cf019647341cf807f18f600ac99d93ad04b2451c0f191ed00c1014600b8cd100ee0514045805100a6328c1cb8ce507823e9c66a405380a2005c668805319ca0f0407c405380a61c8402b405381be005c66880770162022c1eb8037186a01142a8854f0eca1d7403080d318be300404180570e3a1bd406c93ad00a603b202bd34d1801014606f8077016200dc61a804500a203a43af80ef1946030438187ff00ae028c672405781be015a077c077028a005c668808b07ae153406a857f228a08cc0b040e981be01dc0588037186a0114028854d0a96206c37b80bf0182317c651851f01dd037e00b8cd100ee051404582150afe328c1128227043e32e46728c7b0ad623aa03bc08b002e334401b8c3519b6037c66f8fa719aa0efc03b81850f82317c39d8dbd0211037e0458037186a11a42358ce308163352065c0cf07ae051467f807e8117022c058c0350066037c60f408b8116335c01b8c351802032c60f80db0162020c5f1817d19bd022e66b8037186a312c0708c01011602c605e8037186a01142a8854f219901de2a7854d08d60ea200bc54f0a96005c03b8cdb078a04ec1c88c1f016203a208ec6f323a102c600b807719b604ec60f8cdf030a317c01b8c3502f2312c070854d014e33542058c0119c611a459040778162335c1ee811d18be052429d9125096e337c035817300ed047608e8cb90d1233a208ec0b119ae0d9408e8ca28163005c01c8037186a0114028854f0a9a152c1e1839107f6337c5f180b11972062462f80c719d21a146728229268902c62a7854b002e0f0c1c883fb17c6337c058818918bd02c609c80c70a9e152c00b83c307220fec5f18039070200dc61a804500a215342c99345043a089c1118c8f194602c463d411d8a7233a2084c179189503a666b83fb01bf2f8c0c78cde81471a1467440178f661eac3b28719002e0ee402f83c507860f1c66d8cd719ca042460f8061019e30049a68be280c315442a681452286080c6474017802e317c3d58731006e30d408e8c1f00c2037c3248c4a80c300e43cd80a319b600dc61a804500a2018409880e9194504c601b8c35008a01443cd803900c208540518cdb023a307c0a2857f19ae30040518cdb023a307c0a287af0e221eac3db8039027a335409880cd12022f8a09ec54f0a9a0e9a08ec7ab02131cc401b931b186903a6112822702d1028e00b8c5f0f361cbc01b8c350146307c06d845325a1037e05f817517c5028e01c87ab0146312c065c17919bd028e01b8c35008a15442a780de802f1eac01c80170146336c229813d183d028e3d98765038e1ebc388879b0f5600e401b8c35008a01442a8854f035a335c07480b501a2032c0308ca318022f8c0848225043e028c0418c8f197231ec12c86ef0ca6036c60f40e9835a335c0a487b30eca071c3d587b7007200dc61a813119aa03a408e8ce282631e6c01b8c35008a01447828215026201820d6c1490f661d940e387ab0f6e1ffc2a6854b01a60f7429d807f2306085422f85a31a82339466a91430359071e2a683c507860f1c1dd8cdb19ae339466a814901a617640d6c97f02c3323c68a8c7a802f1e6c3978037186a058400b8c1e82c31eac01c813d806e30d402285510a9e06040b78be31896021407086ee823b00dc61a80450aa2153c0d18c4b01bf300407080de81f34d6c66a40ed86ca32e206fc08b0ddd016611c8160806f014407c8cdb006e323c076813f00b2334406f8215043a08646728ca3066e0e5c06880cd19ae317c6008be30a2a261a06fc0df183e00d402c8cd101da00dc647804701f2336c02885510a9a080c3b2811d046a04f4651816119ae0f24098870282c30f5c06a882a827b03b408e82350aa2153401b8c8f04061d7c06f8c1f006a01646688ccd008e03e466d80512546335c1eb8c7306c6317a08ec5510a9a00dc64782030ec21d5c02c8cd101da04fc07c8cdb0a9631ec2da8259023a0f241e68cd719ca0e5c11e8ca30c3609745f1411d8aa2153401b8c8f0406152c07680df0ece20843b28c1f006a0164668813f008e014438180b50b2e03be2d18ce480b303b401b8c8f00b2307c071811d042e46ec63d405981f2336c1e28037191e15442a680590f661d9410340ed806e323c07c8cdb0aa2153465c821b04061d843d680ed183e03bc668813b878a0162077ccb9006e323c10d85510a9a080c3b0875701da307c09d8c7b22d603e466d8767104203bc0958ce4827715442a582d903c903b607c8cdb197215442a68037191e086c1018767104203bc6728bd7023a33447e080ed200904762a8854d006e323c101875f008e03e466d805100720f1437b8cdf030a063c62f80bf17c503be2a6854b04520f342d14037999a0c2465c830b01f2336c028854d0a9600dc6728229079a168c40e88210ffe1eb43c6831d06c20d7c1698c5f19463f0409e80d1045a307c03f82d918f621241388be300b233441e783d719aa335c02488f680b3153c2a58453072500de666830919720584077811d072e335c02c848b19aa04c401b405981f2336c077811d072e335c1e4845f00b208c4666830919720c2c5eb85510a9e15342a5830f046e3f049938c1f18f60b640f287550f6e0ea466a83611abe034462f40ef80b20c2465c830b00a22f5c2a8854b01de) (ReplayFast.packedGroup 6 0x1be02c8dcf000237bc73387cd215e0b4c627908680c300046f780591b9e049c0308e0f00de365405c852880df01847078efd000237bc02c8dcf01b6049c71d81891aba00dc22f81110e6e1c7c6ca80b7237101860308f291df90186030845f000237bc02c8dcf01b6049c0a6817d1aba36547c5811080c301840d183dd096e399c0378f03136a42ba037cec11c7602c402c8dcf000237bc0228229014e0f0406a40619dfa05f46ae8f0102e601847768fa71dd605f46ae8e3b017e0f740b18e671d8201bc7818365136a1142037cec100b2373c0008def008a0f1c11480a680c338ec05f80011bde0f7402c8dcf01b6049c01a847125ce1cdc7338ec1215e0b444da8f0280b3022c037805900963bf202cce3b00de018402c8e0f1dfa063c6ae80af1df242cc06f80011bde02d423580d588163bb205ac085017e00cc0008def025201146de87410e661cdc25c8d3720424c3c12c829909be3a84035902c815f02fc000931d1bdd018603780610a3a3bf2030c145000237bc71d812900c23bf40bc818f1c1e357405f8c230376117c3a38e3d02c634dc775895d1de5018677e8e3b0162051403780011bde04a4676817904ea383c77680af096e38f40b183b907c23bac7798f0300720dc473480611d8208a406c40af9c7600046f781791c1e01bc0a282751dda04a422f8dbd0e6e063c3de8d5d010a1d0425c84df1f1e439c5f98eea80df38ec0008def1e0201bc28685130a223bcc77e8ef907ba05e40a284b71c1e117c5908d9480df38ec77e80011bde05e4707818f1aba02fc98e4061853e46ea02cc1791df90006000805901dd00060578dcf00de38ec02c8ef9026e01840008d9528121bc495040af80de02060588e3a80b3018400080590966009202cc061024a01bc71d8ced00b20c2434582b30d060c847408f03016a038c7e08047043a3bb46e783c1006a155202cc061000201bc71d8ec1026a0d9475080590cd619a47e08dcf0162040c789908680b305040378e3b00b23c0427c86711de636546ae80830ae10186092806f1c7601640308f00800304940378e3b00b23c0400080618a2614447798efd1df205040b14001824a01bc71d80011df205040308f7d245a12dc82683b907ba0f847768ef3018e043a030c0011df20504092806f1c7601841e980810d16479c33f80e91d823bac779813506ca0f0c3a68ea107f619c46ae408180023be40378e3b0162018478190f101aa3f046e78035025e06ec3a28719023e02041ba8eeb078e228417c4081824a2abc08b8081015d01860008ef91dda04747798eed077a018206ac229043a0352030c06f1c7602c40a084b3021e1a2c33f8ec1026a0d940dd8ea10e8a19c438c80611ab9043e0378e3b21e23f046e7812f0376043c3a4411d80de38ec05880011df203a478183c1023a04bc6e790f11f8103a60a0806f01d238ea08ec0011df201bc71d81bb0e9205040378e3b01d2043e78190f11f82373c01a919b0c3e035606a8ec0800301bc71d81370932049402c8f0101de4d740848eed077e119452c87e50fd61edc3e983ab074a0dbc8e680011de504267b18f5323ce4a7c2c640efa2c63f02000c0c7000210942ce93711e0503a63458397215902be0578d94817b0f5c93e406f8342383c0748ef900b23c044508d950116373c01a81331dfa02f477980f91b9e037477c813301fe1ca403780ef1ab903e69ae8d0326b61052077c71d269902f628783c9017a46e40c4871d0e46357438287d5020208542128259053618344738ea081d3070407440ed83123572074c12500b239da037c1891df901660d2805880bb4d6c9ae40599c7602c402e806f1df242cc06f8db1034e383c773813f026e36541b18ea100b20e5c7758f03007246e438e861f01ab0c24740406f834e383c71d80b11b2a01bc77680d51b9e00d40978db11dce0d8c75080191de60ef499e871d0d160c24781861f1d0101be0a0805d0a1a01bc90340e387a61a2c18482fb06f6484202ece3b1b62069c7078d95120e04bc02e8dce81ab33b40718ee712b60c247e088c31d020b4c1788eeb0d1639a4781855f090d01be71d80b108be120c2468ef91dda04dc02483bf01d2373c01a806f1d8203540768fbf09461f9c18c92fc81ab3be41df80491c7604dc28690b3215e3b046e780351df226d406a8f0304521c0c8c487ff26ba47f48f2855b0c1a169a076ca2526b901be0748dcf09063be42468eed077e38ec22f80b1034e383c773806f01ba0d8c8598ea100b24d7483140e9891233b407182ad1b61037e1df85111dda102c78040d981c201140639242819708042a040b181723652053ce3b1d8204d401a86f70e6205046f780db1bde38ec7608135021d028e05185251de60f2c3458f028147052c25b84810d163bb41e08f028117061477e407f9de63bf403b81731c1d01de38f933d1b2901869a68d9480af18348614053806200da028c233056100de1ee853b2305005e01b8c3500a2307c06d805319b6005c668854d014e03e2029cc010a9e154401b8c3500a2307c06d80b1008a014c5f180830239014e045801719a24734013805307ae0e7c8ad86011a062f5c135920280a7022c00b8cd122b609640678051183e00dc61a91c718f6014c3ad872b00160b6465c814b0959014e0288c1f0aa2152c2da924b191e36dc65c4051802e))))) (q (q (q (ReplayFast.packedGroup 6 0x28207dd15101f6012c14e860915a24984418880d1e9e523455d9453158e0f9433740fba7222a72050cfb308fe4cc41fb879f24e200cc2c9883106ce0dac044921f1fba1954063813501420f2c3888d371daa489c30f8747132e03ec2c34175838a503200ad49304b20b4c0258175002a43bc7c784db031605fc0bc829d08a240b40be41898c0e0a242c8417d812e07340d483f303a6047c9ad827a82f30964169804b02f20d74a23903910d6400c6ba4179856e0964169804b16c62cc45d588710cca494c0bc8b8d0a0e06ba0bcc54d198d00560ba949300960054228829d17960d74a23903910d6043e801809f8eea494a00ac175052e524c33380151796027c18b90e50d1e1dd47d8401582ea000412c9493002a106c26b8b26802b0b4c025902d0cce3ccc784818b03220d7450c8f7f1882043c11c8031002905d6a49825902ea17ac14e800108a205e454e8ae10836182430b88311e9e523404b8aba82f3012c81690ef031605fc0c9819102f2106c552808f1d1600c42838d7a82f335946eb8e151422021406e873e82eb0b4c5758aa115ba43bc26d8ab1159613947a68ff910e205ce43494e2827704ec89741618052012c03586e50b621a5c8528031245a0f640fa414d90da219a09cc5951eee202c0274127812e476205cc02913fd028e8a88ab4813f0d743f7404b8dce13d4a3381390c6a012c06186e71e92028c04740878cce40ca025c4dd0096058409c86670c6a12e4a3386e70d521a84a418603013e03b40108a870c56070404382b704824cd40a784f70a82150c2598435085a082c42780b8813f1b9ca4186030c6a04e4a33809f137218ac0e0812707ee0a7451c8ad31575049e4dc863913aa198412b835d09c2113204fc6e70c6a04e4a33862b2906180c4218667013e28fc53389cf150622fc45d824109d2169204fc14d087619d48ab87f50fe61fe48359039013e302c4c18126813f027ca238adc80971b9c0258545014505862a286e70145012e31a946702721aa40aa915107ca1b9c0b084e10096520c421860302e605d41ae83f7048244ec52d914121d105d6558901f154d05ce4fd901f13e505a61ae889e82c318d4a3386a902aa058409c863522a2519c373802909ba3cf42748aa713e62ce437f8a5282c31b9c26e81c11ca105365bf8abf049a282209ecd571d8d04ee94b92751b2104e63738273027218ac567946717421b9c01494650382285c53b81df0dfe3d245d5829d0cb104e631586e728ca04e47a494670dce09cc37380a3011e00a413c835d027a0fdc5ce813b14e504f61ae89c9218a280209dc24d26f22c4a09cd4670c6a3d2409c86e704e504e651d8ac7159600a426e8c1113ae17549d394d1075904ce30586091bfe2d72098cbc71f2e2e0a095c29d0c12219c435880d0dfa3f748cf891c824f00a44ed412386ba300a08ec04510fd00be129802e822f0f9421d865d0b761ab40a7885910ae1f1c3ec8401098a1162088c02f059e0dfa087cdd71e3a114c7984109a0861b6428541038642079c1a983f481ff2f1475c83631d1103e613f805a81df19ac17440ed8c72008450b40e98a22390a072c1df00e5038e0a78f68814712ac0514035824e00d203ec07d082100d6022803520c9037e5d580211795036612382850ba2048a06ac5210dd9030e0108b2681730bfc0cb40b78a8a1bac25a84b30a3a14bc15586310b5a0eda05ac5951fc902c628380a6815f19d421e911110a21ac42de85bf21e5029e1da81472481028e0e084f30195027615b83308117458c852805e81030d6c00040498092011c742407f8c9a1a3a03ec097085101de2a2809c80e717bc072406f812e163a030c67b05fd017e5e6802117590176018869080b30b1c1804001800202040008efd0312357405b8d948003018477c80011bde01646e780db00ba365402f90b31dfa01bc24d81891aba3e2c22e406f800237bc02c8dcf01b6049c07f806100be1cac02e807f2165017e6ca80611df200046f780591b9e017c0378eed08d620f2037c061000237bc02c8dcf081637c407c91f280bf01740308ef900b2373c0008def093a12848f9405d80c23be402e8eed077e01646e7805f000237bc06d8c3880bb018402c805f00ba00046f7805923e6373a02fc0611df200046f780591b9e036c0228df108d63bb4037805f2672102c779405f800237bc02c8dcf01b6049c03780ff0e5e1fb40308ef900be12a2037c0611df200046f7846b1dda117c02c810926b9018600580611c7602c428680011bde01646e7812703761d14398931a80c30704005c061000237bc02c8dcf00de01f41ec83d307c23bb477e931b1e063bcc0008def00b2373c09380350e661cdc39380731c8a24241688e811cd23b040e5800b05a60baa039c0c7018603b471d406f80c23bcc0008def00b2373c06d812700de460c22f81110e6e01dc039893680ef00046f780591b9e049c01a8045036e1a2c2288f0301920f2c2b3407385a600046f780591b9e049c01a80451d82421c028845101920894810807307963bac0958f0280df3bf40378e0f1c7605f46ae80771b62018477980011bde01646e780db024e052c73380a304ea117c77681110e6e13446ca407780c23bcc02c8dcf1e02144c6c38d9480df01640a7819500b2373c0308ef3000237bc06d812700de117c08880770e6d) (ReplayFast.packedGroup 6 0x13940f8400f8036013403c800f2556005c169802100c5005e1698017292605845934017a9262e1c031869d21821fcc1698161178e01b457082b706622d6a007c07905a6006c02680632926003c0618017179601a40b340178036013403180c321821fd44069493005201e402580171462436402787751459005e031869d218210f43fa800f005202748a88016813b0a7404e40c38036013403c9493001e0b4c0618062802f28c45758bcb056e0904442854b0cc6164c90f8bd10cee10643a9876d0f261de4851930106be0592007c00f0392117c173801722a22a9200bc2d300c610f434e845f056e074c00b805b038e06f43328b2d070219dc3d4949483a700a44f882b70482018c21e869d03862cb42a686770c0e11e43d3866500b507262ad80291f1e27c41a88014801f018c01485ff05a6138c22f8f830d42072424d86651f3a0e0400741c98052018c1f2839d21821fd45b181078ede1f1c16980290836184c1fe85c70c0e0e044b58a2d0a623fba03cc07900360134031810702c205e69558021150d041e00d804d020e01e4031949314a22a44034c49b09c601a203cc35708be012c0bc8f7d245a01ac91b807923060f641e983e1219207243448947283907261ab802921ee06144a3921a80f3117c02581791efa0d5c035923700f248b40e4868901fd07261ab941d215e174c19481ad9e0a103a0bcc3570036041c24d817906422c620d0c9d9154905e600d8107093605e40c2835722f105e61ab8ef4820f006c026810682674aac52f410780c600a402d915121821fd43b792ab14be2ad44ff8357048201ac5b18531227d03ce5d3829d21ae164c340858c813b1dbc40690a30b8e4982031c09d00c600a47c186e50db22eac50b8b171742106c13c90cf21fe1f6c2e280a9901a3f7204ed49300c63e0c054809d14ed02a61ab8000813b3e0c5d08b170052285c02582d303be02745d5841b053a11448168fcb1ce502767c18029142e0b4c5d0806d159e093450c406380523e0c2ad8063065602a4169809d2926285c0b08014813b1b6415b869f00523e0c50b8b1704821b945d5809d03862e9c19882788153117c03180a900523e0c35086e50db22eac50b8b1714ee0a74120835722f244fc187810703aa0de44ca90c90ee6164c41d90d6815317fc7c1941d208629da04ec29d0eda20d44ca947321ad018e8a88f8325562b3a026c01b009a02a404e80631f0609e422f808f124a05848a88aca80c7117c0258161038e023c0318f4b2181027600d867509ce117c1ae86cd10c63fdc0d68f8304f2006c054804d1f06217404e816114e502a6026801b08be023c1ab866d0bfe3e0c03580a904f204cc4cf40a988be023c33a84e709362494054903f06ba466407940a986ae01ac7c180a9202e2b2a054c02906ae01ac7c18a1306ba0904366886510c61f647b58321066a18dc054404da2a2013400d84e7034205e48148e0882f3117c7c1886510c61f647fb81c906ae01ac0478087218205e20e4c8631fee139c22f8f83035a28ea0d0c04d003619d4273845f06ba1b344318ff7034206b621e901b011d068633a84e706ba1b3443287d908be3e0c0d085fb0dca5074047817914dd068604e867509ce0d7436688650fb2117c7c18b9d011e05e68678278813b117c7c18279124a023a026c01b0cea139c34d80291f06013404e82b706ba191436688631ed6511c31c8943087a0c9a04ec01b009a02748a88f83064e03ce1f290f30143182c704409d88be023a043c0290c72028456e404d88be023c42e8439093619d42738029124a021c33287870b363e749fd8ff3009a444431c836307f20fec2e39006810f00a47c1808700da284c20e8b9c810f00a47c189d7083a2b1a00dc45f00523e0c02580250342524c0bc81cd0036183403681ad01e600140438a0f17220934562408788be012c01281a1292605e40e6801b0c1a01b40d686e501e600145c3869b09d2455c04387f315a202745d7400580523e0c02588ab139629b453c8a63000a28f200dc45f0392117c0148f83009603cc00d8a0f172a0fdc8a88ac4803700a4025915713721fd450d801b176107367c1804b173200845da4179a9260684025802508be05840de817908be012c54081c98392023a0bcc04b004a05842ff866708be00a47c180f3284e071c1bc8179039a074c8a88ad883a73e0c02589b9060e2b120e6c04b22a22b520e4cf83009629f453689b91501071e014896a82f3199422f804b1f0650dc014869f056e217450f8bbb0482153433b87a7177e17ac0bc41bd80523e0c1f941ad8052012c43d41a1a926012c01481ad143e3e0c5cc81a108be03cc1ab802527f22b6412081c7176a06f407b9178838f012c0148a1f1f062e64079802527f22b641ab8241284a1a840bc87f51e9a13848bc913f061e041c0f5918d0ca105e60258029143e0a743b7880d132a521c2c985ab02f218520d6c04b08be03cc01281a113723e0c0148a0f07ee4fe456241a18096117c079835700d600947c18b95177e13a433a804b177e3e0c5ca93fb233209da0c7ce9906c638d203cc029009601e207fcbc501fe0d841b28e9080f33df403c417d977e286c0b48bb082f3181c5dd40b58ce602d207dc29d0bd618241208fb308fe0fdc3cf927126f202242d083670e2a0daa050c29d0bd6182407d835d0482)) (q (ReplayFast.packedGroup 6 0x13bc230402f805e03540af86572321035633e8251005d001600280d481170014045405f800a017a0fec00529d107ee002843283f3001491941f5800a42220f9c005238507c6002909a83df001485041eb800a1bb20f4c0051765079e00289aa83cb00144b641e3800a25a20eec0051799076e002891083af00145de41d3800a2e5a0e7c0051311073600289848397001456041c9800a29020e3c005159906f60028b6e835f001454741ab800a2d920cfc00514fd06660028bb8831300145e0417d800a2b5a0b9c00516f105a60028b1c82cf00145c74165800a2bb20b0c00517a505560028b8a829b00145e44147800a2cca09dc00517a904c60028a3282470014574411b800a2eb2083c00517510416002835a81f7001454940f3800a29a2078c00514e903960028a8a81bf001426f40c3800a2cba05cc005162902ce0028a4e8153001455140a7800a2caa052c0051219028e00289ee813b001450a4095800a282a047c0051439021e00289dc810300145154079800a28ba03ac005173d01b60028b2480d700145424069800a2e02033c00515bd018e0028b6080bb001459e404f800a2972026c00513f900ee0028ab2805f057c8e98005005e0d6c02684c9000a1a9441f803a809b01340af81af000a0134017846106b6061c0e0883f0dda229c03a404d800a00bc1ad86a50a0613bc26582e10dd9012e0608d2480770b8406a402f907e001433e86a50dba00bc06a86ed02be07040cc402fa2de057c30e83ef0d4a08ec8e9844b0892093c0174029864200a41a9916a805300a417b80b300520bdc18f803b096e0aa42fe81ee80770c8401482f70b161b7c2fe866b0d260d0c311818122bd00a619083532009006e0538777200245c408d85cd0462188200bc12f120d00560028080801f083416540079cca3a4412e8d58800b524c04b80050052003c00d89c7000e012c5018f83140227cc88a8665002a0d444ea82b7002e1dd4503401580523e0c002804b012e37040078a031402001c0358a09002a023a00dc0291f06001402580971b82003c5018a01000e0d5c047806b141227cc00ac029033e1acc31c4007809600a40028f83142e003c50680b90cce001c01884af00d627c486c8a3107ca141c0a38a2d0da218e41bb868521924d6c9d78414800f00140078029141a350c0028029001e283405c8007024a3e0c50b843b01da274400a8069005228c47c18a170096287c4f8849507ca0e742708062802b17fc09286671f06012c35e8001265a062c0d4400780523e0c37290a5002a03b2002c00f000a001ca49801b01463e0c025802504f22cfc02d804d00762d8a026c3e50bee090434f829d03123e5c5af401b800a001ca4980a304821a7c354815502c22d8c2f5829d1f0609e402580250052016c4b583e503122d7a00ac06b00621b948b14007801e001400a80071f0609e4272801b009a3e0c13c835d1aee0d741208f8304f20cd43218939012901368a88ab1154e28dc5c3866700d61b940b083ad00622ab4814814d0d19006e002801506ae0254035801a803f09041ae89392076190c8ea401b9f0609e48a88ab106ba15b43ba8b5c802b001400386091f0609e402d83e5083602a43374007800a012c0124005800a003c8a880070dca3e0c2fd941d108605849f3806b0322019c5c38015148e28ec5388a6114de17dc1c682410a0a00c453b835d27fa007c7088dd307ce03c200ac6670096005400d824d110a16642c9826880373e0ca498ba102462e6a00ac66700523e0c3508a99158e0e340ef813b1cdd001e002800f1f06001c04b8b6c800f0a740029151001e3e0c082800522a20054007801b29260fdc20d86671f062dc40038ba10bfe0134930860701e5013612088330ed626540ea85730a0e049424a401b9f06012c2cc8a9920ae090458b85530c1211fc99880fb0b261da458785311fb500567c1804b161a2b145ca83f729262e62003c139174e45c42c9937f0b8a37a2002d151003610ec002804f000e40fc27294450fea3fe4835886906ba40a41d681c7170e021c605804c800f524c0078007012e2b0a003c6672926013c002801b001e0904003801500d6210c372805d0062062c19286cf085e141c50240158482001c01080150aea071c0984015804210ec7c1806d1522037c00a812500d2141c24a406d8bee0f9434e829d03122a3447d8bc700c712f408387f4800f00842fb83e50d3a00a40258b83000e25ac5c68b89053a0622027c0052926006c03180970eea013a031c43b207e1394a22835d1ff21dd40b940058036524c007800500c601b2039c12b200501b60258ad907ca10ec7c181271f2e12f487a83ac80c70f9421d869d1a86049402580630dca141c24a8069039a0fdc53e824d176101a601485ff27b63fbc86481cf03961a1c1884063824a012c3338f8300c643bc9968f8f0a0e062c0d54063809600a40e683f706ba018c0be8a7c80c709042fb804b170e01ac018868d0b26018c53c8a7b0a963ddc30593d080c7090433280a5056e26945d740058096199c5bd894515720fdc5bb80070dca52e45b98169000900560728014809f17dc1f2869d001e2e241ab806b171a0a740c4823f04823edc561404d887651143f987d90fea20643e384e50d8e1984359838d00e6167c12d85a5117e2e1c45b401b801e012c04b8598802f) (q (ReplayFast.packedGroup 6 0x139436b8b30806300c4019803527aa004432e86ad10a23d940e080970086411402293bf0cea2b2c82e860b09a9010e0e08043008b00445b6934901e9010e00881c1277e284c9cb93931596053ca504035806200cc00885f30b7a17048989169208a2144550835d0d9500ce9bb827f002207049ea84f70136032c24c80330a86105c08b8b3080670704000817f272500c6084939100222efc13b916910a23d3c8018bb70386487c5d88593294e2c6a008c097002200c40af8106806300cc0aa84e9006100ce0188033020e00d40918011029e05541ae833d0eb20ad415b882d035e01e41a98321227e3afc0ea8063029a2b24061403582ba0042019c15f002300c40aa803309ce0044363850d03d600d408385011e2100d60198155002214240614033a72a075a008c35d002100c6084813a803303ec02780f1226e02ca008d1a3024500360be835d0311002e334805e8013070400480d3246e1a2400483dd01a605246dc8019102e0a3a004c689001200c4005400980121a2400581870316496a004c68923060f640058187031647c2003c0ff000e002471180011a8e1a1c3448e39031e0f346bc8227018200cc0218101269a096414e825d0e3a387c3dd87050b4e36bc2ad926c8013001c1b18009000203fc006813f0d0e3a7c1848e7d043a011c6a880bf00660044344818f0c5a3a740d3947a801b001c1b1800101fe37943438e9f0252001c1b18d51017e002400681bb0e961d24019800101fe1a240c78d072642087472b8e7d01b24a72006c00106c603fc00686891d310036286800106c603fc24c86d51d3607e470386871d3e0f340948045017e00cc1b1800d0e264c8481080551cae087412c929d1cf9003639b864880130c8407f40079c6203fc7488d59000200cc006800704b21a2476f81370d0e3b9411383cd0069001e00080ff000e1a2476f400781fe00247188e91001a35640198001018a04dc3438ee5044e0f34025829d000e46d42ad92968097089c01983cd026e00d602580831b19003602380451cfe0c246f540099d2238c407f8001006a37ac0558129008a0004062800901fa0032004cd59000e399410f8008806b38c400080c505a603fc01a80071cca02ac3448edf026e26740c0403581fe38c400080fd006a02ac006c2f11b8e04bc6ac80c5001a096400440fd844e1a1c77240ab8d0e1a2477283cd1dbd00360068000806b011c0c0400d818a0b4c1788dc7006a37ac0978d5921ba3dbc834875f0e5603f400686891dbe02ac2b7935b1dca3b6c91e8181861239fa004c03305a6012c3818fab00121d746e381e105e2399208bc5f3022d02361278253011905be159830c82af07ac267800081df1394077833310c6538a089c0d726ee044c9cb937701ae28c42f381c1002a27fc98c8859101a43c419082c10b26220c18686150426181c516411383fa27fa06ec0df020235aa042c2f50ad1008e7268f31291614340bf81910326008c6ec8d6901ba021408988a90e1a1cf40ab84b901bd044e9ad91ea815f13a4057403f9ee2216442b88510ede1dec7b2803f2601042e27284e7037903be7fb86f9075d039e0cb819b01de042a054c3e51b6a0d3a050c16f286602840b792ab01ce2a92050c0a925562a940b781131542028433a867301ea0eb47e68895076608442068f728153038405440a181524aac55280a10d92218c37c86ae81cf03d427380e682df2a6402d80a925562a949df8145812e03d2050d2ab01422a92089c05b25562a94054809701ea243c9df8a9901cf4f5454d40e18cba016a017c693005e1a3204dc0e101361bac5cc811b01ce29dc13c865d22d2215c3ec82c106423f5c5b880d1292a46841c080f70d2e2732070c09b01ce29dc878827901c22c5a04dc11b02262b3c0738a77175609e432e81fd00020d4c50b8241053a16a422882c103aa05145d3921f09a6026c19084fe8137039c53b811b02262b3c5d5827903fa00041a98a17053a4c6442c876f0482026c13141458236039c53b8bab04f219740fe800106a6285c6fe91348137026c0f78b1723e234b49ad90671e86181c5d34113a0a6039e0738a17208a044a096c6690b621a4a089cacf056e039c50b811b20922eac9128775174e215c08d865f03de025c5b891b30831039e08d80e710b2215c428876f0ef63d949c88acf2602044c5d0812d007e0754437403f848217d401f8c48825b039c4288f6527222b3c15b8201029e09041698259020a21643b78bab053a098c00a809b03d600149c4411383be090498091b11891039e7b8811a81c3046c2c985b1098d034601481ea80c300c401cc0391e7100760e09183006e06040b7818507a638f4a008c8d081e0fc41f680d10cf6018400e80e706f903468f8925a819318340f58000817705142bf4039807206d42838582807300e47288207021a02ec0688507092102ee103812d08be114405d87391e66143c0648f3d0346367c8e58e1a817740247694039840e043422f86950d1a1934335893d1c6619a47a98e510346044c09680451e7e3c8c6cf8e1b08a20f3401c80bb01c2089c8654113825a04340db83b907a20c5408983050e6e1cec3f684a503063cfc7918d9f1cf2088c5ec41839baa060c7784207824a37ea102c6910e721a32101c0dd20da1e82100c241067500be190802e811b1a94046801c81ab) (ReplayFast.packedGroup 6 0x2e4068819302f6061c0c68d9f1c36394400b8ddc81a3037406f8d9e8173029405c40cb8316018a05cc09706664aac03c832b002a179c3588851202a1dd48ae8297017217143038829171102e62f386b110b22034059d261001d029e858800e814b4aac03c80970ad1028e9ea883f019250d40c5815f283502860d8829502b201b403e409385fa0614162406d8412046431040538342066a01cc03902ce004c00781ab093610e49c0864b005e164c041887d03b900e60b380930026059c007811b2182405440087f920721fcc3f0843d09c614640da803908ea11dc1d086770196058201cc11b0026003c086803927d6164c04181fa8073059407d82b7010a04c40d4814f0401004e955801300a600e40b3805b00d9024e24d81aa80db003c286811b001601e434685930eea409c0b0400b8cd6002a01cd4332556004c286807900a600e2031c00f083614341038f33021a490428381230b0500e628680df0071014e031800f0026106c28692ab00f203240c580531e65018e03180132556143403c406380c6004c28681c50001018e95580130a1a01e4009850d2556032495580130a1a018c007841b06a603ec036868b064a487c0b081ab0c9e04e41ec870703b901b60368f9f00ae2f9a036c26f054e040c7998ecd1ce6064416c8dd680c704c414e922d1efa34d42284013a556004c303877502c1004e955818900c60b0400981c102b213dc0d8807d0232109c2168621041205ba031c00f255606249ea811b07ca07040b285e901f60adc009814f02b213dc0d8877500fa04640b084270dc2153474b813080274e540c4400f8026003c95581468027051422f92ab001e004c58b805b82be14043ba917680274aac0078013163e016c8b48851202a215c3f0814509c6437c25f81b5029e1dd40d48b2d021a19dc8084013801e03e400081c108564e4c0bd925a801f4e4400980a1001e1b1c03193d5012e03d433a84e90aa6035c070928280c7004c0e080a1001e038c9c9401381420d740a2801309c213a42738b0d02be4e040bb844b00dd004e007805b0cea2b9c366400f801e4e44050400f812e03d400780b310ba016a007c093058219ac0b481db064201b405180130d4a0bd49d8830f01ea028402d84370892112c273867506ba1adc366876f101a2194431886b0fc23dac37e8f79202214ac1d0810d00c60c4405381ff299a164c1f7800f011a43c4084827a802701b4051809305a605a405c84e501a20d2405094b70172024c0b4835d0d6a1f8c3ee84e503b6029402d80df08761c5c81d84bd02a6054443185c507d23dac31992630c7a0af42ab801301ea1cdc09285070229034604980df233213ec050406d8642024c160816906a643541629179136601b407b805b0cc2034405c9127087602841ae86b51ff21f7422d838109ca32cc21d815d097a19d433983e301ea0444053415d8876024c0b491110fae468407a81250a0e32cc39a40d186a61b1c068800081270da407a93d5017207049c880a1012602cc15b835d02ba4e4a049c2c124b213b48db902b023e082427b8621012610420aec14f02ba0cf405041d7852e0a4a03fc07f0601070e19082c11fae00a20ddc0250836016a031c0cb00c60e84239802e81ab03542698694836f041472541af832e377c9e341a18c9e3bf40c7c15f01bd0616213842d0d7d060e12c939100290606279807682ff071c4dc80a0809b04c4047804d013a40fc051416d812a26e4051416b8cba4c6488191a082af0fac101412d870202ba068c2f501a10016096800482ab3274002414d96ae0012014c0290009052630681a0816f02dc002408b8116001209fc1ed000904ee30681fc826f3e1400240d781ae0012001c003000904a61d8800482471834369411782d60012087cda50009042612a8004820f0aac00241038c1a48da07ec60d25710366437800481ab183462340d3893e0012065d4d50009031630693408187512c00240c18862001205fc283000902d683f8004815f1a5c00240aba68e001204fc647000902168248004810716c400240798c1a07aa031c5ad000901563758004809f1894002404b8c460012023c5f9000901162dc8004808716dc002403585520012019c627000900c631880048047179405a40118a1a2602002c0972556008c5b18b3b002202bc0029433006100160028031804609e2002c005004620fc5b140058d8e00149ea81eb010a4ec400a400580462cec363803103d60014011801109620354558894d02be040c52d403180462cec008800109622ac44a6835314b5008e01980110062143432e80350212008c5d5835d0d5e21447a78f652006527c9298f9705d9008e00880310a1a042401a809705da2134401843b03d600cc32e83330ab200045c685bf07c6126c86f8f81282206d420b814f081e008c0d4922d1efa413201ac83f006a00c4021850d03d615a201ac0110cba00c43578857006600d40218b8d0a1a2a4415b93f5013d010e018850d088613f41f78156806b0044018865d0d5e21447a7850d0d8e0d740874033821200cc0a78035234600c4008865d15962bac9488fed01dd00d600880310cba143435788511e9e05b401a4033806605b400880310a1a197441f86af10a23d3c01ad3b115d640a404f403380664e44565403380224c2c018865d0d5e214480a915509c2)))) (q (q (ReplayFast.packedGroup 6 0x4c01a80ad01220fc40d981a90e5a00dc2074009802e037c9c88f7d0026006400480af01b20f64761920926b638f40288027082a06dc2e781ae8013004c00b80df0036002400e828b06250076009801701be3df4916801900364e4400482950db6007401b80bb009e00cc03f81b6803b0a5436d815b002e439c06f800f27223df49168009027a1fa400e802306c224ca011c1a308d9007600481b303520074396819d081e04141f6805880373df491681410a6a4134069840f191a104c08b85af055e069c0d280e68033004c01a4017802602dc02a81c1018500263448023005e00240a58013002e1a2c00d813f0062008c05b8f7d271e399c1dc82391e0a006400780df131e00f40c884b90642005412c826f217222f402983090092010469f812f01d6353c1fd8e7280a742e445e8da9008234fc85d931b01b61cdc08e8d4f23be3812020ce111ba648a46b1403d802602dc733809f00120654190807a805f064c000402380261a2c00d80310472043c00c814b001e47c406681ac8037004c0a5801a802f004c0a5801700370f7425b83230181005e00c8013002e02dc0c740198026052c1ec84b7029a439a00bc00f23e205ec00040138026014c822807900824aac00b801b0046067c0e480f327aa0d7400c80f08047006c0398053008200bc00b802306ba00f40b980570082005c0b986751fc2219c40680730c12074c00785e90bba185a01ec35d27aa00f40de800f0cea3f84433906b06a617a47f28593228e018c2f09192807b07041ae8609001e26e401e8fdf0eea07c201ec5e906a6219c43288630f8e20343ec8ff7007a4f042c9814f228e0484034402382fa072c9ea817e803701e40298041002e006c0e4817d09e6020200dc01700f201cc029835d0a0e01f404481c10036003c07285e90ce6008c7f2806b0b2618041c784ab017a01da044c07d0a0e014c040ccb306a60704255809300ed01f6020801700f2014c955819f06a6032203cc05300824aac0178017208a01e49ea817d001a0324862817502e501e60299045008200bc00b8079038e074c42e8369037901e6017843b00a6411433280412556005c03c817d001a217415b85c302e619cc09280b1033101e60178053208a005c00785e907ca26e404b81cb24e208fc050401989d20062009c053208a005c009407380a6091c14b829080c707a49ea807480a74aac017801700a604ec03c93d5038201f40c080732556014c017813b008202049c88062810317ac14e860906ba4cc47d9824107ee1e7441891db06ce0dac7ee8089026a031c2034063a55600bc029813b002e01e49ea81c100fa0604031407da556014c03c807d06d2005c955802f0276182403c93d5082e3f744188f4f26624e440e39077039501f602992ab00f200bc09d801700fa0da404a407da7aa015c04e407382da0272029c05300fa0d74304802f002e1dd40398369010207c47ef93d506ba010400b81e303ca04ac04e40738082005c0e681cf011e01cc0cc408186ba18241b481f11fbe219c431886b0ede20644068f6b0dfa0204966852b02d9020643586fd10c63dac433880d0ede079c295808080fb005c020802f272205f49ea836900c7071c0e580579372003a029c017255604c402981652332060a029c0170656004a020c01700820cac009807d00820d74955850d00f200bc00b800f01be106c81f89251e6606f402b806307ba071435180fd00a501f602092ab0a1a01e4017801702be1404a0093811ee605dc325800f07ee249404a8cb30d8a45bc00789250a1a015c8e68163144201a41c68f251e3e08140744041a55600bc00b939102ca01041f7807c80834e4400b81c70146096495581650a1a01e400783e50081028e9558017272205942868079010e005405188311e9e52340e582f51f2e02a2051c29d0c1202ca03ec15f1fd6003c49281ca808317a40e3817d09ca106c80f866f03961f1c2838fbd02023682017c017005e025c02e403ba72200ea017c017255606ac01793d504f2182483b88631fee07cc274901b001d00be95580170356009401785010a0e09e402e942f10c63fdc03e402fa55601e400b809700ba009495581ab0c1201044318ff710ce2034273802f04f201f6860800e805f00940af94012702003c0dd864b24ca3cd42c9805702c600ba036c113143d005e051801700fa028c9558017013650fc4288f4f00da02941ae8775272202a609394e2814b50fc4288f4f0bce3f84355867502e101b600b80a32556026c30482790cba13dc0e080a10362177c208841700da075c93b407d8cba09e200bc01700fa4aac2f3800f0d6221441f281c10d3202849c98775012e08fc0a7828901522e22050c1c109ee02849c9407d802e02e40ac8609038213dc0d8807d00da075c05240b9a72a005a052c41703a1005e9c885e7014a1ac442c880d255601e405c8015048e005c304903101dd005e9558079017203240c185e7014a1ac44288f4f202a21643e380170146003c0a480c529862b0c08081c50a0e36740658da10a2235f205cc5e7014a1ac442d86fb10a2405400b92ab0192028c169835301722ad40688d3d158645547ab806502ae05aa068d2ab00f2277c14e84510192071428380cb01aa281205cc77501dd02969c892ab002e028c56c800f024e050a00bd2ab019201e405180a50306) (q (ReplayFast.packedGroup 5 0x6fc160801d09fe0d12019c0130066001e009867900861a140428006806701540e14031a72203ba005d391038d001601e8005276200149ea800d0016002401c400ba866001601a80130066001401b800b0876012401880570cca0adc05780d901060e040ea8125001e1254270901b1f3a1fcc24c877b10be1a4a024c0051a8600da01ad3910069001622f800900260014006805500b10016033801308be1994330803100920c84004800480cf004c01984e30936003c3c38f9d025a012201cd2ab0071002e955800a80c74aac04d405fa55603b2008d2ab00210166955808a80af4aac02f4021a5560082029d2ab113101469559462809f4aac5b4404da5562682024d2ab03b9011e9558ac280834aac535403da55606aa01bd2ab02cd00d6955816480674aac08d4031a55603ea017d2ab141900b69558ae080574aac5c14029a55627fa013d2ab156900969558b3e8047021400a401f816a0eb200dc0d903aa00fa00cc6a5008e125c11d400d8036350c009800d00b60062006c00d002602d400d80290056007c01293bf0046016c5c94023801a004c05a801b005200ac00f8025277e220402d8a0e803f4aac5bd8b751102280a006d2ab00264e4400681890036009405a91b7033207fca66859300124faa00dd2ab004a004c9c88097003e06240be800d033e05cc33a864110c602d402d801a803f4aac34c80970026009405a802b003e2a045bd80231775007e32e835d003e009c355402ba55600949c88ad915724efc02d8ac4804f17cc007400780264e4400a8105000e1a4c022804b037e03fa003c3230d0e0c9415981bf020e001c06781548007057c2808002803f2dd44a68a7a803707d400d4019a55600649c88ad880334aac5cc8189004a2dec013806d232a215c05a8bbb27ea0064197801e80334aac0128189004e01b45cc919516f607bc32e8857005613b492c811f01be006467884e1061e01bc1bd865080574aac21e8a8100420adc5da84190cd204a45dd4027a55606245bd81ef208a2b640148a81004602d45dd4023856e0cc47834019a5562e645bd843d03120064007401fa616003a00dcfc9033100668bf8fc52035005e0dc83c303b23d42004c01700120fbc28094db096e460c0a0919c801300248ae8009002e037c9c8922d002602ac00d8019015e036409b920926b638f44b38037005600b432885cf032d006600f80df001e439c00e8018803f021c026835d0261006600c838d1ac23aa412e8e6c803b07dc36d824f051d006e00480171efa02b41298290803307a40ee8067003e01d2004c0171efa48b40098009006a00640568535209a0fc420740199efa) (ReplayFast.packedGroup 3 0xe041c690b1015e00aa00ac013000a00348b488570fb2197400a80af01b20e040ea9495008200bc01f8046802b004c0108005001a45a442b87d91dd2216c37d865d005600b40bc805f009a013ca4a90df21623e040328017007d000e0098003010a00a2001c003004a00546a18132802b00549c88026802b004c002801b00a5000e002800d0006029c031400388be016a000c013000600042b480148003003400080df00c1005600993910045000e0019391002a004c9c084490cae14040af940107de536400186a5254a0234a6b80bf0032083c14786c50db602640c98070800f004c003868700860114041804b0066))) (q (ReplayFast.packedGroup 2 0x182c9c8801e80034e44000805b000e000c006801504f245a44288f4f0022001480180b516d50046009805b000600341ae80b50022538a00ad21f006100168d6800c8007025c02d8013012e0004001800700c64e4400293eb010a0052002c0130006025c0318051000a00348b488570fb2197424c8455001e) (q (ReplayFast.packedGroup 1 0x72a002c00f00b6000c006800504f214241ae803a800b000c02d800d0216037c007849b000a0024785835d0015001600980030cea00342848ff306ba) (ReplayFast.packedGroup 0 0x980d7012e004c000800f00b6000c0068005037a017481f835d2722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34620 : (runProg 6 (evenMask 217) (s34620,get4 s34620 0) p34620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u71 := (R u103 (R u87 (R u79 Z327 79) 87) 103)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34620 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z5157,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R Z1948 u46 46),(R (R Z6061 u30 30) u71 71),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),Z7296,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z175,Z4168,Z175,Z175⟩,⟨Z1124,Z5402,Z1124,Z1124⟩,⟨Z2220,Z6370,Z2220,Z2220⟩,⟨(R u124 Z3093 124),(R (R Z7596 u30 30) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z464,(R Z4486 u102 102),Z464,Z464⟩,⟨Z1338,(R Z5673 u102 102),Z1338,Z1338⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6622,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3351,(R (R Z7767 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z689 78),Z4659,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨Z2632,(R (R Z6970 u64 64) u71 71),Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5178,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2052 u39 39),(R Z6130 u30 30),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2902,(R Z7410 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z250 u14 14),(R Z4275 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5528 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2253,Z6450,Z2253,Z2253⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7651 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4558 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5693 u102 102),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2483,Z6682,Z2483,Z2483⟩,⟨Z3388,(R Z7812 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z732 79),Z4691,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1765,Z5827,Z1765,Z1765⟩,⟨Z2679,(R (R Z7035 u64 64) u71 71),Z2679,Z2679⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5338,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2102 57),Z6222,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),(R Z7464 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4300,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5557,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2319 u46 46),Z6510,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3207,(R (R Z7696 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z581 68),(R Z4588 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u95 95),(R Z5761 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2503,(R Z6763 u64 64),Z2503,Z2503⟩,Z3445⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4731,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u4 Z1828 4),Z5852,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7122,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,Z5382,Z1099,Z1099⟩,⟨Z2191,(R Z6310 u30 30),Z2191,Z2191⟩,⟨(R u57 Z2954 57),(R Z7511 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4396,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1314 u30 30),Z5576,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2401,(R (R Z6554 u30 30) u46 46),Z2401,Z2401⟩,⟨(R u124 Z3296 124),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4630,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1612 32),(R Z5784 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R Z6859 u46 46),Z2581,Z2581⟩,Z3500⟩,⟨⟨Z885,(R (R Z5128 u102 102) u106 106),Z885,Z885⟩,⟨(R u68 Z1864 68),Z5986,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7201 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 (R u87 Z948 87) 91),Z5161,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u103 Z2005 103),(R Z6078 u71 71),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2808 53),(R Z7339 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4182,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1128,Z5408,Z1128,Z1128⟩,⟨Z2228,Z6394,Z2228,Z2228⟩,⟨(R u124 Z3097 124),(R Z7633 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4494 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),(R Z5678 u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u79 Z2446 79),(R Z6638 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3357,(R (R Z7786 u64 64) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z693 78),Z4667,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1724,Z5810,Z1724,Z1724⟩,⟨Z2649,(R (R Z6981 u64 64) u71 71),Z2649,Z2649⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5183,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2062 103),(R Z6154 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2906 u119 119),(R Z7433 u64 64),(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨(R u78 Z262 78),Z4286,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1212 87),(R Z5543 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2268 u60 60),(R Z6458 u95 95),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3158,(R Z7663 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),(R Z4564 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),(R Z5698 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2487,(R Z6692 u46 46),Z2487,Z2487⟩,⟨Z3415,Z7821,Z3415,Z3415⟩⟩,⟨⟨(R (R u79 (R Z752 u71 71) 79) u95 95),Z4702,(R (R u79 (R Z752 u71 71) 79) u95 95),(R (R u79 (R Z752 u71 71) 79) u95 95)⟩,⟨Z1789,Z5833,Z1789,Z1789⟩,⟨Z2693,(R Z7052 u64 64),Z2693,Z2693⟩,Z3629⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5356 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),Z6250,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z7478 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4311,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5561,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2326,(R Z6530 u64 64),Z2326,Z2326⟩,⟨(R Z3232 u64 64),(R Z7719 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4598,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),(R Z5766 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2507,Z6787,Z2507,Z2507⟩,Z3471⟩,⟨⟨Z833,Z5080,Z833,Z833⟩,⟨(R u4 Z1836 4),Z5858,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z7131 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,Z5388,Z1104,Z1104⟩,⟨Z2196,Z6330,Z2196,Z2196⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7530 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,Z5582,Z1320,Z1320⟩,⟨Z2413,(R (R Z6565 u30 30) u64 64),Z2413,Z2413⟩,⟨Z3304,(R (R Z7744 u30 30) u46 46),Z3304,Z3304⟩⟩,⟨⟨(R u79 Z639 79),Z4641,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5790,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6877 u64 64),Z2601,Z2601⟩,Z3527⟩,⟨⟨Z897,(R Z5132 u102 102),Z897,Z897⟩,⟨(R u53 Z1888 53),Z6006,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),(R Z7244 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),Z5166,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u119 119),(R Z6094 u71 71),(R (R u103 (R Z2027 u71 71) 103) u119 119),(R (R u103 (R Z2027 u71 71) 103) u119 119)⟩,⟨Z2878,(R Z7376 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z206 65),Z4187,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z5414,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩,⟨(R Z2238 u123 123),(R Z6410 u30 30),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z7643 u30 30) u95 95),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4507 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5682 u102 102),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2461,Z6654,Z2461,Z2461⟩,⟨Z3375,(R (R Z7795 u64 64) u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z697 78),Z4671,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1735,Z5817,Z1735,Z1735⟩,⟨(R (R Z2665 u119 119) u123 123),(R (R (R Z6997 u30 30) u46 46) u71 71),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u68 Z1006 68),Z5189,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2073,Z6174,Z2073,Z2073⟩,⟨(R Z2910 u119 119),(R (R Z7444 u30 30) u95 95),(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z4291,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨Z1224,(R Z5547 u106 106),Z1224,Z1224⟩,⟨(R u124 Z2278 124),(R Z6478 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7682 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4573 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1461,(R Z5704 u102 102),Z1461,Z1461⟩,⟨Z2492,(R (R Z6700 u46 46) u64 64),Z2492,Z2492⟩,⟨Z3422,(R Z7836 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R u79 (R Z756 u71 71) 79) u95 95),Z4708,(R (R u79 (R Z756 u71 71) 79) u95 95),(R (R u79 (R Z756 u71 71) 79) u95 95)⟩,⟨(R u103 Z1803 103),Z5839,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2703 124),Z7076,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5362 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R u121 Z2940 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4375 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5566,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,(R Z6537 u30 30),Z2344,Z2344⟩,⟨Z3237,(R Z7728 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z618,Z4606,Z618,Z618⟩,⟨(R u78 Z1536 78),(R Z5770 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3481⟩,⟨⟨(R u65 Z851 65),Z5087,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5865,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R Z7148 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨Z2207,(R Z6346 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7551 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4418,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R (R Z5664 u102 102) u106 106),Z1328,Z1328⟩,⟨(R u103 Z2432 103),(R (R Z6588 u46 46) u95 95),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3318,(R (R Z7755 u30 30) u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z681 78),Z4646,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5795,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R (R Z6900 u64 64) u71 71),Z2610,Z2610⟩,Z3533⟩,⟨⟨Z905,(R Z5137 u102 102),Z905,Z905⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6028 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2760 53),(R Z7274 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z5172,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2042,Z6118,Z2042,Z2042⟩,⟨(R Z2884 u64 64),(R Z7393 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z225 u71 71),(R Z4266 u102 102),(R Z225 u71 71),(R Z225 u71 71)⟩,⟨(R u32 Z1193 32),(R Z5524 u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7647 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4511 u102 102),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1405 32),(R Z5688 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6670 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,(R Z7804 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z701 78),Z4678,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1761 u102 102),Z5822,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,(R (R Z7021 u64 64) u71 71),Z2670,Z2670⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5331,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z7451 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4296,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5552,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,(R Z6493 u30 30),Z2295,Z2295⟩,⟨Z3199,(R (R Z7688 u30 30) u95 95),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z566 4),(R Z4582 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),(R Z5755 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2497,(R (R Z6730 u64 64) u71 71),Z2497,Z2497⟩,⟨Z3428,(R (R Z7845 u46 46) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z778 32),Z4719,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u124 Z2710 124),(R Z7094 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R Z5376 u106 106),Z1076,Z1076⟩,⟨(R Z2159 u46 46),Z6294,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7504,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z387,Z4388,Z387,Z387⟩,⟨Z1302,Z5571,Z1302,Z1302⟩,⟨(R u78 Z2378 78),(R Z6546 u30 30),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3291 124),(R (R Z7733 u30 30) u95 95),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4620,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u78 Z1546 78),(R Z5775 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6839 u30 30) u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3491⟩,⟨⟨Z875,Z5109,Z875,Z875⟩,⟨(R u68 Z1859 68),(R Z5954 u71 71),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z7166 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4158,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,Z5397,Z1119,Z1119⟩,⟨Z2213,Z6358,Z2213,Z2213⟩,⟨(R u124 Z3089 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z450,(R (R Z4475 u102 102) u106 106),Z450,Z450⟩,⟨Z1334,(R (R Z5668 u102 102) u106 106),Z1334,Z1334⟩,⟨(R u103 Z2438 103),Z6602,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3331,(R (R Z7762 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z685 78),Z4652,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R (R Z6936 u30 30) u71 71),Z2620,Z2620⟩,Z3563⟩,⟨⟨Z914,(R Z5151 u106 106),Z914,Z914⟩,⟨Z1936,(R Z6046 u71 71),Z1936,Z1936⟩,⟨(R u117 Z2780 117),(R Z7287 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),Z5158,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1949 u46 46),(R (R Z6062 u30 30) u71 71),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2788 117),(R Z7306 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4170,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,Z5404,Z1125,Z1125⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨(R u124 Z3094 124),(R Z7611 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4487 u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1339,(R Z5674 u102 102),Z1339,Z1339⟩,⟨(R u79 Z2443 79),(R Z6626 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3352,(R (R Z7768 u30 30) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z690 78),Z4660,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1718,Z5806,Z1718,Z1718⟩,⟨Z2635,(R (R Z6972 u30 30) u71 71),Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5179,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2053 u39 39),Z6138,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2903,(R Z7424 u30 30),Z2903,Z2903⟩⟩,⟨⟨Z251,(R Z4276 u106 106),Z251,Z251⟩,⟨(R Z1205 u23 23),(R Z5530 u102 102),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2264,(R Z6453 u30 30),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7656 u46 46) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4559 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5694 u102 102),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2484,(R Z6686 u64 64),Z2484,Z2484⟩,⟨Z3390,(R (R Z7814 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z735 79),Z4692,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,⟨(R Z2690 u60 60),(R (R Z7036 u64 64) u71 71),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5353 u102 102) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2121 121),(R Z6230 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z7467 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5558,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2320 u46 46),Z6514,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3208,(R (R Z7701 u46 46) u95 95),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z586 68),Z4590,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u95 95),(R Z5762 u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2504,(R Z6778 u64 64),Z2504,Z2504⟩,Z3446⟩,⟨⟨(R u78 Z799 78),Z4732,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1831 4),Z5853,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7124 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z5383,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2193,(R Z6314 u95 95),Z2193,Z2193⟩,⟨(R u57 Z2955 57),(R Z7518 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z5577,Z1316,Z1316⟩,⟨Z2402,(R Z6557 u30 30),Z2402,Z2402⟩,⟨Z3298,(R (R Z7738 u30 30) u95 95),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1614 32),(R Z5785 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,(R Z6862 u64 64),Z2582,Z2582⟩,Z3501⟩,⟨⟨Z887,(R Z5129 u102 102),Z887,Z887⟩,⟨Z1871,(R Z5989 u30 30),Z1871,Z1871⟩,⟨Z2753,(R Z7214 u64 64),Z2753,Z2753⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),Z5163,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u103 Z2008 103),(R Z6082 u71 71),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2817 53),(R Z7342 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4184,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1156 87),Z5410,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3098 124),(R Z7639 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4498 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1381 91),(R Z5679 u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6642,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3359,(R (R Z7787 u46 46) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z694 78),Z4668,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1726,Z5812,Z1726,Z1726⟩,⟨(R (R Z2660 u119 119) u123 123),(R (R Z6991 u64 64) u71 71),(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5185,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2064 103),Z6162,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2907 u119 119),(R Z7434 u30 30),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u78 Z268 78),Z4287,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1215 87),(R Z5544 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u124 Z2274 124),Z6462,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7666 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4566 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R Z5700 u102 102),Z1447,Z1447⟩,⟨Z2488,(R Z6694 u46 46),Z2488,Z2488⟩,⟨Z3417,(R Z7826 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R Z753 u71 71) 79),Z4703,(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨(R Z1790 u39 39),Z5834,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2694 124),Z7070,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5358 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),(R Z6253 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R Z7479 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4312,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5562,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2332,(R Z6532 u64 64),Z2332,Z2332⟩,⟨(R Z3233 u64 64),Z7720,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4600,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R Z5767 u106 106),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨(R u65 Z840 65),Z5081,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z5859,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7132 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,Z5389,Z1108,Z1108⟩,⟨Z2198,(R Z6334 u46 46),Z2198,Z2198⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7540,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5583,Z1322,Z1322⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z6566 u30 30) u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u124 Z3307 124),(R (R Z7747 u30 30) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4642,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5791,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2602,(R (R Z6880 u46 46) u64 64),Z2602,Z2602⟩,Z3528⟩,⟨⟨Z899,(R Z5133 u102 102),Z899,Z899⟩,⟨(R u53 Z1891 53),Z6010,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),(R (R Z7248 u30 30) u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u87 Z961 87) 91),Z5168,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R Z6098 u64 64) u71 71),(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R u103 (R Z2028 u71 71) 103) u119 119)⟩,⟨(R Z2880 u64 64),(R Z7384 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4188,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),Z5417,(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩,⟨(R Z2239 u123 123),Z6418,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7644 u30 30),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4508 u102 102),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z5683 u102 102),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨Z2463,(R Z6658 u46 46),Z2463,Z2463⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z698 78),Z4672,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1736,Z5818,Z1736,Z1736⟩,⟨Z2666,(R (R Z6998 u30 30) u71 71),Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5192,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2076,Z6182,Z2076,Z2076⟩,⟨(R u57 Z2914 57),(R Z7447 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),Z4292,(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨(R Z1234 u96 96),(R Z5549 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u124 Z2285 124),Z6486,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7683 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4574 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,(R Z5707 u102 102),Z1464,Z1464⟩,⟨Z2493,(R Z6706 u64 64),Z2493,Z2493⟩,⟨Z3424,(R (R Z7839 u46 46) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),Z4714,(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨Z1805,Z5841,Z1805,Z1805⟩,⟨(R u124 Z2706 124),(R Z7078 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3874,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5373 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2151,Z6274,Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R Z7487 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4376 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z5567,Z1288,Z1288⟩,⟨Z2345,(R Z6538 u30 30),Z2345,Z2345⟩,⟨(R (R Z3258 u119 119) u123 123),(R (R Z7729 u46 46) u64 64),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z619,Z4607,Z619,Z619⟩,⟨(R u78 Z1543 78),(R Z5772 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3483⟩,⟨⟨Z859,(R Z5103 u102 102),Z859,Z859⟩,⟨(R u68 Z1853 68),Z5868,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z7151 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4142 u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z5393,Z1115,Z1115⟩,⟨Z2210,(R Z6348 u64 64),Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R Z7556 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4419,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1329,(R (R Z5665 u102 102) u106 106),Z1329,Z1329⟩,⟨(R u79 Z2434 79),(R Z6594 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3319,(R (R Z7758 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z682 78),Z4648,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1680,Z5796,Z1680,Z1680⟩,⟨Z2611,(R (R Z6916 u64 64) u71 71),Z2611,Z2611⟩,Z3534⟩,⟨⟨Z908,(R Z5148 u106 106),Z908,Z908⟩,⟨(R u117 Z1914 117),(R Z6030 u71 71),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z7277 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5174,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,Z6122,Z2044,Z2044⟩,⟨(R Z2885 u64 64),(R (R Z7394 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z228,(R Z4267 u102 102),Z228,Z228⟩,⟨Z1195,(R Z5525 u102 102),Z1195,Z1195⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7648 u30 30) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4512 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1406 32),(R Z5689 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6672 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z702 78),Z4686,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1762 u106 106),Z5823,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R (R Z7026 u64 64) u71 71),Z2672,Z2672⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3832,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z5332,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4297,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z5553,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,(R Z6494 u30 30),Z2308,Z2308⟩,⟨Z3200,(R Z7691 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z574 68),(R Z4585 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R Z5757 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,⟨Z3430,(R Z7847 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4720,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1822 4),Z5846,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z7107,Z2715,Z2715⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,(R Z5378 u106 106),Z1082,Z1082⟩,⟨(R Z2161 u46 46),Z6302,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),Z7507,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),Z5572,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u78 Z2384 78),(R Z6549 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3292,(R (R Z7734 u30 30) u95 95),Z3292,Z3292⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4622,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1548 u96 96),(R Z5778 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,(R Z6842 u30 30),Z2560,Z2560⟩,Z3493⟩,⟨⟨Z877,Z5111,Z877,Z877⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z7168 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4161,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,Z5398,Z1121,Z1121⟩,⟨Z2216,(R Z6361 u30 30),Z2216,Z2216⟩,⟨(R u124 Z3090 124),(R Z7565 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z456,(R Z4478 u102 102),Z456,Z456⟩,⟨Z1335,(R (R Z5670 u102 102) u106 106),Z1335,Z1335⟩,⟨Z2439,Z6606,Z2439,Z2439⟩,⟨Z3337,(R (R Z7763 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z686 78),Z4656,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1700 65),Z5801,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2621,(R Z6940 u71 71),Z2621,Z2621⟩,Z3566⟩,⟨⟨Z915,(R Z5153 u106 106),Z915,Z915⟩,⟨Z1937,(R Z6050 u71 71),Z1937,Z1937⟩,⟨(R u117 Z2781 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z942 u23 23) u27 27),Z5159,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R Z1950 u46 46),(R Z6070 u71 71),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2805 u102 102),(R Z7319 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z180 1),Z4174,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,Z5406,Z1126,Z1126⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨(R u124 Z3095 124),(R Z7617 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4488 u102 102),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1340,(R Z5675 u102 102),Z1340,Z1340⟩,⟨(R u103 Z2444 103),(R Z6628 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3353,(R (R Z7772 u46 46) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z691 78),Z4665,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1720,Z5807,Z1720,Z1720⟩,⟨Z2636,(R Z6976 u71 71),Z2636,Z2636⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5181,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2055 u39 39),Z6146,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2904,Z7428,Z2904,Z2904⟩⟩,⟨⟨(R Z254 u14 14),Z4282,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1209 87),(R Z5531 u102 102),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2266 u60 60),(R Z6454 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7659 u64 64) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4560 u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5696 u102 102),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2485,(R Z6688 u64 64),Z2485,Z2485⟩,⟨Z3412,(R Z7816 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z738 79),Z4694,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1787 u39 39),Z5830,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2691 u60 60),Z7038,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5354 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2123 121),Z6234,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R Z7473 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5559,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R Z6518 u46 46),Z2321,Z2321⟩,⟨Z3209,(R (R Z7704 u64 64) u95 95),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z587 68),Z4593,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R Z5763 u106 106),Z1498,Z1498⟩,⟨Z2505,Z6781,Z2505,Z2505⟩,Z3469⟩,⟨⟨(R u1 Z814 1),(R Z5076 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5855,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7126,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),Z5384,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2194,Z6318,Z2194,Z2194⟩,⟨(R u57 Z2956 57),(R (R Z7522 u30 30) u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4402,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5579,Z1317,Z1317⟩,⟨Z2404,(R Z6561 u30 30),Z2404,Z2404⟩,⟨(R u124 Z3301 124),(R (R Z7739 u30 30) u95 95),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4634,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1623 32),(R Z5788 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,(R Z6870 u46 46),Z2585,Z2585⟩,Z3505⟩,⟨⟨Z888,(R Z5130 u102 102),Z888,Z888⟩,⟨(R u53 Z1879 53),(R Z5990 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R Z7228 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 (R u87 Z954 87) 91),Z5164,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z6086 u46 46) u71 71),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨Z2859,(R Z7356 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z192 1),Z4185,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z5411,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z2233,(R Z6400 u64 64),Z2233,Z2233⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7640,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z493,(R Z4505 u102 102),Z493,Z493⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5680 u102 102),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z2454,Z6646,Z2454,Z2454⟩,⟨Z3372,(R (R Z7792 u46 46) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z695 78),Z4669,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1729,Z5813,Z1729,Z1729⟩,⟨(R (R Z2661 u119 119) u123 123),(R (R (R Z6992 u30 30) u71 71) u95 95),(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5186,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2065 103),(R Z6166 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2908 u119 119),(R Z7440 u46 46),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R Z277 u102 102),Z4288,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1218 87),(R Z5545 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2275,Z6470,Z2275,Z2275⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7674 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4567 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1458,(R Z5701 u102 102),Z1458,Z1458⟩,⟨Z2490,(R (R Z6697 u46 46) u64 64),Z2490,Z2490⟩,⟨Z3418,(R (R Z7829 u46 46) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4704,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u103 Z1796 103),Z5837,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2697 124),Z7071,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5359 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2131 u106 106),(R Z6254 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R Z7482 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4373 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5564,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,(R (R Z6533 u30 30) u95 95),Z2334,Z2334⟩,⟨(R Z3234 u64 64),(R Z7722 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z595,Z4602,Z595,Z595⟩,⟨(R u78 Z1534 78),(R Z5768 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6792 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3475⟩,⟨⟨(R u65 Z843 65),Z5082,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z5862,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3971,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,Z5390,Z1110,Z1110⟩,⟨Z2204,Z6338,Z2204,Z2204⟩,⟨(R u121 Z2977 121),(R Z7542 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4416,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,Z5586,Z1325,Z1325⟩,⟨(R u103 Z2429 103),(R (R Z6568 u30 30) u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3314 u96 96),(R (R Z7753 u30 30) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z641 79),Z4643,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5792,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2607,(R Z6882 u64 64),Z2607,Z2607⟩,Z3530⟩,⟨⟨Z901,(R Z5134 u102 102),Z901,Z901⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6014 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2758 53),(R Z7251 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5170,Z970,Z970⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R Z6100 u64 64) u71 71),(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R u103 (R Z2029 u71 71) 103) u119 119)⟩,⟨(R Z2881 u64 64),(R Z7387 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4258,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R Z5522 u102 102) u106 106),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨(R Z2240 u123 123),Z6422,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7645 u30 30),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4509 u102 102),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z5685 u102 102),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2472,Z6662,Z2472,Z2472⟩,⟨Z3378,Z7801,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z699 78),Z4674,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1741,Z5819,Z1741,Z1741⟩,⟨Z2667,(R (R (R Z7000 u30 30) u64 64) u71 71),Z2667,Z2667⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5328 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2082 u102 102),(R Z6193 u30 30),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2917 57),(R Z7448 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨Z1235,(R Z5550 u106 106),Z1235,Z1235⟩,⟨(R u124 Z2287 124),(R Z6490 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7684 u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4575 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),(R Z5753 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2494,(R Z6710 u64 64),Z2494,Z2494⟩,⟨Z3425,(R Z7841 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z758,Z4717,Z758,Z758⟩,⟨(R u103 Z1808 103),Z5842,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2707 124),(R Z7081 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3875,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R Z5374 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2157 u46 46),(R Z6278 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7488 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4382 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,Z5568,Z1291,Z1291⟩,⟨Z2346,(R Z6541 u30 30),Z2346,Z2346⟩,⟨(R (R (R Z3259 u95 95) u119 119) u123 123),Z7730,(R (R (R Z3259 u95 95) u119 119) u123 123),(R (R (R Z3259 u95 95) u119 119) u123 123)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4616,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1544,(R Z5773 u106 106),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨Z864,Z5106,Z864,Z864⟩,⟨(R u68 Z1854 68),Z5871,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z7159 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4150 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,Z5395,Z1116,Z1116⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨(R u57 Z3011 57),(R Z7560 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4420,Z436,Z436⟩,⟨Z1330,(R (R Z5666 u102 102) u106 106),Z1330,Z1330⟩,⟨(R u103 Z2435 103),(R (R Z6598 u64 64) u95 95),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3321,(R (R Z7759 u30 30) u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z683 78),Z4650,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z5797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z6931 u64 64) u71 71),Z2613,Z2613⟩,Z3546⟩,⟨⟨Z911,(R Z5149 u106 106),Z911,Z911⟩,⟨(R u117 Z1917 117),(R Z6034 u71 71),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),(R Z7282 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5176,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨Z2899,(R Z7397 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z244,(R Z4268 u102 102),Z244,Z244⟩,⟨(R u32 Z1197 32),(R Z5526 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2247,(R Z6446 u64 64),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7649 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4554 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5691 u102 102),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2481,(R Z6674 u46 46),Z2481,Z2481⟩,⟨Z3385,(R Z7807 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z703 78),Z4688,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5824,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2673,(R (R Z7030 u64 64) u71 71),Z2673,Z2673⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5333,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R (R Z7457 u46 46) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4298,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5554,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2316 u46 46),(R Z6498 u95 95),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3205,(R Z7692 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z577 68),(R Z4586 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R Z5759 u106 106),Z1473,Z1473⟩,⟨Z2501,Z6742,Z2501,Z2501⟩,⟨Z3441,(R (R Z7850 u46 46) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4729,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u4 Z1825 4),Z5848,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7108 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,(R Z5380 u106 106),Z1088,Z1088⟩,⟨(R Z2162 u46 46),Z6306,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2952 57),(R Z7508 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),Z5573,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u78 Z2390 78),(R Z6550 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3293,(R (R Z7735 u30 30) u95 95),Z3293,Z3293⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4626,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1557 32),(R Z5779 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2573,(R (R Z6847 u30 30) u64 64),Z2573,Z2573⟩,Z3495⟩,⟨⟨Z879,Z5113,Z879,Z879⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4162,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,Z5399,Z1122,Z1122⟩,⟨Z2217,(R Z6362 u30 30),Z2217,Z2217⟩,⟨(R u124 Z3091 124),(R Z7568 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4480 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1336,(R (R Z5671 u102 102) u106 106),Z1336,Z1336⟩,⟨(R u79 Z2440 79),Z6610,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3339,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z687 78),Z4657,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1703 65),Z5802,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2622,(R (R Z6945 u64 64) u71 71),Z2622,Z2622⟩,Z3568⟩,⟨⟨Z916,(R Z5155 u106 106),Z916,Z916⟩,⟨(R Z1945 u46 46),(R Z6054 u71 71),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2783 117),(R Z7292 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z943 u23 23) u27 27),Z5160,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u103 Z2004 103),(R Z6074 u71 71),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2807 53),(R Z7333 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4175,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1127,Z5407,Z1127,Z1127⟩,⟨Z2226,(R Z6386 u46 46),Z2226,Z2226⟩,⟨(R u124 Z3096 124),(R (R Z7629 u46 46) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4490 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),(R Z5676 u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6634,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3355,(R (R Z7783 u46 46) u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z692 78),Z4666,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1723,Z5809,Z1723,Z1723⟩,⟨Z2639,(R (R Z6978 u46 46) u71 71),Z2639,Z2639⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5182,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2061 103),Z6150,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2905,(R Z7430 u46 46),Z2905,Z2905⟩⟩,⟨⟨Z257,Z4285,Z257,Z257⟩,⟨(R u87 Z1211 87),(R Z5542 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2267 u60 60),(R Z6456 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7661,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4562 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),(R Z5697 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2486,(R Z6690 u46 46),Z2486,Z2486⟩,⟨Z3413,(R Z7817 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u39 39),Z5831,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2692 u60 60),Z7042,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5355 u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u121 Z2125 121),Z6246,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z7475 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5560,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,Z6526,Z2325,Z2325⟩,⟨Z3211,(R Z7708 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),Z4594,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1499 u95 95),(R Z5764 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2506,(R Z6783 u30 30),Z2506,Z2506⟩,Z3470⟩,⟨⟨(R u1 Z817 1),Z5079,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z7128 u30 30) u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,Z5386,Z1103,Z1103⟩,⟨Z2195,Z6326,Z2195,Z2195⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7525 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,Z5580,Z1319,Z1319⟩,⟨Z2407,(R Z6562 u30 30),Z2407,Z2407⟩,⟨(R u124 Z3302 124),(R (R (R Z7740 u30 30) u64 64) u95 95),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4636,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5789,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2599,(R Z6873 u64 64),Z2599,Z2599⟩,Z3506⟩,⟨⟨Z895,(R Z5131 u102 102),Z895,Z895⟩,⟨(R u53 Z1881 53),Z5998,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2755 53),(R Z7237 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),Z5165,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u119 119),(R Z6090 u71 71),(R (R u103 (R Z2026 u71 71) 103) u119 119),(R (R u103 (R Z2026 u71 71) 103) u119 119)⟩,⟨Z2865,(R (R Z7361 u30 30) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z193 1),Z4186,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),Z5413,(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩,⟨(R Z2236 u123 123),(R Z6409 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7642 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4506 u102 102),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z5681 u102 102),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨Z2459,(R Z6652 u64 64),Z2459,Z2459⟩,⟨Z3373,(R (R (R Z7793 u46 46) u64 64) u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z696 78),Z4670,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1734,Z5816,Z1734,Z1734⟩,⟨(R Z2663 u123 123),(R (R Z6995 u30 30) u71 71),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5188,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2066 103),(R Z6168 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2909 u119 119),(R Z7443 u64 64),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4290,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1221,(R Z5546 u106 106),Z1221,Z1221⟩,⟨(R u124 Z2276 124),Z6474,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7677 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4570 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1459,(R Z5703 u102 102),Z1459,Z1459⟩,⟨Z2491,(R (R Z6698 u46 46) u64 64),Z2491,Z2491⟩,⟨Z3420,(R Z7833 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 (R Z755 u71 71) 79) u95 95),Z4706,(R (R u79 (R Z755 u71 71) 79) u95 95),(R (R u79 (R Z755 u71 71) 79) u95 95)⟩,⟨(R u103 Z1802 103),Z5838,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2701 124),(R Z7072 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5361 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2140,Z6262,Z2140,Z2140⟩,⟨(R u121 Z2939 121),(R Z7484 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4374 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5565,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,(R (R Z6534 u30 30) u95 95),Z2342,Z2342⟩,⟨(R Z3235 u64 64),(R Z7727 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨Z1535,(R Z5769 u106 106),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3477⟩,⟨⟨(R u65 Z845 65),Z5084,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5864,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4126,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5391,Z1113,Z1113⟩,⟨Z2206,Z6342,Z2206,Z2206⟩,⟨(R u121 Z2979 121),(R Z7545 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4417,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,(R (R Z5663 u102 102) u106 106),Z1326,Z1326⟩,⟨(R u79 Z2431 79),(R Z6570 u95 95),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3317,(R Z7754 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z679 78),Z4644,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1659,Z5794,Z1659,Z1659⟩,⟨Z2608,(R Z6883 u64 64),Z2608,Z2608⟩,Z3531⟩,⟨⟨Z903,(R Z5136 u102 102),Z903,Z903⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6026 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2759 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z5171,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R Z7391 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4260,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5523 u102 102),Z1182,Z1182⟩,⟨(R Z2241 u123 123),Z6426,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3105,(R Z7646 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z520 79),(R Z4510 u102 102),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1394,(R Z5686 u102 102),Z1394,Z1394⟩,⟨(R (R Z2475 u46 46) u64 64),Z6666,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3380,(R Z7802 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z700 78),Z4675,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5821,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2669,(R (R Z7015 u64 64) u71 71),Z2669,Z2669⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5330 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,(R Z6194 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4295,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2290 u106 106),(R Z6492 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3197,(R Z7686 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z564 4),(R Z4576 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),(R Z5754 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2496,(R Z6712 u64 64),Z2496,Z2496⟩,⟨Z3427,(R Z7842 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z777 32),Z4718,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1815,Z5843,Z1815,Z1815⟩,⟨(R u124 Z2709 124),Z7083,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5375 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2158 u46 46),(R Z6290 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7502 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z384 u71 71),(R Z4384 u106 106),(R Z384 u71 71),(R Z384 u71 71)⟩,⟨Z1296,Z5570,Z1296,Z1296⟩,⟨Z2347,(R Z6545 u30 30),Z2347,Z2347⟩,⟨(R (R (R Z3263 u95 95) u119 119) u123 123),(R Z7731 u64 64),(R (R (R Z3263 u95 95) u119 119) u123 123),(R (R (R Z3263 u95 95) u119 119) u123 123)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4618,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5774 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6835 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨Z873,Z5107,Z873,Z873⟩,⟨(R u68 Z1857 68),(R Z5914 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z7162 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4154,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,Z5396,Z1117,Z1117⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7562 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,(R (R Z4474 u102 102) u106 106),Z440,Z440⟩,⟨Z1331,(R (R Z5667 u102 102) u106 106),Z1331,Z1331⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z6600 u64 64) u95 95),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3323,(R Z7760 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z684 78),Z4651,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),Z5798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2618,(R Z6934 u71 71),Z2618,Z2618⟩,Z3550⟩,⟨⟨Z913,(R Z5150 u106 106),Z913,Z913⟩,⟨Z1928,(R Z6042 u71 71),Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R Z7286 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z5177,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2050,(R Z6129 u30 30),Z2050,Z2050⟩,⟨Z2901,(R Z7401 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R Z249 u14 14),(R Z4274 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5527 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2249,(R Z6448 u64 64),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7650 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4556 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1423 91),(R Z5692 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2482,Z6678,Z2482,Z2482⟩,⟨Z3386,(R Z7811 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z704 78),Z4690,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5826,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2678,(R (R (R Z7033 u46 46) u64 64) u71 71),Z2678,Z2678⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z5336,Z1023,Z1023⟩,⟨(R u57 Z2100 57),(R Z6218 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),(R (R Z7460 u64 64) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4299,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z5555,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2318 u46 46),Z6502,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3206,(R (R Z7693 u30 30) u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z580 68),(R Z4587 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u95 95),(R Z5760 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2502,(R Z6747 u64 64),Z2502,Z2502⟩,⟨Z3443,(R (R Z7851 u46 46) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4730,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u4 Z1827 4),Z5849,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z7114 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1098 u30 30),(R Z5381 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2189,(R Z6309 u30 30),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4393,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1313 u30 30),Z5575,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6553 u30 30) u46 46),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3295 124),(R (R Z7736 u30 30) u95 95),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4628,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1611 32),(R Z5782 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,(R (R Z6852 u46 46) u95 95),Z2576,Z2576⟩,Z3498⟩,⟨⟨Z882,Z5114,Z882,Z882⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z7191,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4166,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,Z5401,Z1123,Z1123⟩,⟨Z2219,(R Z6366 u95 95),Z2219,Z2219⟩,⟨(R u124 Z3092 124),(R (R Z7588 u30 30) u95 95),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4482 u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1337,(R Z5672 u102 102),Z1337,Z1337⟩,⟨(R u103 Z2441 103),(R Z6614 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3341,(R Z7766 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z688 78),Z4658,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1706,Z5803,Z1706,Z1706⟩,⟨Z2623,(R (R Z6958 u64 64) u71 71),Z2623,Z2623⟩,Z3569⟩,⟨⟨Z917,(R Z5156 u106 106),Z917,Z917⟩,⟨(R Z1946 u46 46),(R Z6058 u71 71),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2784 117),Z7295,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34620 ok34620)
