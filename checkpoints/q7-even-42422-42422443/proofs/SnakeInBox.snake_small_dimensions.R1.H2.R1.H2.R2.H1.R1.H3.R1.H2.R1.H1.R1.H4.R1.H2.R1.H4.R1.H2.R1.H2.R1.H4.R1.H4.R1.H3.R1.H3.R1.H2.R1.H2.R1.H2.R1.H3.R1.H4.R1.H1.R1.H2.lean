import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s28790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064484294710) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 9298185933928534933558) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 6051198665889813790732) (lf 7047028805) (lf 7047028805)) (lf 13577312605488510992432)) (node (node (lf 1138699) (lf 1080990361923141637) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 139652608131148) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 6493947549655459119124) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577667257)) (node (node (lf 7748434236364146507923) (lf 14630420524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 124805308334094) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820175514) (lf 7010555466210603302938) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3178789)) (node (node (lf 14832279693) (lf 1144052855495163950) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 1022425978070679588) (lf 4228309039) (lf 4228309039)) (node (lf 16175145191) (lf 8117360117232259432486) (lf 16175145191) (lf 16175145191)) (lf 3375461))) (node (node (node (lf 1335435) (lf 1135009369605242938) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 119860593377338) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 8117360102938608271372) (lf 13758980291) (lf 13758980291)) (lf 958563)) (node (node (lf 9887652990688889487364) (lf 918829986595848236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 17047437518) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 990895282047385620) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056411)) (node (node (lf 963870386017198214) (lf 1135032458745249836) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7010591510958326464662) (lf 1022431474555158548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520221225040) (lf 792724804620124198) (lf 193520221225040) (lf 193520221225040)) (lf 3408175)) (node (node (lf 188431) (lf 1135020367875637300) (lf 188431) (lf 188431)) (node (lf 175926021652528) (lf 124807187660848) (lf 175926021652528) (lf 175926021652528)) (node (lf 1941731) (lf 7674701315354766327856) (lf 1941731) (lf 1941731)) (lf 3408241))) (node (node (node (lf 188423) (lf 131955220865136) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 1135024766324801594) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939107644646129676) (lf 6493947546356924235790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1859795)) (node (node (lf 1187857) (lf 1135006070465789996) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 131956026818672) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 882793497961725974) (lf 64327403610181) (lf 64327403610181)) (lf 2072817)) (node (node (lf 12416458905) (lf 837765193840148526) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 103364428587034) (lf 12416622761) (lf 12416622761)) (node (lf 134705812644005) (lf 936849888300892216) (lf 134705812644005) (lf 134705812644005)) (lf 3522875)) (node (node (lf 55528894308389) (lf 927843790033993782) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 104466221916222) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389533805) (lf 990896384243367998) (lf 8389533805) (lf 8389533805)) (lf 3506557))) (node (node (node (lf 1106053) (lf 138552827486332) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1026933978429161548) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 8117315068041846112270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798647)) (node (node (lf 14027202705) (lf 1080966172666970156) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 1144052859119042660) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 8117396137233185439766) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195149)) (node (node (lf 10805797005) (lf 1135020367472984110) (lf 10805797005) (lf 10805797005)) (node (lf 105015911211163) (lf 124807858618438) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143297191) (lf 990899680899203140) (lf 131407143297191) (lf 131407143297191)) (lf 3260743)) (node (node (lf 88859811084653856798556166) (lf 1035941176207523894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1468229558381068294) (lf 1022425980218163268) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7584211047) (lf 8117540284307098763344) (lf 7584211047) (lf 7584211047)) (lf 819750798618968110)))) (node (node (node (node (lf 548871) (lf 1135007170581987382) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1144046258962169910) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 720660612170072076) (lf 13490512069) (lf 13490512069)) (lf 16175194345)) (node (node (lf 9597722763) (lf 139653412601861) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9298239989218691383372) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 855771900063236116) (lf 7583965261) (lf 7583965261)) (lf 16443580633)) (node (node (lf 83418980840614172431630340) (lf 17046339628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 1022424877082640398) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 7674674281662374150170) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 990879889287708812) (lf 1144014372990271540) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228341815) (lf 1044959919126413348) (lf 4228341815) (lf 4228341815)) (node (lf 15638241481) (lf 855787294433984550) (lf 15638241481) (lf 15638241481)) (lf 3506533))) (node (node (node (lf 1597603) (lf 113263388958796) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1135020368278290490) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 8560172032700990390284) (lf 14698537163) (lf 14698537163)) (lf 2023669)) (node (node (lf 13758472331) (lf 119858444746796) (lf 13758472331) (lf 13758472331)) (node (lf 3691405347) (lf 139654889848956) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 8117423157731438084116) (lf 1728595) (lf 1728595)) (lf 1711436586065756252)) (node (node (lf 3825410071) (lf 1135039055815114796) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 124805308399638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 811043) (lf 828759099197292592) (lf 811043) (lf 811043)) (lf 3375413)) (node (node (lf 10805772432) (lf 1080962874132299828) (lf 10805772432) (lf 10805772432)) (node (lf 21475295280) (lf 1022424879364341808) (lf 21475295280) (lf 21475295280)) (node (lf 1958115) (lf 7969930285327948841008) (lf 1958115) (lf 1958115)) (lf 3359091))) (node (node (node (lf 1237127) (lf 17047339143) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 1135026965348057146) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 792721504877281294) (lf 112713566560397) (lf 112713566560397)) (lf 8389566565)) (node (node (lf 3288473613) (lf 113261911916588) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 1135039061855010928) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 64327135043605) (lf 1044923084547358742) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 1269787) (lf 1144016571610906670) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 1044959918455324698) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074085041039229124) (lf 107764757299268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440961)) (node (node (lf 88255274414891845003001860) (lf 8855274924974350483510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 108864268427334) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693645) (lf 990910677894529112) (lf 7315693645) (lf 7315693645)) (lf 95666437472300))) (node (node (node (lf 1646727) (lf 138553095921788) (lf 1646727) (lf 1646727)) (node (lf 105015105904807) (lf 119860458324044) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 8117360104038119899150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023607)) (node (node (lf 1812111379) (lf 112155823800364) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 15235252347) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 7674728322658879438870) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383)) (node (node (lf 12684845205) (lf 1080959575597416494) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 124809066578008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 972891879459455056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 100617059377319) (lf 119858981929014) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173379) (lf 1044959921273897028) (lf 127007486173379) (lf 127007486173379)) (lf 17114734831) (lf 1035923580733145134)))) (node (node (node (node (lf 1138821) (lf 113262181015610) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 963882482926190650) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 828750301762093068) (lf 14027399365) (lf 14027399365)) (lf 132507057856689)) (node (node (lf 10403045515) (lf 139654083944560) (lf 10403045515) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 14631419988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 1044923084413141012) (lf 132505178595533) (lf 132505178595533)) (lf 1908921)) (node (node (lf 810731505810817156) (lf 138552827412524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 124805308383252) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 8117504225823265783834) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 990895282853150860) (lf 9297996781644673400884) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866543) (lf 124807187578918) (lf 140200551866543) (lf 140200551866543)) (node (lf 909421) (lf 8560118009296671146032) (lf 909421) (lf 909421)) (lf 3211625))) (node (node (node (lf 172037) (lf 1080976069681348684) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 1026922976333430842) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 720658413281001486) (lf 1679437) (lf 1679437)) (lf 2007219)) (node (node (lf 9961448974183116652550) (lf 819754091852234796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 131956025983060) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 846761402407534614) (lf 14698569923) (lf 14698569923)) (lf 16980484285)) (node (node (lf 5973155865) (lf 1144013273075974190) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 1022424877619511318) (lf 3825655833) (lf 3825655833)) (node (lf 1859747) (lf 891809493980594224) (lf 1859747) (lf 1859747)) (lf 3178809)) (node (node (lf 11476967587) (lf 1135026964945403956) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1044959919931719728) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 936852088934760504) (lf 1859787) (lf 1859787)) (lf 3449251))) (node (node (node (lf 204805) (lf 125351037140999) (lf 204805) (lf 204805)) (node (lf 26941189316623) (lf 8855473085556978401338) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 882793497424855054) (lf 130306960662733) (lf 130306960662733)) (lf 7852564533)) (node (node (lf 10805715087) (lf 1026920777309929516) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 1135033564565307494) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 7305658333195195957270) (lf 119311441748167) (lf 119311441748167)) (lf 3383707)) (node (node (lf 14698111123) (lf 981896880630366254) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 124806919094328) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892455) (lf 127555966599272) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 1026913085091496068) (lf 918834385179476022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 124809066807384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315497005) (lf 8117540274411494113342) (lf 7315497005) (lf 7315497005)) (lf 14630821932))) (node (node (node (lf 1646725) (lf 17047437447) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 1135019264605585484) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 936852086116188174) (lf 114912858267791) (lf 114912858267791)) (lf 16577781975)) (node (node (lf 10403094675) (lf 1135019264605519916) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1022407284762116108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 828750302701617178) (lf 14564384921) (lf 14564384921)) (lf 3293461)) (node (node (lf 14832607387) (lf 139652339449902) (lf 14832607387) (lf 14832607387)) (node (lf 139100906021045) (lf 127558583844968) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498665) (lf 1044956070567280732) (lf 57731273498665) (lf 57731273498665)) (lf 3178841)) (node (node (lf 127005875298467) (lf 1035945574254034998) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 1022438075651555408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 139649654775854)))) (node (node (node (node (lf 1138823) (lf 1026922978548154426) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 9298077849736501100602) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 990879888347725836) (lf 15638077641) (lf 15638077641)) (lf 16175145137)) (node (node (lf 13624369291) (lf 139654889177095) (lf 13624369291) (lf 13624369291)) (node (lf 131953275027624) (lf 138552828084348) (lf 131953275027624) (lf 131953275027624)) (node (lf 132505178579145) (lf 855787293226024980) (lf 132505178579145) (lf 132505178579145)) (lf 1024123)) (node (node (lf 118209782145171) (lf 131956025983020) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 1022413882368851988) (lf 105015642742935) (lf 105015642742935)) (node (lf 761945) (lf 103365100175396) (lf 761945) (lf 761945)) (lf 3440941)) (node (node (lf 4228079631) (lf 963882482523537460) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044470) (lf 1022435873809694758) (lf 139650796044470) (lf 139650796044470)) (node (lf 909355) (lf 936852088397889584) (lf 909355) (lf 909355)) (lf 3359083))) (node (node (node (lf 1220741) (lf 14631419909) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 139650459664442) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 7674521152677973508110) (lf 51132727140365) (lf 51132727140365)) (lf 2023603)) (node (node (lf 927820697673220230) (lf 117659824193580) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388627) (lf 139653412601940) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 792721505414152214) (lf 48933972369429) (lf 48933972369429)) (lf 17114718399)) (node (node (lf 14563877015) (lf 963870387492798510) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974297) (lf 1044959918186889238) (lf 101717107974297) (lf 101717107974297)) (node (lf 107598678076773038304280612) (lf 1044931881311469616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326265)) (node (node (lf 12013887651) (lf 9298239976024551850036) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1022424879901212728) (lf 14161633475) (lf 14161633475)) (node (lf 1663147) (lf 882809993186279486) (lf 1663147) (lf 1663147)) (lf 3391869))) (node (node (node (lf 335897) (lf 17046741076) (lf 335897) (lf 335897)) (node (lf 105015240155307) (lf 1144046259230605370) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 1044923084010487822) (lf 121509793800333) (lf 121509793800333)) (lf 2007221)) (node (node (lf 11879456909) (lf 113262180384812) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 139654889947260) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 7969786155846221561878) (lf 135804250415255) (lf 135804250415255)) (lf 3260681)) (node (node (lf 120409073868947) (lf 119860593279022) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 16845865120) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563297027211302) (lf 1044939577892864062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293509)) (node (node (lf 1368103) (lf 1144026467752575030) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 127558584074344) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 8560226106682844512324) (lf 15906676941) (lf 15906676941)) (lf 131948911886343))) (node (node (node (lf 1384601) (lf 1135032459349426276) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1080981572004216908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 8560226076996030562318) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2023641)) (node (node (lf 12013723795) (lf 125358150811692) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1022424876948422668) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 936836693758705690) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 12684894349) (lf 8486529190285791756334) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1022418281489170468) (lf 1564735) (lf 1564735)) (node (lf 13282160193960348811304) (lf 1044938478649671716) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 1080983769551077430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 1044959922884509788) (lf 5973286983) (lf 5973286983)) (lf 16040714415) (lf 98961684070407))))) (node (node (node (node (node (lf 286725) (lf 119858982330422) (lf 286725) (lf 286725)) (node (lf 3288670247) (lf 1144039661892304950) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 7231790286609372577804) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510795824)) (node (node (lf 1006739467) (lf 1080990363332509798) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 9298185946023162839116) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 792721505279934484) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007273)) (node (node (lf 1220629) (lf 125351037141036) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1022408384407977998) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 7674638252865355120666) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 14832607381) (lf 6863008549512073887796) (lf 14832607381) (lf 14832607381)) (node (lf 516151) (lf 1022431475628900388) (lf 516151) (lf 516151)) (node (lf 15638257865) (lf 8560081975002093977638) (lf 15638257865) (lf 15638257865)) (lf 3391845))) (node (node (node (lf 1597579) (lf 139650460065850) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 1026933977221201978) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 855787292689154060) (lf 14698520779) (lf 14698520779)) (lf 958515)) (node (node (lf 9887797105876965343236) (lf 113261374980140) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 139653279236196) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360118928) (lf 1044938477575929876) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056379)) (node (node (lf 963870385950048390) (lf 139653278367788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1022435872601735188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827491) (lf 828753601639153702) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 516119) (lf 139651802628148) (lf 516119) (lf 516119)) (node (lf 21475344440) (lf 103365905178672) (lf 21475344440) (lf 21475344440)) (node (lf 2056429) (lf 8117423173124600873008) (lf 2056429) (lf 2056429)) (lf 3457393))) (node (node (node (lf 319495) (lf 17047339013) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 139652339548218) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114897932) (lf 7010456380421731205134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1859763)) (node (node (lf 1140973581) (lf 139650056749100) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 17047437526) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 936836693490270230) (lf 48933972254741) (lf 48933972254741)) (lf 17047716080)) (node (node (lf 14563942553) (lf 8486340039101441851438) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 1022424877887946778) (lf 12416622745) (lf 12416622745)) (node (lf 128108474179749) (lf 972878685319921720) (lf 128108474179749) (lf 128108474179749)) (lf 3350935)) (node (node (lf 55528894341157) (lf 963872587052957750) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 124807321976894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194637) (lf 1044939579771912254) (lf 7584194637) (lf 7584194637)) (lf 3539325))) (node (node (node (lf 1187975) (lf 17047404677) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 1135020369486250060) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 846773496498749454) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089207)) (node (node (lf 7674638256168252850316) (lf 1135009369000722476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 1144052859253260390) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068054) (lf 855787293360242710) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244301)) (node (node (lf 12684894363) (lf 139651802578990) (lf 12684894363) (lf 12684894363)) (node (lf 102816351084699) (lf 138001998151750) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266394310) (lf 1044942876427747396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511)) (node (node (lf 88859811120682653817520134) (lf 1080977172481310774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 1022431477776384068) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 8560262142076933308496) (lf 7584210991) (lf 7584210991)) (lf 837765197128482862)))) (node (node (node (node (lf 548875) (lf 139650191630390) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 1144052856032034870) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 738678309214519308) (lf 14027399367) (lf 14027399367)) (lf 16175194321)) (node (node (lf 10403029131) (lf 139653412855910) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 1144046260438564940) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 882793497827508244) (lf 5436448785) (lf 5436448785)) (lf 16443580601)) (node (node (lf 10182981059645284720644) (lf 14631485484) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135802505339063) (lf 1022431474152505358) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369941) (lf 855787293628678170) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 990895282853200020) (lf 7527109350565335220276) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228341807) (lf 1022413883576811558) (lf 4228341807) (lf 4228341807)) (node (lf 16175145161) (lf 1044938478783889446) (lf 16175145161) (lf 16175145161)) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 112159112200268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 139651802677306) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 720657313769357326) (lf 13893197963) (lf 13893197963)) (lf 2056437)) (node (node (lf 13758505101) (lf 1026916379263352876) (lf 13758505101) (lf 13758505101)) (node (lf 3959840803) (lf 131955757547604) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 8117504222524730900500) (lf 14698602707) (lf 14698602707)) (lf 1711436586065690716)) (node (node (lf 5972893719) (lf 139654083772460) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 137999447932950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876195) (lf 103365905481776) (lf 1876195) (lf 1876195)) (lf 3424565)) (node (node (lf 1335331) (lf 139650057011252) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1022431476434206768) (lf 1597507) (lf 1597507)) (node (lf 2056431) (lf 8117504237917893689392) (lf 2056431) (lf 2056431)) (lf 3391859))) (node (node (node (lf 1368199) (lf 14362386516) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 139652607983674) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849485) (lf 828750301896310798) (lf 121509793849485) (lf 121509793849485)) (lf 8389566549)) (node (node (lf 5435957261) (lf 100061195714604) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741415444) (lf 139654084608112) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974726248130400632900) (lf 7674584207470803320854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3416479)) (node (node (lf 3959644171) (lf 927853685101920302) (lf 3959644171) (lf 3959644171)) (node (lf 11585104751532957909018) (lf 124805576917028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074085041039229092) (lf 114361827065936) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473729)) (node (node (lf 88255274414894044227608580) (lf 9297996782744185028662) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 114361826566224) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 7969876249829001691198) (lf 7315693613) (lf 7315693613)) (lf 102263507337260))) (node (node (node (lf 1187973) (lf 17047437317) (lf 1187973) (lf 1187973)) (node (lf 96218744414351) (lf 1026932871938080844) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 7674674275065304383502) (lf 114912858300615) (lf 114912858300615)) (lf 17114783975)) (node (node (lf 1812127763) (lf 117661435002924) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 124809066274904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 8117504223624242528278) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 14832328853) (lf 1135002771931168814) (lf 14832328853) (lf 14832328853)) (node (lf 9224218816401005428890) (lf 138003206111320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 990906277968969808) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 127005338443943) (lf 1080963973643927606) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 1022431477910601798) (lf 127008023109831) (lf 127008023109831)) (lf 16175194319) (lf 1080959577006932014)))) (node (node (node (node (lf 1204357) (lf 102263507550266) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 981896881435672634) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 103364831576076) (lf 14564270277) (lf 14564270277)) (lf 16175177937)) (node (node (lf 11476787339) (lf 139654083960944) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849705) (lf 138552290541652) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 8117306064141126238228) (lf 114912858316945) (lf 114912858316945)) (lf 1777849)) (node (node (lf 1237015) (lf 17047404588) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 137999447916564) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353243) (lf 8560226083593100328986) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 1812127759) (lf 1144016572013559860) (lf 1812127759) (lf 1812127759)) (node (lf 140200551833775) (lf 1022421580158320678) (lf 140200551833775) (lf 140200551833775)) (node (lf 893003) (lf 855787295105073200) (lf 893003) (lf 893003)) (lf 3260777))) (node (node (node (lf 303109) (lf 1135019265209892940) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 1035930175722389562) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 6124994650483552600078) (lf 51132458688525) (lf 51132458688525)) (lf 2056439)) (node (node (lf 113811198713999) (lf 918833285130780716) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170899) (lf 138553095848020) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 7010456384819777716246) (lf 14698569875) (lf 14698569875)) (lf 16980353213)) (node (node (lf 10268893333) (lf 6863008546213539004462) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 1022425977131155478) (lf 3825639465) (lf 3825639465)) (node (lf 1876069) (lf 936845490254381104) (lf 1876069) (lf 1876069)) (lf 3211577)) (node (node (lf 12013838499) (lf 139652607934516) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 103366441852984) (lf 14161584323) (lf 14161584323)) (node (lf 1859755) (lf 1044938479991849016) (lf 1859755) (lf 1859755)) (lf 3187075))) (node (node (node (lf 204817) (lf 126450682986501) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 9298194943326812946490) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 936836692953399310) (lf 121510062301325) (lf 121510062301325)) (lf 7852433461)) (node (node (lf 11879456911) (lf 1135007169977434156) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 139653413552230) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 846773497035620374) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 12550627467) (lf 8855355985369596788782) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 138001058627640) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273252903) (lf 936853186835775550) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 963882482657755190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 120958896332892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 7674737355146901635140) (lf 16175177957) (lf 16175177957)) (lf 125353386082348))) (node (node (node (lf 1253521) (lf 1035953265466703877) (lf 1253521) (lf 1253521)) (node (lf 131404458745999) (lf 139651667624012) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 7674701296663068655630) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943)) (node (node (lf 12013707411) (lf 139651667558444) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1022413881831981068) (lf 1499191) (lf 1499191)) (node (lf 119311374549144) (lf 103364831690778) (lf 119311374549144) (lf 119311374549144)) (lf 3326229)) (node (node (lf 10805747853) (lf 1080983769014206510) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 138004279853160) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243913) (lf 846773497975144484) (lf 62129454243913) (lf 62129454243913)) (lf 3211609)) (node (node (lf 127005875364007) (lf 1080981570527821878) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1044959922079203408) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 113261778346036)))) (node (node (node (node (lf 1204359) (lf 1035930177802911802) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1144026468021010490) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 846773496364531724) (lf 15638143177) (lf 15638143177)) (lf 132506789224625)) (node (node (lf 7453250302387237781643) (lf 139654889267324) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275027600) (lf 17047404750) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178579089) (lf 882808890990297108) (lf 132505178579089) (lf 132505178579089)) (lf 1007675)) (node (node (lf 819738705199775878) (lf 138553095847980) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322663) (lf 103364025933844) (lf 135802505322663) (lf 135802505322663)) (node (lf 761937) (lf 855774099891798052) (lf 761937) (lf 761937)) (lf 3457325)) (node (node (lf 221199) (lf 1144026467618357300) (lf 221199) (lf 221199)) (node (lf 139650796044462) (lf 1022438072832983078) (lf 139650796044462) (lf 139650796044462)) (node (lf 614443) (lf 972880885416919088) (lf 614443) (lf 614443)) (lf 3391851))) (node (node (node (lf 1351813) (lf 14631420039) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 1026938375267713082) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 8117243010447808053262) (lf 51132458639373) (lf 51132458639373)) (lf 2056419)) (node (node (lf 7600842263877932630150) (lf 119858847449132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 1135039055815114836) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 828750302433181718) (lf 46734814781461) (lf 46734814781461)) (lf 1148555360443678910)) (node (node (lf 10805780629) (lf 8855256906177794457646) (lf 10805780629) (lf 10805780629)) (node (lf 12416639157) (lf 124805308432410) (lf 12416639157) (lf 12416639157)) (node (lf 107598678076771388835266596) (lf 103366442352696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 8338730055520019054755) (lf 1144046258827952180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1022431476971077688) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023323630321834) (lf 891817192441036862) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3416479))) (node (node (node (lf 598041) (lf 17046339591) (lf 598041) (lf 598041)) (node (lf 97318524510351) (lf 1144052856300470330) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 846766899428884494) (lf 130305886822541) (lf 130305886822541)) (lf 16980549861)) (node (node (lf 14026940557) (lf 117660226895916) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 1144040764490956900) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 8117360108436166410262) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 120409073868939) (lf 1026933976415895598) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 124807321747518) (lf 103916399583387) (lf 103916399583387)) (node (lf 135805324288199) (lf 891820489096872004) (lf 135805324288199) (lf 135805324288199)) (lf 3342661)) (node (node (lf 56628540153895) (lf 113261912162358) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468213065706651654) (lf 1022424880303865918) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 16980484301) (lf 8560262135479863541828) (lf 16980484301) (lf 16980484301)) (lf 138547391594540))) (node (node (node (lf 1646745) (lf 139653278638180) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1135024767532761164) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936862535504150670) (lf 720658413683654676) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023609)) (node (node (lf 14161207443) (lf 131955220676652) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1022431474018287628) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410684874907) (lf 990879889287249946) (lf 120410684874907) (lf 120410684874907)) (lf 3162395)) (node (node (lf 14832377997) (lf 1144039661355434030) (lf 14832377997) (lf 14832377997)) (node (lf 4228341815) (lf 103365099675684) (lf 4228341815) (lf 4228341815)) (node (lf 13282160193960214593576) (lf 8117540260117842952228) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408225)) (node (node (lf 8486322024707362447494) (lf 1135026965079621686) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 720654015100207116) (lf 7047028807) (lf 7047028807)) (lf 1974385) (lf 117659824857140))))) (node (node (node (node (node (lf 90119) (lf 1026920779524898870) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1144040761403949110) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 720658413146783756) (lf 7047094345) (lf 7047094345)) (lf 13577312605488242360368)) (node (node (lf 1812045835) (lf 1135033558256893957) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 1144039663368699980) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 828750302298963988) (lf 1712209) (lf 1712209)) (lf 2007257)) (node (node (lf 10182836929063844724740) (lf 131948912214060) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 103363623280654) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 7969786158045244817434) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227941)) (node (node (lf 14832607373) (lf 927841590876487732) (lf 14832607373) (lf 14832607373)) (node (lf 516143) (lf 1022435873675477028) (lf 516143) (lf 516143)) (node (lf 15638257833) (lf 846777896155938854) (lf 15638257833) (lf 15638257833)) (lf 3424613))) (node (node (node (lf 1335443) (lf 139650459451399) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 1035941176475959354) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 8117423153333391573004) (lf 13758980235) (lf 13758980235)) (lf 679987)) (node (node (lf 81000834017446539126980612) (lf 95663149137964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1135039061318140016) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360086160) (lf 7231979442191768993812) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2072701)) (node (node (lf 1253401) (lf 1135033558256893996) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 1022438071625023508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843875) (lf 936839992696242214) (lf 843875) (lf 843875)) (lf 3211569)) (node (node (lf 516111) (lf 119858847711284) (lf 516111) (lf 516111)) (node (lf 21475344432) (lf 138001327194160) (lf 21475344432) (lf 21475344432)) (node (lf 1941707) (lf 7674728336952530599984) (lf 1941707) (lf 1941707)) (lf 3482023))) (node (node (node (lf 581639) (lf 17047339141) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 1035947773545726010) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301387) (lf 8117261024846317568014) (lf 121510062301387) (lf 121510062301387)) (lf 1728691)) (node (node (lf 3288473615) (lf 837769590141796396) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 139653279301732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 64327403610133) (lf 972865490509299734) (lf 64327403610133) (lf 64327403610133)) (lf 3162371)) (node (node (lf 14564139161) (lf 8855274920576303972398) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 1022435873004388378) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 130307497435301) (lf 1044936279357980728) (lf 130307497435301) (lf 130307497435301)) (lf 3375425)) (node (node (lf 88253503491431971867082756) (lf 981886985562439734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 107764756799556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194605) (lf 972885284268736580) (lf 7584194605) (lf 7584194605)) (lf 3383707))) (node (node (node (lf 1253511) (lf 17047404679) (lf 1253511) (lf 1253511)) (node (lf 131404458762415) (lf 139651802824780) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 7010555459613533536270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023655)) (node (node (lf 1204243) (lf 139650459451436) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1144052859924349040) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 936852086653059094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685)) (node (node (lf 14832378011) (lf 119858445058094) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029098) (lf 124808529707088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394278) (lf 936857584882286662) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)) (node (node (lf 88859811120685952352403462) (lf 1135020368009855030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 1022435875822960708) (lf 127007486189767) (lf 127007486189767)) (lf 7449927727) (lf 1026916381478387758)))) (node (node (node (node (lf 286739) (lf 139650191646774) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 927853685907226682) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 747685508469276684) (lf 14564270279) (lf 14564270279)) (lf 16175194289)) (node (node (lf 11476770955) (lf 139653412872294) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 1144052857508429900) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 936836693356052500) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16443449529)) (node (node (lf 12147925139) (lf 125358687682604) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 1044959917650018318) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 936852086921494554) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 990895282853200012) (lf 927843789899776052) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911309487) (lf 1022418281623388198) (lf 105015911309487) (lf 105015911309487)) (node (lf 16175145129) (lf 8117423167627042734118) (lf 16175145129) (lf 16175145129)) (lf 3457383))) (node (node (node (lf 1089541) (lf 117661435486284) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 117660227108922) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 6493920524759159963662) (lf 14698504387) (lf 14698504387)) (lf 2007267)) (node (node (lf 918813498284261508) (lf 1135002771930857516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 17047404628) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 720660612841160726) (lf 14430134467) (lf 14430134467)) (lf 14020088513050675347548)) (node (node (lf 3825410069) (lf 139654889177132) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 103364160151574) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 855780696961564720) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 2617548835) (lf 139652339499060) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1022435874480783408) (lf 4765294659) (lf 4765294659)) (node (lf 1958091) (lf 8117540266714912718896) (lf 1958091) (lf 1958091)) (lf 3424627))) (node (node (node (lf 1630343) (lf 14630821972) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9298185936127558189114) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 103364831592462) (lf 121510062301381) (lf 121510062301381)) (lf 8389566517)) (node (node (lf 5436219409) (lf 117659958427692) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 139654889914492) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632852) (lf 6494001593950499291158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 1270046982567772170) (lf 918829987132964910) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957843482) (lf 124805711134758) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003056068993060733092) (lf 118759873577048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522881)) (node (node (lf 125906229436579) (lf 1144016572147777590) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 124808529936464) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501005) (lf 8117450202418946539582) (lf 8389501005) (lf 8389501005)) (lf 112159246352428))) (node (node (node (lf 1253509) (lf 17047437445) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 1035940071327039564) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 8117396132835138928654) (lf 114912858300559) (lf 114912858300559)) (lf 17114783959)) (node (node (lf 3422773267) (lf 119860458258476) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 124805308317708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205720621080) (lf 8560226081394077073430) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3195157)) (node (node (lf 12684845197) (lf 139649654358062) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 124809335013468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 1044949473497514064) (lf 62129454243941) (lf 62129454243941)) (lf 3342673)) (node (node (lf 100617059360931) (lf 1135007169977679926) (lf 100617059360931) (lf 100617059360931)) (node (lf 7896134315035445444742) (lf 1044959921408114758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194287) (lf 1135002772535476270)))) (node (node (node (node (lf 1335429) (lf 117660227510330) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 8486421110491804434490) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 882793497290637324) (lf 15638012101) (lf 15638012101)) (lf 16175177905)) (node (node (lf 13624270987) (lf 139654889177093) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849681) (lf 17047339092) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595529) (lf 846773496901402644) (lf 132505178595529) (lf 132505178595529)) (lf 15638143161)) (node (node (lf 10256632912558071889926) (lf 125358956118060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 1022407285298987028) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980353229) (lf 8560280126788628873242) (lf 16980353229) (lf 16980353229)) (lf 3375405)) (node (node (lf 4228079639) (lf 927853685504573492) (lf 4228079639) (lf 4228079639)) (node (lf 105015844192430) (lf 1022424878693253158) (lf 105015844192430) (lf 105015844192430)) (node (lf 892971) (lf 882808892869345328) (lf 892971) (lf 892971)) (lf 3309929))) (node (node (node (lf 565253) (lf 139651668025420) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1080966172667183162) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 6493929531958414721038) (lf 51132727140421) (lf 51132727140421)) (lf 2023651)) (node (node (lf 113811198697611) (lf 113261777682476) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550856883) (lf 17047437396) (lf 12550856883) (lf 12550856883)) (node (lf 981902380672499858) (lf 8117261029244364079126) (lf 981902380672499858) (lf 981902380672499858)) (lf 9335178535360133824700)) (node (node (lf 10805780631) (lf 7527091332868290822190) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 1022431474689376278) (lf 3825639449) (lf 3825639449)) (node (lf 57731139018789) (lf 972874287273410608) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)) (node (node (lf 11476983971) (lf 1144039661758087220) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 124807187726392) (lf 13624729795) (lf 13624729795)) (node (lf 2056395) (lf 7674701319752812838968) (lf 2056395) (lf 2056395)) (lf 3219847))) (node (node (node (lf 335889) (lf 131950321729620) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1144040761672384570) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 972865489972428814) (lf 130306155323533) (lf 130306155323533)) (lf 2072821)) (node (node (lf 14026940559) (lf 139650190983212) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 1135039062123446384) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 7010555464011580047382) (lf 135804250415303) (lf 135804250415303)) (lf 3211529)) (node (node (lf 14698111115) (lf 9298077843139431333934) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 12617777251) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 972881983854805054) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 1026919682161262724) (lf 8412634131997808754742) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 124809335242844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177933) (lf 7969930296323065118788) (lf 16175177933) (lf 16175177933)) (lf 126450682658821))) (node (node (node (lf 1384593) (lf 1035953267547095140) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 119861130395724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 8117423154432903200782) (lf 113813078204559) (lf 113813078204559)) (lf 16577650871)) (node (node (lf 14161191059) (lf 14362984492) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 103363489062924) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 855771900465889306) (lf 121510733439179) (lf 121510733439179)) (lf 3162391)) (node (node (lf 12684894357) (lf 1135026964542750766) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 1022408385884373028) (lf 16980091061) (lf 16980091061)) (node (lf 62129454227529) (lf 855787294299766820) (lf 62129454227529) (lf 62129454227529)) (lf 3277145)) (node (node (lf 6715398561535624495238) (lf 139652339515446) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 1022438076188426328) (lf 4899528773) (lf 4899528773)) (lf 17114718415) (lf 113261778362420)))) (node (node (node (node (lf 1597575) (lf 1080966174076698682) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 113262180597818) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 7231916387398939181068) (lf 1663051) (lf 1663051)) (lf 16174948529)) (node (node (lf 1155085) (lf 810743593928343596) (lf 1155085) (lf 1155085)) (node (lf 1080961229026295952) (lf 131956026753136) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080978823360118984) (lf 936852086518841364) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2072827)) (node (node (lf 963853893275631750) (lf 17047437356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322647) (lf 124807187431444) (lf 135802505322647) (lf 135802505322647)) (node (lf 729169) (lf 882795697656070180) (lf 729169) (lf 729169)) (lf 3522861)) (node (node (lf 516123) (lf 1035941176073306164) (lf 516123) (lf 516123)) (node (lf 139650796011694) (lf 1044959919260631078) (lf 139650796011694) (lf 139650796011694)) (node (lf 109412288176133264657432618) (lf 990895283926433840) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 1613957) (lf 126457662455813) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 1035945574522470458) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114947140) (lf 8559964868217642598414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056403)) (node (node (lf 927837190414786694) (lf 1026919677798285356) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824083) (lf 139654083772500) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 103364831658006) (lf 51133264076869) (lf 51133264076869)) (lf 2089213)) (node (node (lf 12416393365) (lf 1144014372587618350) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 137999447965722) (lf 12416639145) (lf 12416639145)) (node (lf 130307766132901) (lf 855785095008075832) (lf 130307766132901) (lf 130307766132901)) (lf 3391803)) (node (node (lf 1351717) (lf 1144052855897817140) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022438074040942648) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 936853188714823742) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 598057) (lf 17046757460) (lf 598057) (lf 598057)) (node (lf 105015240155303) (lf 113263388557388) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 846767998940528654) (lf 130306960629901) (lf 130306960629901)) (lf 16980549813)) (node (node (lf 11879587985) (lf 119859250151468) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 9298240002412830916708) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 846777895082197014) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 981886983751221386) (lf 1035941175670652974) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276715) (lf 124807724400708) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805324288167) (lf 936856485370658884) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 56628540203047) (lf 119860593344566) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1022431477373730878) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1135039063399366860) (lf 7969930297422576746566) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 17046741036))) (node (node (node (lf 1646761) (lf 139653278367751) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 139652339695692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 6493929535256949604372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16577798361)) (node (node (lf 12013756563) (lf 17047339052) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 1022438071088152588) (lf 65424767508503) (lf 65424767508503)) (node (lf 1126020867820241098) (lf 1044923084815794202) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359007)) (node (node (lf 14832607393) (lf 9298239972726016966702) (lf 14832607393) (lf 14832607393)) (node (lf 4228341807) (lf 124807187562532) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404901) (lf 6789194543922755797030) (lf 132506789404901) (lf 132506789404901)) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 139652607950902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 846754804666581004) (lf 5436416069) (lf 5436416069)) (lf 62129454063665) (lf 119858848112692))))) (node (node (node (node (node (lf 155655) (lf 1080963975053443126) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 9298239977124063477814) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 6493929530858903093260) (lf 7047159881) (lf 7047159881)) (lf 13577312604388730732592)) (node (node (lf 1812062219) (lf 1135033558861054054) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 1144040762880344140) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 103364831641620) (lf 5436448841) (lf 5436448841)) (lf 2007225)) (node (node (lf 10182981044251920580612) (lf 138546787287084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 1022421578547707918) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 3260709)) (node (node (lf 846764701211852940) (lf 9297978767246163886132) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 1022438072698765348) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175145189) (lf 8560118003799113007142) (lf 16175145189) (lf 16175145189)) (lf 3457381))) (node (node (node (lf 1597587) (lf 139650460082234) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1080977172749746234) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 7674728317161321299980) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586)) (node (node (lf 9887797121270329483268) (lf 117659421491244) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 139654084542576) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 7969849205141493235732) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1711436586065756268)) (node (node (lf 1677910037) (lf 139653412601900) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 1044959918052671508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 811075) (lf 1044926383753330726) (lf 811075) (lf 811075)) (lf 3309873)) (node (node (lf 1288063580033433614) (lf 1026919677798547508) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 175926021652528) (lf 1022421580829409328) (lf 175926021652528) (lf 175926021652528)) (node (lf 1941675) (lf 8117450194722365145136) (lf 1941675) (lf 1941675)) (lf 3539313))) (node (node (node (lf 1171591) (lf 17047339015) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292748) (lf 1080983769819512890) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 738678309348737038) (lf 114912724082829) (lf 114912724082829)) (lf 9224480056518695862450)) (node (node (lf 5435957263) (lf 918834384642424876) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530132) (lf 139653413519462) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51132995510293) (lf 990879889018814486) (lf 51132995510293) (lf 51132995510293)) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 9297996778346138517550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 1022438072027676698) (lf 1531963) (lf 1531963)) (node (lf 134705543946405) (lf 104466222415934) (lf 134705543946405) (lf 134705543946405)) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 8412553067204515938358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 124807724630084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501029) (lf 990899682778251332) (lf 8389501029) (lf 8389501029)) (lf 131950321729543))) (node (node (node (lf 1384583) (lf 126458467762181) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 117661435068492) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 7674638246268285353998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023639)) (node (node (lf 1543675923) (lf 113263388491820) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 16845865059) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 990895282181603350) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326221)) (node (node (lf 10403094669) (lf 1026916379263664174) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 138002669240400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076843046387410583718) (lf 1044943975939375174) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 96218610196643) (lf 139651802644534) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393151171) (lf 1022438074846249028) (lf 118211393151171) (lf 118211393151171)) (lf 16175194343) (lf 1035923578652311557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836587491065914) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 918836584202731578) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 792721504743063564) (lf 15638012103) (lf 15638012103)) (lf 16175177961)) (node (node (lf 13624254603) (lf 1135039056419192944) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 14362984532) (lf 7583703057) (lf 7583703057)) (node (lf 114912858317001) (lf 972865490375082004) (lf 114912858317001) (lf 114912858317001)) (lf 1908953)) (node (node (lf 12147957909) (lf 131955757547564) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 1022401787740766228) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 7674701303260138422298) (lf 68725718556749) (lf 68725718556749)) (lf 3211559)) (node (node (lf 990895282450497676) (lf 837768492375031860) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866551) (lf 103365233893414) (lf 140200551866551) (lf 140200551866551)) (node (lf 8855486620552901755048) (lf 846777896827027504) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178857))) (node (node (node (lf 106501) (lf 1035940071326973957) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 119859250364474) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 5682272792713718054926) (lf 14698504331) (lf 14698504331)) (lf 2007251)) (node (node (lf 1171471) (lf 139649654046764) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 126458467762260) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 6493947550754970746902) (lf 14430134419) (lf 14430134419)) (lf 16980484317)) (node (node (lf 5972893717) (lf 8855247898978539700270) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 124807187447830) (lf 3825655861) (lf 3825655861)) (node (lf 1859779) (lf 882802294725836848) (lf 1859779) (lf 1859779)) (lf 3522869)) (node (node (lf 11208532131) (lf 1080983769416859700) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022438073504071728) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 855787295641944120) (lf 1958059) (lf 1958059)) (lf 3252619))) (node (node (node (lf 204807) (lf 125353251864660) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 1144039662160740410) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 855771899660582926) (lf 114912724033677) (lf 114912724033677)) (lf 7852564565)) (node (node (lf 9731956877) (lf 119858981683244) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 139653279334500) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 846767999477399574) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567)) (node (node (lf 12550627475) (lf 963882482120884270) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 124806382223408) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074083391570215076) (lf 120958896832604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 810740302977712260) (lf 927853685638791222) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 118759873077336) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389500973) (lf 8117504245614475083838) (lf 8389500973) (lf 8389500973)) (lf 14362386476))) (node (node (node (lf 1384581) (lf 17047437319) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 1080976068271833164) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 855787292823371790) (lf 131405666967751) (lf 131405666967751)) (lf 17114783927)) (node (node (lf 10134659219) (lf 1080976068271767596) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 137999447851020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 792721505682587674) (lf 14564384969) (lf 14564384969)) (lf 3277077)) (node (node (lf 14832328845) (lf 1080981569990950958) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 138003474546780) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498697) (lf 990910676015480920) (lf 57731273498697) (lf 57731273498697)) (lf 3424597)) (node (node (lf 127005338427555) (lf 139650191228982) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1022435876628267088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718439) (lf 139649654759470)))) (node (node (node (node (lf 1597573) (lf 119859250765882) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 8855355991966666555450) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 936836692819181580) (lf 14564335817) (lf 14564335817)) (lf 16175145169)) (node (node (lf 11476885643) (lf 139654889250940) (lf 11476885643) (lf 11476885643)) (node (lf 97318457376912) (lf 131955758317680) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595473) (lf 8117360107336654782484) (lf 132505178595473) (lf 132505178595473)) (lf 1108019664322756792)) (node (node (lf 118209782161559) (lf 126458467762220) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 1022408384810631188) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944780) (lf 792723705108496420) (lf 138553297944780) (lf 138553297944780)) (lf 3391789)) (node (node (lf 221207) (lf 918833285667848244) (lf 221207) (lf 221207)) (node (lf 1144019321196298414) (lf 1022431475763118118) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909387) (lf 891816092124102704) (lf 909387) (lf 909387)) (lf 3342697))) (node (node (node (lf 1155205) (lf 14362984583) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 1135009369000935482) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 7010438366023221690382) (lf 44535388872717) (lf 44535388872717)) (lf 2023635)) (node (node (lf 783705509597364358) (lf 98961684070444) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388643) (lf 139653278367828) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 747685509140365334) (lf 48933972369477) (lf 48933972369477)) (lf 17114783935)) (node (node (lf 12416393367) (lf 927841590473834542) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1022438071759241238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280644) (lf 990888685782925360) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881)) (node (node (lf 12013854883) (lf 1144040761269731380) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1022421581366280248) (lf 14161600707) (lf 14161600707)) (node (lf 2056363) (lf 8117504242315940200504) (lf 2056363) (lf 2056363)) (lf 3375485))) (node (node (node (lf 598033) (lf 138547391594580) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 9298239979323086733370) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 990879888481943566) (lf 130306960629957) (lf 130306960629957)) (lf 2007269)) (node (node (lf 10805715085) (lf 918836583665713196) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 139654084640880) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 7674638250666331865110) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 14698373275) (lf 1144026467215704110) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 15235252384) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798886) (lf 990896382364319806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260741)) (node (node (lf 1026919682362613892) (lf 9298077847537477845046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 127555966140515) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980484325) (lf 8117504248913009967172) (lf 16980484325) (lf 16980484325)) (lf 131950321729580))) (node (node (node (lf 1646737) (lf 1080989263820882020) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1026938376475672652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 7674728318260832927758) (lf 131405532684431) (lf 131405532684431)) (lf 2023657)) (node (node (lf 10403111059) (lf 14631419948) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 124807187365900) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 882793498230161434) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 14832378005) (lf 139652607885358) (lf 14832378005) (lf 14832378005)) (node (lf 138551150198964) (lf 1022413883442593828) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282128667113555558440) (lf 936852087592583204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342681)) (node (node (lf 8486285992611741450374) (lf 1026940574022533174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1044959922616074328) (lf 5436416071) (lf 5436416071)) (lf 17114718383) (lf 98964972666932)))) (node (node (node (node (lf 1204363) (lf 1080966174210916410) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 117661570121786) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 7674638245168773726220) (lf 13893214411) (lf 13893214411)) (lf 8892402629997261095088)) (node (node (lf 42334217707533) (lf 837765192095219756) (lf 42334217707533) (lf 42334217707533)) (node (lf 131953274978448) (lf 138553096519804) (lf 131953274978448) (lf 131953274978448)) (node (lf 941365585509941392) (lf 972880883537870868) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089211)) (node (node (lf 7896026202252887867526) (lf 1080989262411497516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 1022424877485293588) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241853521) (lf 936838893184614436) (lf 6241853521) (lf 6241853521)) (lf 3359023)) (node (node (lf 4228046863) (lf 1080977172347093044) (lf 4228046863) (lf 4228046863)) (node (lf 4228325425) (lf 103365904982064) (lf 4228325425) (lf 4228325425)) (node (lf 1958125) (lf 1044938479454978096) (lf 1958125) (lf 1958125)) (lf 3375473))) (node (node (node (lf 122887) (lf 131955220848752) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 1080981570796257338) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 720660612304289806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2056371)) (node (node (lf 927837190347636870) (lf 1080962874132037676) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 6863008549520194945170) (lf 139654889177172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 855771900197453846) (lf 51133264076821) (lf 51133264076821)) (lf 2089201)) (node (node (lf 14563877013) (lf 927843789497122862) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 1022407285701640218) (lf 12416639129) (lf 12416639129)) (node (lf 134705812644037) (lf 882806692772347960) (lf 134705812644037) (lf 134705812644037)) (lf 3473723)) (node (node (lf 29140078338083) (lf 7527109351664846848054) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021443) (lf 1044959920468590648) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584194661) (lf 972881985733853246) (lf 7584194661) (lf 7584194661)) (lf 3473789))) (node (node (node (lf 79791760605869320014184452) (lf 131955757719664) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 117661570269260) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 7305658328797149446158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547829)) (node (node (lf 14027071633) (lf 1026922976333217836) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 1144046262049177700) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 7674674279463350894614) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178765)) (node (node (lf 10805797013) (lf 1080977171944439854) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276699) (lf 138001863934020) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608413863) (lf 972885282389688388) (lf 128108608413863) (lf 128108608413863)) (lf 3211591)) (node (node (lf 88858040197222780681601030) (lf 1026933976952766518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1468229558448218118) (lf 1044959920871243838) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1957999) (lf 8117504250012521594950) (lf 1957999) (lf 1957999)) (lf 17046757420))) (node (node (node (lf 7379454317793767374980) (lf 139653278654564) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1135026966556016716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 7010438369321756573716) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577798329)) (node (node (lf 14161240211) (lf 14361985068) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1044959917515800588) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241050) (lf 846773497304055834) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408159)) (node (node (lf 12684796045) (lf 1144046258425298990) (lf 12684796045) (lf 12684796045)) (node (lf 516155) (lf 1022424878559035428) (lf 516155) (lf 516155)) (node (lf 15638257893) (lf 846773498109362214) (lf 15638257893) (lf 15638257893)) (lf 3514795)) (node (node (lf 1384489) (lf 8855464076158700388406) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 720657313635139596) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510992464) (lf 139650057412660))))))
set_option maxRecDepth 524288 in
private def p28790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf421e7c03d079d0f5601e83d487a700f41e943d7807a0f5a1b2c6a306c90d9e351836686d31a8c1b4436b8d460daa6fdc6991bf5153e295854e8d6b1a7435a4f1d808e3c722a4c5d30a913a7e3508e9e8f33012c3cc4df3807a37ca362c6c5001d3cbe05b80931e5b02542dd492980be041437686d4915b24a4143828b115924a64be828312513cae1f8852f076e191a794c64702023c8a793c5b3047608e43238f25895a12bc0154f238b6616c404d8e769e4335fc6c782fb19a53c7e0c8818b011602b278ec0d508da3c6278dc3b507dd3c6604a80b89e2f011c02582789e2b172c0e182429d53199c2f5852d0b023aa2751c33f1d453c3e08b8f0e9e2717ac788c41f08fd3c3e27884e09d470cf403f47b98092012c19545578a4a179433085568e77148475187b88aaf07742ab46d18da21cea786c6490b8e1a9e34c86a69dbf14b476f471b8f4a1c6a785c03900763c2658e8b7d05862ed2783c28316ed3c161b78f03807200ec703c6591c0d3c061188e668d531a643544df9846237e276fc5810cca3b7a77fcdc30a6a36e277ec7c30d9e0e8277dc4d10c8d3bce0e18ef28f0b070c3c24ef9857e191a775c6591dd53bde15782a110421a6c118838706913bd6157836f05dd3bce2e585230ca20a8c19785391de30b143c3c7870f4a1cb2777c22f1ccd1e1632885230b960a0c116853904861c663c287b10e311f6e14187da8e471c8c39f4eed98960b0c6154eeb807200ec1568eea8e3f1f1438f4eeb86760bb2774c1c316f93b9e1008b9c9d9f3b3c02f4ee584b6098c1b640a780be3b3c0534ee38bda08d41c6827e9dc301ac03782969dbf179c2b24edd89461d122a4c52b0a913b6e15a83228a93195c2c385489db31e943c346d78f5e1b5c02f476b8ed6017a76bc6490b8e148c17681bd0a721a9c76ac7850f621ef2769c13700fd3b4612e81f68ee31dc437ac7b30de93b0e0a08ec28f571eec3d586268db31b6402f46ed8f6a1bb2767c6e10da93b36350869f158529fe53f850915653b2e1bd8a0a930f0a9415389868f5b1ec43d686268dd31ecc3744ec9873209da370c7b50dc13b1e1cd83229d8b050c761c0dd00fd3b0606f807e89970ef426546d98db2041c3ce86ee8ed71b5c3d7876a8e0b1ebc3824ebf90f621fc03f4ebd81aa01fa75dc14500fd3ae6117834c9d6f17b413d4eb589560edc1f64eb386560c8c07b813702393a96350850109fe16b47524eb181be06a403d84a49d5f3794756c0dd03513aae070807e8e831d3c3a0478d8f4a1e32754c3eb0ac53a9e25187b69d4b18dc35d4e678d360dec7334ea38f761dea750c0d301713a7e2d886410a053a76248847c9d370a0c1d24e99882a01fa74bc6a31bda0dac6f782bb057a3a0237dc7b30df5397672e805e9bdb1a8c2dc8239047637b239bc7790e6d1b4636887149d2b17b413b4e7f8d46191415d82bd1cfe1412749c6a309fe19141b646cb8d961ee2748c2350b753a3e3518235072217dc35d863906d937a61f58de89d1b1a642e782830d563a2e1d2877d8f721eec3a346cd8d9a1df214dc0f702450a6614d80750531139e0f3827e89c3139c31b84e09d1310ac213802a9d0f0fac3388569090611e413780d5016d156629285589d0b14b42f883eb0ce215a2741c21b042a152a3ccc52d0a6207da2cec6d10f321672738c6a31ce13a062178e7f885a00aa73ec425084200aa73dc099077203fc0154e798516180273bc52f0a6200aa3b3c7a50ecd39d63dc87bb0f4139ce2e28e690c021c7c3e2879e9ce30dcc35a4e6f8516180a736c5d90b7539ae295865b0bae152a734c22d050a095a3cdc79b0b39399e15383489ccb04e408d47238f4a1c8a731c0bf017a007c039811c9cc307d42f981f89cbf03bc0884e5d8f3a1b6272dc2b90c8e03ec1924e59875e0fba72bc03b042a06bc0e942f186120d12173c2e70c620bc272ac04b042e09740fa4e53895613fa728c0f501e6191a727c2af06c9393608d86750239392e15683249bd319cc6f44e498c72191426f4e479c8e34a41098d389c8f083c1088d449c8b00e409e807e8ac314b42b085ba9c8706bc0e881cf1c83197c1754e3f835e074271ec65905d538de71b8d6307fa35b271dc5d90baa163a6adcd5b1ace0fd46b14d5b87f610046ad426984d20d8471cc1b5047938de20284011ab938d60a2841b1c5938ce2f88e31883e16ea717c211041a345a716c04b043201fa715c3950bee0e62714c4230b75389e30b84a69c4b0134207807e9c4715fc0e94e218a5a1a7c33586469c3f0d1470ec65905dd386e0af816305dd38660b9817905dd1c0e3da87029c2b085470a4e17828206a270ac04b035e07e2000c00b000a0004709c05f07b61b4c3aec7b30eb9384620c807e9bff1a846ff4e0f80e613ca706c5f9090537d625586a11bea141421683ee89471f1439d449d893a01dc2514deb9bd61412705cdb9184610dc6de4df78a4619442e58df69c130cbc1d14e07855e0bba702c52b0a911d3633a86468d9f1b3c3a64e03879600aa700c6a1095637fe21484fc9bfb1a846fa4dfb8c9a173c353473d8f761cf26fcc2a5069137de0e1853a9beb10a425585048f371eec3cd4df3875e102432b83d29be3173c3554def8a0619141b54ded8a0637ae25884b3005537a629685f303e615a26f3c66f0d7537960398079053d) (ReplayFast.packedGroup 6 0x74a7fcc21f03a13fde151832f05893fd633483229fe7192c28586a89fe3037470b4e99807a3a627f7c08901592abe2858aae9fdb12ac2714feb9d4e3bba7f4c4b50c8d3f9e0628d329fcb031c6244fe384463f3a7f0c4bf020d3f7e36a87270af53f762e78fdb8c961a9a7eccf2509c53f5e31c864509c53f5604480b69bf310246fc4fd3835a07127e8c691092217ac2ea861f0446107c7e7847e879b38141e68df89f9f098c06982969f770ad47dd4e739ce609ea7e6c13502413f2e06880bc9f9317c40f885689f8f064c6274fc5856a0c927e1c2351c9d3f063258f3c9f7f17247cf4fbd80e60a727ddc38d046a0db27dcc3b709691dd672e87748ee31dc427647758eea13b27ccc2b5071a3e627dbc5cd0d553ed607b811c9d1b0e147464f99846a3e647a14fb386763ea27d8c5af06d93ebe15a86469f5b17c433883eb0ac53eae0e186510a713ea61568e3c9f4f192c3544fa5855a0cec1744fa383860b127d0c5f707221aea7cfc3c10a75393e1b78e4e9f3b0dbc7c34f9b855e3c9c7274f9982e20db27cbc3590c8d3e56793836a9ed717c47b54f938cbe38127c8c6571d053e3e3268f3c9f1b19942b44f8b8266046a7c4c1dd04ad1eb629286610f593e1e157836688af115c2dd4f858c9a1aa27c1c123053603e41b34f7f854e0d2a7acc1390241281e10c81fa93f315ac2a5493b927627e42898f7e93e70a0c1d049e380e6129a4e4c2af05d524ee4fc8f7f140e27ac28589f9139218bc314864b141227cc4f184290bea37f43428f5909c61aa407b811b0f6e01cc37e893b015e11fc28884a69f0304d408d49c9939227e47bfc9f31c02278a49dc4ab0cda37f4271893b0292044c0d3493b86f20e1435d85f71275272628389f90d42281c4f5864b0d86198c35487b7094627cc4f184ab0bea37f435d814902e205940ab837916ae272432382a106953df637686d29ef717641e94e9782ae3a5a7bcc1571ee93dde2fc85ba9eeb108c28885029ee70abc3234f7186d608d41ce476b8ed612327b7c5150d693db604980be9d0719947414f6b87d611e27b4c3b3079d3d962e786a69d0715fc2b3c5630ace167c2f98e831eca07d27b3c1b3039d3d960d7854a9ec71a9c7b0cea706953d7e10d81f49ebb04f41a24f5b8cb20d127acc07b0cce13bc1f18e689eaf0f0c3a1805e9eab0dcc1cc4f538f8a11f21e6c5d9079a381279bc5d71e6d3d4604880b69e9f03dc7a6c13702353d2e1b7836a9e93088c1a24f478daa1c340ef4f4584f609f411981f89e8708d41b24f41854a0d2a79fc091017d390e2e48e429e7b173c3564f3b804602da79cc1150dea1b2279bc65b1c093cd60488ea09e67024405c4f318a1a3cbe2e686ac9dcb035405e4ed7844a01fa768c21d03ad3b0e112858e9d73009c08d4eb389c63a1e07b811a9ce7034403f4e6989c2137c257811a9cc712ac27e4e43878214da711c0d3017911ee2d6847a9bf30ebc1f84df58d8a1b226f8c5f11d0d029e01780a69bdf1a6476b4deb843e388a3e2c0471e5d1eee3dc8eb28f6b0a1473947b38d4237aa3d8c03b1c851ebe0268df48f531a8c6f747a58d463b9234dc69b1bf11e8e0258ed08f3b088c76147978d363ae23cac6991be10bc609b82f08f27178c73447838092398a273c23309cd1dfe06c829e869b1a6c1a645378a4614da082c031020915562928554838f00cc0e341c9806607220e2c03303890f2601a83c8878b00d41e243c3806a0f0a1e3c035078d029601780a4814300bc05040a3805e028a08ac041022904260188108816300fc05841e1808607820f1c04303c5077e02181de83cb010c0f2410b8062042a0e5c0330395041e018810687bb01141ee43db808a0f6a1f0c04507c10f7e02283de8e2f1eec38b47798f761e0a313c7c50c4d1bf63e286fc801f1e7400747578f3a1d5a383c79d0e0d1b963ce86e48ec31e743c947558f3a1d823a7c7af0ea91cbe3a7872e8e3b1d3c38e47698efe1da23b7c7a50f451cae3d8872a8eb71ec43b747438e861d6a3bbc7430f2d1db63a187768ecb1d0c3b647538e861d92393c7790f291c463bc87268e1b1de438847098ef21c22363c7b50d8d1b763da87528d8b1ecc36246db8f661c32313c7a90c4d017e36e805e8dab1b6c02f46d38daa017a364c6d300bd003e364800e8d8f1b1c00743498d360d221a5c69b06950d3e34d834e8d5b1a6435646ab8d321aaa29cc5230a7114ee291853a9e37013478d4f19808e3c62732c0491cc93a860238ea09e2712447894eb5809a3ad2726c0491c9939860258e609d0714ac7414e5f8072397a72cc04d1cb10a6e024829a9ca71a847294e4f8d46393a71fc2151c7d09a604b826883eb012c0fa41f7809607da0fcc04b03f107f602581fc87e301341f843ef809a0fba1f6c04d07d91aee34f86ba9bcf1a7c6f341fb809607ea0e8c03b03a11406350850089ff1a8427f436d8d460db2282c6a10a0913f635084fc8a071a8428141bb8a6206ea1ddc52f077502ee02380ba817f011c05f45698a5a15a208ec0490239047e024811e8247012409141218092048205ec047017902de02380b68173011c05c40ad806e02b2088c0390221046e024811a8a9714ac2a5454d8a5615322b3c52d0acd159629685648ac714b42b141cf8076073a0ebc03b03ad074e01d81d283ab00ec0ea43d1807a)) (q (ReplayFast.packedGroup 6 0x363c8c8c665059d463e0ff8025231e367c10382131afe449c6c7518f97422e948c7865920e5463e07780f90c5219fc175518d81f6009483982cf202d462e0fc8d7ea313130c8c3c3cf1b2946161d78409079d460e20984f2a303058467f517f819610dc051517d810a028a8bdc66d229545e61fb83daa2ef089c03f5175a2e2318a8b9c14322e303440d4516f84320d128b6c1a118c545ae839811ca2d30c5418e8646a2cf10341f6430b81de0472180c30b0602191a8b2c2211c49458e10282011b1e0b746b95033808a40ca8b0c013003601fa3d5c1b3057d0b7e008801900fd0b3e16f82cf0c8d1e2e21d80a28ab31eac3c58558a2bf11641e7515d8cce19941f84e278832389a168c11105a20b84323515b875e37e41f6808f8be21592046c08d011e16ea805c4152015430e10a90c2a2b301d403e80ad00460f3a36cc0310db1455e018812f08061b628aac4510c2645328a9c1391f69454601b80d700fd453e23684730b75453620b84a6a29717d435d514988f6107c23c90450bf23f528a3c37d0d3529fe1d983d494d329fc285850d14d111de23a84770b75099e12d82670b75451607484c7207d450e07482c30209450611f80a4849700a41f481f6848309042ca824aa27f150472b513d81ee3992707c0771c1d44ee0fb9139804202da89bc201035a072289ac4a5093e17542334e1181c23842899c03507fe3972898c0911ced44be19d9106a25b01240258ffca25717f45b25129962204bc5b4511d8a6a2df288cd11917d20ff45f94ee7a23a3b9c5c45127861a07e2892c6ef020d448e0678fd4a24302140504ffb8a5614c47fd4b0b819a0314585511f87822f1a88ec20d040e2dd288dc03500662dfa88cc40508022f8a88bc437014d445622c83d4a22700c401a8b1ea223034c131829ca21f0b748834b03808600fc5814b8b97162ec41018b9c971708441038b8aa21b2da428e8b64a2172fc4884c5fd175d441e295853121c9441623883eea20714d45ae51018eae1be2599c04500822cca87fc6350c82138a877cb6d21de2da287ec52b0a6208840e950fb96ba130c5b450f98a5614bc1e950f5a1ea2d3287bc7270da943d62a98b60a1e70cb41d050f1889a10441e850ef8a3e2d92876cb89164e0b0c5df50eb8822036c22784a6a1d314ac2968ab7157a15b455c505181b641420a2c6350c8614b42988079028a439e0fb8326a1cb087c0e950e396a22d2c1618b10a1c314ac29690df80f601e42c750dd81c2129286dc65b0d6943660aa81510055435e1bd8eef21ab3b741d250d3813203f40ae4771868a0bcc3b88114a1a306dc15f50cf82ca37f2866c6591cbd432e1d783d2a19310a423f50c7a0e6046a26ec4db09ba191a862c21903f14036726900d0235397e0998e5ea18706bc0e750c184aa35fa85fc2bb04720d927afc5691ebe158a4a5c489129542f606c80e108c542ee33d86870c8d42e60688f509cff191473f50b78b7208e411d87b2a16b0e3c6f3476987821da2859c42309f942c610f81d6a15f19a419250ad9d3e16ea855c135023942a67b28e750f11429e09b8120a14b1efc3b785fea14701cc08d4e7f8a0a10bc73f50a18956137a7d7c6691f5d38ce2968e329f5f1a8c7d7509f8ada17843c447258422032405082910dc21c9284ec28b0485426e33885629cf30ad41b247898b8a39e2219c433048d1da629b843d0ed21e2284cc22103ad425e2bf8696a12b3b741d050938d3e19bc848c2ad0c8d423e14583a0a11b08bc1a4508b835e07d23bcc7790f4142260a1908781be06a2842c2b3021a0baa841c6370d2d392e334833b1c95420609f84f2a0ff055c83ec4ab1ee93e6e3518f9aa0f72404285891aa0f3127425380d509051a2607c80fb0cfb1a2433e8646a0ef0b0c0e25075823e41ce07d80f90c8d41c611981ef0be609da837c0250042034409a80b703da046a831d0630d91405609c9014a0db130c07381089f1b167c2d6846288d33e342c7445d88d21694230444b88ba112c2dd506b85620adc1a25069857608e41b5503f87ea0eb4083903f0785419e2a981e0a0cb154c0f083df0ea61c4a718c3d3079e176471850638db6077c12680b6a0c300bc06586c8a0bf169c2dc8464a0bb05040688e98a0b70b7408841c183820f1a71dc65f0a9d1206207855f1c7638c41f7447b88f6120282cc5ef0d75415e36a8711052141561be83811399407680e8700a0a70384253505188a6129a827c0db0949413603e807909e5412e81184a69f7b01e47de5049a07e041a823c14303513c462fa8f10a08b167c2d68464a08737940d4504180f606a281fc7430de540f62518745074540ee03e8075094940e62b683c4a06f01e40d450358bf60a62819c3fb0dad40c603e829ca05f38243be902d8b8240ae32686a6a0530ab47fa50278ce617cc0f98564a04b1dbc3a5465d8cba1ad2811c44708aa16ea194c20b006601040948e5c86430ca431c8320a04304bc80fc0e70229407636d81e09fdf033c7f7501b81fa191a80cc0e7020d0b9611080251ca20b9480bc54103a5405626b811ca0271764808c6570a95403e18883050c8d403618b8646a017150c1e9500983620742803c0e9020d401637681068e1307240f186db0e011bc638486f0a0070bec0d681e2a003020c0584fff8112033c05c4ffd8c8618d41934ffb843a) (ReplayFast.packedGroup 6 0x157464a803101ea006c00980270ab63654209915100fe306c060808520661b8c0518431079d156e02280f719fe101401880f50ab6306c04280cb1d9e45fa2adc0f719fe156c8a287548abb3254093812f025a334c6cd855d1b1d14fe20b853e8abb2e845d286812321156e21a87548a8304d40a08f208637058408041db83b61a3c6cd41db83b614646ce817b1a55076e34181da85c3126c1e841db992a1be460d81db192a039408382e100ae032c6958d99083214fc3b68d9a861f11c405c42e19836076c0728c95061e03d401386d907e60b84218831b07fe461a18dcc951836076c1708431061e039407a86d907e6009c6cd918707e60ff42a042e1861e039408386ef0dca2e845d280a3001602140418cff18c603fc07e864705c219f46cd42e181ca03d436c83f3020e009c8ab82e11b32365c238855b07dd076e18781db1ae6325401880f501ca006c013868f1b3604bc26184bf1b2a367420a83cf086211346cc80cb0806397436986ef0dc2041405182c30106363c631905d1a550c3e020862919a50b861fc831a83b732541708cd303b6009c5d08ba5201615746ca41db992a0b8466986f90c5234ac09a830f01ea039400d801303b61b646ca80c100fe389420c8d971b3240fc0658771886a306c3aac17b1b391be6097812d1b361a546c74629804a009c02280430c52365c6bf8119081e157c1f84689808a1b62314c0450086365c3b88d7e8abb130c3448d9a861f0b8466983f3061e365c0ed8d9507fe366c09c82e589ae13ca170c2e11b2e103c0ed8d9505ca0ffc1fe8d9b0a833664695853f8286037c8b042e5804a0b9434a81cf03a20acc72042e5804a366c0e782e50a8232541708d9703b636540938041006203d400982c1056641b417586ef1cba03048c78e2485cb0b846cb81db1b2a32540938041006203d401281d305820acc83686ef1cba38f400980c11c4a00941a181d285c33254013830f05c2366c172919a89db032c6cc42e5824e00941d684c3063641b416081d30a660f1c172875086371bac172c75d07b50b8618782e5004a0c6c0e982b305c10c6e1798113004a15fc0fc86951e410c3e1fa81db1b290b9664a812703b636541d680e5022a1be43aa83da85c31a5471e41db804e402a07ac0f51b1e084c6cf820b1ae608146bf8e1f19a607fc0128ba1174a076c07882e519fe15740fc831b032a364a0edc0f51b1e084c6cf820b1ae608146bf81ff004a009c5d08ba5192a402c6ca81db03a6405c29982e103f207dc15c830f0cfa03d46c782051afe387c6698ba1174a18dc07f8e5b19fe09bc7ec430f83fe03d46c782051afe00940fc82f30426367c70f8cd300ba007c00d8013004e366c1878d97232a3c9433a84e2861f130c1d6902122020f1a170c0f51b1e082c6b982131b3e00940ff81db0afe074a0edc0f5056638f20e0c4ed200a1dca07ace1f19a6009c0e082c10566076c07a8c950c520bbc8058d950a7e1a546cd40f583b60704159830f03fe00945d08ba501ea0b848b186471afe15740fc453f80ba016483684c30ed9076e6cf8025061e14fc6f581ff040e35fc33281f8838314fc18781ff004a18a40e08d9f041a081c6b98d7f03a63a0c0fc41c18c5214fc6cb830f1c3e334c02e81ff004a009c5d08ba50d2a366c0e08533231a07e46bf82011ae6402c6ca83ad2326325426183c70ea21d7437a83dd03b640828c9c67f1ca146361878e828383387c66981ff004a009c5d08ba503a635cc1008d7f03f215442ae8e51192a467c1d6805d07ba1d7c37686dd038118a629f830f004a18a43458deb83fe367c1038d7f03f239842b1453f83fe00946f58d9f041a35cc0e781ff061e00946f58d9f040e35fc0fc866503ea08346b9853f17422e9416784af01fe33fc8c68077035234aa8c6ce1f19a607fc013916107da02cc7ecc19318c537ae1878e1f19a6017402c81ff002600940138ba1174a19fc207868b0d2a1dc47288d9b1afe32541008d73201636542618fd91bd60b04836876d8de61db42764fd99c3e007c00d8013004a009c7ec83f08a7f1a4429f47718abe07e229fc34303fe00946cf820d039e35ca187d18d1ae608046bf83071b260c3c1068d9f0572387c669805d00b207fc0728ba1174a0cfc19d868b0d2a39446cd8c950ee2130c29f8d948383017402c906d0986070229fce1f19a6009c5d08ba5082a0f4c29f91930c8d467e6ca919d882a0f4a8c6c6692319466e8058d94a32b103c1f8518d974a2e8415c918d232a191c01281ff059e195c0e951959b3e081c6bf83071b26387c669919381fe065467f518d86762e845d282e5192a07fc01281d30a8636548c6918f828234aa8c6ce1f19a6017402c81ff01ca1a546cd84c30ee1387e0ff8ba1174a387c8c78d8f061a0c446bf82070402367c8c68d72a31f387c8c78ba1174a081410582131afe35cc6cf831f2325387e0ff91951b1e04dc70f8344a333006c00984111d81465e3ae83dca32b082c6b982131b3e2e845d281ff004a08146bf81f90aba41cc89fc659227d464e89f9072a3231a34839518f81de387c07c8e3c9c3f464c6cf918f03fe2e845d28e1f061a19cc6bf918d040235ca70fd18f01f62e845d28e1f1afe08048c88d729c3f04dc8c98d9f231e03bc07c81ff17422e942ae918d1c3d464e8c780fb17422e9410682131ae6))) (q (q (ReplayFast.packedGroup 6 0xa7a8dbc3b909693a4e74985b90a0146d614388aea36709dc750827ea363392473284e89cf339e42d78de6a35f034c14f51ada16e39fc1b64e03839a380a8d5c2b51f7612ac0ad84b10f7607b40154c979b5a325c2618da6a35304dc08e51a78ad618028d2c23303da06ea29cc5c70c9214e28d1c4230a013a0632282b31d0214123b6c5e30ed946868cd90d909fe1404259919f885e00aa8cdc4b1085a13f21dbc029076e45128ccc6410b7546368c686a6a32716fc8c586d121194646141822d1e29463e1188f0d231b3a9c733518b838608bc84e518982ae461e15a836a8e3b1c743e15181a0563a9c34d508d854a4232825c0db2095120610d84809f2b1a8c7ca4df18a5a37c2880c5b52201070609781c085a304f41684f278d463c9a795c04d1e551db62e0876c879b17641e647b58bc61ed23d8c2150f6145162f79144821704b4085401d882200726cec0491b39450e0969142a28303248a0515b8812456a83bc20b20ed408609c902083a708840e94c1b86ea306a185c1330615457e209915ea2ff19b47d04fd384023f4a0a2c1390289416e09e905aa0530cec8144fc98ce63f22800c0c3200145b610e81d09fcf031c7f34fe5819a3f923d1c2170f45458e111877ea117085484550cb8812432a8a8c41321f1416633590589cb3102472c4e3f807638fa8a2c66b1ebd440607f809902b9436e1438efd20593a0e1598e82a0db0df484a9146a0cf1d043e186a8a0cb108c2888500a0c30a041d4505da30a158a81fc6730ad1059e0af816701c53aee1118ebaa067087414f502189b2047a172c3cf05ca0f4a80dc403019a1b2280cc5f91ea1405e020812b0dad3e4e0e78f9303a1402e1038535200b06b40e34fe18bd60a72138c23704e23cb23a7c5eb0c3e169423f41d38a86074a1e1c0e9025e3f82004c0350e9e1b5c00483c29fb3034c7a84f7b8b5e16e4241410b8586042a7b9c26d0b75007601e80db089e01fc00e83d09e43199c274455181b61542708c2251c213b3e04c80970b753b0606f84a69d070ac40154e4181aa127a70fc5eb083e17542dd4deb82b200aa6cec1351d81365e3518f729aff0ac41598e889837145432e4ba582a6053c73b4ba38baa107c789877384ce1dc606987c48edb0a1c300427d88160fba13ac27d0b5e09d22cec5250bc216723abc57f204d1d562eb90da8df33dec232446188c211942ec90ca8d130ad47a1467d81a23cca314c1272031157609b8309023515661e79185076211e22a8c44f015913b605b824d20c9131687b857689730fb404783f081ff03fc80d42f581060bd2002cd2b000a0c6e03c807503510bd606180a285cb17642a541db875a45e20dfc03507fa3972083c40d00fd03d6340868d1ca1001600280ef19a603c40cb8cfe800b03d4072801b002632540ed8d9f0aba0b946cd840705ea0c6c6958135000a366406f919900fe365420584c30d12365a002c2f51a5604d41728d9b192a00142618d95020e011401f8d9718c610240689160820f325417a80f719fe34ac1728d9b000a0c6c0ed8d9f080e157401880f5004e1b4c370810700ee035c8c48c1b086245f2083cc9501ca007c17a80f719fe34ac1728d9b000a130c6ca84bf1b3a15740ed8d9f080e03d418d80311cba1bbc08282c10da61b8436486db026a006c0098025004e01fc0bd84091836365c04280a3014210c41ea81cf1ae60b0c0df8d8f020e066463180b7049a419c6bf830d1f2207e2083c2f11b25001617a8d2b026a0c6c0ed8d9f05ca366c203855d192a03d4072801b00261b640838045007e001400486ef1b2e318c372875701a201fc2048d9522fe1dc41e1431b85ea0b946cd8c950972130c25f8d951b3a34ac09a919902f60c6a25cc1db1b3e0b946cd84070aba325407281c0863713b460d42f583b6367c1728d9b0aba325407282f51b2a130c20381c085eb34ac0ed8d9f05ca366c203855d192a039417a8c1b02f6367425f81c085eb0c6c6cb840919a601040ed8d9f05ca366c203855d192a00c407a80e5004e0bd46c7814122c2030406886d30db2318c370862885eb365c2048407006203d4072802717462e7c0e084c5097246241e9853305ea12fc6cc844d1b390bd602080cb20c21b5437a8727022a15dc2bd82f505f60bf42f085588637334c02081db1b3e0b946cd84070aba325407a80e5004e0c6c81086f70dea1bb408384bf1b3a05ec60d90611b3210442269188863719f418d8c1a8a831d4c02f43df8822113c1e7431b804a076c6cf82f30aa20b946cd84070aba3254072831b1e4215041a282c1020a0f7c375431b85e6076c1ec80251cc207e42b186390c6e0c6a33ec02503b6367c179855119a60b946cd855d192a19f40fa86f90196030c6cc8c63233209bc0a08d9305f2363a37cc041080e00c407a86c907bf1d741ef467d85e6334c02081db1b3e0b946cd84070aba325401880f501ca3c842a09199068a366416080cb125115462a88553231518a68c480830ab710c4051430f81aa0c3a29fc5fb09390b961728d2a87b71a1433c907285cb18a46cb82e519a601040ed8d9f0a7e366420281430aba03d42ad84131b2a0eb41ed875d20c2306c0cb91808ab7006c009855a8c530b9466981430036004c206855b80fe03448b642e58286156c6cb840d05c9156e07b8cff03b6367c29f8d990286) (ReplayFast.packedGroup 6 0x38a63508e28a52b174c94a52378a5648da7dfc64f1f7d4b2e32592caa52317549484e438c9e390a541c5c115053eae2e58faa8f53144c1b9815706d618c498987a8a0c7010c83144ed840e13b2778c5cb1f56070c778532183fe078298fc417093d4a2e335928aa63b124423c52f38b9e4bca98dd08b23754c667318e011e354c5e2eb91cca62b01cc24f53138b4a1ad2988c5091519431e2f085fe9c931a7c336864709d2392409c90c6a61f0ef42b58f36a61b1cf4985c23106913d867b086a8a5fb19c497e5309875e0f42983c4890b86180a982c8f10a12241a981c5c311e14a562f39294a60310a428252ff8b5a119a530c48914c1265624489949efb10ac23f41099efa042280ec1ad203a072297ec3eb09d14bee33885f30ac94be616e8190a5ef03c48e34147821e051a154c5290552189a32fc0a9084a11922a5c5d3050b197c2a54245845a0a1412252f5a5e20d22979ceef25e33a9c35652ef8e560b12976c2231c893dbe2ed8f6ea5d70f9c1dd52e9857a05641b352e7a0e6048a972c22f1fba3a9c1a44e0386e6380a971d13d09d14b8671f8326a5bf1c6478a52578ce6495a96ec1c31f561e1c164465d86ea197296dc4a30f014b0695885ad1cc53f069608fc0a19f433c70050b38a2242ca96cc5d31c094b5e3229213085a1412266c7bd0eb6133296ac3cb0775467e8cd919f09f94b4e0aa842f0a094b462118e62a59f062c0c8808b02b946061c59180a59b034405c52cb8a1e3cba909c2b724254b261e08d60a58f11e4962c0d51ea14b0e3368646a5833a9c3cb454ba39a152a169c2d30c8d4afe2088478a57b13f40b885049f1308b41418f889c07055c2898e02a57712ac28252b982ae37f295bc03b00720bba95ac5f7256127ce3be89f2a567128c84652b18cda1aea957c1491bf94ab61b686390d7541762f3857d20ba38127b8c2af02ae3dc2955c5eb0922187a737c5c51cdd4a4e74f92930a054aa60ab8fbaa54f055c8325067a0ce1a6a952c17102da1192748c5ed1d214a8e20a90f8a543117c0b78462a53f085c14b521f89c6138431e8641095e12b4026921ea53b1a7c2fb8e909f3b055c7ce529b88461444731503180ee40c294cc77d07454a5e0ab8dec86b70d6c2dd52958afa187a7bac4230a223dd474f9293896212cc90fd21f0b753d0e157836f1e854a46248841f08c54a3e07f8ecf02b94a361b986889e870e447a14339855a043c19c82eaa51717bc2b151d1850e4742944c41307ad4a1e3a49278a50b0df4941c7a70d9e24ba940c65b0bae153a93fc2870bc6180a8e6c03d0076153a1d3c383074d3e562958f948a9747342a54f959b2e0abc2568f950a96054c0e68f24a4fb19b426f527b815a061a93cc383074549de031802aa4eb304c6a584371a9149ce2118464a15b1a840ab8235215949c609e8110a4df055c11a8f4a848f173c7b28283045a091c3df526d89464862935c119095e0402397c6a90e5e1f0a4f9c38113e549a62f6839c89bb013479284dd0201499e479828312ad4996140861ea4c7143c54052619eca3a9c846525f9d0249762d88646a4b7199c32c82af1e4e3d2a740c2b11d0149664bb81f315a5495e2f88562a4ab3a0c32352538d8a1b7a928c6671fd9493e334865906761a5a926c5350789492e4fe838112ed420e31790829e970abc7a544cb89d6132a924c5f908fd491e116909ca48b0e7472745558cc21552921c9230ada249a920c6650ac548fe31886390d2d48f67538f64a477012c0268568925f0a1c1d248bf925e0a0c45f523992320a0c4b952378cbe365a91ac1dd0f2548ce0d78326a46306bc0fb522f8cda4282916c383211f3d943be908ea457055c70152298bb23812913c031006a133a7d8c2b5071e3ec485a4e79871e39e2912c1d90f69488e1bf8348a34b0adc8d252218852140277cc02700523be290fc237046600aa8ebc64f0b86475c7214fa58cb23e921a6c37d04620d3290ec3bd013a117290dc37b1efd48661bf908ca42f12ac323521582920dfc1a65213857200aa908c5f9085216ea907c3d308b9306e2ed8c1aa41b17e423c42478e36091a84ad0952119482e7f78188a41317bc3358564a40f104c1e7520598b2068466452038516435a900c28b074947fe81e8f7ea3fb08cc0f781baa3f711742048460a3f305740788190a3ef17dc1c98de6a3eb02ac05480b68a9738ec2a58415079d2a0e2e185bf150547ce20f8464a3e3009c0ae4e298baa38a28f7c381074947b603c8073052d47ae6778197197147a6111829698a331440d08cc098ab33140d08c54a3cf31340d08cbca3cb03dc2ae4c5798ae068466351e3997606846254c2b98f6068461551e197f6068460251df823647760398f50a3b742dc73f836a9c0713fc28086450b720daa653c65f1c05116e2638ca68893112422d85baa3b3199c27151d78ef218028eac3b107a9474e20983d2a3a3178c30051cf8afe19942b24e038bb23814701854aa39b073401551cb839a06ea344c38d0d1147261d883ce9ee33dc41b34f918cae15fc7c891bb8a96153420483af0bb20f3a8dad1bb236a24aa262c4050989471e09f8110a38b16b428251c38b7e15b484f87791f55470613b82750bf23cca7a9c5af0b6616e47a951bf827204728dec225053d46ee145828312fd46668cc84fc9d7301ec75c51b981c2)) (q (ReplayFast.packedGroup 6 0x4dde19c937d0d1e4ddc886537da6f643840d4537b8a5614b49bcc07700ea163a9bbc33921c214ac29684190b1e01d40d48b6d0a322da29bac5e121513cbe19b8f2f1fa5445e86c8e9e867318d4316869706721b0c88b915126ea37947568b4b16ba14d429585b10c822d5c56786b309f94dd639486350c5a1a5c19c86c3222e490c145915126e9490e295852d24854dd62958b4f16ee2ea429a8ba1159e1acc0b18e9ea22f0ce45df8b8926ea2dc40a18ead176246d45868bb1018a00fc10585a90b6609ec13c831903522ce403b80df01ae04a487c8bf315fe2fa488c823f222d4dd68b98b70867314ac298833903a94dce31a864304c6097c19143398a5614c40e8862d25ba0ce403a937183522d5a9b6c52b0a6245b2885d10b17f144ae5b8912b169d4d9e23c8a9a8e531ca452c936d13764d9c2d986430b4218b4361837106d627240b586b4a6cf4db49b3536f838624aa9b6c72914b21b0c160852b15be14c449581d503860dcc5be47298e521b0c160852b15be16c43208531125607540e18b7d0d662d2c0b1850315ad1ca64dd872925bb0dd4361511f8a5614c49af47298e524b742958adf0c5a1ca431a8697157a1b0c7b791511517447c5455367867626ea9adcb870a6a2f9a936c46507a91ca6196852b15be0cec4dd8651054a24ac0e182c524da1ca2898c0f7226139ce2d485b31ce61e6296ec56b0a562b7c298892b26be172c7d289bb0ca23c24152810325b940fe2f883eb207d4bbe20b84a49f37196495b8f9a9d7b105c75e526593562ae44848abd23862ada8d8c28305161faa8b2c2db06891d36909874c9e43162c2c6807e9d67013402484ab1e413a7633684ab103d3726214936694af17d420f8482933f01a403284f292ff17ac0268047083e3a72420c40d082e11e241fc287204a49fa3cdc58124811bfe2e7879a8d5f00ec8b240b381661abc37f8ae51126224494b481f8092013427446ff81661bfc357477b8c7246c237fc1571122224c73f90b7157a41947a58a8b1256143c37f893b1f763a344bf46ff93762af432582a3065e4bbc56f852b0cae2b2c33392168d5f02cc52c41a78cea0adc32341138cae15fc33540b3a4ca20fc51f8a2710820f9c1f185f50cda207c40e899f072a02cc08981a7229a4324131826f09e237f4336807f0d261a14347822921b206cc2989216834f28545134113895637f470084e3022603dc08d81350a2205241bc8a17094e432488680af04da069c90886ff0d5e1b2c52b40b38bea37f433684ab00e602cc86484850926285c7598e010a0e13ac290877b0d961af452bca57259628d24cfce0123ee251435e850714ae3a344704841885217d46fe8dc908f2120c8fb92c4907f499441f83911c06055c2148dfd0a0225bc56485071d1a243a41fd265071e24ec1c8895f108220fc9a481571c063d2c552899f11f619349ad5265a6da49940ab936aa4cb2a5c8a584290c6e49929b6ca3f22f6289a7c5c0ef1f15041e0268106a35b055c8d6536ba57616b49584dc98cda12ac971922e9b8f04dc7da4ca19b8e32842618dc8a6d3451c3689190870f17941c353678bea120a9b2c40b07e14d8e152864d25e94d8631186a6a4ab196435085b1085e4952177c17705dd4976350925d0a09497e32c86a1095619b492f92ba9c4f0c2c9704dc5896212cc2d28dc48b2702a4233444381b6389a21fc4430b2610fa780d2cb1daa3efa391c5c10d4d0e1e1c38f0103ba1c8c12b535f844207429aec2bb04720db29adc32f13e54d6670493578efa37ea9aac42114a127e611f8aec8c031ac44fc86009c130e0c70450db8702436a9a9c08b0055485e3509216a6a300a403e83d2a637196401d803905d937c620f8df09b8b10bc21182848cd719ac2f78dc52515409681283a48acf15f42b38dc5a636159264fcc9f098e371298ec41f26394d3e3be9278a69b1e5c7538f0ca6973bbc76e9278a6930d8485b53479eca1df474d5345881e0fba9a1c1b104794d0622f818508c54cfe99f8e42a53f034c12f929ea67f3b54965533d8bd611e299dc2490192090a942c3e708f11e6e116879a9f934bf41f58f6b1f920464744526582ae1412820c077208147d6248841f0bd63c4c23c91f521964a4277fceff1ae93cbe38387349ceb39d479750c78ada431a4f9c9f31ec943de2f68e289fb717047ed434d82920d32851c3e709d12956242926494a74a143b64a518baa3a42522d1ed1d5928f687b85788dfb1bf452986bd14a928562888e008dfb28f437e8a1525362912519c5f508f11bf637e8a44944b11e44a1c40d07e11bf651992cb0f821b343db86fd0f7e1dbc28785cd0862289451e8dfd095605240a88a550bea19b48bd837926761484275927d09c60f8c08986bf034e2944057927f2192250c25391f721454cee24486bf14a14ce63338696a66f1b2c7984e759cea49fa99ac09102b945de20c9176a66708cc90841b5836a0c9a998c6cb0d553f8633186ba8ee3034c3b88fe101794cbe090811b0cce41ca996c413007a011c0698eba821304bc0748108a657107c248845ea52f1ea42899296a65304440c352ef9f1e070c97787bc9eef08d47bb53278ede1cfa992c0e70db148f691e8eeea64739ac8618564a6271cf43658e670b2a1a9a80ec20120393a463518e909f3f193c7cf524d88024932908c6a12421) (ReplayFast.packedGroup 6 0xcf419d833f003a4d9c8f4919d24ed4d9e2d485a10d22187a9a6c571006e027416583390b5216848b88b2717d249dc19d91e90c3e1a4c06d8bf7098621747518495152947a606c816d23d20dda93bc2cb17b147a67dd91e8a2e31a4404e512d89862afa5e6caf7178e10dc5e64571859602742b8833b06ee2a1e3488bd88ae316cc321857106d62d5c0a78153150e385c04e4a878a6214bc03592768ae302742d98643150e058c1b683091c2e01ac0318570950f0274165869116e115c631a86410c8618ec31681751e52091e0688e16813b14ac1658571150e45c45ab86430c5a0ce48968af305da4d3404e816d048e00dc0c287291239091e1bb8fbb26ce091c57087851301091e6fd864d0f7e091c76c8fab12f54d9e4da89bd12621924123534d8ae20ce4165912d150e45c4579934d13f327e45a7534d8c8618b417690e311852bce5ab8039030605fc394891d16da16c42d089f917622bcc30b8465175610e4546926314e527e64fc8b4aa32b086c0fb5171950e0b2c19c861916e13c26321862d06ee05d41764a87950e3ff4739c1351d592a1e8b89195225a18d43218a87064a04d40d4807700ea01ac7394a87867245c48ca85710b6618b432182e9225a0b2c1bc8319269a0dac1cd826f150e185c7848f0b0ffd3c262d085b10c823c240b981770a0611945eaca6917a93c26316864305d218d4320863b1e12040479489bd1cee02a40bd929f17a94d36316864305d214ac0a4815f1e12230c4da87ff137a4d345d28992a32b44b431a85a90b66190c1918327026a06a403580d104f222541cd51718ae246542d986430c5a4d9c0ba816305da45c29b3c6430c5a05d41768377071a0c6c3cc5195a25a0ce431a85a90b62190c2d0852d0a5e0c9c09a81a900d6037c06880d702c6187c7918119232a4d9a87acbaf170e08fc57e45718ae20ce42d485a1223e4db430f45718672395c84485709caf18d431686170d2d15c619c82cb0c2e2dc2165c6350b621904296862d0ad615c4165869709d6395c9bb848526fa43d478687c10d9a148428384fd15a543d6316856b0c6a1a5c20b86350c8614ac29881d11c7e01d403c8327222e06a487a537d8c6a18b42b582cb26ee1a5c84486350c5a15ac1658e570d2e454488153779cae0ce431a862d0ad60b2c34b85a90b42187c7fe813926da45442d485a10ad60ce430f8ead2205445e296852f09ae0fc25bacb750a6a2e527e8c50b0a1a29ca72bc6350c5a15ac16586970a56395c2778ac49caf15c4165912d0a560ce431a862d0ad63c1c34b85a90c86168472b861f05023ff409c89230f2a1f0c3678fd1064644261bc83a49fa314ac2968531042e3afc14a81f69e0f14ac43d91089caf0ce416586350ad618b434b852b1cae16c43208f0703522d5c95e8ace9caf14ac2788ac485c30ddc5d2836c859715ac2d083390b52395c349833b225e15c47e886490b8e187c1968f0d0f7e1ef476c872b26ee0b8488b87ff0fba21640e18b850a76130c16542e1807a0b8288bce57065a15c488b93778b5216cc78b87b90fe20a0c3ef5117a22e15ac2d083390b52395c8978fd10c3e3a8c06f9102a53f141c3948b0ca22f0ce42d485a10ad6395c30f841100ee44bc7e88e1722053f462b585a1067216a472b861f0a5621ec43f8fd11d4612545514fd18a560ce4783c49715450b86295852f08220b847514efd882243e23dcc6350c8614ac43f87b906f23b1e77e8f0c9caf0cec2b88281065a3b1c72b8f0c9d8f14ac4da89230c9a3d9472bc7c30d9e0ea244ccf650e3a464244acba506d515c619c856b0a562b842968ae30ae215bc44b889b0b52168472b89bd249e3f44763861f1e0e26f419d82f32112226444a8b4f16a22c4409683370e6a3974144892c9e0f060c7834ec78ad6226c44b862d1cae26f47e8833b0c864db41768ffd01de05fc7634ffd8c6a190c2968531064a1e8c7fe4ec78c5a15ac72b89bd1136225c7e8833b0c864db417681690c6a3c8c9b9836f253e3b1a881d10316953f46927833b0c8618b41758b5722e642140b9815f1e45395e295856b0582395c7e89107222e2df27e8c2c10c5a18d434b8fd11ff63c2409f82c11ff63ab49be4fd1867216a42d0861f21122d5a72bc52b058218b42b586350a623f4434b81d51cad3c1e44b889b0e522b6272bce5705820ddc295838d26fa445c4968981028a3ab47834e57858218d42d986430a560c8c72b837706da058c9be4fd18582441c7e8937726fb14ac88b8b4aa6ef0b042d9864302c645c61b683769fa314ac570852d15c60cfc1609107067218b444b889b0c6a1904321863b06120c1c7e8817902c605d48b88f289fa314ac296852f16962d3429a855316ba2d842048e591fa20f429b8cb89047e2bfa88bcae1038624b2884c50716731ca45674b0d8a1a2a022c9c5b10b42164a543cb391692064c58647298a6214bc88b42c5854a0b1219cc3390d221a4c19d86c30e524dfc543806300d601dc3ce80df26e24ddc244851f221214549c04a878d862a1c070937c950f43bc28a8a8727032a144794a8789122d92542c52b0a5a2a1c54291c313354dfe39483390d220cf414f8e1726fb2d3c145924316e12c6658c84c317514dc65fb937117594dde5f98bab26e30a2c9215109a2122fe2870c17b08bd0ce636193770d660ce49bd90e126e1)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee4154852b0a620b045428ae103aa095c4964a858a560cbc9ac8a8512452ae601c85310a5e0244078802a951716a42d98277112a2f7a543c399176d027604e82c7150e0dbc457852b12f60aa429881d504ae24c2543c09d0f722604295897b0c92252491e88ae8f730b1c1ba82a90f722edc163801d1ea927ce9bd91bc8f730b1c29687b9065e26da3dcc52b065e0dcc3dc48958a5a14c442ec21b03f10b1e1638bc28f73264c46189b51dde1b0439f89bb0ede427a163c2a9176a1ee442e82c71e162252163c01d05520b1c5da87b90ffe2252163c643176a14b431682c690bb00741cc47b98092012c4f94721873209fa163c2e905d638547c589f2813b0074126809d072e2f0c2968531003a09340fe809d072e2e4c0ee82a9176e0cbc4db82c706ea2b8a163c52d003a14c412681fd013a0e5c5c9852b03ba2b6c8c7885c813b2a1c163936d013a0774296852b15b6190c2d9836b05520dbc4db892704af0cbc0e18b78813b190c2d982c706d62a1c140852d0a62007412681fd055214ac5c6832f06e60dbc46189b7136a26f411685e504ae027439042c78a5a14c400e824d03fa0b1c126801d0a5a1ee40ee888b17492a1e126801d150e2a2c1ce8b5b174e42e41288b069517007412685b30c860e741b64a878a5a14c400e824d03fa0b1a4f9cb2f05f62e4242ec6fd03ba2522264c5a90b6211e2177c07b00fa0d12154c2ef05520074264807b00fa0d14295852f18360f52177c691003a198429682ef15c60aa4264840900ee385c2b8472f8f5a2faa2b8c72f16c1132687c82a885df0aa429590cb0d860bbc2b8828104460aa4196801d10ba13241a2485d8a5a14ac56d801d140a16cc763837906f6393c37e457185521a442d485a11dfa187a177c6c30552007433086910ae20bbc42e8efd0f59217600e86610d22223415485a90b62190c29585a10a5e18b4242861f044643e403d834507aa119470c872e85df16a42d086910d860aa442e861f0446007433090f900f60d1444686430c5a1cbc0be82ee90bb14ac29790f08f5b2fcc2a98b968e5f2d342a98b708af310c41ea4571855243e403b8e1716c1132603d90f8897714c429581d0858f0e745c942a985520b1c25bc2d9220d0b1e1548571065a007429584b710fe280c25d810305b626d415186c115c23c1c326872f058d12ee349801d0a5612dc501852d15b619843488ee7055221742b885fb156e1fc44f98a8715d62c8c26484c709762fd43598ae11fe615ec3de87910f5a1c0c1518578950f130c25e8b2502fa2c424f9cb1f17ca12fc5748be68fe310042038be48af3130454591371732130c58b44c196fe44dc5ca44b78a5a217400e866116ea0aa4543813d098212dc2a983fb0ae217ec31a86410d261fc4563857909ca0b0409b8344827b04f48b245798a5a2b8c324801d140a19845ba86911dce0cb455c86930af22c543c7879116fe1b6c38181ad03c227cc7e94a87950e217400e866116ea130425b85530a5a15c455c82a90d821a4c5718b150a164d6c574c17d16b92a1e42e86910b4215c42d482230c3e01d4033807d055216c40bf81830d8244d49488a868cc314b429890c4898319042b882a910ba1fc42d884c1257a1982543c6610e524d6c7e888968cc3145c534935a898316c42d0852d0a5e4d04205849107dd12de5f0853517010aa642e8b19221e2a1c2b886c10d2621742fd801d0a5614b45e3840115d22df45e8820d0a6a12dc26084bd15b6280c570857b0d5219843c887bd0f6e1c0c3d682a90546072258cc69310ba22348b08a86962b14d4545cb8509862c52543c52b156e44745e3488d8a5614c47fc485d8d261a445f4832d003a14ac5fb888d0fe2217403d8a8722ca2c9c2618ab713de2afc542d34f1e1922363488bd90d2208645ce804304462ec410f8b8903fe2fa45fb83ff006a14ac4468b2709862adc48481c3051208fc0848aff02da2d22446c17516e12176348801d10ba04f48b28bd890bb1a44298852b03a22e24296801d03f22e745fb8be90ae22c9c2618ab710ba21644848b39038625b44d5834300fe0a5406c47f18d8215c23dcc80d111a07743f845718a6214ac7fc85a10c5a15c43dc90e90d261b0c35a916102ee2d5a3dcca870ae315c435986c28ae31b0c348852b0a5a0dd493286930ae22fa45fb84bd17f115c61ba86930a5614b493287b90b621684921828b1516119c542857115be2eb45d484bd175d2b7e11191b89517458c0bf8b18912743ec58847b98d2214ac361889317121ee4896489391262244545872915ad2a2e36190e90a562b7c31686b31ede2a2a8b8d10316e145865e88bc709862c7258ccb19175944b656f936f137522562d9864311292ce655c81dd13dd0ce67d592db2119007600e86c106711ee61ba8bd88ae314ac2b8887b10fe2ce22b8d35b059614d421a8b8285972be421c8be281b316a42d0861f176214ac298807501b607449b8409d8d963c3200ec09d0d22036404e833b067e0cf42b882cb067216a429585a10f722c9c5ec91e90c3e00743498be9225a2fda3dcc571059605fc5ec40d98ae20274165833924ee0cec8b880d90f724d9c8f48bd88f7301a401b8499253e06045fc40d986760cf409e83390b52168406c861f01b6458408840d9806e0cb414080d90f723a8a93bd34d0ae2027419c852b0a5e) (ReplayFast.packedGroup 6 0x1b961318298814302745dc80df0142000c5ca80d91ffa0b8609a81a8814321fc5bf8539168603a404e8bb9025a21f408286ef0dca2ea41708af9047e028243fc52b0a620752050c0850192028243ec09d177214ac2988827858607545bf480d849a0a62260c52b0a5a07fc109820f17d22ea430d84190b1d02765ae84c1013915be1318f50813b02743708b43101a2be42b78827175115be064856f2241209e7f88b5c8adf14ac298823f0add20365e3817916b91fc62d885a1030a117c7f747b985961bde0b88be6858f2f8c06380cb16122be41638b5c813b0274330830d060e2cc40d18bda83970fcc31a86430c7614b43168be507f243fc0e5409d813a2cc40cb8b430a732d74260c163178d02765ca809d1752080c09b804300621a445f484c10a721b4c06081a916b914e6097869317c902761118137013a2e5402180310d2214e45f483450d26081c5f2812f0da61bdc5f187318c3a2b7a37bc6430a5614c431680cb16ba2be48b68e18813b027418486350b521aec00e456f9ff22dfa154cb7f26da2ea204ec2f30dee2cc4093901e8007000c756832d0c6a18b40a1869680070374001824d044a186414e4003800604947568b5c8007027400182a9040a4db40218b7f223606b47a3400380060bcc17d8f8b16610aa6295852d07e60aa429c8b3107e62fa488c83fb01c218745f084a508e20684584400380062d7229cc52b0a5a0fcc26082a917d113061f987f107f6077e88b8be080074db40ef82fb16622c7c5bf82c3035a04b4889820503b2010c41380130036039409a81050dd61bbc36d870703c2130404e80031cba38442b78be883bf2c7c096820516fe06b416181df0db61cc419b437181ce24a2001c0dd013a0dc45f1820500860cdc39887350db6077c00181ad1cba2dfc88c83f7007608747128be086e30374102804305f60cc44138b310026006c07280ef163e444c08286ef1cba0fcc76b9118813b14e45bf81ad06e22ea43dc8b5d0db602747398b308f731ee458480c7101a2f8a413c2f305f63e04598480d96ba030430e90428f732d74398853916fe014c10287b917b60bdc19b8bc7058605d458f47b984c6291229cd36d17520dc60648b5d15f20b860bc8bc6858f16c42d090e11fdd0aa611286190b1d072e7958be0813b081417d81de803b02741c18827003a14e404e83790b5216cc16380d906e224f413f880b101a14ac50182a90c6a18b446a936d0d2e1ee4170801d0a56280c15486430c5a072a170d36d0b66190c316887d05da0b8243ed36d0c862ae48a887a51e12440a3dcc8270a7200743dc8a0a904f14e416386190d8514e6163889b0a720b1c9b6801d11aa14ac5018b89038621f45ec4539803a14b4502852b140615b44db42c7803a14b4502852b140602741548539104e15b450482c70d82282a163c01d0552027429c88270c6a18b434b84eb0a56280c29685a91e1a1f0436685a1140a15b4504861f090a0b1c2904827977e0e7c5d84539813a0de400e85a90b66225413b893d06e30e1404ec01d0a560274501887f14160dc42b588271e1a1efc76c8539037a19242968a05101a0aa4321862d11aa226c9ba8fab14122624176817515e521fe413801d06e202742958a030a6223549af889b137621fc5bb49bb813a007446a828b136f1b04504489b8c3227ca413c371003a02742958a030552190c298862d11aa4d7c0e5c2e903950dc600e809d0a5a28142958a0306e215b450486c1141618d4154862d0d2e13ac78687c10f861b343678827058f0074405880d058d209e2d485a10a4229541d24371803a02742958a0317be209c50588d517b20dc45c4887f838621f61ba898886e314ac298936d03aa0dc45638396904f007404e87b98a56280c2e3864917b23c343df8ed90a7214dc0de87b9003a14ac50182a90c8618b48768def13111ee61de801d0b6216840c1817f17f22bfc233843b13b10b1e283872913f9072e774898881b314b4298821703f10276163809d01b214ac3dc8635055218b436186190d2e0dbc14083a50e8e1b2c0e5832f16a2095e0a18eac839726f478689b481b30b1c04e87b9055218d4321852b0c5a1b0c30e86190d2e0ddc8a881cb263603620e5c87f1136209c3ef8649247903669b682a90c8618b417685b10b42060c9a0872914d23c245b6409d803a02740e58a8b07320b1c12b809d03962a142d985a91e2e190c1548aeb003a16c429585a10a5a14c41b788c3136e26d40ea85cf0c923c343df87c31db21dbc36785390a6e427c1d2823f077a26ec06c889504f21a3c72b93411fde4a7c4fc817d15f9036631a862d16e21a5c06c904683970aa412b8a850b5202743dc82c70c6a16c429585a10c5a15ac0e5869709d61b0c30f848506de26d478687c10d9a148428390ad1365072e16387b9013a095c00e82a9158e21f40e58331150d21f62b582a90c6a18b4571911a83970ddc574801d158e15ac15486350c5a1a5c8a881750ad614ac7179171169e2d2c5ae887d08022c1c0e5828b05123f7a583c70b0e061ddc369828f0af52bae98d87fe95d30aa400e86430c5a2b1c1764ae3a2a21a5a004c0090dc52b6e594819316012b1e2d985a90a5a2b1a542c7b904ae26f42d985a9013a0b1c00e852d06de2a14563ce151d912a1616387b904ae26f41b782a9003a3c241cc8b5a84af)) (q (ReplayFast.packedGroup 6 0x1bc632b91cc8dcf1bdc373807f0de21c2a1a5c2a50ca6143c2e6834a8ecb19d432c82ad242d1cc61e08df686974bc41a546f1a3ee211421488631bfa380428984ab23ee225c32586f1216620d2378d1f7112e141c0a485cd02ae4af441186f10ffe0a9435687b70e5f128c1bf834a8e171b9c03f91f710b11bde37386f700fd1c1632d93168def47dc43646f586ea1bc632c82ad256d1b9e8fb8047009a2124706842910e10296064823f20161c2c38287430dc6493400580a48b930eb470944a181aa12822bcc409261112862058471094115be83b86f1228515761bf89488ab70b0c65144e38b921da2260c17f16ad123656d8b3a85eb050c17a436ba08e138a17ac0c10351015e16387310cbd015602b80550e4e15da13ec4710a5a14bc13e42eb84c602da163c419091904f60ff8211041a14ac29881d116ed036607486d8815f14ac29680ae8163089c74c40af9cae163a006c6350c8614b429881f703f209bc1924003858e02bc001852b0a5e2c048ce8efd16e202c45a5820d0066011c01e852d0a622d9420282eb22a22da409e8b4f01b203340068705202e2ca40778e77011227e417a8219224d0bd65a68fd305970b0472f400d801a2cec37182cb0a5614bc88a83d515da10c40429140827b454431a862d0d2e0bac0238b65027a032c576808901622d2c29c8b4d035a034c5b884050446391420484ed16c104f60588b4b0a722d340d680d305d645445b4800d16e22d94202820d0066011c01e85b30c8614c429782f515da022401580ef165204ac83182ff05e60bec5ad8b5104c6088c09e829d06d6116635f839885eb2d340218b3b16e22d942028b4b041a00cc295852f010a0bd436986e10ab60f5217ad15116d204c40958b511652397c16d8b5685d72dc45b2840516220bd457680cb05d61164096812f16a24cb45b4445981622d2c29c8b4d035a010c5b8820d006600f4295852f0da61b8422c8b3b0af245f222cc539169a034c023809122622ca483182ff0ade2d6a175cb6505ea2bb40658b1116e210140588b4b041a00cc023803d0b521684895861f13f21f6417591311652049c295852f0af2029a175c7d915da2c4459d91210dc61b5c09782ea85eb14bc29583d516ca1164165d15105962db2175d15116d1036631a862d09d61a5a058c88d0dcd02be001852b015e0b1c8658b60815f000c05884c11dfa02bc0b9817705d502be9518efd17e60fec2d883d90b5202bc23e85b30a5a0bd45ee855d0dea03643978b9704fe09544ae40d981b20c340cf8b348deb2f745f980af0b5216cc29585a10a5a187c5d5827b04a6256c4ae856d12bd15765ee85b107b216a4057847d177615741cf8baa8abb2eec590803d0c6a190c296862d26da2e0c17682c3133a1fd43d682170d2e104c76242f5964216c42d480af08fa190c29685310c5a0bd43d1872f1fe22eec9b68b8305da0b0c4ce42f580622fcc01f80af17562c2c10886e722a22fbc09786d70dc60bd430d86d9166a03942ae42f58a5614bc25f83d517e210c422c82f515f51b9e8a8865f8c6a18b434b461b824e4c92246c52b0a5a1232260cefd16c9123630d8ec285530c3433040b180060fdc15482c716da4a8c24280c70a5614bc87c83d508621164576808301461b7c37386e90eca02c4246824d0bf640c489542c78006410487c42a9890a0fdc063803f00061684283819b058e0bac0b08173161e0aa432f90f9007a14ac298852f00d201f420a8413005607445a48b4501ca2cfc09784bf041a1b62175c5b10a561684297926c858f2cec1638507090a16c429585a10a5e11941e884130597147c5b442c7838a068459442a98a5614bc1ea41cb826a3ed20e2c04901ee071208ac40d222d000e5ae8003163e05d45e34105955e2b42050c61d20a502762059104801b011c55c40078a5a14bc9b24003800602745dc820f04160aa2001c0a1013a2ee409680031662039c0068105058e001a006c09d177214ac29882c1104d001e0738041013a2ee409680310dd61bbc37a8e5d2232045417982fb112a2e52001c0a117c602745dc812d006201240e584c10dde000c0038b09007e1b4c370800d16fe0b0c8a18105168603940e28af905ea0b2c37b8bc6838b14c4297803726a500360508be3000600c40e5809d177204b40038b09007e1b4c37084c10dde012408186430a6214bc316803b10fe0b04175810501ca03a40158b4301162be43dc82f4800f13043778049013a2ee4096852b0a62001c5bf803b22622d0c074810505820752003c4c10dde1e645d480a117c6000c0e58049013a2ee409680310586450c0828b43000e003489886d3006e1c0c57c823f03891e66024809d177204b49b68b7f0586450c0828b4301ca44c40368fd926e6046a001c09d1772030406680c701962ea45848af916ba000c0448b9504be02da260c0a1058e130229cc21704be1e62260c0a117c6072c04e8bb9025a00c431a862d1cba01145f084c1081a103c34b44c1806202845f181cb013a2ee40968e5d008a2f8488b851d17c9077e0c28b5683970fcc20183f703be2f92050c09d177204b408180310c8618b42608539168603a405082c105da04149b686ef175221f4584803f018a39745ae80df0352050c09a81ca90fb027408186430c5a0284176852b0a6203545ae81a900f20742050c0a116b9) (ReplayFast.packedGroup 6 0x1b0455e40d9956e19441608ff713de409c360926480e32adc2e58abf10b640ac11782a5038619442e587bf0f7a1edc76c871b0e56128c6fb824326760b14164834f0802083c09680d880df194411786f71de20e7c19c406d845e488a035c1371eb64cba030c237016a026a01ec35501ee0caa01dc38d0bda08d413b40398be61d5c8e790c31f2100b62e985872021005600880491da5004e6e78c25086e3732008c6f100221964016803b007a004c3f183a70fc200543f28e3b0a9a174c0ee87c90fd63bbc2bf873f0fd21dbc2f08060802b1bc401680130fc60e9c3f080390c9248f43e44013870e004c0ee837d007208c400886590f8e01c478686a70c46192c985873f0ede215442785e300c1004e00986f10f95004e1c2806b005a0a0c01c80130de2004400a806f00da20643248ec7065a4c6c15681f5070e20742f190a90ad6482417843878d7e004a036c06b045a0a0c01c8011005a0054037806d00e23c3443b8eeb03ea20141c3880280e300443db87c309461b3c1a483a105420cb498d406d845a00e42e7801100da423c353832d0f6e4c6c25182a1069101b603580390c961924427406b80da0df4035406d807600f400886590a9a15ac71d85d30a9e08b414180390b9e1bc434c881d101e178c03090a90f42188436587170dfe10cc355406b807600f40088e3b0ba60a0c01c85cf00d601b491e86a7100e1f0c15686cf21e64c6a036c03b007a004432c854d0ad638ec2e9862326161cfc775857f0f1a201c2ab888280d700ec01e80110cb215342b5828300da00e2009c6f10072004432c802d007600f43f7882306fa01ac21887dd05061bd443d80130a9a22442b5806d8bc6018485487a10c464c32035c02d0fde004432c806d00d601bc03888350a9e3afc37a82830fb91bd601687ef0de2208c1be803900220b0437a88010f311bd601c86f1104600b43f7918f10151bc6782801083bb00b48d888130fad00e60088659007200ec77a86f10dea20841d3880900de00b400a81f50fda225c1c38887241215fc76f81dd111d1bc637a802d0fb61fb21d3ceeb0021077637a802d0fda0a1c2fd802d00d601bc14e86f500223bac43c85bf03ba15ac37a80111dd6202401687ed23a21e843d3873d0d9e1bc419683a68de31bd401687ed00223bdc98d41dd8dea2024037802d002a07d43f688972412221c2b681dd1b050bc640d856d1031004640a80111026004440a802d23621f5a008c6f10dea00b43f68385002201ac05b881500de0a743f9806d007200ec0d48c831a5a312468b81a1058632e41788d288de31fcc378902d0f861b3c016806b00de205414e806d007200ec0d48c831a2e0b0c1d446f18fe6193440a802d0fd61ff41c286f08ffb2054016806b00de0a743f9806d007200ec0d48c830ff70b0c68b46f187423b1c3a393370de11fce3f987ff0bea0044016806b016e205403887fd0ff6432450a84a6902b205435f87fe902f19bc1c78eda902b1bd440a86bf112d205601e8549005a01b4035806f00e21afc3f78ebf0fba193444c4813805a46c414387c8870f08c41c346f58d7a1bd2382c6511f45156e2ad8db28deb1c1443d802d0fde01ac03887dd1dc20a0c40a881303861ffc60d86f50d823c0c41a84a7072e415444884891b4120563ee870510f600b43f7837506e61ffc9b48822902700b43f787dd05063b8401d8d7280c300ec01e91cd0a9a16f48d3401788723692009c0610026004400b854a8f37179c3cd4803807a152476f88748fef0f0428787f68de321dc378883090030cb4763454f807600f42ec854e8fef3e3c76a8df68c37010430d47f584ba0c9a3e8c0411e711eee7dd82b51bd207cc33987ba8f9f122485247b98f72119a3e3c5bd0b8e17048e688768f5b170435547a3832e30c2373c377032100de67a8fc7197d00b601b802d109a00b433186e71f420dfc40946e7805a1af442b86bf10aa01b403581a9002600ec01e91f71002046c81787f70cb2212c255876921661a3c8a6882b0a9a12244278d1f1ada14d46ae402d8dce00b433186bf0d7a3e84410806d0026142c8fb8fa1023620747ed87c10d9a20542558769216613ac40784890a4100b62fb86e7049a47dc3d186bf00da01ac0d48fe106f200b47f987c30d9e0e9442f828b0f9d00b6036801302361afc03584ab0ed242cc275868f229a12ac859850b0c9600b401e8ff31c6e1f043e186cd0d9e14841d183a5041e03343d687c7100e48f419890568f5b12242fe88291ae235443d4c1711bf91e8e036801302361af435f806b035200ec01e888f10c212ac3b490b30d1e1a148a688330a9a122443c83c11ab91b9e35e806d00d6198c03780710dce3e844348803102e192c91e87d0806f21b401b870510f61e8c3ff87dd0f52208c1bf91930d8222423d4c2350f5100de42c87a30ffe225c3ee87ad10f621b40e185cf10b2194c036806b007200dc01d803d00e2142c35687bf1db237dc7cf88350a22108c22e8c93226a130c50a84f31af51eb63ff87dd0ca600ec01e85490cae1534448856b0afe4dd444547a39dd6202c42c87ad0f46225a3d6c6c10f591ee620f84a48f5b2244382887b00d600f40378375183620d43ee829f07820a2c6ca47a38c961f7491e8f0510451e663ff82ad15d51da63368fec8e171ef47ee46f18bb21bc237bd2df1f55))) (q (q (ReplayFast.packedGroup 6 0xb0c7974b07960e318a5bccce9034231da5bbc5f525091b461178eef0da21f725bac411094d2d9611785cf26c20d22452c28b11492d762e1876f0ece10f498785fe8d1b050406f868c96b70e7c78a42d38cb20b4a008c04700212d260d881ce968b04bc0988c849687007c05b4b3f982a08fc68e4b398a8638fa59ad07321552cc607381c0965f050c279403d8d123eec15a8235072619bc2fb8323065609dc13f803d026e034c5578f328d370df434d471983863c5438c8fbe964f06dc0fc4b219aba10ec60b49219e5624841f84b1f81a601fa58cc54321312c5e025821b00fd2c5626983268af315e495f83d6961f06cc0ea47878e0a1e1c6fb45358a6a1f4a585ca27161312245064b0798b608fc5fe4af9935624240388a3895e719942bf9322924734f468d82c3191124860138029057d247e29a84011fbd24561368f1d0b7524362f590c88e5b176c28a872c920740a471f8ae291f30ac40e847d38fa6248a46fc4ab1041234681e8f40917b0ab4334833b1f4a389c7d948ab854a0d223f9c42d13911f4e35f891f0d7a248433187d311be3e84455890d050e240c7f987c30d9e23e4884917a8fa71afc48f86bd12421fcc45589150fa624323f9caf30fe51f4e3e986bf123d1f4e3368fa111be1af449091f711a20a9c95a83790fa6170481788bd13de05247b1864b12052bce285890295d7009425a4ae980e60d12571c2ad06760bb2037c2a500dd2b6e0de832d05d11eee2e184890c0d07ce2f98235071a07cc7dd87bb2366024413f49e380f6278a568c221044e0bb22bec57d25b12b1e16c81ce95730ecc1e94aafa2f604724a9c28b0506254a545c04b035e21fa543c52b0cae191a542c2ad05d1295609f9182948b05bc7004a09881611c4720499d86e6145a444c6230e45085610a9230910b043c1764881811a02b234dc3a51dba1a6a439c41920f1219e33985f1247640fc1f58fad03e2086c433885f08563dac241841901aa3c3c03f48679f5a40fc10d81f107d619cc2f8923b133a137c97e8119027220d400884828fe7170435587c30d9e1fca429c5d30b0e187a41ec383074920be21083ba8fcf19e421f47d5843e0d12164c03300620b2221fce51238d091644482450d7a2212122c24510790b263ad872b244e1894164424590a6091441785cd005e00cc01a864b0a161ab43df87670e3611042cd87e6848b09142e787d4848b214c325843f048a22042f580350006219c714822b005e00cc35687bf0e361f9e12487d4887f142c4294245848a20bc42992cb0f7e1d9c122882f005e00d42878489087d09162e0824514121bf2122c2450f7e29143914245948a1c6c76c841f0b8200d400180330a7621cc2ec880f0fce1f540178033048929163258852941300bc01987d5045e092438d87bf1fba214a008c0111d79281600891308e53004439449f380223c824f7c01124bd27260089254820f0044083474d80221d324ddc0111d2d26de0089348933b00447e4498980224a5a4adc01123b524a60089212913300448cf489780224b5a44ac0112525137600884dc9123004490f488f80223e52446c0111ee9222e008925a910f00446534883802246aa43fc011234121f60088e8090f700446ce4879802235fa43bc0111d0521d60088eba90db004485b486980224362431c0111c2121860088e7e90bf0044792485b80223c9a42cc0111e3d215e0088f2890ab0044791484f802239ea426c0111d45212e0088ec48f3b00443ce4845802237b241ac0111d1120ce0088e7c9063004473b47b380221eca415c0111c5920a60088e34904f0044712402b802200aa03fc01100fd17a60af85e8802f209c00b8dab086e369a00bc43b002d209e6108c1f086a3072411c94f050623aa2f4c1631046037406f80d11f6617a435f839d07320d8470382791c7e4a5470a48238d7e058c7d983991c2e200a2e4c3f50b9117a62f4926890431a7c961481d8c8218dc31e862f25cd206e00884171d55206622791588acf179c2b348158b9a39d2409c2af1f351dee322877a8fdb16dc3f646f1812e1bc207ad15101e9203e3518f76815f106405742c58c9a0b120d3c531034d202e32c8e1a80c310ac03042eb81a60baa3ddc38d0f7520262979354900f12b49754805857249aa401c6591391200632c8d968fff196484247fd8cb2424a174c65905d11fce1c5892e89db0fec27647ef86de3dc23f6c5a71ea51fae2f58ba28fd343e471847e58cb237ba3f1c64d20cd1f862e9905c8fbb171484e47db8d4246623ebc5b122011f2e008841b044a3b123e4c3b323391f1e365873d054a40ac2ca83488f330cac19180fb23511d5e00891ac8eab011c026847b10911cb632a8e708e2f0dcc3aa46b58caa1ad237fcc191ad610dc6b046f78bae1972272c66709c91bd63478f3680cb019403181a88de3004411c8dea8d4f0c54323456f81ee477a0d6c1ad0add0bb632c82ec8d1b00448bb468181a63d4405c841f04cd188601780cb0da9155e01780c30d9103d609f841309e61a34340869501ea0b4482d84ad05c9153e19e8ff4886719a434b43a78cf61a1c07f40a1882e02821c3c031005e2ffa19cc3391fc10d3e8bd833984de3832178c25304a236320eecc6918c2093c63a40d98b8a491a038cab7054a01bc55b81c30b9615ac038936912da0364396871b2316) (ReplayFast.packedGroup 6 0x34f22adc2e703ae156c6418ccb1b31240e70785fb209a0a7c35e86850cf21a3c977899f0d3e240c35c8b53015a008c010801f240e21fc53484b522162dcc2a681cf05a6358a5a9ce0f1a51240e70785fb209a0a7c35e868f25de3a945c8897885af394416b81d10c8e00a425a43879afa06045d4437182721a4c347890316b22d4a0f5cbe5070e0dc2071d28b241207ac13780e3020d360678c85049aff385459382ec9afb16842d8845e9af70e7c6954d178b4216c423342e785ce38f247ccd171aa10b9e47c82e69af309546c041018c8619040804d7790ee38f2664ccc9032e33f26b9cfff0f45358e823818a8dd33d4423f43f79a961ba48f5437187ee0dc241cce3706e320e4613804106e1097612e829c93e314b45a88b29169a15c417d89f09a5f47dc873461b90720ca430d84c71ac634bc2fe8d5c9ae30ac417646d7972a2e0c36b4c11806a00bc6084d6788260ecc1724d59a33632226a2c1f5097125e65348517065115d620984f3027234f22b9c5750ae625e25c8ce0f208d2dfe5f78e37184a2dfc5c880cb014d34f605e80369a53411c0c44329865235aa68cc1391a310d661ac86430b524974693c3551fc10d6634f8647183e0d648e28fe0963f089458f4d238a5e14b42d883f11a3b17d483c8a3285e30bc40ee4d1b842e2c9a68cc69f023a3d6433790729a2f34ac2fe8d4a96d704e45b54d0f844a46ba674c22904ee06c40ea49958bee09e22adc9950ab633766b98d8f05863252668c38f1f8924d6244893499970a2c143889c998b31dc82c42ff99ba36bc17f8d8499770a1c4a5455b8bfa156a639cd0f033631ca64ec40107f6374a5ffcbff190d320e6d88c9d058635da3fdcc830ff634a22adc55b1af132de2e085c52605311e2e090a52059248e49181a51dda311a612cc251919317e0228043007e317a653cffb043a3d9c3234831804220c2601c031006a00bc6014c859a82082c68f4bef97de31ec0948c84983b07fc0fd8b949823304460e4ca38086010465b410b8c52042c6654c9381fe4cd25f2cbe5019a032460b4c01806200cc0178c00992334b40d18cb89913008c8f84c8186be191a63bd2091c4231d60db8313057d318667c8c5b832e330a62cc4170f71314e23d840d181d27e68b889f90fa530f66ac85fd1aa530e662c8cc9033e3562418c02502b904060808830986714bc77c4c2da3ee448a490c69f04ee482435b8920985306546794c27997217f466443299a6e17f46b841bf825206fc1948d1c8c37186c41c4c0d80823032612cd251a8233e40d68d1e8dd317f46a8461b9c6e391c374861a981f17d423f847b084e0fc25c1c041181d00de01b8b83187e067c6564839907232325d2c2670531181e5d28606984330e42fe8c3c983f1a7c35b83510c8d2e960668ba49833073c01481af0971304661485fd184d002e01a86d70dc610ec3c5800b1ead2f8658781d50a62191a41ccc830bfa3242374c485107217f45f045578aae1ba4800461b9c6e186c6614c0f808a010c6684c0d808600fc6194c0b8e060722025c04b042e01fa5f3cc0518222f9c60643f7890a38dc20283f722b6359a5ffcd3b058634625fec2990efe0ddc2fb8217046a0e4413f4bfb81a20b825f9cbf31a02067c6574bf781d2455a5f9c1990326335204bc395012e05725f7c12d024e32ea5c8cb9317212fae1fe83c6963f011c58f4389871224f25f4ce2b1ee60e525f3c2fb066d2f9660780cb1a652f8e5f180cb018e2fea5f1cc170186314a5f0cd331a7232e4202861a97bf45340838a57094925762a9895c97bb011c067807e97b732040cd8c2c8c0f3f9c7f28c6685bf104416f46059892068465c45918c0e16443024bd180c221da5e3c28b050e22a216fc0db05bd1ee63dc84a69787168c2da846497770a1c4504bb7846e3cb413c4ba5818a314a5b9c5dd11012dbe026840900fd2dae34f811d0d6e41ca5b1c04b16c52d9e11f87d28a6b08fc29a4b6390ee00ac0d78e1c96bf04bc0938cc485bf0b7c2a84b598a6216843218f9305d92d4e1ed811e967b03545ba4b2b81aa02da589c26f07292bbe06d84a6812f025c13c48399922186c664476b8baa4caa1d5c6571c090dae39d8f3c80030dac5b3851b16de2dac00086a10d3e2b0c26b8b2b032e2cf40b88b5880030dac0008ba516cd00061b58b67177616d42d5847906d62d8c41c8bb7075600043498b53025a2c4c0c18b5887571a3c3498b7304262d4a000c3f7008a000436986c90ed61b843ae8489014645e40ed8aef0756457c5af4bb781962bbc0c28b588ed70fdc02286a10d3a2edc3b548398d4220e25dfc5fb0d852eee31e863309be3b325dcc14323052ede218851697631a7c2d585a30d3a1b0c5d6c68f0c3d0dae5d686a10d3e16d42d5847f01a22b0c170863d0c660daa5d6c6a10d3e2a825d5ca4b06f627f25d1d0cd01de2e8c18586a71f152ea62d085b108c52e9e353811a974b146c5b74ba3863a40825b5c51d16d52e7618c811a9733397c32c86a6972f196416b86468a8f151c1eb4b95972a2e5c10882031b0d2e5e5ca8d7d040e36425cac2050426083c6c14b93840e084c6914b919a4e08146a24b8d8272041a5c2c2bd0ef52e0e01b8199032a30c2353c4d30d4d2e061368f6c8f472e040cd87a2970330fc0d08cac96ff30345ff8c051822302c09382fb040a)) (q (ReplayFast.packedGroup 6 0x1c7078b2f094e455433c86851fc2029c0b88b570a224a3a053c41f0bea1a7c7d0835f06c23d447198f2b0905001e0a28417014a025c2fa869f0bf6383c5978fe1000e3d4413680a703222d5c82540a78bf6051420b8097014a07ac70784a70d7a1a3c3428d590d3e17d47f080071ea209b43f484f31bca1a4c20f847106722e5404884310cf20494597899f22a605b41bb8d1718060b0407f802b035609a45c18d5b051e0a2c36a80a70e6e2f9a134cd311a7213b46904007812e17d40a280a503d63f842fd84171c1e129c20f867909e6379435e868f165e267c6ac91530d3e120c0038943097209a42b0904b0bb238fc14681ef10d20e1e3028313851641ec62b428d872a2b8c37341eb828a105c05280970bea1a7c2fd8e0f165e129c33c8fe1083e3e841aa83611ea2120c003904b0321051605280970bea17ec35e8e0f028a0e1c823868f1bca05c447c41459c1e029404b85f50d1e19e43428fe1208e05146ac81bf1ea209bc904894308f210a43eb41bfa1921f5c23f41459f420d547a88f1110b1029604b85f50d3e17ec70780a5082e129c3478693133e413482384f31fc204e40f58451037e11c41468145016a040448a4145872a05143e2428da5161a7c85a8e8f0f8a07ec4f841eb814a105c27981391c1e17ec04b85f51fc2411c4cf84a70d3e06fc0f580b504da0404811818883d7448c0c441bf814a105c279813916a5029670780970bea029409c811d1eb2009c8fb866f1bce0c645a1847b18a610345c685850971029670786bd012e17d434f85fb0d1e1a4c4cf904d208e19e43428fe1053e02941c3807b051a19ac20f8f1108f207ac8fb80b504de09b40809209124212e422583cd058200a40e881be83d7025c2fa86bd0bf61a3c3498e0f208e19e43428fe1209a0a7c052838700f60a34335841f08f23c441ca80b70046007c4a184b9062607ac710466b97de17d428b855921923fbc5f2818718060ddc1608e4710723182146d04d0bea42d4747828d083e3c4423c80b7004600846a2428d8bea1a7c28b8d2321921f1452a866b0bb9029604b85f50bf61af47f08e0f209a0a7c33c90470d261a3c34f9221167e02947889149224609bc8ad83290c3647ac146907a967f06247f78f7d015929562fa869f18a61f1405b85a5004621044a18d1c8aeb157c193455b8c8a0c9a22fc45f1aa6330c0ca8cf888bf309c1fb85fd187a065467e43f79a5a0654677438789e6210416bc429083e145a0f5c511096906fe5ca8bef03d6305c6998c25047e347a052c45d20be107c20987e9075e11e204bc0970616413470780970d1e17ec977829f014a057c0b488f8814b025c0528fff02e61e8a052c0a5209a267c7078097027e01fc1f9810714aa1a1435e86930cf21a3c2fd92ef053e1a7c5a981a9017a02e413780230042007c040811105820fdc21883872452419422e82d70306352c5f28c11037d0fde22f818307ed06fe5c18b951a76309c09481bf0dae1cd437180a317cd117e0c6887f05aa29a425a910b0c8d02967078097027e19e435d85f7017a06a43d140979c1e02948239153012e3ffc0efc16d23cd025e8268e0f0bf60a7c977868f0cf21af434280a5012e077c823869f133e23e40b8835506ee11746ac915108260f4c07f8425110d077e04b80a50cf217ec70792ef209a267c35d859f0b5a077c09c807f08264a820efc5fb1c1e4bbc05280970cf21aec0ef868f209a0a7c799855b02da117a2adce0f014a19e435d85fb25de025c0ef8f33209a16b42cf868f053e11940b8845f9a9630e42fe8c9083bf16b42cf81611772118a04bc0a522a6383c2fd904d053e1a4c35e80a503be115c82386b90d0a19e4347899f1e660dc434f819106aa35641bb9167240e2d642b180ff08be47dc6bf809704f208cc434445f872a240c57182ad039a34ba0efc0a522a6077a22bc08b0159077e70780a517223ccc0ef837182e2479a0efce0f014a3f8434786930b3e2e4479985fb25de413414f86790d3e156c2099289240e3da48088a871ab248dc7b340a59c1e17ec34292ef06e2117c5c88575014a2dac8a881df175102965c88d73014906d61ca823d056e06d2052c6930d1e19e434286bd06e2117c35c8b9117de15d42188e0f0bf6413414f92ef0d3e2f945a98f19017a02e45c08fa104de008c0108457172a459c9148c03170607440c38377058247ac5bf88391a4a347c59f8c17014a35b25a9cb910f45240e1b7839515c60ab49704457a2a2115a2bac45f06e21a142fd8e0f25de15d45b586f9a2a235f22bacb911ae62d4a2adc6070c35109622e8023084a1be222fc3711c1e17ec34292ef1fc216a422f89030aea3ffc2ad45758bf6383c97783711fc21a1422f89030bee15d47c64903977205ec7c6445f9fc216a42d6859f0bf6383c977904508be3ffc5dc855b9a3200da1b8ce0f17220dc40c38fef015a007c2ad43718cf21a1435e890306e22e4428b8e0f0bf64bbc4cf8b7306ee21f492e864116d63184349868f0cf21a1435e890306e22e4428b899f16e60ddc43e925d0c822dac5f782c11c1e06142fd904d053e4bbc3d180bd04de2e540f54b739c1e2e447d88e8f1eb202f43d1455ba37e1e8a1b8c6850d1e3f842cf86bd1206145c2d685050962481c70285f7133e1d5c70785fb209a0a7c34992ef0d3e156c0be837706e2) (ReplayFast.packedGroup 6 0x3c442fa841f22462f7423c917f04de134414782d30451036605281791ffe036426987a281b302a437c85fb019e1b0c5d8868509e202940bc8d7318e2044c14740cf814a02a406c84d1019e02940bc80d909a635ca06cc0a50152036426b8313019f11ec06791491fdd0c4e06c86bd014a05e405486851ffe007435e8bb109e2199c839932f02264034353827519050366054868f014a05e433384ef01b23fbc303831281b302940bc866709d21ac434780a917621be46b987a308be448c1368476814b199c05284ab01b213f4759919b139213fc0ab8376813312ac333919b1d6613f44e484ff013216c435084ef0d1e1a1436180ff18221d3466293191c91036606c8655014a380425586a10152199c277868f0d7a1d5427e919b0b5a16c404c89c90e9a191c07f8c110ef60afc6138f1a81b3394c052c0d90152199c2fd8685176202941d8846114d21b0c8bd835506a211546129173124911861b983b088ab13c426984d70992044a030c06102010ec605280a9176217ec342868f01b2199c1d88a690d860ddc88585f5088e324c37f444788f6309423f804d10f10ec634780a501521a1406c84ef0d7a0ec40b18c8917ca0f3c223809102ba03dc30d44478cce06fc23d85f909ae2ee430243b18d7a1d54278868f1f5a2ec433386ff031211ec612896b0352135c26883e700ea0ec42238bb90aba3162223c5f900c224a47a243b187360e64030874c814b02a45d885fb0d0a13c434780d907620dcc53486c3014a058c4bc40a5a2161bfc7d8932f01490ec605485fb0d0a1a3c06c83b114d21b0c1bb910b18e2111c0b18328888f1bfc05243b18d7a2a82189c55b0c35036696880a9208a13bc189917301b2107c230847c82273ebc99740d9876202a45e190450df213c42fd86850d86111c06c90b5265d03661898447076217ec36186850d1e058c8b980a908ba411437c866719a21aec7478c5306f2307c08985d91ace11940de841d014a041483d8b830b8a08b406c87150e3e167491a869913c9111e1d885fb0d861a14278868f062606a403180a908ba2f0c27784250df2199c1bb8c7118a617644439011095e0b4a052cb2f014a066c0cb8c2087630c4c0b191730152117482f8bc309de109482286f90cce1af432a85db06ea0dcc347846508420b945bf90c3076246cc2ae8c731772146c052431381522f0c2778425208a1be42fd831303120e1e33386850d8603fc693815c862702a433386550bb611941b987d7031102a627890870cce13bc2fd868f0626036c8758aef088e413c0b684550152201c7008fad070e1b0c8bd8bdf0c82207c08084d714ae448c1378b6d0ae204125efc6c30bea45ec34f868509e2421c33384ef10ae16ec5ef848306a6019c268828f10ee191a1c3c68f0bf613bc189904f15de1a148759229015211540b6844701b61a741ba83730d7a007440384f1210e0e1c3d18b7f89e231e21c3c4730022453c3e2885716fe33a2189c4f1210e17ec18991511a2e1274700838714ab29a45b64387862613c484385fb09de16848a887b900ea14ac298868f06ea073c4fc431389e2421c0c485fb0d0a199c2778a550d860c4c253849d01aa38048bd83550fae347426b8a6918ad0c4e2fd8a550d8613c484381890d0a199c968838706aa30448bd84d318720c4c648438789e2421c0c485fb0d0a199c52a86c30d3e03fc968815d01220ddc638838694ab13c484381890bf61a1434786670d3a1ac41ba83730d7a295424e8e01198e4a3a52ac4f1210e062434e85fb14aa199c278908709de17ec3eb883119124a3c23382e5039e40ec663c5f90736320e5dc8d2d0abb0e142ae4c7980924cbc269874c98e31a7c278932f09a61ff24b5c5b10b5225ac1784b839706259252ace0125a212724b5c4d70905259e20990f90d1e1a143f382e305aa4b746b388208b5716ac2da8482899b1aac32584cc8f272954082907b178e178430187a10f3e1b2c38f87931706259c786896a98db1a7433380a718c3454468b49679706259a62cccd51a02064c6324c53a3a6432c25684e88ab73da48c284e8876313bc22e905f208a11941d891d305ca2bcc86183ef04f2156c2744c3d8826156261cc0d525dd15962b283ee984f06dc2b24c2588f63bec60bc5b10b5211fa60ac40d07dd30463518f968ab7156c1cb4be782da1ee25dcc5fb23692e5667081a118d92e0e2858974970316e40dd883496ff09ac71c46ffa2e60622224c3bd000609cc13684488dcf1b9c37f4b2f965e3442590c59f0b4e09da373c6e716412dce6778cfd0bfa33e25b5d18707392d4e143828b114d2cfe06f817918b12cbe68385fd1a2929562df85c50fa527c617381d6924b33ec0cb8cc6924330240cb8c0490b3192c7b14857922a1f1241ccc7919da064c68947e98fa615b449246e7887210d460a466b90ee3872085c6290216337a2a2cb490a8a16ea2c2c26f1e7d15862868974836b08cc0da43cd80ea0d12178c62d0c86190442b428f86ee062a146c59f25fd09a61028d8a83d7318c67f819319a507766728c71032634320d5c2631c45051610f8f66814f19541ba843e814b336c683819318d1025e17881dd1af2368a003c007012e04fc2fa84f3108210a409f85f50d3e19e434284f3133e21042d884270856394421f88771fd1001e04b85f50d3e17ec0528145082e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efc295852d0bf613bc76186930356398c5348bbd17f22fc49ad8a61182e28cc29c87f109ae2e6c57e8ffd166e10dc17d89d4835705c495d8516819f029c35e80a501c2105c03386350c8217ec053881f10ea000c1de936d0c86168406787b9167e05b40bf829905da45fc14740cf814a019c2fd84170c6a190486e80a7103e45ec31d817103060614372896a814f0074033c1ab014a17ec14c83730d3a199c32a80a70d661ac406785f91c02019c1338257251e107c9054067814a06ac2fd868f019e3eb414c85f90d7a1a74333865506e6019c23d8c2508fe013426883e70b7210ac3a68d1b0e41033e2fd80a503561ac434e8299019e034c78c8266819f17ec0528de51d5a033a085c27d08c9033e0d586b300ce17ec05286bd0eaa1a4c34786b10d3a199c053865509de0a641ba8373084a2fbc21f816d1ab203fc5f181f70ab61bd46018ed1019e4a3c2f9826118ae48148f183ef18be13241098c2b1cba1bbc13f810b16f1033e067921683ef04140fb928e887f1e8c212c1ab0d66019c05286bd0eaa1a4c347869d0cce029c32a84ef06ea0dcc26984d707b6109465386471cd6033c21f816d1ab21a9c903827f18022f8c64285c8887f248c4c6837f022906ae0d5843f22f62efa21fc0a50bf61b942fd806703561b0c336869f0d721a140528257088e3c44864847f184a2ff421f851706a2434c0c444478cb21b0c35c869f088d139e20f9340884b1364300442181a63a8479a8e23163e012c01192fb07de0ddc2b287a4835717ec0d584ab0d0a1b0c3368e9d06b20e1e12e87f306ed06ae0d58a690a2e029412b8bbf0d3e1a1427884210bee47dc7f0932f04c6315a0d5c1ab25a206ac21085fb0d8617dc1c3869f09e21a14052825723ee3f8499782630f450e1e2fd84ef0d861a7c033816d084a0e1a0d5c0a50bf605f40b886c30cda10842fb84e703561aea2d9c5e113c1139e2fd86c30bee19b434287930d75108681a80a484ff1224532427d8842483a132cdfd0a2d097625592bc83ef16b42cf92a4820b12ac21192bc80cf17ec052841721ba0384829841f020a379402581f70bb6097432a869d0a2a0dcc1ba829915be46e45d290330cce1a3c2fc827f0642019c2738e6b046e217c3238c33057e0f4c07e8b3f006d097634e829904b3096413285ba820b17ec052841721ba09f42fd80a5082e43748298a1501c20974742837903ee107c24282810d861a7c35c829904b2098c84485bb0b7a114462b81050bc2409430141f78bf6029420b905321ba107c26b81f70d3a176c14c8ba51c1907de2fd80a5082e43740fb827da2f61b0a0fbc4d70bf6029420b905321ba107c14c82631c19045667a819b189d029605281f70b4219042d891510d66045495e87a8822b02940b880a50d6607dc8a886350c82045440f827c822b02942fd86b303ee16c495d81830a2e10c40be84ef20a213c434991510d1e000c01a81150b6600440ff8b4f15da2dc45888d5b16c22d44064812d0c0d16ce0fb85fb014a13bc82885a90d661b0c31a86bb0092060c0be862d0a5a454434786410b6618ec295853112d6215481d880503f209e41ca836f17c227e23d4d3410a2d09f631a86410c8618b492e85170c6a16c4320863b0b4213a40c18185268209f417840a997e602a22d1c5a30b6a118a2e4cc8d1a8235942e48d5c875b0eb41fa83dc83ef1a3c0fb45c9825a1722303c0450da6017c36e87530c0d172602285c88e2b1ea428b4607875a40e41ee41f7814a05f438a869f03ee02940b886850d6613c430384d3022631c41bb47e7883e28ca071c4d1009a13c427787af0f32038c1ca4799a5a6225a0fbc0a502fa17ec27780a520a21a1434986b30cce060c0b887150d3e07dc6fe85f522f6145c30d8451088a113424985bb1c0a0ca442b83531ef60134268882106ee2f4448141f78e2a02940b885fb0d0a127481d8c3908a211143cc81f718e200da0fbd0590d0a029434f81710d261acc278837726ba4a740fb8817265e00da3ccc5fb014a30e438a81710d0a1e4e30d87a28e2b02943598bbe8dff17648f9410b898e042a353c16d1912483a30dc66d0d3e180609c86008c0f47ac66485fd96e617f462d4601a0e62e9a2cec72914d115c6322879884bb085c12e4565856a2e122b1ca451bf90b2632982c889bb080480144c9880a3272246c42716ed11de100900488c3108496a445f8bd64c7222ac21f158d0ec674e89ee869f011c5024329884e201a189c36f111d0b8e32d860085ab009426e410980620422169c38d11050a36350889481b31a8444640cf89561a8427e887f233616b40d381b70aca1dea054cc65186a065462040a58d2602940b48e530bf602940ba80cf0d8602a45d886850d1e05a40bf896708ba29a488587e718e22492067c0a501522ec433380a70d1e44aa054c0a502d2199c27785fb02ea02a457784a7093a018c06a8e01019e1b0c534869f22f6249407788551745033e0b4869d014e2154077848c815302940bf80a502ea12142fd868509e21a3c0b4866718da3184361869f25a21f9c4b382e305aa31c4914828d0c8e1aec26883790ac602a420f8a57002208a40ec834f0f262492054c5fb18721e8a052c0a502da02a434780a502f2394c06780d914d20ca206cc5fb019e1b0c0548bb109e21a3c05281790cce13bc37c80d922f6) (ReplayFast.packedGroup 6 0x281620384011abd15d62ba843293df00ac42f90a28fe3378465584c31bad1dfe8b187f10efd135626a8efa933b03544ce49d58a3a34d243acb5f10ea04ac63d49cd93aa27346f184011ba91f4607387d093ab100c4ea49e1968a27824cec471133927866a1812d191d27561fe84051bb527361ff84071bb1272627884ef00fd094e1298c5c935f086473049a78a3a352a45fcccb117d267620584a492ff4304631497980ea2ba24b9c28723dd25ae1bd832f23fd259e52f8489152d25460168ace927b011c02681e691df254c47745e58506243a1f4c02907e102963399257011e0fa40524381870217947c449338f2a3edc474492ba64e49fa0f7c23303dd160e15682ec87cb17c41f28583248103ee07d91b68af347542bc424b84960fc2491c13720e9247e99f8aa29207192c3248a30912b0cbc86d44e38c9e138a2c7d3790b1e209c20c847a911f199432b90968aaf08d414b42bb84720aec0dd403f807e155a37dc6fb1b2522366798197197918ce3198cf5034632b2441cc4d033633ca43cc5191a6d21d65af8c8e90c3130c8c28d5c90af000c1de8ba890ab0e141bf83831265207e4f19086902f01f403c873a879b0bbc4f183cd094d201e10f81ce900b01ec03984a48feb46e456f87f1844a1a5a3f1ca0f0a1a28da308c6111a1d1f7e11089f08df73bfc6ba8b671845053637586fb02991e962088f688f27012409b884d02411bfe1e986ff1ed11cee41584b88b5b16942d6861e8e43022489181ed00551c5606f8e168deb42bc33487f48dcb11e480c847a884b175421246b1825604bc63f46a784b20e6a345c4530002112a33fc68b0cfe191a32ac5a70b5e187a319c197033a32fa315cd471af634ea30dc67b0d0e04dc8b5460790fa38f2301cca1193e12f425f8c9a88b7116c6e543258c6618fc19246018c5618cc34b45db856e19a454345c987f637722dec6592121162e6aa85191aad0e261c489488acb3f449888abe8ac3192c324864d134d1566208840b0775029e2e780a683df07bc13c41ab846606aa24dc5a704f1111e223849a8a730dfc4e644c98e7a1b2c5b242678686099a1c3c3871a9d126e6b7851d1ad5119603d93148843182c210420d841a247a223c5190a3635a2210c61301b622021c5c1bd00590e1e28c8d4c8217162c08541f78c1607da1acc3590a16143453743599512142455d427f858608fc4594229800610ec21a8afa83ef184c2dd41f18ac225420f3c5eb090506ae0f382788227000c20083f517d9038e1bf87c70e8e382204cc38b0fc5007607180990d7a0072071c0e30d7e007404c40e382260d1c03380b302260264320863b0a5618b4278866709de019c1b78be115ae038c34786930b52000c01a90f90c8214b4298881f216a3e8449d829903fa3074114807f018206ac5348b8717362fe45de80430662247a0d5c0ab1a2d044e04c81130b620972089c06715620ddc277809921f21a3c34980e30226411c0ba807516b1044e5b6850b15a9038e27580671562026427790f90b62168428387a9090a2b5439d8ff2819f011c026847a814b07c4015409981320dcc0524099813202940ab86671d66218434292168133033c35f80cf013218740d580a50d0a038c1b786670c1a095c27884ef156a09fc0fb8113156a0dbc2ac8549088d07de2108c568357029434280e3019e026412b836f09e2199c277899d02e2044c21087a282271a8c70f897f06ae216a071c6a309e2134c08940cf814a033c03383470165033e05280990cce06ac7d08298814b033c35f80cf0d7a033c33380e31d3a0292071c0cf01320a040338ab108ca126c32c8c710a160a647d385c70f8624ec367883c819f038c36080e3013213c427781f70a720a0433383770cb21d9490b82a106b2142c3258fa70f6e1f0c25186cf070e09f40678293052a01fc03687de870f20f44e6435994b624b486b8a0a83ef2ad413f8ad903ee0a4c14a887100fd07de48e8e8d12ed0416149829500fd038e04c80e30cce195403381ab242e0a841408a5906fe24ac86a806c81c7019c56b806709922a9a052c4ab070d026604c837303ee1afc04c81f700ce038c0528ab081c7199c255868506b1029604c81f70cce019c7d08ad512e6142c2b2409983ee1af40fb8067013216f435f8ab0813307dc33384ab020a1afc052825d093a16b495886850d1e026490b861b02e206140be80e309d116f60fb86bf03ee019c232865918e2126c7f987b70946291c2de85c712763bbc48c45c78726392a2dec50b00ce25cc2b2ce8d1231126e0338ad488cb2b547f987b708ca126c8fb893a89373fcc3e186cf1c1226ba232c4a3148e26bc8a3897283ef07dc3608465093614e654a84c9942a029224dc1f70d8211940fb84eb09360294554850b1f4e1f043668521090a09742d285ad1759126e0828465956a07dc36081f709de13ac13f8ad9154217ac21f8fa70a2e2a043e086cd0a4212142ac8549159e0f0499f8d610ad6411c068874e888f2b64540891d13661fdc567443f8d1e0a3a085c5d50b0e27cc24d80ab02151096822861e851f1754955427f8a162b6213ec37d2615099e1a0807e84c30f9c22f41f780ce1b0c35981ab1c022a9a0d5c06715ad033e45792f31279029e2e387d2814b1c54700406780ce1af40534067814a019c9b680cf0b62168400183bd2682)) (q (ReplayFast.packedGroup 6 0x1faa297c00310010236001808c8a5b000c8a740ff800603fa1edc00307b50b3e00182ce8603000c18042d180060b42295c00320e51306001904a8977000c3fe44b780063eba225c0030895120600184808887000c811434f80061f1219cc0031ca10c4e0018e5a85e3000c2dd42d38006191a163c5cf0b9a23ca154c0030d3e1adc640429f804600a421687b2853b1e6492e42898852483213fc00313ca1d944d0426599ee33e421b8c088453301466184371981083681386fc83df10a492441c599921e8c88885fd23d502be0578d74822b04540ce81a5187d06b6113881682ff011c390413d8c8a1e62030c63700c1044e31b8570821317cc0f741018cb20c4a061c66f1a5d02be019820c814317d419c406189660b4a02bc3f91661002609a90868007000c03280088007015c00490890005015e004800301be015c32f9037015d015e00487150007000c02b80608007015c00480a102863ab4004817b02ee190c29585310d2638f40ea80028143015c03080a10cbe226c02b8643014200240bb8e3d02f6197c87e80038c8638f442b8003077a2e8458e8b7d15ee2f3413f8bb48143015c050872900060ef46be85a10d6a29a45fa851d17e1028600481411d5a00240bd80570d222ba409e405780ae00745c8800880af002431a862d00ae028438a86968143002402b80df00060ef42d084190d1a395c0be81790f71015e0048175014218d431680c30d2e088c00480dd02fa015c00183bd1afa4db429581790e5229a45fa8bf917e22bf4592935b086e130c53540c39136028600481750b42040431a862d0d2e12dc00485a90c3e05f40508003077a35f4295852d0226058c1ba81090452030c5358a6d132e23a48e18a6e821316842d4861f0c6a18b434b81090005044e08080090c6a18b434b85a10b52187c25b817d0142000c1de8d7d02c61ca4534810997ea2ebc5f8910b168e2c9457e90f5019219843ec84c317ed0406004817502021a44321911f05d90406348856b001243f40be817500060ef46be80090a5602840808229018629ac4cb88e91de601bc3c2816313a2283c7dd894c8203000c1de8d7d175e2ef45c38bf115fa1fb459240c39646000a050c179001101862d086b50e52000c1de8d7d17a90036132931e801726541ca400996ae00340058009003a000c1de85b10b42018437c90bd0c3a413414f40618016002400e800d1c1e41344cf80570e52295202bc6c1053d0036004801d001a105c84080570012003420b800b003a267c279813901421b04030859c8143002400e800d082e002c2798139133e383c8a6806180060ef468b816d0b26040202bc00b16d9003608480090b42000c1de801d0a5614c4826800d1f2627e2006c009003a002c5b68003077a35f40b68e9f0185002e0c1800915f6105c00e800b01c2028430e845321ba05c4826899f09e60a7409c8060801714b4297800915f600744a184170016000c01a85a90b621a3c0898171030a2cfc0d680070d7e41e4218904d133e13cc02b84bb024a04e40068b3302021b5c04086e3014605fa0d6c0090b62190495e801d158505fe578820d15fd0426347800880af18d431d84f3133e04e4178400b8d2600265ab800b0012197c00183bd0b4205c487780af1cae106403a8be680172d5c004865f001604240578e5700060ef42d0807508321ee40bf80090cbe04240578221043607fc16380030c860bb45b48b1116762d448718b4b169e2d341ff81ad0512015a084d0ef00172d5c0c1800b16ad015e5b48b111676224c02b400b8012197c0018643001602bc163844303fe08845688b3f16d22c4459d889321c60ffc02bc7f90211002e31686350d66000c1de85b10c82190c2d0925d0f510026004800b02d22d5a005c00b00ae0634004805700060ef416d800b0b6216842338e9f1cbe43fc5b680c394d21af4561405789820022005c00903062d5a004c0032252002402b869116d22c444498b6d16e20ffc29a81c505520d3c5768b4d16022c0c10380c3001514d60018b6907fe2cc459440578a6a015c88645358d2200240b78003077a14ac57489f8827b2e84001852b15ee2df429a8bd8801300240c58691221a44a400183bd0a5614c409e86c108aa2b7c5b48b111676224c5b88b4f22e20ffc0748e2f10a21f4c14486d8827b00243488e9f221a000c1de8531027a2da45888b3b16e22db45a783ff07861984377907b08aa1d8414591710af504f631a862d0c3a1dfc0c4400996ae1acc88686350c82190c3168009030e114c5974009a21a015c0c2912900061a4459f8b3708622da459d889316e22bb41ff917d027a002259fcb4f01922bb259bc6350c5a19043218b2fa4ba145a591c4bd098e2c8a574c003077a16842988ae895f7000c1de85b10c8216849a086b3257a145a577c0db01592ba610f8f929127000c1de88928887114c2214661971608441048661225e2e22563c06900c6129a54bc233052d29869a18d7104790fde1fb8cb88aaf1a8c2ab86150b75297e6a38c2919792966637897f99c6064c68547ed886e09fa17fc3f10fd9019e033800685f719d419342f9969239b40eb424f849e25fa17bc2f705fe338c17d8d8884d3084c13442f785fe0be417b8cce948b157c8ca425383fa4d440fd424f849e094a518cd891b26094463749a7934e35321adc6a306b5) (ReplayFast.packedGroup 6 0x1cac943403d807a07a4559403d807a05a4558403d807a28bc3fd83a90e8e1cf4365888a8ff700f41bf8a2e87530e94145890086e70df414388170e8e0e920f6c37f240100f601e81e98d7a2ad201ec03d02d31afc55a403d95662ac401e89651202173c1c28e8d0a3620fa01ecab5007a1a244f4838307223d0c4d2832f1b5e25e470b8d46807b24041b98ab306de26943268ab51eca1f0c36786bf15622a44480828b0bf648041bc838306fe0ea44f48a2f065a0ad43448fbb007a3f0c857816302d2053c0f481ed134a073c5578de50ff5222e5b289008b5f16bc2d380d5069d206e09c881a8fbb06f43ee4349854e0d220acc33924e1006600c815890ef006443b47c580321f1214ec01905390a7e00c829e8c0f0064303468d80321a32443c019139121fe00c89ee90fb006497642678032099a082c0190209042e00c810a827b006409e487180322e02436c0191aed19ae00c866a81630064058475780321d5a40dc01910351f2e00c87ca90d300644f947f380321fca432c0191b8917ce00c85f290c700644db485f803237c22a5c0190a95216e00c895a909f0064494428580320a12426c0191131212e00c8896851b006414641018032040206cc01901b1212600c888a908b006444340618032018241dc01910fd20de00c887c906700644364813803221a2408c01910c51ece00c88128f3b006474c47558032217a38ec01910b51a2e00c884e8b7f0064426447b8032212a221c0190f39033e00c884480ff0064419406980321eca032c0191c8900ae00c802a80c7006403f404d8d16110c223404993aa34ca023c45105e1006e2df90c680330064438801b00331afc031801900d2033c252401b909210a400c806300d224f42538a1510c900663aa8047009a11ec02480650f4600644088157107500660248047009a11ec3d1801b00320d1c0ae8e9d106d1bc630c829883cf0c248538f4d0e3a0e620adc42909fa059498041599bfa056c0ac84290d4217ac2e982f10c861bc411c83e70f8a4b140f3497389561a843338a8692df14c421f495f8d1e3eb22f2c5e512dd254e4a98daa90f321e469a49538a3236a24a7c37b212924ae4558e67066d21de32c887705a5033e023804d019e295c56349158cc63eb400386968ff31224495914685d31fe417446b780f62452246c48d07ce4b146e4431d863a1adc1854943833a065c671492f86fe286a491c73d00d924560c5818f11df035c0d448eb9f023f3438ec66d0a55136638e84d91eb1237e2fb83911fc11f26141822d09dd1c8607b8f808a87150c3e48720914b0b74861489b827e0c2c7c580ef1cbe393426985bc8abf114c7f743e9881e29142af83e89127106458b4889844e209a440c7f7123921762b086ac90af0e144974851803a4ce241ac85d218a1a5a416c5bd055a2c52410ca5713c51c762958e6489df173c7b2871d04850b3e8c2855b09de13820a2ca870cae153491f82cf0289203e295812290034a2c10a47fd8cce16ea3fcc18305d91926324872285c71c6c3b782e28f9b0a2c479831311da12ac3fc88c707061f340a484ff076222cc289902f11e11f3614588f3062623b425587fd11ae19b43fc88c707061f344b588b30fe6398c283851311e232dc3558ea71efd1ff614588f306260a1c8bf88a08ff30a2c14388a123ee23ca052d257009a02921b4cb6b06d10c4e53e83130d7a29ea189c80f14220dfc34f87f90cb21a9440088eb0cc61ff44e9833b0b8e0e4c18990ab0dae1afc6f28a79051634b2407c7f91e86203c4a747f9904229ec53e8999105a274c19792790e8e1b2c3fc482d9332193447591f7129e208e1c293469043266441688211422262453a482186fe0a9447586c100da29e425187452401203e35f86bd14f620844078998904329e4143902d0f861b3c1c283a4901f1a94407824d0d4a2004416836f137629d2407c50714f63a3447548019422253c1be8a7b100229dc4118e8b1e19200653d88011422253c4118821101e0cb419d906d133120862b5858714a629e240bc73d0d96222413e480f8cae10cc53e86bf000e29e2400ca11129e08c44e98e6709461d1453e86bf12e629e23fec7fd1fd61e523fec50b14cd1fe67f98a6687431f0c36787bf0e36090c56d83a08fdb32ec47d828312bd0e2682a83888ce719cc04742e38fba06f417147eb9eca0a2c74547d99ed22a1a3e2c835250a00aa3d4d1ed1e911e6660c91ba8f0b0dbc401477fa67e2b3a3b9cbc724711dc64a98bbb11dd1d9614388a48ec325d41438ad484e73b94139868085f30354799400380060be22abc0030aad0d6e001835a89ab000c26a474d8006248a345c0030d1519fe001867e8e53000c8b446a780061a9a30dc0030c351c860018b968df3000c99946e3800643da0fbc00303ed16f600185bc8db3000c85d44218006108212cc00304b11b5e001916a8a8b000c2a246b780062e6235ac00317d11ace0018bb68d03000c48a466f80062cd2330c00311bd197e001888080d7000c035464780061a021d3c003074d190e001880e8c83000c528463b8006403a31ac003104118b600187648bfb000c3b945f380061d322ddc003242d16c6001932e8b53000c3b845a180064a3a2cec0031c91164e0018e9085ab000c16a457b80063b3a2b8c003242114d60018e2884e3000c13845318006))) (q (q (ReplayFast.packedGroup 6 0x1d643a1870d0de6078c0f28203049a09545cf8b0501a63d4407a420582322e3c0288bcf05e614a42928bb3040a078c38786dd04162c6c10b8bc505970ffc0974217976604645c7820505e614a429281e30e1e1c0c1058b1b03922dec7d48051179e1c4c3bb813116322f5a0e4c5290a460b0c0e4420b80a22f3c5d982f30a52149408c8b8f040a078c389877702622f5c573817f178a397c54286690a8505fe17985290a4a04645c781e30e1e1b740288bcf0a4e148c1ff83c7097a2f4c099c17716a904c629285230426101c2bb4119861a2ecc18b8051179e0bcc02785250a4604645eb8213080e15dc3bb8739066e0b0472f8b1b05861ec45bd412f8a4e148c26183c682330c645e0830d176604bc1058119022e20445e5813109b612b45e48133018e032c582817f15e904c60288bcf0416045c4088bcb080604c410d830d17660c7c18b8ae70a52149c2928523112a0b4c72f913f16362dec16181c90e021d741ee8bc9024a209a105c131061a2ecc18f831705e6013c57385290a46082c16985bd227e397c5bd8b1b058607243818733066d082e317831f15ce19bc5aa41cb90f62d52099c051179e0fe40228131061a2ecc02785290a4604cc5e28b39150a2dec72f803316361b4c1618c0a826701445e783f9008a0bcc02785270a4600d4899805f0e6a1d0c1e384c3066e0b2c58d4131861a2ecc1058b7b041e2e7c18b81af04361ec40e881330b12018c092c0dd16a90146028812502622e3c1868bb31f52082c8618b7a82630494102820717661a545eb412596aa0bcc294852502622e3c0f187130ea6149c09284d7032b0f845e4412585e614a42928131171e078c38786ed0086014458d803102722b9c29381cb168203a43638081010e02145828af501a202dc0bd91bf17a6049401382b9098e2f14209920717ba11242a7413186322f045aa813103962d045fd8199160904c65aa831917820c345d98051163600c402785270a4a135c5e4804502622f141fa83dd0eba0bd43644131882604b4097c39f173d04b610b847a8253135c5e48045009e028c1fd8540824b013c80340f5a00e2d02051c5270a4a135c5e483fb07b9016e1018207173e1f2c5eb40598272149c29183c707922fac1f9840108622f2c5eb805381be21a4760405195ce226a027cb550146013c3908b2d024e057c58d404f8146013c5d9812d02522c6c7c58b2c809f2d040298b1b024e2cb40978bcf01d201440278059024a14a429380f515ea035c02d878f0db61b140438b05105225245c7405b8d2a2f5c02d80590a4a148c2bb40f59682014c58d812f179e1a545eb80e900a2013c02d80590a52149c2928523010a1b1c3c8857680a7028c0298051009e2b9c294852702ee05cc5e98af5010a3e2c596812b01d62f3c36286df0f1603d45e240a380a60164294852505e606545e7812f025604c458d8b2d1766057c077830d06222d045c781e30e1e1b84573817702e62f4c57a808501461e2c2188439178a2f2c3d282d0832b0bcc028804f00b214a429385250e762cb40938b1b032a2e3c0f1870f02be25320cac73b165a04a45d9812716360c1c5e0815f032a2d024a6cb4101d61b1c042888982e62bd239dc2f300a2013c02c85290a4e149439d8b051112039407b80ef16822c6c043812d0d8e2ecc387830d03c62e3a444c2f300b601640928ae70a52149c29290ab202a39342698bc90b7a0f743b1870d03c6222239dc05b00b2049457385270a4a034439d90ab202a39342698bc90b7a0f743b1870d129222265c7830d1766397c0968b1a8e77016c02c81250a52149c292802702322d0c077824d163604b45d9830d06222e3c0f087130ea60f745e4840d11121cea4a4c5290a4a07840f1824d05e602dc00f8e649053034410c830d20de20a40838fcd218a26bc84d4947928e066c0cb8c36928f310c0d08cb2928b3a1c8f149418e520e5249fc56b2449218604a85048f0f12fc3144781896600aa38cc39f0485003e00791248d5708bc15283c10e621c643c38781073e4aca03fc07f05e1135620f8642859f1af43558a49059e1afc05942cf8d7a1aac520866d0bf612245148a49085238046fe84ab23ee1a7c218825d25a6056c0a8816b10c21da416784e910fe1a4c342832909aa21b40d98bff1321218649f811a8d571afc35584890166291a355c5f71fc20de43558a3f10c21fac46d48618c9628b2355d1f70bee3f841bc88610a1a1734355850d0f821b3429084eb128a250401e49458a1a1f04366852109d63f841bc864b1282291c3f588dc928310c46fe84290ed21c84743825d127f278c6a548618cc614342188b0b093a287c5138a21138240bc255898d143a19643f983b12596167473187c10d9a05940b5852110c2323249ec4ab25a621da44fc949127a1af435f8947128a250432587eb113d24f61bc8663229624fa494c59b1155248e7c581869203110c0c348e9860e2a1244cd1f90319225e19c80ff030d1196232908688d711ac17848958cea16f23fdc7fb14e5188e1bf81ed0fd61d1c311892291170dbc40bc15710b51fee5338a5d0ff625348bf8a0f23ee274435e8a7101c6265c01e8659076212ac3fe859d05620f9c40947fb83d219b452e917b0d7a29c41b98a0f071e274444a89970a5e12ac5348e8d11d10ea61b7922a83d329cc35f8a6e82d3) (ReplayFast.packedGroup 6 0x32c2027c11b024212bc07c863480970ecc37f404588e61a042d7852c808717ec250403383120b6c0c6401586163e2c44a8e5e801f17ec4f1400d96aa003457a8161006500360288bcf00962c6c0068bd3097e010c00a8b2d01ce0114020804f0a52149c2928787001e1bac04080830eba2c141878194801b010c0068bc508222d5422680df093e0054596804b1636039c02280410a52149c292817b15ea01545e483e10ebe1b1c0428165168101460218059160a03540298bc900a22bd400a8b2d00962c6c0738045001a2f1420880410a52149c29283e10ebe1d8c363870d010a2d040d18b55258a2f040a1824d04de018c9908b8e80b3014c5e4805115ea0054596804b1636039c02280410a52149c29280830d8e1d7c1f04053802a2cb4029804300aa0054596819705f22d0202ac015165a010c238805383422c12028c00d178a010c1ef80230aa1012e5aa815f006501160068bc5008600c458d802f15ea011406d844f0a4a0914208881907ae0194447404581b6104409f881900c5010e5aa8043006700cc5a0404380862f3c0af8b1b00622f2c00a8b2d0082013c292852302c22bd406586930d1e012c5d9404397962d540198b410a3e05945e94033802a065c596400d801a2f3c291852700860ffc1e384bd17a60b2c0998b1a801b010c293852300662c6c0228bcb082e2d540a180df00a20f141e38431098e3b042798bd30d8205940064051808a2f2c20b8b550286037c03181ff00662c6c20083f500a22f5c5e4870f0d1a1abc3818bb303922dea025cbd704261312022c5270a46010c1fe83c5086e2bd40198b1b17d6131c5e9817b16a900ce5aa85230a4e010c0228bd708020f140b98af5087600ca022c13f0086149c291841b008a0f14218804b1796014c5aa404b8a46149c0218045078a10dc21a8af503022f4a022c13f0a52148c02e83fd07ea2f2c5e48811173e2d5402880df0e1e1abc3818b7b038e08fc444404396aa1d4401a804500962f3c26180431635012e3ac870d00a21d0c3a88035002a2cb4020804f0a52149c02580c101ba034406b805f173e2c1457a805b041e08240418b8f17662dec36288a501ce2c6a025c04b1796050c3ac870d00a21d443ae803500aa076c5e440558e861d6400a8b2d0082013c2928523081a041c0ff805f018e03345828b9f163e01545eb404b82861d6438680510ea21d743938015165a149429180df082e018c0ff8577075a2f5c5e4868d162e012a028c015165a14941ff83fd08020fd45e78bcb17ae2f240a180df11261a34025c6af171e2ecc26e8b7a808b1d0c3798015165a01143148b1a808b1d4401a8043802a2cb402085290a4e05cc0af8af51682021407586c4806705dc5e9401580a2028c0288b550e422d040748015178a013c2928fcd00661d7c1d68bc909ae2f3c2619049059500ce0288b550e422d040748015178a00d429485270dba0b2c5e784d700b22f24263804517a61b1c042817b15e900565aa8043168201447c58b1b002a2e7c5738fcd1f02009c012801f01f200cc5eb804b01622ecc436870703a61bbc043403380a23f347c58b1b006200545cf80331796033410881290a3a2f3a058c01f004a009c58d8ae700962ecc436820f0392074c5bd4087a2862dea025c4af0cfd010e028872116a900ce0288033179e2d5439084111cca3e2c01383df079e11340c7403396aa104400a8b9f00a2013c2948527026a21ec39080df03fe2d047e68f811f16007c07280f9163600c40198bb3016220ac5eb8b8f080e010c0258b05018a021c6fa404b8a520c3c2768bc880672c6c00f81ff0a4a148c0198bd70442224c5bd8b8f058640741268251016e2c12019cb1b003e2d042088ae70a4e149420381310f1e1e443ae86ed0e060f741e181c917922f4c5bd82d5089a151a00ac0510096104400a8bb316aa04d443d881103fe08745eb8b7b00662f3c09887910e060724051cf8b163500ce09a805115ce00cc1ed811e806704e440d881103fe08745eb803316f50056111801480d70224175404b96aa01ac5d9805100962f3c20987cb08f604b45eb8269043a2dec7ac80338066149429180a3025201543b1404b81ba04d40358bb31796013c29485250806034c0258063171e07fc112821d00862f5c5bd813100661e3c3bb872700be1b6c31080c703c22bd4582824d1fa9034e20185270a4a10542048bd7179204c48cb878e80d70144573822300d5014608c8b8f040a04dc0698bc500a207fc103820317ae2e7c092879c80a303bc58d803101a62f14102813702322e3c0218051179e0bcc02785290a4e14940f187130e1a1d4c07a821f025e2e7c00a8bcb08061b540608b6f07ba2f2200ac41101c20052097c20501ea087c17985290a4a04645c781e30db603bc58d803101a62f140218051179e013c80d8bcb0822072a07ac2f30a52149408c8b8f03c61c3c38180d3178a081409b8051179e148c5bd847701ea100c2038bcb17ae20441138b9f05be08fc57a40f585e614a42928119171e078c291820501de1c4c3bb870d163600c40698bc5026e010c02786d5018202c42bb8bd681df081408c8b8f05e614a4292852301de397c82d82c116f6080438440d3840a04645c780d3163603bc0bf820120b62dea069c051179e0ffc1028309178204645c782f3009e14a429284c3025e)) (q (ReplayFast.packedGroup 6 0x1c541c386870cf6036c350874d0c26182c07082f1018a0b2c1cc8ce301e61b6427b819c81e70e6416581b9057e03cc07e855f1a16064c63740c5811a1afc38a86870cf6036c350874d0c26182c07082f10b2608ec11c839d25d200ac25886d906c6297a046c0db0c261a8430580e105e2031435f867b0d0e1a4c3fe90a103720d2c046830f01f20d8c83e842081f30b2c15f839918de03f407c897e86971c540dc8979069603cc24f83631bf90d2e0dc84ab1ef203ce15f80f301fa061a06dc0c50b7e037c06a80db067e1a843438693070e0d1431d91e6868b12cc27b932881c3031435086930852108c216842f093e037c4bc884f0db213d41c340c58822152485886a109321084349807700f60d9c06281a9070d031620584110d7e19ec34990a100f601f41a2836701c2031435086130c160bc430e84990d22152424a850706ea141442d834b07021bec1cf837d14550e7e44f8a65115e24c44b686ab12f50e06196837905c6029c94c885c86eb1a840aa84f7109e1b62070c6a100f610b4217884f0db212cc27d84f501c10d9e00d807b00fa0d14350868706ee1d5c0ab82b5096e20cc18381f7037604c21a5c6bf046e08cc01584b3158506766a3819d19e50cde3c180bf09562182098c3b9096604c218fc2b724650c463c18f3f0c650c3630686150af50bd646682f51192380446742f585ea144446742f58036232c46385171192006c46a88cd095619b4469917b1bfa0de40a48157118a0d2c45881ab8cb202c41f3859c820b17b408281aa85c7006c56642739be61a5a128c01b20f508fe6ba8d93047e308a120c17702be140a101c01b0c5e4ce435f84e1004212ac5fd80950406090428b8873088d090631e809501260bc431b86bb09c2008425784ab0c5e1764120807b00f2045c86f846904de3d7a120c6110bb21aec0278b9d23ee15a49bc80bd146611443b98878840718dc32285f70d7217bc2fa9195017a0c8c0398e68811f006c361406f861204dc2d8401b8d7a006c128891c8037006c128803c8037006c60d86bd04a226cc037820305c5006e360825100361af456b401b851609041288273061a0c4435e84890a1217141288ac30036199c56782f513fa0c7c98385e1011d0c7e3d381ed8d9e07b2188c2510d7a2a02186c6bd066d090635e831f0d82094434e8ac315022b5c4fe86670a121744244828b048208d419b801b0bf22b3c2eb831105e226cc20e830d0e9620f200dc01b15a63eb42b591d70b2e138a19bc251154109061288a81091217444fe924b12ee49fc3cf871f07022b4c1208aa0863f1b0412886bd251a2a0456b89770ba212241c2883e862f0b3416543118bae0402186c71b0ece0b042448b5d087a16642ef85e1077a2bcc49387dd250101be128872d0d821af456b891d159e292c8e1919326d201bc5698bab0ad6409c4bb408f95a6122414587bb24fe2a842b59259011d080e32d853304a23dbc35e891d0d82080c56b42f5845e0a2c73386d10e7e06f43b78e6b0ad61eea171c2510a2a1c5c139c6bd14950116022827285ab254c28e851b1b59094635e825105aa268c12888fd04a2380c51582510d820a941138aa685bf25e470b42d584a2144c32e85a509fa12ac35e8a9a827f04fc47342d389ea1fca166c37f10aa0e0c16789be85970e0c29c428d873a190c1cc42518a26094213dc6d91c7909c621485f90519094635e82511c02380c52142519c02094435e891284a31af43608e031c02094413d828b135a1bdc1ba827107320dfc6c98eaf1a8d09ee7008aca84e30dd445e42518a261af43608e0115961af42898e0104a20a94113891284a3144c70186bd1c02290a127c37f132507a6286850b03d10906742893f1f59082609c8208844f01b476e81ec84071af4567828b045e0a9412082270bc2080c39f806c848325dc117828b228e178c101873e844f0b0401c8ad2844b0cbc4a7401b8ada390c3bc801a840f136410391be843b134c4a042178bf61d94284877084270dfc468420b8df220ea104cf590cd21b5a103c1e503c108160e18df7243a0902101c5c505c50806012801f01fe01a20ffd1eb1e7e18120f2c645056e03f442641e381a219f46c041e18cea16ea0edc2cf113d074e336919b0161072e1278a3083933a3c06880bd016e17d404992ac838f34b40d28c48835b33c40cd8c4a832b065c0cd8c3a831f134c44a418182ca35620bfc659059a0b4a0b9c307162504fe24488fa826700c43e84131885e00aa097c12f13fe1afc501412f940604bc35e8a00825f280c331812f13be27dc2148a030bf61a94331914b0bea1a7c1ca886305e24a9c2ee412f9f42271c31187d2825b182430782f082531a8c78e80d50b26031a092c343021e200a08fc5fb1009046611b86b304e209ea083c947034606940ce8c2e81eb31140d08cb481df1f641eb40eb8b3e126a073c1410fa90386088818e81bb2c3456c40579bc21fc46758ddf00ae32aa06bca95123e2992069c26f2275032e12c8298818f02f42f5834e818b12c41dd40b18d4224f2051c48d1bf902465a985e4810f19d441640838d3e23aa040c075035901967d68e8504360fac4af84e1063217c4241826f03ea19c473480732271017e332857480bb3e9c499405ba1be163a02cc54503ad0156048864680a71c841b382bd1f0101464a18d0b0346) (ReplayFast.packedGroup 6 0x1a1c33d8003068600a4350802110ee009419d85b109ee05dc756824720ca05f4834866b16c606c41d5894700160e62034c00306860cec41d88ef048e05f40b2851110b60eb41ca8069046e026a1d6c3ab0d42000c1a1833b0d0e16c44a343ab80060cec1bc8f87062d0dd670587fa85af07a41ba401b80360b5a1cfc01b0ec109fe00d827e872f006c765438980361f8a1acc01b06b10e0600d856486fb006c5c141f1803607c206ec01b01b90dde00d87e886eb006c982436780362a0a1b1c01b14d10d4600d88ac8697006c4c3434580362b8219ec01b13950ce600d89fa861f006c4ba430d803628a2182c01b15310c0e00d89a08603006c52042e58036264216fc01b14910afe00d89b8856f006c55f429f8036279214bc01b141509e600d896084ef006c4c042598036296a122c01b159108ee00d8adc8473006c5524223803625f210fc01b1551086600d8a8c83d7006c57241cb803624b20dcc01b153d06ce00d8ad8833b006c56a419380360dda0acc01b137904de00d89b08263006c460412b8036145a08ac01b14c503f600d8a8881f3006c4aa40f38036275a077c01b1431039e00d88f081c3006c48d40db80362442066c01b11c5031600d85dc8177006c52640af803627b2056c01b1575020600d890680c3006c51b401f80362a4a001c0ad00061a8433d8687065a02bc1bc835506a20d4c037829f0db216ec953801f0f46018428384f501760204171929900b9020600d867b0d0e1a4435f838f0bea0f3417782f114661774040879881771a840568003015e0d441aa868700de007c3d1867b0b762a6c7d0838f12f202f200fc0ad254e000c343867b0d4202bc1a8835506a61a440a0817d1076140400f85a5060e06ec8588e0501de01dc0d440618a02488421780bf017201844bc40af8eae02b600d8377000502366d181a319b5014615b92bd25a620ec27c884a808301040288dcd097e3292028c4c3097a32a2020c45b1ba1007e3ea916f0375005e22883cc8007007c350867b0d0e1a4c348800302b201048cd805102823ab44778e1706361c5441d807712f241ac8d282e50b76180c22e87fb0122005a028c0410d260e1a020c0410d4219ec343808d23ee0144180863b053a452c0b28f3f23cd0146020808d23ee0cfc34385110cf6007c25584f7015a1a847568715048e19bc02881dd03d61ae486487ec815b13dc2558041011a1a1c33d86a102b2061c616861b0f450236343867b0d42023425584f70e9a0b7c446408d8d0e19ec40b86930d22010400f89790d421b6470b92d3011214441e682ef12f21a8404680ff09f23d3c868876923ce12e437280b8811b0674037888c81131a842588c328007006c00f86c30cf61a84343800301fe205c04484f70db21eac180863b23ee452c0aa8165017e479a044c67b0d421a1c00180ff20b61a1c34980030d4219ec348883b151606cc36c85bb09f6186c1c39209043e039c38a8e17048e0cac03b8c0f0d7201643018a8e8083006c00f86c28007000c280869109fe12cc82d85a5234642c41d586b71ed1000e00d821f003e1a8433d86870d863d9c40386d90b76008401284f520b6186c02886b9000602240208fef15de4322044c807004202241c9897901ce49ea044c299017e02440f54041830e1c5412390c8803f010430a860d003e1afc34386931fe202240ce860d0c2a3fc4350830d011a0c1442780ad085a17f2056cff123cd023635086930db213dc1c340899fe21a84180838709ea13dc17888330d4d010600f833f011a1afc35086870d261a4432a9189008202241838301073617b437182791fde091c1a2838681131a1c35f91890cf60224123819c81131a8408a8eb70aba296433783050ff9010634986bf003e0234348865523120cfc35080411c2e23bc0af816500ee10940448f690a92180c57c4089867a1afc34386910db20c041818f671d2a00b42ae83d70df5010634983870d0e1afc348865523121a8427b86d906020c0c74a855d1a8d00c620284070b91007e00f815710b6007e4bc808d0d7e1a8433d86870d261a440628089067203fc295801f1c2e225a00fc9790d42007c30686150a6a197a00fc4b3003e009417789790bf616b40028503015a0e5c1c48dbd1b8636fc6718c990806033410886b1008200c47ef853321ca3bfc28883d6815b1b8c0564089818a25e405786e3011200840568459011202bc2f680c505de1a8434980bb0c2a110c06d82f109f20e1a05dc5ed011a214c83882772162086459380ba81b70bbc4bc887d120102ee35086930db206ec10c916f1eba05041c384f7030d022606280af0dc617b417786bf0d4219ec34882bf0db203bc25881310a9200ac17890e50c2a0e6475b808905961bea057c0c505de023435f85fb0d4219ec34386930d220e5c1c48dbd1b8636fc20187a91b26033410880bb057e1b642dd84b10e9a338c020812b01b614d442983d1100e02bc6dc40db8bf617ac2f389af1d6a36246dd8553048a28f205dcdc305de25e4014802101b617ac2f380bb140e0fbc6c481cb12ba36ea06dc53510a602b41e890b10df503164bc808d0d22195411180db152e031206dc08d0d2219547a4813705de110c35f86a10cf61a1c07f80db072e297a06dc5b90b4e096452f40c5844625e435082bf0db212c40158237052d0236349808d0d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x12a432286271c7a0bf47c58ce702ee32f20cccf431152065635f891910ae170412893310e8d0616683819719b505ce28881d2829705dc303413f8a1600f2089c385113d042e0c384530315040e0ab812a81eb065407a40559bf61efc3de87b70e361cac2518055211903be3e78f3081db1874232862a815f47dc05740c99b46341c0cc8c6917f634da057c38f0532198c73c914b0eae3ec40b18153017e1dcc0e3403180623cfc1b6406d80da286a040c64b0ff501b61898a130d7e285c0408e63095614140b592bd0cda02bc7d98659016216741f3806c815f03bc4c5902d0f861b3c7048857137e02868fb889e8137000c34b40818852108c036c5fb16160c345068a1d03b614343258814807701b4525837f007626cc01e81b3011e142c0368a4b1fe6026c4fe833b0f7a1d6c325891d25ca18940408acf0a92132c04a408180da292c0d9803d007626cc48e92e5055618940478ff30f6e128c3cb80ed045e173c28587bf013627f419d82ad0f7a1d6c38d8ed90c9621ac43780a1037a2b8c1748103099e13341e084eb01022a02050c5cf0c96092499d8f010a7602148be83bf24a5026e0d9864b00da292c91e891c80db247404d806d12ee08b414181b30b9e00ec4d9836f070a0abc050409b8136492c01d89b306de026c4bb82af123a0a0c0d985cf248a08ac050c3a11fba00f204dc08f01362a042ea84d51541026e047803b136608d47a5836f1f8610c401d89b3036600f4287812b0bd2353a01dc03b1239025632b85870865024e1bf88aa80ab08bc2e78719058900ee05787b7094600ec90c8a4a807702bc3de872b0f7e1c6c04989fd05460cbc3828acf00760152049c0af0f7a1cac3df871b00da25dc8c88093159d01b6344836f1366247405787bf0e361a240f98ad306de26cc03681b3123a0254395870b007901b648e8acf00da470c56b40958d120dbc4d980938076023a02ac1b315ae247432689fd065e48b201dc91d058202bc016809b012a024c86189fd12ee00ec33482b51f760a5414983230656371c443805480db247405787bd0e56026c4fe87b709461efc38d81b3159e02e403680a1149502e60e1822f211a2d6c16240af9bf606ca050c7bf0f7a3b6438d872b012a026c4bb89fd234a3eec0a9814f005600f440487311501024e3df87bd0e361cac04a809b12ee0e344fe406d923a2b3c0e181b30c9a0b040eb90c3161e153c1bc806d14960e343e4897680db06cc326926080ab247403681b30c9a3d943de872b013627f433482c10cae174c2c3802d0d2e06f4861832d058a292c35184b7071a3eec01d8ee302260154049409b83661934151832f1fee1c140de895080db06cc32685070d521f0c36787bf0e3601b4525891d012a25dc7cc8e0913f902560d985cf050646441168acf0716090a036c1b30c9a141c35482a50f6e128c036891c812700f454081b324c6199c55085eb012a292c04989b30a5e21241b784af095a054c3d9854b0bd22b3c53f92c881272a040d99263012a292c35192cb0f861b3c704809313fa0ad404d8acf0cae174c2a48a870d2e1e9419690610c3d026e44081b2812b06cc96587c30d9e1edc25187bf0ece17342fd837f01260e8c1d2832d0d2e196432b89b3159e02647a09363211a4cfc1e0814b0b361c942204093836615ac2c3877e8103292c0d9803d0c9602045678093249e0ab419d856b0216043c3f24093949627f4777891c810306cc2c3891d249e48f44fe406980d2024c04a8e95267a3f2a034c0b7259a3a542dc933c806706846274031846a3db2017d1bf0dae009c2da8a2480170e64320839c8007000c034800b06de216a005c6870cf6000c19d86a100d220dc2dd874d0066002c0178185111900be00186870cf60cec3508069106e16ec3a680330a220b4c00583410d261a4431989210f4633241cc86b502e600bc7f186bf018a328c8f585330192084444682db05b221d48dd854d167a07140188fde80d300cc0b884f7000619ec350815500161a4c34382d300d100fe01f8c4c80d321dc1a1833b0b62269c8f3855901aa099a02bc399009b0b2c6a340338016000c19d869300661afc1d483990596162a019c6930006023c343867b00161a441d486a106860cec2d887690682466c41d802120d621dc019914b0bea0e54119857100d2073402b804d018901a6119914b08521a848fe81bb014209bc795840b03dd015e16c92f880670d0c1a0883b20d6008402b8069017e17dc7f08033004202fc11980b900ee009427d82f907561f6c2c291cb018901a662a851918ad015e7ff81df0f450106350878110ed002e33d800300161fcc211886523aa13ec255842f08524b34169842d0d420d0c19d86870b621a4c348832d03523ab438a8077075216b41f6808f2516010416d82d500ae2c2c09f934b051624ea02bc83900ae0d643e6828b0a1a0dda020c96703b9002e350800306860cec343867b0d261a4403480290042009443b800b01360ea447781a90e2a01dc1d583cf010201040e6854c81030ea418b404180520d0c0d4807700420094477871507560f3c756833b065a0b7402081750df5010602087fb002614341c48081269602ba16ec2d905ba0dd21d5c45d108a2ae21baca7f00820dd204dc0690016000c1a1834120d60cec1d48399072a08cc75682470a0226540d7880a8017) (ReplayFast.packedGroup 6 0x11e018804723d60d546954047806202bc12686630d4602447c58047224615bc0468189030e019c025899d0091012e9178e69025601cc0f987e70179011e05780310d72198c35180910096019c1aa8353009e01247c5805309b6102c2608189012e12742228046812f006c98082f108a204aa029ce6910422012027c24d101e0484091868300f601e40398027004a07d425c804910421292025c0af1f1600c435c86630d46012c42d8187031604ac225810b06ba013c38e880e809f1a14024404b815e3e2c01886b900960934351836102a6055c14d913d1d0e479403d807900a61d5426d9083012e15fc0fd82bb0a7a0bc443c801b009d025e2b591e506f20934048846903b208d43da8cdd1175014e0578e8700f200c48f2913d0536053c0ab815306be3e2c12686630d460aa4543927d1be621e4095805303f6217c027405380f227c415d802b0652013e40280488063014c0e38053049a02bc01883f71e7e198c8a54031811a45ec01880bd0c6201cc027408d8242048c0398b4280a7093402990b90391014e057805302ae3a4c0ca80a902fa3e0a029c0af011a02a47e68f8100a645ec15e817902fa0db475880c920be0d8a046c04b015e054c0a781630e4205940b090bf005604f40468097076a47ec1b18c6919b6067c6d14097a17e09348a281fd012e0d8c230825103aa08fc583819f04aa3332046c0af02c605940b0814f02a642fc015813d0e42012c126866301be02345ba83af08c245140ea8253012e09441c2823e811b037c046859f0d7502363dc808d081620bc1b1413da17e0934322868b076e0ecc1b281fd0b4e025c23383628097222c331852f015e09343518659016616c40258167035223bc843807701a230d40cd8caf02a6053c0b2815f19b604f43c2416780961a8c32c80b30b6232e2025c6a30cb202cc2d881a1032e059c30291eb03fe448c7a892c500ee34cc0258d3702d61e1434989d48097141c1b1804b08b9059e05981a911de421c03b80d11882059c0a9814f02ca1e14634813d8d220eac1b1413399a634ac0d09174824f3cfc19b4105824e04ca019c1a3006501f603e8104824b1a8410040b386de0492056c1e5027902460568091155502b6048803d016602b4048808f035626a40ce8064835719b404880ad09560ec43f9852f0292398c51a921b0a0e1d043e187951209067628392d103d103f610786d5041e1c4439b892b045e08c414840b3812227ac0488abd015e024448280ad146a0dfc26487471d3647dc4b44091811e02b4285864b0d521f0c367809115822a748bd8379074a02cc07e8a46816702b4285864b0d521f0c367808f15822a748bd8379074a02cc0ce893a816747dc3b94091815a142c32586a90f861b3c059837f074a023c3db84a3001a4bcc3cb908d127605248fb8091076222fa0ced2f3001903f61c88772815b06740598245095607ac056866d127608e46fe814912d606ac15f40ad83d602cc12284ab0d4218b415f82a523ee088c13e873f04723b646fe8e010146052405682132166056c0b8816b102603f464385db05863efc11d424385321a4c31542379a8e069462642358632422a112c31d1f15085e865888f1cb107ce228804483df0a6c40e9300814f029c35641df868a072c0e18158839b122408a40518c8a01420ddc3e51f5a13ca0ccc003074e4cd20c0c663072a452a0bbc28b0449010611982370081033e1ad80ce81df18bc95e40998132038c02e890881333fcc32580e300ba1edc251850b122605dc04c88e501de05247b08f410542230c32c87fc82ef055c077cdfd11f9038e006803a81330dfc472406580ca3e1203fc42904b90036006805d80ba01fc07184ab23ee18b48598099113e235c2868fb70f861b3c42b86bf11c102661bf80ef0c9a1f1c1528747074a04240bb8099114505de10b82d6821312ac6fe8dff0292141c7b040ef913a22cc2868fb70f6e22d4251834d1bf9038e02e807f23ee236c45383730d7e243a02ec07f05ea03bc17a807f095619b485980e30cb2074c05883b10b3a141c0a483e700ba1edc251921b11b1038e25590b305ea0e0c084807f0326351c1ca80e3059e235a071c383054e038c45a88b31bfa173445b814910b1042617a807f03320e540bb84ab0cda433c96981e303760544390818100563fb4274840d04ae04241f741bb895642cc1d88e530a0e01743e186cf1c1222d20bbc2f500fe03be1c1817711b6196415386630d7e243c2e08007013623fc2b5864b0a164c4c97a8f630e8e16640a4883d01de41943e64199832a198c8a588f4832b4dac0b292c082ef236c07188b880ff01fc44588b51116055c6fe88b880ff01fc35f80ae80ff0bd41c18e09205e1d1c3658ff30d7e2412032c7c30d9e3822006c00d032a47dc454400d801a0bd445d832f0c9a4d3c39186bf1231003617a819911ba1964006837b04a200f47d3864b0f7e1edc3e1890b0f1a1dbc25186cf06920e8c2ca8599065a214435f856b123203bc2ff88f711da12148bd87e7083e01941ec8555122d003617a819911ba0dec15386590d3e1a6435f891906e617044548251007a17dc3d6864b0f6e1f0c8c68f6112161b3c115814907460cb40068635056201fc6a7812b0896248c446407f8cb21a7c18d808300fe065c673407f8ffe05dc09582e70bb201fa006c32d001a)) (q (ReplayFast.packedGroup 6 0x56c969832702a209248f380b7014a01dc03a824a80bf18b4003924e808f17d4214804700be031c23f405f8d3e0024331914b23ee1a3c34180df0852049402f40df895625048ec405f985a47dc00d90350d06198c027869f061619bc08e91dd030d011e21486630d060494347800323ee17d434f805104ba031c23c847f081e3cac2bf805f023a01cc7a8834f20ca011a063c56b0cc6452c1bc91f7090a006c8128590811b198c34f81270012031c06f8429229603ac34780f3011a097407840f3a19e03c64e18623013102364d38387011a220c28891e7001e3a1a075c5f5024e037c21480eb0c5e03bc3428657260242cc27e815b1aa2269c6a6857902a205ac502800f1a92321c08d84c3166232f2075c6630bea049c00480df0302452c0018429024a026c003801d108239947008dfd142a156c8678329048a16ec6a88d49197a479c0b5816f016231d45c9840108e2098c6438be50209037e06381270012271406ec62301c5031e09380090cc60ce406e80f3067a0dfc17a92010516089c3a582a106961dbc32c87bb0b7615ac063809a81bb0cf419c837f05ea480411787470e7a485483240d185ce19640d181c7033e07d41e58040818f001c04740b5820e01a631980df01a2411c0d48e17011e01ec06e81210d0619dc09980c901ca02d431e8645018e046485792cd00d2138423a889080d3191431e80d11e5601a423c8289106a109c57540dd81a2385c82380dc81bf03448238e17011e042c06ed083016b02d48ec8ac2816b4c040f1406b81d204a2019c24d006632fa033c1a51895014e283922b01b900d600380670d3e00d40e98e531c024bdc0a881911ffe479c3428206806b001c03380090d3e00d48bd805323ce019c34f8009000e00d48bd80530cda01ac99a868501fd01ae0c6892500d647ac1458250812319640c784d8806b002434f803500a6479c7ff8191031a03c499a4053844a062c07b92ce806b001c33686bb0bee024200bc0170d461a7c1cc808f00a6020c2df401781be00d400b81f3011e0e4c5a9401781be005c045c009011d005e01a80df0006023c2fa8715072a022c3d1846d0d6a02d413680eb05de005c0b3810281d71e8c06a8267091e030609583631249022e1ca87150cf61a1c00183a7033232240ae87d70116383420583f101d6099c25a849302fe0b4406040eb811e1a1c0018691096a31da01ac0df0d261a1c34891d909c212bc238846f006a46ec82d867b0d0e000c04780090e2a1e8c2d0883102ba176422a808b018304ac0c840358d26138433d80df219611bc1f1847123b212bc3488fad0d0e000c04780090e2a1e8c9028c5518a216844188407006a03ac183833f249e16fc606811103e6030443a8c2b0422130c3ba40eb872a43140f3828101d5037e09380530106037c2df839881bf1a1c349867b01be03a40fe812700062b0a0fecfd709c21c7423541f3811e1c54004869f0cf61a1c34981fd0c0a06648f541e78e2a002434f917b03ce138410981fd0c09023620c80d503e60232126c033034a30c2081c193113100666fe8e01003206840814249a58e120a122c4ab25c64282121c04b09cd05566fe815510fd08ee1d7915d04e500262fd8008803717ec00d40918bf6090a034c069012103b60768090812b0254048400b8016024203ec07d0121005e2fd8016825b04b4048412982520242063c0c70121032e2fd80ca847325bc04840198032024211ac5fb073d07162fd81c48463214c04842238aae0242109c5fb1339016e2fd805a841f243404842018bf60f320fec5fb0fe907ee2fd881e83ef109404841f58dc602420f8c1f7012107be130809083d710fc04841e5851e02420ecc76b012107562fd93788393117c04841c78afa0242016c02d01210706434809083571e6c04841a38ace02420d0d1f50121067e3f08090833b4a4404841898a6202420c2c74f0121059e2fd84c082bf17ec82941538bf63ef20a7cea9012105362a4809082873c4c048413d8b0e0242047c5fb011d04ce2c08090824f1afc04841218c320242085c617012103e630a809081d3184c04840e58c1e024206fc60b012103263048090818b17b404840bd8bd60242057c5d5012102a62e98090812f1634048408d8bf6129a042c61d0121020e24b809080a71254048404b89220242023c5fb018900c630f80908013002446f8298801300c400480af008e055c46f801b10b6014c6fe81ef244205f40254053812212744a58d03032e066c66b812718cd011e46f80310256011a025d1eb02e2013a023c009006207c405780910036011c6d589350912228407c87950efa20f2023c009006207c400d881f1a6d00c646f92a70012011c13c8091008e002405780310f5a1f0c367801b107a24da023c009061e002405780310122006c00687ad0f861b3c41e920106f245ec49c4031a54e237c004837c803702441a8828b013100264068091050e093435180af00621ae4023831b00963f347c58f8101060b843908bfb0012009c01280e5095e0f6c341865700ee07d493e83d3139a48241f787af08fe3c4400d836317b636b464b81c0809700c402383470122012c029835502ea05e40be8185011a31f46578cd9180e03a41e18085029902360c281970a323412029c24d009f334c09981a1032e01cc6318f5119fd012e03381430265) (ReplayFast.packedGroup 6 0xa2c90087490e563fdc38281bd01760c0480985d922f61a440658d8e801b00141c1801f131e192c39187c30d9e4804006401f870640ba00bc08f001f00fc0078053059e0604186400f801e0014153822701b5003e01f80170a7e0734007805d0372000c25592d3072a02fc6da819500cd005e007917b007e0e52007c05d0cda1a7c2fb801f22f647dc02f806d0cb20d8c0958075009e07ec00780351cd216c402180171729013e32c8db70d220d04037804f037e03d203ac48900a501b602e801f23ee017c2fb805300da122403a406d8cda07ec007806d1cd204ac01a407580be45ec336869f00ea25e43438e1700de03040cc81be80eb0d8c0958db680db07ec0078201008625140d6405f8956433c2148003257a34ea00fc53f039a017402981b9000612ac6a0801f03c614246358db703360594684405d800a014c244832f05e619b42e1838300ba12ac41f81db2406017c12e84290fe60c0a02fc053091204c4255866d0cb20ec40e980b10b3a05941f3853f1a9501761c180530912170c41f81db24060382029c0530432001402f806d054e017411380e680bf014c10c8009024d017602981270431014e02e80531336017c036807502ae01dc7dd89d91c124d5c479407780ba014c4cd864d12ae208c479405380be01b403a815700ba0dbc157926f1f3a3d2c02988f3058e499c1bc822b07421e5203ac05d1501017e189834700ba24bc5408a650ff6192c02e8e01021237f40b582a7054a05c44ec8fb3133501760938081001201b4002923d0131016e096869680a304f43ef40158536023c005801503ca0c44019404984ea2c847ff8462807f0bcc0024025a3aa29fc281401b82da478200ac39d000f3f640194005802a00144ee800500360094093801501c6188c0718009014200244c6864d1045001600d8025024e0054002805d0c4600244c64005800a049c004801b004a170400a902d0f7e1edc3b784a3007e15ac04c9219000e49fc737889f0bc20832003d02d0f6e128c90c828b0f7e1c6c76c80090cc61214584929b0a22001c102809b0cae28ea01fc009009202640c9828b007e367c8139034809340b43db84a30f7e3b643268009009215fc04c90a91f5616640498a228093002402e803f8c9a4dd431186fc800b049c004801b004a00543318005000e00fc024812f0cae026c2b5857f0b660bd485487890c9a1e9c0f689828093002432487bf1db21c6c0248485139e144417a828b0c4608144c1404980121edc25180490f7e1dbc73782f4809316644e08093130900fe00380090b82198c2188489059a012409786490f7e1dbc93f81db007e276a024c4890cae026c2b5857f0b66311c4c24005824e002400d8025002a198c34f84ab000642cc1668005245e085c4e7848913b6192c287881503b600fc0978657111e05140449344807f4b2c3db84a30f7e1d9c2e0803f1252261201fc3c10a1e10f2002c009095642cc29f86630d3e007434284d90d1e0224330859d182a4164904839518ee06dc72a826f02a200140ee84890f99006e01281270012005434f86590036001c04886930d1e00fc4ee81d307621984283814905421eb43db872f138100fe00e84bb055a0bec7d285c709a2200200dc127002a0094028803f249e15ac02d924f0c5a1964331869f23ee017c36b811f02a6006c024405f8de2006c0ff40518cb2009409380150cc61a7c028833b09760ab4927856b00b618b4258866f1c960c9c02f81af1516204c0be814a80bf160c0ba88e880b747dc02d87a10f4e1b2c36787ad10ae0df202dc76d12b1014600a8127004a00fe17a80090c462702012c127001200541868015024e009414f803f00120c1432b86630d3e12ac8fb8973053a02b40288f3f02ca08dc4a091e6807f00540938025053e00fc1b3830523ee045413f87f904f100fe94d8304804b06e400ac127011a17d400a8fe1007e15ac1bc83930012009406e889f25061db2012c03f004a0e4c02d803f00120b7a02dc235061e1a6c09b4015802a0232023c37f0225005601f80090cc61a7c8a591f700b640d400d80470612017c00a8685043900568418d9b002a325426f83e304763654261803c80bf00148558d2a80b700940048192809f066412380170389011e81a801b009d009634f8659067600949278915000e00740438fa523ee0852012c4bb067600fc00485f50cc61a7c012917b10ce12b41c9868f008e0c648ca821509c2008441881b511d2160c24081750181011e012917b072612ec25784ad10ce0ab402385a5083e10ac43882850442075405b805a808f12ec012833b0cc60ab419384db0d1e45ec1c985f5090611e406a8203016d009615684bb067600fc32c85f50cc61a7c8fb8025064e1b5c29580fb00e63ee425a8f3b090500968fb8663229612ec2fa831907d2009425a91b70046120c5958478804b086c156833b004a043406185830afe38fa01fc6632296000c8fb84290bea011c02f80751cbe0c6418a867300ee12ac6fe8a15219e09742b181e112e64b4c124868507c6278401f82eb258a23e201fc5f508fe34ec0af8269182634ac1438d510ae600fa03bc003085217d40039083260242cc7da8073001e1ba203ac663085201dc003807501de026a03bd1f70d3e12ac8ec80a325a61a142f940758cc6000c8fb84290bea001c841923f2602))) (q (q (ReplayFast.packedGroup 6 0x72007c07903ae002403d83d700a61734007800900c202b402381931dfd003e029856b001d008600285a708521a84039807900f602f432c8343021e016c31c866505da0744014802107e202dc074847c802f001403d801508521a8403980bd05e200c400b80b30686043c442923f14c2042c099802305fd005e0028015004e014c073802f00f60f5c21480bd002e064c00485610b9a1ab43df871b0d4201cc1a782f100f6033c0ab835706a605f401b8793003b0074021805d00aa464402f4017800a1a8401380bd00e60054029802f00f60f5c21482f10062197c00b80050d4210a405e82f102ae20ca00bc0ad008e47b46dc823f002d00c60138015005e01e4804402f800a10a4350807b017a02a4016814d05e20f3c01181b100f20164059823c804f005403c8005009602bc05e81a1028600042d48230802b001405e80150096009c01d8005015e1444939816101b1009e0028015083e012c057920d004e432c12189a6804f001403d814d027a37e411d834300710056002807b002a02a4016814d027a47247b4802f0076001403d814d079e009c01680a900f2000c2b880951692048c0a3402f800a01e405e81410276180491f800d05e22d24018827a802b014c004802f008a01ac037933f1e0200542b581bd247e2212018c17d02c609c2017c00300750076004806b1e020f040de8d491ac234fc44280bb03060b0c6454015801201ac3fb80ba801f0024069933f00d500260028015027a0224054802f011e007404680db1dde128c3a2801f269620f41968281001e03140188035000a04f432b800910a242246a3401d800a00d43338015005a06f4054802f011e024c00e8101010a194c033401d806a41fc0434015810e0014045832d00da196404480c7005e023c350888b003e0234777873f09463b643a280350cce12ac2dd87f305620acc0498015003a024402b82f7063609040688b26802b001432786670b7602242e5802f011e026c2b5809702660324090810b0a6e390c0fc8015107a0ef40298049001d022e0368089005e022c04680e3010d022e017934b011d01b6063802f011e0214070865100cf0cbc0b48ff6805f024c043808b005e4ae401a402f806a0234043862d010a022c03f90cf00ce014c1bf8d47005e031c355808880cf021c21185111cc600d2030c06700c2460403640a78ac2029a06dc0db0119005e3e983c100a9003e00b800e81d7005c1b440e7802e0e02071c0170fdd038600b81de80af005c02b403b802e00ea06fc017049d037600b82ca81af005c06b40db802e0e5a06ac01713cd034e00b8af880e3005c03840cd802e210a065c017108d031e00b83448187005c52140c1802e2a6a05fc01712e102ee00b89ac816b005c4b140b1802e28aa056c0170735029600b89308147005c4fa40a1802e2092049c017056d023e00b8296811b005c12c408b802e087a044c0170395021e00b81b2810b005c0ac4081802e268a03bc017132501d600b88c280df005c489406d802e293a035c017158901a600b8aa280cf005c4bd4061802e26d202fc0171355017600b8ab680ab005c484404f802e28e2026c0171529011600b8aac8087005c4b6403f813200fc029850d1f1e1edc2518045002e010a022c017013200fc029850d1f1e1f0c3678e0913ce4aa4550403f802e026401f8dfb0f6e128c021d219145500fe00b92a7154100ce94483d507ae432c75c84e4805f1a843348657095625cc0d387290572055200dc02d037a015200ac4ab00fe433c96982370ef611c43e2401182e2059411b400b863e073a003c693000a005c05e904d1c1e2e440058053000e004400d80b5002a30f422b86e702e218aa00ac005002e02d40198f510d0a19e40748a091e3a01ac0d5801503e21684135823310760c840b8804c802b16dc3508325238220c40fc4011800a383c826868502722e341048015002216aa00dc00b000a383c82680bd002e1a1433c86930036104c61e928923924614074819f051a120c069803f0089006e00580051722005c33c8693005e03a400d80c10f461a84022401b80a6010c628837118ae10ec00d91e680873c749628045051a09bc01f402f800a001c005805317221a3c0c28fef0dce00bc0b89274805f09940cb8228800f001404280f91722413400b8015000e3f3c107800c802b02f434786850cf204e40dd802e800f02d4019800704b615c4561400b800a383c8268017009607ac11c81c90286002c2d18b8d1f9e01a40b781d8801700140a181c903d6413470780bd083e088c5c880170d1e19e4349841309e604e40058043016a005412f915a80871a4c002801703d6107c8268e0f017a088c00583250311002e00280af00161a9c1cd863f0de900fe31f8326806b005c171401f8732005e0028126801f072c1418276801b00140938ac28013195c99c4005801a023c002808f0012003c1868301142a0b7a002c099051600141c182f300121fac1d2864b12061d1c36587ad143a141c09f838903021764105400d811e003400b809901b6002404c801f02e6003a00fc09901c1005e9018004801b023c0068017000a0a9c1138098802f023c002800d054e022c00b801f044e04c200fc00502ee25ac0a480db20fa0382006c08f0116003400b800d00c20c3400682e50ca60014151832f07061a7c20f80cd0326) (ReplayFast.packedGroup 4 0x24141822d001e017c316813f1d19003e00280090c9a13bc0de81c3005a0172006c00d008a0034004850b1fe6028c3db8065094600ec05d888b001d003601d8009002a004432c8657002641fc029800d0131004e00280150022195c255800301ba007c00b8013003a14440bd8053006603b4705401d800a12ac0048dc1216607a2009c0050012058c0be817920fa009402981e908ca004a00bc015002219640c98056802b433c03f92b900ad004600280030012004499c885109d613c400a922b01ba007c02b8dc12112095c47781f703d1005600280090a0e14440298fb70f6e1f043e180d509461b343678065070620f406580cd0a4249e4040848709160cc407e888b0161004600286a1001215ac347813d002216c409a80150a22035a00ac0050216111a008c68f24a1003e051806f1dde030a006c06901021fdc0264001801a003c0008010801f433c0074001800a003409581ef000204f40e0919d01560672000c005009600040c481e48023380401d400f800a053c33384ab257237f4700807f09be4b4c0a883e307ce00ac4d38083013a018c008807d01590036006803b219e494495c807f022e015a006c00d000a10a401380e700a6005403d8009005e0f5c00b85a70042003c0ab800301ca029c075923f21061efc281871b02fa)) (q (ReplayFast.packedGroup 3 0x4644037401180123fcc3db84a30f7a1cac3df871b017201ba005c0050006053401680950826413427981390015000601d800d0c5a000403a800d0c5a0004004800f0c96142c41180a5255201dc06f8fc1255e0202000c0050012003c7f987b70946192c04c92191046000444f801901690006002800d0012003c7f987b70946026490c87bd0a160b2400187bf1db2192c01f92a9142a37f470090cf00fe0284029856302d634ec5ff80010e62304c199833500a213ac04f8d5106d610147ef400f80aa01140068011001e010a008c045001a004402f862d007900460068011009e4aa401d4011800a002400d8070801f) (q (ReplayFast.packedGroup 1 0x2428586a10b7a12c432c800300de3a3406080bf0852001c020805a80170034334800f000200ec00580091fe61efc38d80bb00d6004406192a9017e) (ReplayFast.packedGroup 0 0x68669001e000401d800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28790 : (runProg 6 (evenMask 217) (s28790,get4 s28790 0) p28790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h48 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u48 (R u47 (R u15 Z2405 15) 47) 48)
  have u43 := (R u48 (R u47 (R u15 Z2408 15) 47) 48)
  have u39 := (R u48 (R u47 (R u15 Z2410 15) 47) 48)
  have u63 := (R u48 (R u47 (R u15 Z2411 15) 47) 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4330 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5497,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6734,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2881 u64 64)⟩,⟨⟨Z175,Z4693,Z175,Z175⟩,⟨Z1182,(R (R Z5686 u45 45) u63 63),Z1182,Z1182⟩,⟨(R Z2028 u111 111),Z7056,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u124 Z3088 124)⟩,⟨⟨Z436,(R (R (R Z5149 u45 45) u86 86) u106 106),Z436,Z436⟩,⟨Z1368,(R Z6042 u16 16),Z1368,Z1368⟩,⟨(R Z2345 u111 111),Z7334,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3488⟩,⟨⟨(R u78 Z696 78),(R Z5312 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1558 32),Z6374,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u124 Z2697 124),Z7574,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4414,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5534 u39 39) u45 45),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6825,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z249 u14 14),(R Z5061 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R (R (R Z5731 u39 39) u45 45) u63 63),Z1235,Z1235⟩,⟨Z2079,(R Z7133 u30 30),Z2079,Z2079⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z544 u79 79),(R Z5181 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1388,Z6146,Z1388,Z1388⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z7411 u16 16),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3538⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5371 u39 39),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6454 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2738 117),Z7654,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4540 u39 39),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5557 u43 43),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1949,Z6920,Z1949,Z1949⟩,(R u121 Z2942 121)⟩,⟨⟨Z334,(R Z5086 u86 86),Z334,Z334⟩,⟨Z1288,(R (R Z5792 u43 43) u45 45),Z1288,Z1288⟩,⟨Z2150,(R Z7194 u16 16),Z2150,Z2150⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u68 Z589 68),(R Z5225 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1435 124),(R Z6253 u30 30),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2601,(R Z7438 u16 16),Z2601,Z2601⟩,Z3596⟩,⟨⟨Z879,(R Z5420 u39 39),Z879,Z879⟩,⟨Z1729,(R Z6533 u30 30),Z1729,Z1729⟩,⟨(R u53 Z2755 53),(R Z7737 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4614 u43 43),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1162,(R Z5657 u39 39),Z1162,Z1162⟩,⟨Z1972,Z6967,Z1972,Z1972⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z379 68),(R Z5111 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R Z5862 u63 63),Z1330,Z1330⟩,⟨(R Z2237 u111 111),Z7244,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3373⟩,⟨⟨(R u78 Z680 78),(R Z5266 u39 39),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1487,(R Z6322 u16 16),Z1487,Z1487⟩,⟨Z2658,(R Z7464 u16 16),Z2658,Z2658⟩,Z3647⟩,⟨⟨Z940,(R Z5459 u39 39),Z940,Z940⟩,⟨(R (R Z1791 u39 39) u43 43),Z6602,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u53 Z2807 53),Z7833,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4362,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5505 u63 63),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z6764 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2890 128)⟩,⟨⟨(R u65 Z202 65),(R Z4705 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),Z5703,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u48 Z2044 48),(R Z7073 u16 16),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u124 Z3092 124)⟩,⟨⟨Z464,(R (R (R Z5156 u63 63) u86 86) u106 106),Z464,Z464⟩,⟨Z1373,Z6070,Z1373,Z1373⟩,⟨(R u48 Z2359 48),Z7347,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3495⟩,⟨⟨(R u78 Z700 78),(R Z5326 u63 63),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1565 15),Z6394,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u124 Z2706 124),(R Z7588 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4470 u39 39),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R Z5540 u39 39),Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z6861,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z263 78),(R (R Z5065 u45 45) u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1250 57),(R (R Z5752 u39 39) u63 63),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z7141,Z2083,Z2083⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z5188 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,(R Z6174 u16 16),Z1392,Z1392⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7423 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3563⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5378 u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z6462,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2742 117),Z7673,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4552 u39 39) u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5564 u45 45),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,(R Z6934 u16 16),Z1957,Z1957⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z5091 u39 39) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u30 30),(R Z5812 u43 43),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2156,(R Z7200 u16 16),Z2156,Z2156⟩,Z3323⟩,⟨⟨Z599,(R Z5234 u63 63),Z599,Z599⟩,⟨(R Z1469 u30 30),Z6286,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2607,(R (R Z7445 u16 16) u30 30),Z2607,Z2607⟩,Z3616⟩,⟨⟨Z888,Z5427,Z888,Z888⟩,⟨Z1737,(R Z6541 u30 30),Z1737,Z1737⟩,⟨(R u53 Z2759 53),(R Z7759 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4642 u45 45),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1166,(R (R Z5664 u45 45) u106 106),Z1166,Z1166⟩,⟨Z1976,Z6978,Z1976,Z1976⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u1 Z392 1),(R (R Z5128 u86 86) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5915 u30 30),Z1336,Z1336⟩,⟨(R Z2241 u111 111),Z7266,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3382⟩,⟨⟨(R u78 Z684 78),(R Z5273 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1497,(R Z6330 u16 16),Z1497,Z1497⟩,⟨Z2665,(R Z7474 u16 16),Z2665,Z2665⟩,Z3677⟩,⟨⟨Z948,(R (R Z5465 u45 45) u106 106),Z948,Z948⟩,⟨Z1803,Z6622,Z1803,Z1803⟩,(R u117 Z2834 117),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4380 u39 39),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5523 u43 43),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z6782 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2898⟩,⟨⟨(R u65 Z212 65),(R Z4718 u63 63),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1205,(R (R (R Z5709 u39 39) u45 45) u106 106),Z1205,Z1205⟩,⟨Z2059,(R Z7080 u16 16),Z2059,Z2059⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z490 u106 106),(R (R Z5163 u43 43) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1377,(R Z6110 u16 16),Z1377,Z1377⟩,⟨(R u78 Z2383 78),Z7384,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3505⟩,⟨⟨(R u78 Z704 78),Z5338,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1594,(R Z6410 u30 30),Z1594,Z1594⟩,⟨(R u53 Z2721 53),Z7641,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4498,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5545 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R Z6902 u16 16),Z1924,Z1924⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z304 u39 39),(R Z5073 u86 86),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1270 121),(R (R Z5764 u45 45) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z7178 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u4 Z566 4),(R Z5207 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1400 32),Z6202,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7427 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3581⟩,⟨⟨(R u65 Z843 65),(R Z5395 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),(R Z7691 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4567 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,Z5577,Z1135,Z1135⟩,⟨Z1964,(R Z6938 u16 16),Z1964,Z1964⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z365 68),(R Z5096 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1317,(R Z5830 u45 45),Z1317,Z1317⟩,⟨Z2217,Z7220,Z2217,Z2217⟩,Z3341⟩,⟨⟨(R u78 Z632 78),(R Z5250 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z6306 u16 16),Z1474,Z1474⟩,⟨Z2613,(R (R Z7451 u16 16) u30 30),Z2613,Z2613⟩,Z3632⟩,⟨⟨(R Z913 u86 86),(R Z5444 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1761,(R Z6550 u30 30),Z1761,Z1761⟩,⟨(R u53 Z2763 53),Z7787,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4158 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4648 u45 45) u63 63),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,(R Z5670 u106 106),Z1174,Z1174⟩,⟨Z2010,(R Z6995 u30 30),Z2010,Z2010⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z418 65),(R Z5136 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5974,Z1340,Z1340⟩,⟨(R u124 Z2278 124),(R Z7296 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3418⟩,⟨⟨(R u78 Z688 78),(R (R Z5284 u43 43) u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1533,(R Z6342 u16 16),Z1533,Z1533⟩,⟨Z2670,(R Z7484 u16 16),Z2670,Z2670⟩,Z3725⟩,⟨⟨Z958,(R Z5476 u43 43),Z958,Z958⟩,⟨Z1815,Z6658,Z1815,Z1815⟩,(R u117 Z2844 117),(R Z4252 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4398,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5530,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z6789 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z219 65),(R Z4731 u63 63),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5723 u39 39) u43 43),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2068,(R Z7128 u30 30),Z2068,Z2068⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z535,(R (R Z5168 u45 45) u86 86),Z535,Z535⟩,⟨Z1384,Z6122,Z1384,Z1384⟩,⟨(R u48 (R u47 Z2455 47) 48),(R (R Z7401 u16 16) u30 30),(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,Z3530⟩,⟨⟨(R u15 Z719 15),(R Z5354 u43 43),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6430,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7646 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4521 u39 39) u45 45),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5550 u63 63) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z6911,Z1939,Z1939⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z329 u79 79),(R (R Z5079 u43 43) u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1277 121),(R (R Z5782 u63 63) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,(R Z7190 u16 16),Z2140,Z2140⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z581 68),(R Z5213 u43 43),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1423,Z6226,Z1423,Z1423⟩,⟨Z2582,(R Z7432 u16 16),Z2582,Z2582⟩,Z3587⟩,⟨⟨(R u65 Z854 65),Z5413,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2751 117),(R Z7733 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4586 u63 63) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1157,(R Z5583 u63 63),Z1157,Z1157⟩,⟨Z1968,(R Z6944 u16 16),Z1968,Z1968⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u68 Z372 68),(R (R Z5104 u39 39) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R (R Z5837 u45 45) u63 63),Z1325,Z1325⟩,⟨Z2225,Z7233,Z2225,Z2225⟩,Z3355⟩,⟨⟨Z644,(R (R Z5260 u39 39) u45 45),Z644,Z644⟩,⟨Z1479,(R (R Z6312 u16 16) u30 30),Z1479,Z1479⟩,⟨Z2639,(R Z7459 u16 16),Z2639,Z2639⟩,Z3639⟩,⟨⟨Z917,(R Z5453 u63 63),Z917,Z917⟩,⟨Z1765,(R Z6562 u30 30),Z1765,Z1765⟩,⟨(R u117 Z2785 117),Z7806,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4175 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4686,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R Z5676 u43 43),Z1178,Z1178⟩,⟨(R Z2024 u111 111),Z7025,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5142 u39 39) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z5998,Z1347,Z1347⟩,⟨Z2330,(R Z7301 u16 16),Z2330,Z2330⟩,Z3427⟩,⟨⟨(R u78 Z692 78),Z5298,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨(R Z2691 u60 60),(R Z7529 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3756⟩,⟨⟨Z967,(R Z5484 u45 45),Z967,Z967⟩,⟨(R u4 Z1827 4),Z6694,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2848 117),(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4338 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z976 4),(R Z5498 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z6740,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z176 1),Z4694,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1184 32),Z5696,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2029 u111 111),(R Z7070 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z440,(R (R Z5151 u86 86) u106 106),Z440,Z440⟩,⟨Z1369,Z6050,Z1369,Z1369⟩,⟨Z2346,Z7337,Z2346,Z2346⟩,Z3489⟩,⟨⟨(R u78 Z697 78),Z5313,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6378,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u124 Z2700 124),Z7576,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4418 u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5536 u39 39),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),(R Z6839 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z250 u14 14),(R (R Z5062 u39 39) u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5742 u39 39) u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u112 112),(R Z7135 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z5182 u63 63) u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1389,Z6150,Z1389,Z1389⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7412 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5372 u39 39) u63 63),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6455 u30 30),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2739 117),Z7656,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4549 u39 39) u63 63),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5558 u43 43) u63 63),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1950,Z6923,Z1950,Z1950⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z5087 u63 63) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R (R (R Z5795 u43 43) u45 45) u63 63),Z1302,Z1302⟩,⟨Z2151,(R Z7196 u16 16),Z2151,Z2151⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z590 68),Z5230,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1436 124),Z6262,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2602,(R Z7439 u16 16),Z2602,Z2602⟩,Z3613⟩,⟨⟨Z882,(R Z5422 u43 43),Z882,Z882⟩,⟨Z1734,(R Z6534 u30 30),Z1734,Z1734⟩,⟨(R u53 Z2756 53),(R Z7739 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4618 u43 43) u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,(R Z5661 u39 39),Z1163,Z1163⟩,⟨Z1973,(R Z6972 u30 30),Z1973,Z1973⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z384,(R Z5113 u86 86),Z384,Z384⟩,⟨Z1331,(R Z5868 u63 63),Z1331,Z1331⟩,⟨(R Z2238 u111 111),(R Z7248 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3375⟩,⟨⟨(R u78 Z681 78),(R (R Z5267 u39 39) u63 63),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1490,(R Z6324 u16 16),Z1490,Z1490⟩,⟨Z2660,(R Z7466 u16 16),Z2660,Z2660⟩,Z3649⟩,⟨⟨Z941,(R Z5460 u39 39),Z941,Z941⟩,⟨Z1796,Z6606,Z1796,Z1796⟩,⟨(R u53 Z2810 53),Z7835,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4366 u63 63),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z5508 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z6779 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u65 Z206 65),(R Z4706 u63 63),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),(R Z5704 u63 63),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 Z2045 48),(R Z7074 u16 16),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5157 u43 43) u45 45) u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1374,Z6078,Z1374,Z1374⟩,⟨(R u48 Z2360 48),(R Z7353 u30 30),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3496⟩,⟨⟨(R u78 Z701 78),Z5328,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u15 Z1567 15),Z6402,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u124 Z2709 124),(R Z7595 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5541 u39 39) u63 63),Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R Z6886 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z269 78),(R Z5067 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1253 57),(R (R Z5757 u43 43) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),Z7159,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5189 u63 63) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,(R Z6176 u16 16),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7424 u16 16) u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3566⟩,⟨⟨Z811,(R (R Z5381 u63 63) u106 106),Z811,Z811⟩,⟨Z1659,Z6470,Z1659,Z1659⟩,⟨(R u117 Z2743 117),Z7674,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4554 u43 43) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1102 u30 30),(R (R Z5565 u45 45) u63 63),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1959,(R Z6935 u16 16),Z1959,Z1959⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5092 u86 86) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1314 u30 30),(R (R Z5813 u43 43) u63 63),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2157,Z7209,Z2157,Z2157⟩,Z3331⟩,⟨⟨(R u15 Z613 15),(R Z5247 u39 39),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1470 u30 30),(R Z6294 u16 16),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2608,(R (R Z7447 u16 16) u30 30),Z2608,Z2608⟩,Z3617⟩,⟨⟨Z890,Z5429,Z890,Z890⟩,⟨Z1744,(R Z6545 u30 30),Z1744,Z1744⟩,⟨(R u53 Z2760 53),Z7771,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4645 u45 45) u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1167,(R Z5666 u106 106),Z1167,Z1167⟩,⟨Z2004,Z6986,Z2004,Z2004⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5129 u43 43) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5935,Z1337,Z1337⟩,⟨Z2242,Z7279,Z2242,Z2242⟩,Z3412⟩,⟨⟨(R u78 Z685 78),(R Z5275 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1498,(R Z6332 u16 16),Z1498,Z1498⟩,⟨Z2666,(R Z7475 u16 16),Z2666,Z2666⟩,Z3691⟩,⟨⟨Z950,(R Z5469 u106 106),Z950,Z950⟩,⟨Z1808,Z6630,Z1808,Z1808⟩,(R u117 Z2835 117),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4382 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z5524 u45 45),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R (R Z6783 u16 16) u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z213 65),(R Z4720 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1215,(R (R Z5715 u39 39) u106 106),Z1215,Z1215⟩,⟨Z2060,Z7091,Z2060,Z2060⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z493,(R (R (R Z5164 u43 43) u63 63) u86 86),Z493,Z493⟩,⟨Z1378,(R Z6112 u16 16),Z1378,Z1378⟩,⟨(R u78 Z2384 78),Z7386,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3506⟩,⟨⟨(R u15 Z716 15),(R Z5339 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1597,Z6414,Z1597,Z1597⟩,⟨(R u53 Z2724 53),(R Z7643 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4506,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5546 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,Z6904,Z1933,Z1933⟩,(R u121 Z2935 121)⟩,⟨⟨Z317,(R Z5076 u86 86),Z317,Z317⟩,⟨(R u121 Z1271 121),(R (R Z5766 u45 45) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z7179,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u68 Z574 68),Z5208,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1405 32),Z6206,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2560,(R Z7428 u16 16),Z2560,Z2560⟩,Z3582⟩,⟨⟨(R u65 Z845 65),(R (R Z5396 u45 45) u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6493 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2748 117),(R Z7695 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4569 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,Z5579,Z1137,Z1137⟩,⟨Z1965,(R Z6940 u16 16),Z1965,Z1965⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z366 68),(R Z5100 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5831 u45 45) u63 63),Z1319,Z1319⟩,⟨Z2219,(R Z7228 u30 30),Z2219,Z2219⟩,Z3351⟩,⟨⟨(R u78 Z633 78),Z5254,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1475,(R Z6308 u16 16),Z1475,Z1475⟩,⟨Z2623,(R Z7455 u16 16),Z2623,Z2623⟩,Z3633⟩,⟨⟨Z914,(R Z5445 u43 43),Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z6553 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2780 117),Z7797,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4673,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1175,(R (R Z5671 u63 63) u106 106),Z1175,Z1175⟩,⟨Z2013,Z7003,Z2013,Z2013⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5137 u63 63) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7297 u16 16) u30 30),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3420⟩,⟨⟨(R u78 Z689 78),(R Z5288 u45 45),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1536 78),(R Z6344 u16 16),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2672,(R Z7502 u30 30),Z2672,Z2672⟩,Z3726⟩,⟨⟨Z961,(R Z5477 u43 43),Z961,Z961⟩,⟨Z1818,Z6666,Z1818,Z1818⟩,(R u117 Z2845 117),(R Z4270 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4402,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z5531 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z6819 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2904⟩,⟨⟨Z225,(R Z4732 u63 63),Z225,Z225⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5724 u39 39) u43 43) u63 63),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2072,(R Z7129 u30 30),Z2072,Z2072⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z540 u79 79),(R (R Z5170 u45 45) u86 86),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1385,(R Z6129 u30 30),Z1385,Z1385⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z7402 u16 16),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,Z3531⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5362 u63 63),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6434,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7647 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4524 u39 39) u45 45),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5553 u43 43),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z6913,Z1942,Z1942⟩,(R u121 Z2939 121)⟩,⟨⟨Z330,(R (R Z5080 u45 45) u86 86),Z330,Z330⟩,⟨(R u121 Z1279 121),(R Z5784 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z7191 u16 16),Z2145,Z2145⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z583 68),Z5218,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1424 124),(R Z6234 u16 16),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2585,(R (R Z7434 u16 16) u30 30),Z2585,Z2585⟩,Z3589⟩,⟨⟨Z859,(R Z5414 u63 63),Z859,Z859⟩,⟨Z1706,Z6510,Z1706,Z1706⟩,⟨(R u117 Z2752 117),(R Z7734 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4587 u63 63) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1158,(R Z5586 u63 63),Z1158,Z1158⟩,⟨Z1969,(R Z6949 u30 30),Z1969,Z1969⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5106 u43 43) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,(R Z5856 u63 63),Z1326,Z1326⟩,⟨Z2230,Z7234,Z2230,Z2230⟩,Z3357⟩,⟨⟨Z645,(R Z5262 u39 39),Z645,Z645⟩,⟨Z1481,(R Z6314 u16 16),Z1481,Z1481⟩,⟨Z2647,(R Z7461 u16 16),Z2647,Z2647⟩,Z3641⟩,⟨⟨Z926,(R (R Z5454 u39 39) u106 106),Z926,Z926⟩,⟨(R (R Z1787 u39 39) u43 43),Z6570,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u117 Z2787 117),Z7810,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4690 u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,(R Z5678 u43 43),Z1179,Z1179⟩,⟨(R Z2025 u111 111),(R Z7038 u16 16),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5144 u39 39) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z6006,Z1349,Z1349⟩,⟨Z2339,(R Z7303 u16 16),Z2339,Z2339⟩,Z3441⟩,⟨⟨(R u78 Z693 78),(R Z5302 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1554 32),(R Z6361 u30 30),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2692 u60 60),Z7557,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3759⟩,⟨⟨Z968,(R Z5486 u45 45),Z968,Z968⟩,⟨(R u4 Z1828 4),(R Z6716 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2859,(R Z4278 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z5502 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z6749 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z180 1),Z4701,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R Z5697 u63 63),Z1186,Z1186⟩,⟨Z2030,(R Z7071 u16 16),Z2030,Z2030⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z461 u14 14),(R (R Z5153 u86 86) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,(R Z6061 u30 30),Z1370,Z1370⟩,⟨(R Z2347 u111 111),Z7338,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3491⟩,⟨⟨(R u78 Z698 78),(R Z5316 u39 39),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6382,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u124 Z2701 124),(R Z7578 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4419 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5537 u39 39),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2928 57)⟩,⟨⟨Z251,(R (R Z5063 u86 86) u106 106),Z251,Z251⟩,⟨(R u57 Z1242 57),(R Z5748 u39 39),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u112 112),Z7137,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3158⟩,⟨⟨Z546,(R Z5185 u86 86),Z546,Z546⟩,⟨Z1390,Z6154,Z1390,Z1390⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7417 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3546⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5374 u45 45) u106 106),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6456 u30 30),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u117 Z2740 117),Z7661,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4550 u39 39) u63 63),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R Z5561 u45 45),Z1099,Z1099⟩,⟨Z1952,Z6928,Z1952,Z1952⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z340 4),(R Z5088 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u30 30),(R (R Z5806 u43 43) u63 63),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2152,(R Z7197 u16 16),Z2152,Z2152⟩,Z3317⟩,⟨⟨(R u68 Z592 68),Z5231,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z6274,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2605,(R Z7442 u16 16),Z2605,Z2605⟩,Z3614⟩,⟨⟨Z885,(R Z5423 u45 45),Z885,Z885⟩,⟨Z1735,(R Z6537 u30 30),Z1735,Z1735⟩,⟨(R u53 Z2757 53),(R Z7743 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4620 u43 43) u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1164,(R (R Z5662 u39 39) u63 63),Z1164,Z1164⟩,⟨Z1974,Z6973,Z1974,Z1974⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z387,(R (R Z5114 u63 63) u86 86),Z387,Z387⟩,⟨Z1334,(R Z5871 u63 63),Z1334,Z1334⟩,⟨Z2239,(R Z7251 u30 30),Z2239,Z2239⟩,Z3376⟩,⟨⟨(R u78 Z682 78),(R (R Z5269 u45 45) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1495,(R Z6326 u16 16),Z1495,Z1495⟩,⟨Z2661,(R Z7468 u16 16),Z2661,Z2661⟩,Z3651⟩,⟨⟨Z943,(R Z5462 u39 39),Z943,Z943⟩,⟨Z1797,Z6610,Z1797,Z1797⟩,(R u53 Z2819 53),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4368 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z5521 u39 39),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z6780 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z207 65),(R Z4708 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R Z5707 u63 63),Z1198,Z1198⟩,⟨(R Z2053 u39 39),(R Z7076 u16 16),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u78 Z472 78),(R (R Z5159 u43 43) u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1375,Z6094,Z1375,Z1375⟩,⟨(R u48 Z2362 48),(R Z7356 u30 30),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498⟩,⟨⟨(R u78 Z702 78),(R Z5329 u39 39),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1590,Z6406,Z1590,Z1590⟩,⟨(R u124 Z2710 124),Z7601,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R Z4480 u43 43),Z35,Z35⟩,⟨(R u53 Z1027 53),(R (R Z5542 u43 43) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z6889,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z277 u86 86),(R Z5071 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1265 121),(R (R (R Z5760 u43 43) u63 63) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z7173 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u4 Z560 4),(R (R Z5192 u63 63) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z6193 u30 30),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7425 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R (R Z5389 u43 43) u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2744 117),Z7678,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4558 u45 45) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5575,Z1129,Z1129⟩,⟨Z1961,(R (R Z6936 u16 16) u30 30),Z1961,Z1961⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5093 u43 43) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R (R Z5816 u43 43) u63 63),Z1315,Z1315⟩,⟨Z2159,Z7215,Z2159,Z2159⟩,Z3337⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R Z5248 u106 106),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨(R Z1471 u30 30),(R Z6298 u16 16),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2610,(R (R Z7448 u16 16) u30 30),Z2610,Z2610⟩,Z3619⟩,⟨⟨Z899,(R Z5430 u63 63),Z899,Z899⟩,⟨Z1750,(R Z6546 u30 30),Z1750,Z1750⟩,⟨(R u53 Z2761 53),Z7772,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4144 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4646 u45 45) u63 63),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R Z5667 u106 106),Z1169,Z1169⟩,⟨Z2007,Z6988,Z2007,Z2007⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z404 1),(R (R Z5130 u45 45) u86 86),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,(R Z5970 u16 16),Z1338,Z1338⟩,⟨(R (R Z2266 u43 43) u60 60),Z7281,(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,Z3413⟩,⟨⟨(R u78 Z686 78),(R (R Z5276 u63 63) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R Z6334 u16 16),Z1499,Z1499⟩,⟨Z2667,(R Z7477 u16 16),Z2667,Z2667⟩,Z3696⟩,⟨⟨Z954,(R Z5471 u106 106),Z954,Z954⟩,⟨Z1813,Z6646,Z1813,Z1813⟩,(R u117 Z2836 117),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4386 u43 43),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5527,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z6785 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z214 65),(R Z4729 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1218,(R (R (R Z5716 u39 39) u63 63) u106 106),Z1218,Z1218⟩,⟨Z2062,(R Z7108 u30 30),Z2062,Z2062⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z517 u43 43),(R (R Z5166 u45 45) u86 86),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1379,Z6114,Z1379,Z1379⟩,⟨(R u78 Z2394 78),Z7393,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3527⟩,⟨⟨(R u15 Z717 15),(R Z5352 u39 39),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6418,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u53 Z2725 53),(R Z7644 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4510 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5547 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,(R u121 Z2936 121)⟩,⟨⟨Z323,(R (R Z5077 u39 39) u86 86),Z323,Z323⟩,⟨(R u121 Z1274 121),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u106 106),Z7184,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3209⟩,⟨⟨(R u68 Z577 68),Z5210,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1406 32),Z6210,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2576,(R Z7429 u16 16),Z2576,Z2576⟩,Z3585⟩,⟨⟨(R u65 Z849 65),(R Z5407 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z6494 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2749 117),Z7699,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4574 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z5580 u63 63),Z1146,Z1146⟩,⟨Z1966,(R Z6941 u16 16),Z1966,Z1966⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u68 Z367 68),(R (R Z5101 u63 63) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,(R Z5833 u45 45),Z1320,Z1320⟩,⟨Z2223,Z7229,Z2223,Z2223⟩,Z3352⟩,⟨⟨(R u78 Z634 78),Z5256,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,(R (R Z6309 u16 16) u30 30),Z1476,Z1476⟩,⟨Z2634,(R Z7456 u16 16),Z2634,Z2634⟩,Z3635⟩,⟨⟨(R Z915 u86 86),Z5448,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1763 u106 106),(R Z6554 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2782 117),Z7803,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4674,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,(R (R Z5672 u43 43) u45 45),Z1176,Z1176⟩,⟨Z2016,Z7005,Z2016,Z2016⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5139 u39 39) u43 43) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,(R Z5989 u30 30),Z1344,Z1344⟩,⟨Z2326,(R Z7298 u16 16),Z2326,Z2326⟩,Z3422⟩,⟨⟨(R u78 Z690 78),(R Z5290 u45 45),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),Z6350,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2678,(R Z7522 u30 30),Z2678,Z2678⟩,Z3729⟩,⟨⟨Z964,(R (R Z5480 u43 43) u63 63),Z964,Z964⟩,⟨(R u4 Z1822 4),Z6674,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2846 117),(R Z4272 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4406,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z5532 u39 39) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6821,Z1871,Z1871⟩,(R u128 Z2905 128)⟩,⟨⟨Z228,(R Z5057 u86 86),Z228,Z228⟩,⟨(R Z1233 u96 96),(R (R Z5728 u39 39) u45 45),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2077 u112 112),(R Z7131 u30 30),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5171 u45 45) u63 63) u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1386,(R Z6130 u30 30),Z1386,Z1386⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z7403 u16 16),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3534⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5368 u39 39),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6442,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7648 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4533 u39 39),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5554 u43 43),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1945,Z6915,Z1945,Z1945⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z332 u79 79),(R Z5082 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5785 u63 63) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,(R (R Z7192 u16 16) u30 30),Z2147,Z2147⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u68 Z586 68),(R Z5221 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1429 124),(R Z6236 u16 16),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2599,(R Z7435 u16 16),Z2599,Z2599⟩,Z3591⟩,⟨⟨Z864,(R Z5417 u63 63),Z864,Z864⟩,⟨Z1712,Z6518,Z1712,Z1712⟩,⟨Z2753,(R Z7735 u30 30),Z2753,Z2753⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4588 u63 63) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1160,(R (R Z5653 u39 39) u106 106),Z1160,Z1160⟩,⟨Z1970,(R Z6961 u30 30),Z1970,Z1970⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z5107 u45 45) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,Z5858,Z1328,Z1328⟩,⟨Z2235,(R Z7238 u30 30),Z2235,Z2235⟩,Z3359⟩,⟨⟨(R Z651 u79 79),(R Z5263 u39 39),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1484,(R Z6318 u16 16),Z1484,Z1484⟩,⟨Z2648,(R Z7462 u16 16),Z2648,Z2648⟩,Z3642⟩,⟨⟨Z935,(R (R Z5456 u39 39) u45 45),Z935,Z935⟩,⟨(R Z1789 u43 43),Z6578,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2805 u86 86),Z7818,(R Z2805 u86 86),(R Z2805 u86 86)⟩,(R (R Z4186 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4691 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,(R (R Z5679 u43 43) u63 63),Z1180,Z1180⟩,⟨Z2026,Z7041,Z2026,Z2026⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5147 u39 39) u63 63) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1351,Z6014,Z1351,Z1351⟩,⟨(R Z2342 u111 111),(R Z7305 u16 16),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3460⟩,⟨⟨(R u78 Z694 78),Z5308,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1555 32),(R Z6362 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2693,Z7567,Z2693,Z2693⟩,Z3762⟩,⟨⟨Z969,(R (R Z5487 u45 45) u63 63),Z969,Z969⟩,⟨(R u4 Z1831 4),(R Z6721 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2878,(R Z4282 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4354,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z5504,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6752,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z186 1),Z4702,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1191 32),(R Z5701 u63 63),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 Z2041 48),(R (R Z7072 u16 16) u30 30),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z462 u14 14),(R (R Z5155 u86 86) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1372,Z6066,Z1372,Z1372⟩,⟨Z2348,Z7339,Z2348,Z2348⟩,Z3493⟩,⟨⟨(R u78 Z699 78),Z5325,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,Z6386,Z1564,Z1564⟩,⟨(R u124 Z2703 124),Z7586,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4420 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z5538 u39 39),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6857,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z254 u14 14),(R (R Z5064 u43 43) u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),(R (R Z5749 u39 39) u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u112 112),Z7140,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z5186 u63 63) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1391,Z6162,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7421 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R Z5376 u106 106),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6458,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u117 Z2741 117),Z7663,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4551 u39 39) u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5562 u45 45),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R Z6932 u16 16),Z1954,Z1954⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z341 4),(R Z5090 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1311 u30 30),(R (R Z5810 u43 43) u63 63),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2154,(R Z7198 u16 16),Z2154,Z2154⟩,Z3319⟩,⟨⟨Z595,Z5233,Z595,Z595⟩,⟨Z1447,Z6278,Z1447,Z1447⟩,⟨Z2606,(R (R Z7444 u16 16) u30 30),Z2606,Z2606⟩,Z3615⟩,⟨⟨Z887,Z5425,Z887,Z887⟩,⟨Z1736,(R Z6538 u30 30),Z1736,Z1736⟩,⟨(R u53 Z2758 53),(R Z7744 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3959⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4629 u45 45),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R (R Z5663 u43 43) u106 106),Z1165,Z1165⟩,⟨Z1975,Z6976,Z1975,Z1975⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z5127 u39 39) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5914 u30 30),Z1335,Z1335⟩,⟨(R Z2240 u111 111),(R Z7253 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3380⟩,⟨⟨(R u78 Z683 78),(R Z5271 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1496,(R Z6328 u16 16),Z1496,Z1496⟩,⟨Z2663,(R Z7472 u16 16),Z2663,Z2663⟩,Z3675⟩,⟨⟨Z944,(R (R Z5463 u39 39) u63 63),Z944,Z944⟩,⟨Z1802,Z6614,Z1802,Z1802⟩,(R u117 Z2833 117),Z4233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5522 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z6781 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z208 65),Z4714,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),(R (R (R Z5708 u39 39) u43 43) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2057,(R Z7077 u16 16),Z2057,Z2057⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u78 Z478 78),(R (R Z5161 u43 43) u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1376,Z6106,Z1376,Z1376⟩,⟨Z2365,Z7364,Z2365,Z2365⟩,Z3500⟩,⟨⟨(R u78 Z703 78),(R Z5330 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1592,(R Z6409 u30 30),Z1592,Z1592⟩,⟨Z2715,(R Z7633 u30 30),Z2715,Z2715⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4493,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5543 u45 45) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6901,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2933 121)⟩,⟨⟨Z281,(R (R Z5072 u63 63) u86 86),Z281,Z281⟩,⟨(R u121 Z1268 121),(R (R Z5763 u45 45) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z7176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u4 Z561 4),Z5204,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z6194 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7426 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3570⟩,⟨⟨(R u65 Z840 65),(R Z5393 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6478,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),(R Z7688 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4566 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,(R Z5576 u63 63),Z1134,Z1134⟩,⟨Z1963,(R Z6937 u16 16),Z1963,Z1963⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5094 u45 45) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R (R Z5827 u45 45) u63 63),Z1316,Z1316⟩,⟨Z2161,(R Z7217 u30 30),Z2161,Z2161⟩,Z3339⟩,⟨⟨(R u78 Z631 78),(R Z5249 u43 43),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1472 u30 30),(R Z6302 u16 16),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2611,(R (R Z7449 u16 16) u30 30),Z2611,Z2611⟩,Z3620⟩,⟨⟨(R Z911 u86 86),(R Z5443 u39 39),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1760 u106 106),(R Z6549 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2762 53),Z7783,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4154 u43 43) u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4647 u45 45) u63 63),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R Z5668 u106 106),Z1172,Z1172⟩,⟨Z2009,(R Z6992 u30 30),Z2009,Z2009⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z415 65),(R Z5134 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5972 u16 16),Z1339,Z1339⟩,⟨(R u124 Z2276 124),(R Z7295 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3417⟩,⟨⟨(R u78 Z687 78),(R Z5281 u43 43),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1532 78),(R Z6336 u16 16),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2669,(R Z7479 u16 16),Z2669,Z2669⟩,Z3710⟩,⟨⟨Z956,(R (R Z5472 u63 63) u106 106),Z956,Z956⟩,⟨Z1814,Z6654,Z1814,Z1814⟩,(R u117 Z2843 117),(R Z4250 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4390 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z5528,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z6787 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u128 Z2902 128)⟩,⟨⟨(R u65 Z218 65),(R Z4730 u63 63),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5721 u39 39) u43 43),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2066,Z7114,Z2066,Z2066⟩,(R u124 Z3102 124)⟩,⟨⟨Z529,(R (R Z5167 u45 45) u86 86),Z529,Z529⟩,⟨Z1381,Z6118,Z1381,Z1381⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7399 u16 16),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3528⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5353 u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1601 u96 96),Z6426,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2728 53),(R Z7645 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4520 u39 39) u43 43),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5549 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6908,Z1937,Z1937⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z328 u79 79),(R (R Z5078 u86 86) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z5778 u63 63) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R Z7189 u16 16),Z2138,Z2138⟩,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z580 68),(R Z5211 u39 39),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u60 60),Z6218,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2581,(R Z7430 u16 16),Z2581,Z2581⟩,Z3586⟩,⟨⟨(R u65 Z851 65),(R Z5411 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2750 117),Z7719,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4582 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5582,Z1151,Z1151⟩,⟨Z1967,(R Z6942 u16 16),Z1967,Z1967⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z371 68),(R Z5103 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R (R Z5834 u45 45) u63 63),Z1322,Z1322⟩,⟨Z2224,Z7232,Z2224,Z2224⟩,Z3353⟩,⟨⟨(R u78 Z635 78),(R Z5257 u63 63),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1478,(R (R Z6310 u16 16) u30 30),Z1478,Z1478⟩,⟨Z2635,(R Z7457 u16 16),Z2635,Z2635⟩,Z3637⟩,⟨⟨(R Z916 u86 86),Z5452,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1764 u106 106),(R Z6561 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2784 117),Z7804,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4678,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,(R Z5674 u43 43),Z1177,Z1177⟩,⟨Z2022,Z7010,Z2022,Z2022⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5140 u39 39) u45 45) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R Z5990 u30 30),Z1346,Z1346⟩,⟨Z2328,(R Z7299 u16 16),Z2328,Z2328⟩,Z3424⟩,⟨⟨(R u78 Z691 78),(R (R Z5291 u45 45) u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6354,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2690 u60 60),(R Z7525 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3732⟩,⟨⟨Z966,(R Z5482 u45 45),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6682,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2847 117),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4408,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5533 u39 39) u43 43),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z6823,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2908⟩,⟨⟨Z244,(R Z5059 u86 86),Z244,Z244⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5730 u39 39) u45 45),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2078 u112 112),(R Z7132 u30 30),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z543,(R Z5179 u86 86),Z543,Z543⟩,⟨Z1387,Z6138,Z1387,Z1387⟩,⟨(R u48 Z2465 48),(R Z7405 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3536⟩,⟨⟨(R u15 Z722 15),(R Z5369 u39 39),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1611 32),(R Z6453 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2737 117),(R Z7650 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4538 u39 39),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z5555 u43 43),Z1088,Z1088⟩,⟨Z1946,(R Z6917 u16 16),Z1946,Z1946⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z333 u79 79),(R Z5084 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1282,(R (R Z5788 u63 63) u106 106),Z1282,Z1282⟩,⟨Z2149,(R Z7193 u16 16),Z2149,Z2149⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u68 Z587 68),(R Z5224 u39 39),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1430 124),Z6238,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2600,(R Z7436 u16 16),Z2600,Z2600⟩,Z3594⟩,⟨⟨Z869,Z5419,Z869,Z869⟩,⟨Z1720,Z6526,Z1720,Z1720⟩,⟨(R u53 Z2754 53),(R Z7736 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4606 u43 43),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R (R Z5654 u39 39) u43 43),Z1161,Z1161⟩,⟨Z1971,Z6964,Z1971,Z1971⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z378 68),(R Z5109 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R Z5859 u63 63),Z1329,Z1329⟩,⟨(R Z2236 u111 111),Z7242,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3372⟩,⟨⟨(R u78 Z679 78),(R Z5264 u39 39),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1485,(R Z6320 u16 16),Z1485,Z1485⟩,⟨Z2649,(R Z7463 u16 16),Z2649,Z2649⟩,Z3644⟩,⟨⟨Z938,(R Z5458 u39 39),Z938,Z938⟩,⟨(R (R Z1790 u39 39) u43 43),Z6594,(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,⟨Z2806,Z7819,Z2806,Z2806⟩,(R (R Z4188 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4692 u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,(R Z5685 u45 45),Z1181,Z1181⟩,⟨(R Z2027 u111 111),Z7044,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5148 u43 43) u86 86) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6022,Z1358,Z1358⟩,⟨(R Z2344 u111 111),(R Z7333 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3462⟩,⟨⟨(R u78 Z695 78),(R Z5309 u63 63),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6370,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u124 Z2694 124),(R Z7568 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3763⟩,⟨⟨Z970,Z5495,Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z6733 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2880 u64 64),(R Z4310 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28790 ok28790)
