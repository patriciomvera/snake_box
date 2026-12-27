import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s23940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964972961844) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 131953878499386) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040730767) (lf 7231799293808627335180) (lf 16040730767) (lf 16040730767)) (lf 2089199)) (node (node (lf 1646761) (lf 1035951066443415559) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 15436021862) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 8191183109130111352846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1040507)) (node (node (lf 12013756563) (lf 1144008871808794668) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 124804099702798) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479638) (lf 972859988790181910) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227943)) (node (node (lf 120957017735308) (lf 131953475846196) (lf 120957017735308) (lf 120957017735308)) (node (lf 1646665) (lf 1130525562998865952) (lf 1646665) (lf 1646665)) (node (lf 7584145509) (lf 8191327234213792120864) (lf 7584145509) (lf 7584145509)) (lf 3408241))) (node (node (node (lf 1597575) (lf 1035930177937129530) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 9372026955618059157562) (lf 12416524453) (lf 12416524453)) (node (lf 12396716473473078755400) (lf 8191147079233580695564) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 974931)) (node (node (lf 42334217707533) (lf 1135033558995271782) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 8486529212276024311894) (lf 11879702673) (lf 11879702673)) (node (lf 52233044189211) (lf 7969714097152671875092) (lf 52233044189211) (lf 52233044189211)) (lf 14093884496544902529118)) (node (node (lf 117657878806662) (lf 8412553062806469427246) (lf 117657878806662) (lf 117657878806662)) (node (lf 483375) (lf 1022431474555158548) (lf 483375) (lf 483375)) (node (lf 15101321437) (lf 720660606801412122) (lf 15101321437) (lf 15101321437)) (lf 3506491)) (node (node (lf 6375563279) (lf 1035926878395613236) (lf 6375563279) (lf 6375563279)) (node (lf 14564335817) (lf 1022431475763118118) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 6789194543922755797030) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473789))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8855464088253328293964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8855446076609772716176) (lf 675618013457858574) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859763)) (node (node (lf 1140973581) (lf 8486313016404165951532) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9298194966416557129828) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 7305604289999667413014) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 12416393365) (lf 963865985822670894) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 972859989528608790) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 7231862355198526914592) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293511)) (node (node (lf 12013838499) (lf 14630469686) (lf 12013838499) (lf 12013838499)) (node (lf 51132727140365) (lf 1022438074040942648) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 936849882932019256) (lf 1941613) (lf 1941613)) (lf 1080958476085460999))) (node (node (node (lf 598033) (lf 17046683655) (lf 598033) (lf 598033)) (node (lf 792728653582860428) (lf 131956025983066) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 7305631307199385174030) (lf 52232641372183) (lf 52232641372183)) (lf 8121147495)) (node (node (lf 14026940557) (lf 119858310889516) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296204436) (lf 1022418279878557708) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510338139) (lf 738672806287671318) (lf 6510338139) (lf 6510338139)) (lf 3277077)) (node (node (lf 14698111115) (lf 981883680853508148) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 1022438072027676698) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 882793492458733600) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 1144034160575987766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 1022439174492110918) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 8191345268403510935620) (lf 16980484301) (lf 16980484301)) (lf 98965106638900)))) (node (node (node (node (lf 155659) (lf 1089590) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 8043744288718243676218) (lf 3288670247) (lf 3288670247)) (node (lf 14966907023) (lf 6051252709085342334988) (lf 14966907023) (lf 14966907023)) (lf 7583965233)) (node (node (lf 1812045835) (lf 1135030260460388448) (lf 1812045835) (lf 1812045835)) (node (lf 1071953480082866318) (lf 138554572243056) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 66526963769431) (lf 7969930266636251168782) (lf 66526963769431) (lf 66526963769431)) (lf 2089211)) (node (node (lf 1243006692703223812) (lf 8412526041208705155118) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 137451504222362) (lf 1022435872199081998) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332690051105) (lf 8117450180428713984022) (lf 53332690051105) (lf 53332690051105)) (lf 3211569)) (node (node (lf 270363) (lf 8043744285419708792884) (lf 270363) (lf 270363)) (node (lf 598087) (lf 124805576097828) (lf 598087) (lf 598087)) (node (lf 8121098341) (lf 8191147092427720228900) (lf 8121098341) (lf 8121098341)) (lf 3424627))) (node (node (node (lf 1335443) (lf 981896878013235276) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 119860458373196) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461164236816) (lf 8117504218126684389388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056437)) (node (node (lf 9887797121270329483268) (lf 1144046255808168048) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 1080981566367072342) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357895706) (lf 7674674278363839266836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114833137)) (node (node (lf 3825410071) (lf 9371783754641110941742) (lf 3825410071) (lf 3825410071)) (node (lf 8523276335) (lf 1022401787874983958) (lf 8523276335) (lf 8523276335)) (node (lf 15101321425) (lf 8117288053041151606810) (lf 15101321425) (lf 15101321425)) (lf 3309885)) (node (node (lf 778263) (lf 1144013269855305780) (lf 778263) (lf 778263)) (node (lf 1679563) (lf 124806381404208) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 828753594928267302) (lf 1941707) (lf 1941707)) (lf 3383707))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9372081008709192351820) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 8117243010447808053262) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 2214731789) (lf 11543167020) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 9298240003512342544486) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057741) (lf 8191048005539336503318) (lf 68725987057741) (lf 68725987057741)) (lf 3227913)) (node (node (lf 14564139161) (lf 8486529190285791756334) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 811075) (lf 8191093047033168429088) (lf 811075) (lf 811075)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 16107044918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939107644646129676) (lf 124808529051708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 8117540271112959230008) (lf 7584194605) (lf 7584194605)) (lf 1144008872278605868))) (node (node (node (lf 1253511) (lf 1026938371845161046) (lf 1253511) (lf 1253511)) (node (lf 1062944631225090188) (lf 125359358771296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 8191075022739054264334) (lf 122610110882003) (lf 122610110882003)) (lf 8523800663)) (node (node (lf 1204243) (lf 11543707692) (lf 1204243) (lf 1204243)) (node (lf 3691307031) (lf 1022431474018287628) (lf 3691307031) (lf 3691307031)) (node (lf 69825364451415) (lf 747680005542428694) (lf 69825364451415) (lf 69825364451415)) (lf 3211543)) (node (node (lf 10805797013) (lf 1144013269854765108) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 1022408385615937568) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 990879885126238240) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145)) (node (node (lf 1368103) (lf 125352379449398) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1022439175163199568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8191345269503022563398) (lf 1957999) (lf 1957999)) (lf 12080701492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726518) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 335909) (lf 9371909862027747311674) (lf 335909) (lf 335909)) (node (lf 999913480043151502) (lf 7674566187574735667212) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175177937)) (node (node (lf 13624254603) (lf 1080989262411497479) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 139654889193596) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866687688) (lf 8191345238716696985614) (lf 123159866687688) (lf 123159866687688)) (lf 14020088513050675347548)) (node (node (lf 12147957909) (lf 11677384750) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860077) (lf 1022405086275698708) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800657) (lf 8117459187627968741398) (lf 53332555800657) (lf 53332555800657)) (lf 3326257)) (node (node (lf 6375612439) (lf 9371927873127721943092) (lf 6375612439) (lf 6375612439)) (node (lf 5973352521) (lf 1022435873675477028) (lf 5973352521) (lf 5973352521)) (node (lf 8121098313) (lf 936838887815741476) (lf 8121098313) (lf 8121098313)) (lf 3449251))) (node (node (node (lf 106501) (lf 1080976068271767559) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 131955086458956) (lf 11745468587) (lf 11745468587)) (node (lf 14027432081) (lf 8191345237617185357836) (lf 14027432081) (lf 14027432081)) (lf 2056439)) (node (node (lf 13758505101) (lf 6862972516317008347180) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 9371972930014716657754) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 990873288056471572) (lf 121510733373595) (lf 121510733373595)) (lf 2072817)) (node (node (lf 5972893717) (lf 123156980039726) (lf 5972893717) (lf 5972893717)) (node (lf 12416589985) (lf 1022413882503069718) (lf 12416589985) (lf 12416589985)) (node (lf 15101305049) (lf 972862187813437466) (lf 15101305049) (lf 15101305049)) (lf 3359043)) (node (node (lf 1297089471455625232) (lf 102262634922038) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663171) (lf 1022435874480783408) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 972874282441343024) (lf 1958091) (lf 1958091)) (lf 112159246352389))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 126458199326806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 7305604285601620901902) (lf 14698569923) (lf 14698569923)) (lf 8389566517)) (node (node (lf 5436088337) (lf 1144008871808253996) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 1022395190134030348) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353243) (lf 6789122477532624715798) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 6107127827) (lf 8855473078959908634670) (lf 6107127827) (lf 6107127827)) (node (lf 11953832472922519257092) (lf 1022408385213284378) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859779) (lf 7231916398394055458848) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 1035945568885194806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849485) (lf 1022425980218163268) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 972891874627551292) (lf 8389501005) (lf 8389501005)) (lf 963865986695086126))) (node (node (node (lf 1253509) (lf 117656804851798) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 138553498501216) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 747675607495917582) (lf 119311441649815) (lf 119311441649815)) (lf 7986667575)) (node (node (lf 5570207763) (lf 8265105209906579554348) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 1022398488803180558) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025195735) (lf 8117360108436166410262) (lf 123710025195735) (lf 123710025195735)) (lf 3277089)) (node (node (lf 14832328853) (lf 8855274923874838855732) (lf 14832328853) (lf 14832328853)) (node (lf 98531217821732469624815622) (lf 1022424878290599968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 8191237162221244547104) (lf 6912794663) (lf 6912794663)) (lf 3457383)) (node (node (lf 88859811120682653817520134) (lf 139646433427510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415751) (lf 1130525566756962392) (lf 14027415751) (lf 14027415751)) (node (lf 7449927727) (lf 8191345279398627213400) (lf 7449927727) (lf 7449927727)) (lf 1008905281503756340)))) (node (node (node (node (lf 1597573) (lf 9060679734) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 9371927876426256826426) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770662473870) (lf 7674584201973245181964) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1085498367919390896)) (node (node (lf 11476885643) (lf 1144039658604183652) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 9371927891819419615318) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1008925627905540248) (lf 8191029990041315360788) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 114852565098911132447113276)) (node (node (lf 84023517546404981246148614) (lf 95665565122606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1423205656064065580) (lf 1022418280415428628) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12986944728738600517712) (lf 8117540252421261557782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227961)) (node (node (lf 1812127759) (lf 8855464075059188760628) (lf 1812127759) (lf 1812127759)) (node (lf 14027399367) (lf 1022418281623388198) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 8117504231320823922724) (lf 892971) (lf 892971)) (lf 3375485))) (node (node (node (lf 1155205) (lf 14362386518) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 8486466156383682871372) (lf 11745452195) (lf 11745452195)) (node (lf 16174948497) (lf 5903633721598635327502) (lf 16174948497) (lf 16174948497)) (lf 2056419)) (node (node (lf 11745239183) (lf 98967589650476) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 9371972933313251541088) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675162) (lf 8191345242015231868948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 10268893333) (lf 138550143057966) (lf 10268893333) (lf 10268893333)) (node (lf 12349472928) (lf 1022424877619511318) (lf 12349472928) (lf 12349472928)) (node (lf 15101272273) (lf 8191345245313766752282) (lf 15101272273) (lf 15101272273)) (lf 3162439)) (node (node (lf 2617548835) (lf 981896874993221686) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 1022424879901212728) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 8117504237917893689392) (lf 2056395) (lf 2056395)) (lf 11543814188))) (node (node (node (lf 335879) (lf 16912523388) (lf 335879) (lf 335879)) (node (lf 97318390243469) (lf 139652339056726) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 6125039686479826386958) (lf 52232775721031) (lf 52232775721031)) (lf 16443547829)) (node (node (lf 11879456911) (lf 837764096744439852) (lf 11879456911) (lf 11879456911)) (node (lf 1098979476296319140) (lf 1022405085738827788) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135030266232520908) (lf 7969714098252183502870) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326221)) (node (node (lf 50031738707979) (lf 1144009971320422446) (lf 50031738707979) (lf 50031738707979)) (node (lf 112713432342723) (lf 1022424877887946778) (lf 112713432342723) (lf 112713432342723)) (node (lf 7852564549) (lf 8191147090228696973344) (lf 7852564549) (lf 7852564549)) (lf 3359067)) (node (node (lf 125906229436579) (lf 1008926169741606966) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301325) (lf 1022439174357893188) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177901) (lf 999917870841004092) (lf 16175177901) (lf 16175177901)) (lf 1080959577141149742))) (node (node (node (lf 1384593) (lf 119854821228549) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 15301804132) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653068439) (lf 8117360104038119899150) (lf 135804653068439) (lf 135804653068439)) (lf 139654554501334)) (node (node (lf 14161191059) (lf 9298167914032467279916) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 1022407284896333838) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 7969822184643240591382) (lf 14967070935) (lf 14967070935)) (lf 3195173)) (node (node (lf 14832377997) (lf 119858847760436) (lf 14832377997) (lf 14832377997)) (node (lf 14430036163) (lf 1022435873407041568) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846502) (lf 7969930276531855818784) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)) (node (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730823) (lf 6051171644292049518604) (lf 16040730823) (lf 16040730823)) (lf 16175194287) (lf 1035926879268028468))))) (node (node (node (node (node (lf 90119) (lf 1135006071070359604) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 12483231802) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966939847) (lf 7674521151578461880332) (lf 14966939847) (lf 14966939847)) (lf 17114718383)) (node (node (lf 7379454317793767374980) (lf 1035951068658057312) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 792729753094504590) (lf 138553901154406) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076798002144061472918) (lf 972855590743670798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007707)) (node (node (lf 14161240211) (lf 9372080991117006307372) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1022424877082640398) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 990874387568099350) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 120957017686156) (lf 12080578612) (lf 120957017686156) (lf 120957017686156)) (node (lf 4899528773) (lf 1022408385884373028) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 8191345248612301635616) (lf 8121016421) (lf 8121016421)) (lf 3457393))) (node (node (node (lf 1204363) (lf 102263642062906) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 1144016568390189114) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632368042000) (lf 972854491232043020) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 679987)) (node (node (lf 9887652990688889487364) (lf 1135039056553410672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 1026938370838528086) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905947) (lf 8191075026037589147668) (lf 52232909905947) (lf 52232909905947)) (lf 17114783967)) (node (node (lf 1253401) (lf 8855274920576303972398) (lf 1253401) (lf 1253401)) (node (lf 8523309103) (lf 1022435872601735188) (lf 8523309103) (lf 8523309103)) (node (lf 123710025212065) (lf 7305631313796454940698) (lf 123710025212065) (lf 123710025212065)) (lf 3195197)) (node (node (lf 778267) (lf 9298194940028278063156) (lf 778267) (lf 778267)) (node (lf 972891882211819716) (lf 1022435873809694758) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958125) (lf 792724797909237798) (lf 1958125) (lf 1958125)) (lf 3506557))) (node (node (node (lf 122887) (lf 15301910628) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 1026932873280389196) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 2214731791) (lf 9297969755648862617644) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 9371981942711529554020) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 7674539171474529533974) (lf 53332555817037) (lf 53332555817037)) (lf 3383707)) (node (node (lf 14563877013) (lf 9371909855430677545006) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 1022435872735952918) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7305649331493499338784) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 11476983971) (lf 15033172022) (lf 11476983971) (lf 11476983971)) (node (lf 51132458639373) (lf 1022439173552586808) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 990893079265771576) (lf 7584194661) (lf 7584194661)) (lf 1080958477629521964))) (node (node (node (lf 335897) (lf 17046757502) (lf 335897) (lf 335897)) (node (lf 1062946280693907620) (lf 14630715482) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 7674566188674247294990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147479)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (node (lf 3825655847) (lf 124803965485068) (lf 3825655847) (lf 3825655847)) (node (lf 69825498701911) (lf 7969732112650693017622) (lf 69825498701911) (lf 69825498701911)) (lf 3293461)) (node (node (lf 14698373275) (lf 1026919677798301748) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1022439171539320858) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820260004) (lf 891800691847692320) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 1135030259721961526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629901) (lf 1022435876628267088) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 7969930297422576746566) (lf 16980484269) (lf 16980484269)) (lf 918833288956182580)))) (node (node (node (node (lf 286731) (lf 1105974) (lf 286731) (lf 286731)) (node (lf 335911) (lf 8265105217603160948794) (lf 335911) (lf 335911)) (node (lf 16040648847) (lf 6493974566855176880140) (lf 16040648847) (lf 16040648847)) (lf 13577312605488510795824)) (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 139654083887216) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12691792317210438467608) (lf 8117504219226196017166) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2056411)) (node (node (lf 10182836929063844724740) (lf 9371756733043346669614) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 1022438071222370318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 8191237156723686408214) (lf 53332690018385) (lf 53332690018385)) (lf 3244337)) (node (node (lf 6375612443) (lf 8265105214304626065460) (lf 6375612443) (lf 6375612443)) (node (lf 5436416069) (lf 1022424878559035428) (lf 5436416069) (lf 5436416069)) (node (lf 7584129097) (lf 828752495416639524) (lf 7584129097) (lf 7584129097)) (lf 3506547))) (node (node (node (lf 1597587) (lf 1008918475777507404) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 123158993305676) (lf 3959808043) (lf 3959808043)) (node (lf 14027432137) (lf 8191291194421656813580) (lf 14027432137) (lf 14027432137)) (lf 2007267)) (node (node (lf 11610988683) (lf 138547525812344) (lf 11610988683) (lf 11610988683)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 104576584816600607743361050) (lf 8117396136133673811988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089213)) (node (node (lf 5972893719) (lf 9371864819434403758126) (lf 5972893719) (lf 5972893719)) (node (lf 1040439) (lf 1022405086409916438) (lf 1040439) (lf 1040439)) (node (lf 123710025113761) (lf 8191075029336124031002) (lf 123710025113761) (lf 123710025113761)) (lf 3162431)) (node (node (lf 778255) (lf 9372080995515052818484) (lf 778255) (lf 778255)) (node (lf 13758980291) (lf 1022424879364341808) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 7674674288259443916838) (lf 1941675) (lf 1941675)) (lf 3408255))) (node (node (node (lf 1171591) (lf 16107044869) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 8191029986742780477454) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 3288473613) (lf 981879282806997036) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 1135033558257041510) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101305051) (lf 6051252714582900473878) (lf 15101305051) (lf 15101305051)) (lf 3260681)) (node (node (lf 7969822190145161576596) (lf 8855464071760653877294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 1022405086678351898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 6494001599448057430048) (lf 811043) (lf 811043)) (lf 3244369)) (node (node (lf 55528894275619) (lf 983094) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 124809065988156) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 8191327247407931654200) (lf 8389501029) (lf 8389501029)) (lf 95666437537838))) (node (node (node (lf 1384583) (lf 1035945570965700694) (lf 1384583) (lf 1384583)) (node (lf 1062946280693858444) (lf 126458870415456) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 6493992582353198022670) (lf 122610110881991) (lf 122610110881991)) (lf 8523800631)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1022435872064864268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376087639) (lf 7674593214670058078230) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 10805797005) (lf 102266661453876) (lf 10805797005) (lf 10805797005)) (node (lf 56630687883331) (lf 1022413883174158368) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986864231) (lf 999887084515196960) (lf 7986864231) (lf 7986864231)) (lf 3514795)) (node (node (lf 56628540203047) (lf 126451891093558) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 1130525566220091472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 8117540284307098763344) (lf 8523751535) (lf 8523751535)) (lf 963869285229969460)))) (node (node (node (node (lf 1138821) (lf 131950321729590) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 8265123232001670463546) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074081079438) (lf 7969714092754625363980) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16175177905)) (node (node (lf 10403045515) (lf 1080989263955099748) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 8265123247394833252438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008925627905540248) (lf 5903633724897170210836) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14020088513050675347516)) (node (node (lf 810731505810817156) (lf 981880382318624814) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 1022407285298987028) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 8191246163922941165590) (lf 53332555800609) (lf 53332555800609)) (lf 3424565)) (node (node (lf 270351) (lf 9298167918430513791028) (lf 270351) (lf 270351)) (node (lf 663625) (lf 1022438072698765348) (lf 663625) (lf 663625)) (node (lf 13282196226605524254760) (lf 972867685371576356) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3506553))) (node (node (node (lf 172037) (lf 1080976069815566412) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 13691191372) (lf 11611234467) (lf 11611234467)) (node (lf 15101206729) (lf 5534689832924518449166) (lf 15101206729) (lf 15101206729)) (lf 2023651)) (node (node (lf 13758734477) (lf 9371729710346070769708) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 9372081016405773746266) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 999880487445430292) (lf 122610245066907) (lf 122610245066907)) (lf 2072801)) (node (node (lf 3825475609) (lf 125356003328046) (lf 3825475609) (lf 3825475609)) (node (lf 1515697) (lf 1022418280549646358) (lf 1515697) (lf 1515697)) (node (lf 123709890961569) (lf 999883785980313626) (lf 123709890961569) (lf 123709890961569)) (lf 3195205)) (node (node (lf 1319065) (lf 1135009369000722486) (lf 1319065) (lf 1319065)) (node (lf 1794251) (lf 1022438073504071728) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 990888681219260464) (lf 1958059) (lf 1958059)) (lf 783720902088310828))) (node (node (node (lf 57349) (lf 1089656) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 7674539167076483022862) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1022398488668962828) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 720658407778156566) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 6107127819) (lf 1035923579860729902) (lf 6107127819) (lf 6107127819)) (node (lf 97926681079912863791333380) (lf 1022413882771505178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 7674638256163890004000) (lf 1859747) (lf 1859747)) (lf 3211609)) (node (node (lf 88255274414891845003001860) (lf 1080981565829988406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 1022431477776384068) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 990906273405468732) (lf 8389500973) (lf 8389500973)) (lf 981880385204600878))) (node (node (node (lf 1384581) (lf 1008926172358901850) (lf 1384581) (lf 1384581)) (node (lf 3288719375) (lf 139653010145376) (lf 3288719375) (lf 3288719375)) (node (lf 135804250415255) (lf 8117315068041846112270) (lf 135804250415255) (lf 135804250415255)) (lf 17114783975)) (node (node (lf 10134659219) (lf 9371909854331165917228) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 1022399588314824718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321435) (lf 8191147084731138834454) (lf 15101321435) (lf 15101321435)) (lf 3359011)) (node (node (lf 14832328845) (lf 9371783757939645825076) (lf 14832328845) (lf 14832328845)) (node (lf 12027736550504451858438) (lf 1022425977802244128) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563297027211302) (lf 7674737335355692335136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342697)) (node (node (lf 88859811120685952419553286) (lf 1144052852273938486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989003) (lf 1022439175968505948) (lf 14966989003) (lf 14966989003)) (lf 8523735087) (lf 1008905279020367879)))) (node (node (node (node (lf 1138823) (lf 139646903238710) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 8855446063959214129210) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 7969732107153134878732) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 13624369291) (lf 1144039658738401380) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 8412724221582542372950) (lf 11879702701) (lf 11879702701)) (node (lf 123159866572952) (lf 6051252713483388846100) (lf 123159866572952) (lf 123159866572952)) (lf 16980549853)) (node (node (lf 83573018345606) (lf 1135002771930923054) (lf 83573018345606) (lf 83573018345606)) (node (lf 3959873583) (lf 124804502355988) (lf 3959873583) (lf 3959873583)) (node (lf 12986944728738600517664) (lf 8191327228716233981974) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277113)) (node (node (lf 221207) (lf 1026919679140855860) (lf 221207) (lf 221207)) (node (lf 14564270279) (lf 124805710315558) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 8117540260117842952228) (lf 909387) (lf 909387)) (lf 3391869))) (node (node (node (lf 1220741) (lf 14362402902) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 9371927886321861476428) (lf 12550791339) (lf 12550791339)) (node (lf 132505178579145) (lf 6124994650483552600078) (lf 132505178579145) (lf 132505178579145)) (lf 2056403)) (node (node (lf 11745222795) (lf 8043591158634331406380) (lf 11745222795) (lf 11745222795)) (node (lf 12148170915) (lf 8855473106447699329120) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029609626) (lf 5903651740395191353366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227907)) (node (node (lf 10805780631) (lf 139649654702126) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 6493992592248802672672) (lf 123709622460577) (lf 123709622460577)) (lf 3211591)) (node (node (lf 87650737709102135901454371) (lf 1008918473160097846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1679437) (lf 1022425979412856888) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 8117540266714912718896) (lf 2056363) (lf 2056363)) (lf 1026915279751708679))) (node (node (node (lf 598023) (lf 16912539772) (lf 598023) (lf 598023)) (node (lf 130304007577765) (lf 123159932829786) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 6493974567954688507918) (lf 52232775720983) (lf 52232775720983)) (lf 138554908639412)) (node (node (lf 14026940559) (lf 9371783753541599313964) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296319124) (lf 1022407284762116108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 8117288050842128351254) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 12550627475) (lf 9372080992216517935150) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311491) (lf 1022425977399590938) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778560549) (lf 828750296393383968) (lf 6778560549) (lf 6778560549)) (lf 3391835)) (node (node (lf 99517413531813) (lf 1026940568519524406) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323533) (lf 1022431477910601798) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 999920069864292412) (lf 16980484325) (lf 16980484325)) (lf 95666438078510))) (node (node (node (lf 1646737) (lf 119855828107354) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 138553766936676) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061571270) (lf 8191147080333092323342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8120901689)) (node (node (lf 10403111059) (lf 9371954890327439704108) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 1022408384407977998) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699612375) (lf 8117396137233185439766) (lf 140202699612375) (lf 140202699612375)) (lf 3227941)) (node (node (lf 14832279693) (lf 123157382692916) (lf 14832279693) (lf 14832279693)) (node (lf 15503777987) (lf 1130522264463933472) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 8117504229121800667168) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)) (node (node (lf 783718705347707014) (lf 123157785346106) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027382927) (lf 6493893502061884063756) (lf 14027382927) (lf 14027382927)) (lf 17114718439) (lf 1035926879402246196))))) (node (node (node (node (node (lf 155655) (lf 1144013270325116980) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (node (lf 13624729743) (lf 8117243009348296425484) (lf 13624729743) (lf 13624729743)) (lf 1958063)) (node (node (lf 1138699) (lf 1080987063388209159) (lf 1138699) (lf 1138699)) (node (lf 1071953480082866342) (lf 139653412798566) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798001593970114710) (lf 990869989521588238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 810743594062610478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 137451504287914) (lf 1022425976594284558) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332690051161) (lf 999881586957058070) (lf 53332690051161) (lf 53332690051161)) (lf 3457325)) (node (node (lf 2214813719) (lf 138550545711156) (lf 2214813719) (lf 2214813719)) (node (lf 5436416071) (lf 1022413883442593828) (lf 5436416071) (lf 5436416071)) (node (lf 8121098343) (lf 6789194542823244169252) (lf 8121098343) (lf 8121098343)) (lf 3482023))) (node (node (node (lf 1335435) (lf 13691314252) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9372080998813587701818) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755344) (lf 999876089398919180) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 111830139851395718072385586)) (node (node (lf 9887797105876965343236) (lf 1144046255673950320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 9371972927815693402198) (lf 11879686313) (lf 11879686313)) (node (lf 104576584825608357357961290) (lf 7674584206371291693076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17114718431)) (node (node (lf 1677910037) (lf 837765196256067630) (lf 1677910037) (lf 1677910037)) (node (lf 1040443) (lf 1022438071625023508) (lf 1040443) (lf 1040443)) (node (lf 123710025179345) (lf 7674566195271317061658) (lf 123710025179345) (lf 123710025179345)) (lf 3244349)) (node (node (lf 188431) (lf 9371981916323250487348) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 1022438072832983078) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 8117360117232259432486) (lf 1941731) (lf 1941731)) (lf 3539325))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8855473095452583051340) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7674521152677973508110) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 3288473615) (lf 9371756731943835041836) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 9298240002412830916708) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 7969687076654419230742) (lf 68725987057755) (lf 68725987057755)) (lf 3178761)) (node (node (lf 12416458905) (lf 9371927869829187059758) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 1022438071759241238) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 7969732118148251156512) (lf 827491) (lf 827491)) (lf 3375437)) (node (node (lf 12013854883) (lf 15301640246) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 124807723647036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 999900278654730296) (lf 8389533805) (lf 8389533805)) (lf 94566053412871))) (node (node (node (lf 79791760605869320014184452) (lf 981902375571374166) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 138553095848026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 7969714093854136991758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (node (lf 3825655831) (lf 1022424876948422668) (lf 3825655831) (lf 3825655831)) (node (lf 6510338135) (lf 8191093041535610290198) (lf 6510338135) (lf 6510338135)) (lf 3326229)) (node (node (lf 120409073868939) (lf 1080962874132054068) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878448541828) (lf 1130525562596212762) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062975421309026468) (lf 936836688792485920) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408225)) (node (node (lf 8412526040113556504708) (lf 1144037459110920246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 1130522267685158992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 8117540278809540624454) (lf 15906480301) (lf 15906480301)) (lf 918833289090400308)))) (node (node (node (node (lf 548875) (lf 119855693643830) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 8855401027962940342330) (lf 3288670245) (lf 3288670245)) (node (lf 16040845455) (lf 720652910220017676) (lf 16040845455) (lf 16040845455)) (lf 16175194321)) (node (node (lf 10403029131) (lf 1035953267681312868) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 16912449656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691900403601495359512) (lf 8117540248023215046670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056379)) (node (node (lf 1243022086067363844) (lf 837765192095285294) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 33539064504365) (lf 1022439170734014478) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018337) (lf 7674737329858134196246) (lf 53332690018337) (lf 53332690018337)) (lf 3260721)) (node (node (lf 2214780943) (lf 9371909858729212428340) (lf 2214780943) (lf 2214780943)) (node (lf 5973286981) (lf 1022425978070679588) (lf 5973286981) (lf 5973286981)) (node (lf 8121000009) (lf 7674674287159932289060) (lf 8121000009) (lf 8121000009)) (lf 3252619))) (node (node (node (lf 1597603) (lf 1026932871938015239) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 125358016593996) (lf 3959775267) (lf 3959775267)) (node (lf 15101206733) (lf 8117540246923703418892) (lf 15101206733) (lf 15101206733)) (lf 2007251)) (node (node (lf 13758472331) (lf 1144052852743716988) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 8412724223781565628506) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825607806998102042) (lf 936830091722719252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2089201)) (node (node (lf 2214797333) (lf 117659421818926) (lf 2214797333) (lf 2214797333)) (node (lf 1040431) (lf 1130491477466808342) (lf 1040431) (lf 1040431)) (node (lf 15101321377) (lf 8191147086930162090010) (lf 15101321377) (lf 15101321377)) (lf 3350935)) (node (node (lf 1318945) (lf 12482723894) (lf 1318945) (lf 1318945)) (node (lf 14698520779) (lf 1022425978875985968) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 8117396146029278461990) (lf 1958115) (lf 1958115)) (lf 3441023))) (node (node (node (lf 1237127) (lf 16107217008) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 5903651735997144842254) (lf 14430134467) (lf 14430134467)) (lf 8121131061)) (node (node (lf 5435957261) (lf 94566053494828) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 1144040757646000230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766861) (lf 6125039690877872898070) (lf 139103053766861) (lf 139103053766861)) (lf 3293449)) (node (node (lf 1269787) (lf 1026916380605972526) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 6789149504627947126816) (lf 1876195) (lf 1876195)) (lf 3342673)) (node (node (lf 55528894341157) (lf 16912449590) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 124809334456380) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 8191345261806441168952) (lf 7315693645) (lf 7315693645)) (lf 11678031918))) (node (node (node (lf 1646727) (lf 1035945571099918422) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 738668408241160206) (lf 135804653084887) (lf 135804653084887)) (lf 7986798679)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1022438071088152588) (lf 1515577) (lf 1515577)) (node (lf 8523604059) (lf 8117315072439892623382) (lf 8523604059) (lf 8523604059)) (lf 3211553)) (node (node (lf 14832378011) (lf 8264979113515059462196) (lf 14832378011) (lf 14832378011)) (node (lf 12027664485213765386246) (lf 1022418281220735008) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 7674728328156437577760) (lf 7449927719) (lf 7449927719)) (lf 3424613)) (node (node (lf 88858040197222780681601030) (lf 1144040757645852726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 1022438076188426328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 8191327260602071187536) (lf 7584210991) (lf 7584210991)) (lf 981883683739484212)))) (node (node (node (node (lf 1204357) (lf 131948911968263) (lf 1204357) (lf 1204357)) (node (lf 401449) (lf 8412697184591615311930) (lf 401449) (lf 401449)) (node (lf 1071978771065159822) (lf 8117288045344570212364) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 132507057660081)) (node (node (lf 11476787339) (lf 125352379449351) (lf 11476787339) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 8412697199984778100822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123159866687640) (lf 675621311992741908) (lf 123159866687640) (lf 123159866687640)) (lf 14020088513050675216444)) (node (node (lf 1237015) (lf 1008901980485500974) (lf 1237015) (lf 1237015)) (node (lf 1423171021246464044) (lf 1022408384810631188) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555735073) (lf 8117504223624242528278) (lf 53332555735073) (lf 53332555735073)) (lf 3424567)) (node (node (lf 6375612431) (lf 9371954894725486215220) (lf 6375612431) (lf 6375612431)) (node (lf 729161) (lf 1022439172210409508) (lf 729161) (lf 729161)) (node (lf 909421) (lf 990882084149493796) (lf 909421) (lf 909421)) (lf 3187075))) (node (node (node (lf 303109) (lf 112159246712908) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 138552156323916) (lf 12550774955) (lf 12550774955)) (node (lf 16174948553) (lf 666610814203101198) (lf 16174948553) (lf 16174948553)) (lf 2023635)) (node (node (lf 7527046280383705464964) (lf 810742494550982700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 8117540251321749930004) (lf 122610245001371) (lf 122610245001371)) (lf 1974497)) (node (node (lf 5972959257) (lf 131953073193006) (lf 5972959257) (lf 5972959257)) (node (lf 1515681) (lf 82470016352278) (lf 1515681) (lf 1515681)) (node (lf 15101305041) (lf 8191291202118238208026) (lf 15101305041) (lf 15101305041)) (lf 3260741)) (node (node (lf 1319057) (lf 1144016568389681206) (lf 1319057) (lf 1319057)) (node (lf 1663115) (lf 1022439173015715888) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 999895880608219184) (lf 1859787) (lf 1859787)) (lf 94566925910060))) (node (node (node (lf 139271) (lf 983047) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 14362280022) (lf 97318390292621) (lf 97318390292621)) (node (lf 981902380672499858) (lf 7969687072256372719630) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549861)) (node (node (lf 9731956877) (lf 8264979109117012951084) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1022399588180606988) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980386013) (lf 7305631311597431685142) (lf 16980386013) (lf 16980386013)) (lf 3260685)) (node (node (lf 6107389979) (lf 9372026949020989390894) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 1022418280818081818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 7969786161343779700768) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 125905424130211) (lf 117655797940278) (lf 125905424130211) (lf 125905424130211)) (node (lf 130306155323589) (lf 1022435875822960708) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 999913472794427452) (lf 16175177957) (lf 16175177957)) (lf 1008901982968873006))) (node (node (node (lf 1646725) (lf 1035947770123173978) (lf 1646725) (lf 1646725)) (node (lf 3154436111) (lf 126459138850916) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631447) (lf 8191102044336818536462) (lf 122609976631447) (lf 122609976631447)) (lf 17114783959)) (node (node (lf 10403094675) (lf 8265123224305089069100) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1022401787338113038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321431) (lf 828744798835245078) (lf 15101321431) (lf 15101321431)) (lf 3457315)) (node (node (lf 10805747853) (lf 112162266251316) (lf 10805747853) (lf 10805747853)) (node (lf 118210990497987) (lf 1022431475360464928) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 7969885240535582031904) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 96218610196643) (lf 112162668904506) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027415695) (lf 1130525567025397852) (lf 14027415695) (lf 14027415695)) (lf 16175194343) (lf 1026919680013271092)))) (node (node (node (node (lf 1204359) (lf 918836587625283642) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 9298167921729048674362) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192781) (lf 8191093036038052151308) (lf 62128917192781) (lf 62128917192781)) (lf 958547)) (node (node (lf 7453250302387237781643) (lf 1080990363332509798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 8855446079352376918102) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 6789122476433113088020) (lf 1794139) (lf 1794139)) (lf 1139548161054703836)) (node (node (lf 963853893275631750) (lf 1144009971319881774) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483383) (lf 1022424877485293588) (lf 483383) (lf 483383)) (node (lf 12986944728738600452128) (lf 8191345243114743496726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309881)) (node (node (lf 6375563287) (lf 9371972909123995729972) (lf 6375563287) (lf 6375563287)) (node (lf 14027399365) (lf 1022424878693253158) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 8191327236412815376420) (lf 811083) (lf 811083)) (lf 3416479))) (node (node (node (lf 1351813) (lf 14630821978) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 9371954907919625748556) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 6493929531958414721038) (lf 123709085556881) (lf 123709085556881)) (lf 2056371)) (node (node (lf 783705509597364358) (lf 8264952087519248678956) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 9372081019704308629600) (lf 12148170899) (lf 12148170899)) (node (lf 9224362949183415074970) (lf 6493947550754970746902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260675)) (node (node (lf 12416393367) (lf 8265105211006091182126) (lf 12416393367) (lf 12416393367)) (node (lf 97322144410151951708749891) (lf 1022431474689376278) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101272225) (lf 6789140497428692369440) (lf 15101272225) (lf 15101272225)) (lf 3227975)) (node (node (lf 11208532131) (lf 1144026463994478646) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 1022431476971077688) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 8191327243009885143088) (lf 1663147) (lf 1663147)) (lf 1035922479140667399))) (node (node (node (lf 204817) (lf 17046683653) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 125358956118106) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 6789122473134578204686) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 10805715085) (lf 112161729380396) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1022408384273760268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 8191075027137100775446) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 14698111123) (lf 837768490630168628) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 1022431474957811738) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 7969822190140798730272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 125906229502117) (lf 1035947767908483126) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629957) (lf 1022435875957178438) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 8191291225207982391364) (lf 15906676941) (lf 15906676941)) (lf 95666572296238))) (node (node (node (lf 1384601) (lf 1135026961925505114) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 139653278580836) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191327264458147414166) (lf 828740400788733966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466033208)) (node (node (lf 12013723795) (lf 8855464070661142249516) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1022413881966198798) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 8191183113528157863958) (lf 17114587355) (lf 17114587355)) (lf 3260709)) (node (node (lf 87971266199692) (lf 125356405981236) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503909063) (lf 1022438072430329888) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 8191291205416773091360) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 125356808634426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845521) (lf 639588116927201292) (lf 16040845521) (lf 16040845521)) (lf 1958119) (lf 1080962875541815348))))) (node (node (node (node (node (lf 286727) (lf 102263641554998) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 139650460008506) (lf 2751782949) (lf 2751782949)) (node (lf 14966939791) (lf 8191029985643268849676) (lf 14966939791) (lf 14966939791)) (lf 1974385)) (node (node (lf 1006739467) (lf 1080987064931844192) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 16107110512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 999877188910546958) (lf 1777753) (lf 1777753)) (lf 2072827)) (node (node (lf 1220629) (lf 6862999539014284247086) (lf 1220629) (lf 1220629)) (node (lf 137451504287898) (lf 1022431474152505358) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332690051153) (lf 7674728322658879438870) (lf 53332690051153) (lf 53332690051153)) (lf 3522861)) (node (node (lf 2214813711) (lf 139650057355316) (lf 2214813711) (lf 2214813711)) (node (lf 5973286983) (lf 1022418281489170468) (lf 5973286983) (lf 5973286983)) (node (lf 7584145481) (lf 7969786163542802956324) (lf 7584145481) (lf 7584145481)) (lf 3359091))) (node (node (node (lf 1597579) (lf 963882479503720524) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 117661435084876) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473473078722576) (lf 8191237151226128269324) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2023669)) (node (node (lf 81000834017446539126980612) (lf 1144046255204073479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1035945570093285462) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 8117306064141126238228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443678942)) (node (node (lf 2214797335) (lf 9297996778346138517550) (lf 2214797335) (lf 2214797335)) (node (lf 450607) (lf 1022439171136667668) (lf 450607) (lf 450607)) (node (lf 15101321433) (lf 7969714100451206758426) (lf 15101321433) (lf 15101321433)) (lf 3277117)) (node (node (lf 6375530511) (lf 1080962874669400116) (lf 6375530511) (lf 6375530511)) (node (lf 6107537483) (lf 1022418282294476848) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 8191147093527231856678) (lf 2056429) (lf 2056429)) (lf 3359103))) (node (node (node (lf 319495) (lf 15436128358) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1035940072535146572) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586627) (lf 7969669057857863204878) (lf 6107586627) (lf 6107586627)) (lf 2007157)) (node (node (lf 5435957263) (lf 837764092583657516) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 1135032458745413732) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 8117261029244364079126) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 14563942553) (lf 9371954891426951331886) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 1022439171270885398) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 8117306070738196004896) (lf 843875) (lf 843875)) (lf 3457357)) (node (node (lf 12013887651) (lf 15435874358) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 124807857881148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 8117450199120411656248) (lf 7584194637) (lf 7584194637)) (lf 1135001673023848492))) (node (node (node (lf 1187975) (lf 1008923973335646294) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 139652607492186) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215052822) (lf 8117288046444081840142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523800679)) (node (node (lf 7674638256168252850316) (lf 131952938975276) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 1022425976460066828) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 6494001593950499291158) (lf 8523620447) (lf 8523620447)) (lf 3162391)) (node (node (lf 981886983751221386) (lf 1135006070465806388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878649892996) (lf 1022407286104293408) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1099004218327990436) (lf 972865486348320800) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993)) (node (node (lf 8412526040113757855876) (lf 1035953265466703926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8117504253868195217548) (lf 1022438075651555408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007367613317292) (lf 8191327255104513048646) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 12080685108)))) (node (node (node (node (lf 286739) (lf 123154228576310) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 963872582892437562) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159878) (lf 7231844329804901122060) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16175194289)) (node (node (lf 11476770955) (lf 1080989263820882020) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 17046683768) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987383320) (lf 8191327224318187470862) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072701)) (node (node (lf 12147925139) (lf 918829986595913774) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860085) (lf 1022399588717477908) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 7969885235038023893014) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 270359) (lf 8265123228703135580212) (lf 270359) (lf 270359)) (node (lf 598085) (lf 1022431475628900388) (lf 598085) (lf 598085)) (node (lf 8120999977) (lf 8117396144929766834212) (lf 8120999977) (lf 8120999977)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1035940073541779532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 126457528238156) (lf 3959775243) (lf 3959775243)) (node (lf 16174948557) (lf 8191327223218675843084) (lf 16174948557) (lf 16174948557)) (lf 2007219)) (node (node (lf 11611021453) (lf 783720896786710572) (lf 11611021453) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 9371954915616207143002) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610379350171) (lf 972858889278554132) (lf 122610379350171) (lf 122610379350171)) (lf 2089185)) (node (node (lf 3825410069) (lf 119858445107246) (lf 3825410069) (lf 3825410069)) (node (lf 1432213954629124142) (lf 1022407285433204758) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 123709890961617) (lf 936833390257602586) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 6509830161) (lf 1026922976333217846) (lf 6509830161) (lf 6509830161)) (node (lf 13758980235) (lf 1022431476434206768) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 8191345251910836518950) (lf 2056431) (lf 2056431)) (lf 3473791))) (node (node (node (lf 1368199) (lf 16107044871) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 125358687682646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 6493947546356924235790) (lf 14430134419) (lf 14430134419)) (lf 8389566565)) (node (node (lf 3288604689) (lf 1135001672419295276) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1135039055815180400) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832853197) (lf 6493974572352735019030) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 3959644179) (lf 9371972905825460846638) (lf 3959644179) (lf 3959644179)) (node (lf 55530505150531) (lf 1022407285701640218) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 792721499374354464) (lf 1892579) (lf 1892579)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 17046683702) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 124809468690492) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 999907975236206652) (lf 7315693613) (lf 7315693613)) (lf 11678048302))) (node (node (node (lf 1187973) (lf 1080981567373705302) (lf 1187973) (lf 1187973)) (node (lf 3288719399) (lf 15033368672) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 7969732108252646506510) (lf 122610110881943) (lf 122610110881943)) (lf 7986798647)) (node (node (lf 3422724115) (lf 8043744281021662281772) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1022439170599796748) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604055) (lf 8191102048734865047574) (lf 8523604055) (lf 8523604055)) (lf 3244321)) (node (node (lf 10403094669) (lf 8412553066105004310580) (lf 10403094669) (lf 10403094669)) (node (lf 12027736542807803314182) (lf 124805307662368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 8117450185926272122912) (lf 7986798663) (lf 7986798663)) (lf 3457381)) (node (node (lf 88859811084653856798556166) (lf 138546787582006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 1022439175700070488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 8191345275000580702288) (lf 8523735143) (lf 8523735143)) (lf 981883680853491719)))) (node (node (node (node (lf 1335429) (lf 131950455947318) (lf 1335429) (lf 1335429)) (node (lf 466985) (lf 8855419042361449857082) (lf 466985) (lf 466985)) (node (lf 1071978771065127054) (lf 8191075021639542636556) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16174948529)) (node (node (lf 13624270987) (lf 125353386246244) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 9298140915524447191126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311374549144) (lf 7969669061156398088212) (lf 119311374549144) (lf 119311374549144)) (lf 14020088513050138345532)) (node (node (lf 5838921751) (lf 1026916379263418414) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656064114732) (lf 1022413882368851988) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332287299617) (lf 8191291199919214952470) (lf 53332287299617) (lf 53332287299617)) (lf 3211577)) (node (node (lf 778273) (lf 8486529193584326639668) (lf 778273) (lf 778273)) (node (lf 13490512069) (lf 1022413883576811558) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 999889283538452516) (lf 893003) (lf 893003)) (lf 3219847))) (node (node (node (lf 565253) (lf 1135019265344110668) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 15101206673) (lf 5682272792713718054926) (lf 15101206673) (lf 15101206673)) (lf 2023603)) (node (node (lf 1171471) (lf 7527082324569524437036) (lf 1171471) (lf 1171471)) (node (lf 3557187619) (lf 8855464099248444571744) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675210) (lf 8191327227616722354196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139654890127584)) (node (node (lf 5973155865) (lf 11677925422) (lf 5973155865) (lf 5973155865)) (node (lf 1450145) (lf 124804636573718) (lf 1450145) (lf 1450145)) (node (lf 123709890896033) (lf 8191327230915257237530) (lf 123709890896033) (lf 123709890896033)) (lf 3342661)) (node (node (lf 1843361) (lf 13690830902) (lf 1843361) (lf 1843361)) (node (lf 14698504387) (lf 124806918275128) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 7969930285327948841008) (lf 1859755) (lf 1859755)) (lf 837764092583575559))) (node (node (node (lf 204807) (lf 1106040) (lf 204807) (lf 204807)) (node (lf 95119232770189) (lf 138552827412566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8191048001141289992206) (lf 1761367) (lf 1761367)) (lf 16980549813)) (node (node (lf 10805715087) (lf 8855274919476792344620) (lf 10805715087) (lf 10805715087)) (node (lf 828761849185206420) (lf 1022401787203895308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353229) (lf 7674566193072293806102) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 50031738707987) (lf 1135002771931463726) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953940561512800755716) (lf 124804905009178) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 8117360113933724549152) (lf 7315693605) (lf 7315693605)) (lf 3277145)) (node (node (lf 99517413499043) (lf 1144031961552699446) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 1022438074846249028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 990910671452045372) (lf 16175177933) (lf 16175177933)) (lf 1080959577006932014))) (node (node (node (lf 1253521) (lf 1080983766396960858) (lf 1253521) (lf 1253521)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 792711603769704462) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 12013707411) (lf 9371927868729675431980) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1022405085873045518) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 7674674279463350894614) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 14832378005) (lf 117659824472116) (lf 14832378005) (lf 14832378005)) (node (lf 15503794375) (lf 1130517866417356832) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365720846534) (lf 8191246169420499304480) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851)) (node (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966988999) (lf 5903597691702104670220) (lf 14966988999) (lf 14966988999)) (lf 1974511) (lf 1026919680147488820)))) (node (node (node (node (lf 1335431) (lf 12483338298) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 9298239979323086733370) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 7969786150348663422988) (lf 62128917192721) (lf 62128917192721)) (lf 958515)) (node (node (lf 1155085) (lf 1080990363466727526) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9371954913417183887446) (lf 11879702697) (lf 11879702697)) (node (lf 52233044189267) (lf 720657308266528788) (lf 52233044189267) (lf 52233044189267)) (lf 2089087)) (node (node (lf 117657945956486) (lf 102266258800686) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523309111) (lf 1022425976996937748) (lf 8523309111) (lf 8523309111)) (node (lf 12986944728738332016672) (lf 6493974574551758274586) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359035)) (node (node (lf 221199) (lf 8855473082258443518004) (lf 221199) (lf 221199)) (node (lf 14564270277) (lf 1022425978204897318) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 8191345250811324891172) (lf 614443) (lf 614443)) (lf 3441021))) (node (node (node (lf 1613957) (lf 14630838362) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8486529206778466173004) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 6789077437138304417806) (lf 132505178579089) (lf 132505178579089)) (lf 1859795)) (node (node (lf 1187857) (lf 8412526040109193527340) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1035953266674679908) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 693636810013884438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3416479)) (node (node (lf 14563877015) (lf 8855401021365870575662) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1130517865746268182) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 738678303845810208) (lf 15101206689) (lf 15101206689)) (lf 3260743)) (node (node (lf 11476967587) (lf 14362001462) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1022435875017654328) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 8191345257408394657840) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1035922481355735084))) (node (node (node (lf 335889) (lf 17046741118) (lf 335889) (lf 335889)) (node (lf 130303739076749) (lf 126458467762266) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907527) (lf 720654009731645454) (lf 65427317907527) (lf 65427317907527)) (lf 8523817079)) (node (node (lf 11879456909) (lf 117659287601196) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 1022413881831981068) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 6789140491931134230550) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 12550627467) (lf 12080037940) (lf 12550627467) (lf 12550627467)) (node (lf 918844288368394372) (lf 1022435873004388378) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307497435301) (lf 8191183119025716002848) (lf 130307497435301) (lf 130307497435301)) (lf 3490139)) (node (node (lf 6641602578041397330052) (lf 1135026961187029046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793800333) (lf 1022438074980466758) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 8191327254005001420868) (lf 15906676909) (lf 15906676909)) (lf 1135002772535476270))) (node (node (node (lf 1646745) (lf 1026943867054456839) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 131956831289446) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 7969822180245194080270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024123)) (node (node (lf 14161207443) (lf 1035922480349102124) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 1022418280012775438) (lf 4094124059) (lf 4094124059)) (node (lf 17114587351) (lf 936831191234347030) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 120957017735316) (lf 126455917625396) (lf 120957017735316) (lf 120957017735316)) (node (lf 8486466154191170060422) (lf 1022439171941974048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 8117540257918819696672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 1035920284480454790) (lf 126456320278586) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14966988943) (lf 6789077436038792790028) (lf 14966988943) (lf 14966988943)) (lf 16040911023) (lf 1080962875676033076))))))
set_option maxRecDepth 524288 in
private def p23940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1892367c7870c4916863bd85a0867b1cc419e41bb8dea06ea366c6f30375019636780648d8f1b3403246c58d8e019235ec6c500c9004635e80108d771aec00843018d0a0c02348c67f0d211a6633f86988d2f19fc34b44a98d0612a2256c6830959129634184a4894f1a0c25344ab8d0612aa2aec5450ab93aae2a88eaa9d2301347484e9d8a9e3a72754c42f1d513a1627e8e849c8308647204e45809e3912732c54d1cc9390e01d8e42892301342484e3b8d1638ea71cc68d1c7138d610c8e3483f7013c0fd41fd809e07f20ffc04f03fd080e027820286ff01441bf46a78d121a9a100c04f0401078601e81e09bf3013c6fc44bb8d1612ea25cc68b097112fe34584be896f1a2c25b44bd8d1612f2704c4cd1c1107262a981c8869715441a5457f8a9e15fa08ec04d023904860268120823f013408f40bd809602f205ac0390169044e01d81128237013408d45638a9a158a2b3c54d0acd15f62a7857c8af7153c2bd45798a9e15e22bbc54f0aed077e01e81de83cf00f40f341e3807a078a0f2c03d03c90d8601f836086bf00fc1af4365807e0d921b1c03f06c50d9e01f8366860f1a3418343098d1a0c22185c68d0615380633f8e008acb15342b245698a9a15a234ec6870d39007e01e801e9cdf1a2c7374e63809e398a35cc6b90021025e05e8095012e16fa75bc37f0aa20d1c3224eb58b6e08fc11e8645089f1134227802e9d6716dc2da809d1cad3ac60c1817f011a02d2143c04b009e0a1a757cd9f0ab63782756cd6f0ab6351a755c39b073e0d2a754c5f707521052753cd4919460b246af401f80d6007c0f146938cfe1a4a382c7850e091a5633f86949d4b13a43504ea3855209aa750c03b007a382a74dce9b00c93a7e0328e9b01513a762fa85788edf1e143b746c98f1a1b24032489b884e226c032476d8eda1e443cf4821827a020a373c7950dcd1fee410830f0ff51b2e36580649c3f1d4c36ec7970db928f62638a3c8da31b4470f829891ab0c3c46a48c5918a0c3c46d4e9b9d1e1b1a74cc6ef03613a562628e949d2f131c262882a9d2b131c5154e9394ca29c42618a349d2304fc08d47158f221c523c4c7910f1218923aac78d0ea91d263a48e8f8f2e1b42746c0e301052a5626f8a948d971b2c084877d0dc138f624780651c7a1d5a44dc6c90f1a1d2a37dc78d0df5226644c889b01053a2e06d80829d1305240414e87855a0aac0414e858d1618041d986a70c6a12da741ce6f097a16fc2298451046e3a06119802e9c270b0415f8e5a8eb3147470987588e9f1e443a74e7f81ca020a73ec29b050939ee14d82888ee31e143b84e79888a13742524e778d0a055427084a89ceb058c3b44e7382c637ea738c6670bde1a82737c5b50c7e12f2736c3b30b7d39ae30285be9cbf10bc2094df587520f926f9c68d1be60c2c6fa82bf0582397a72ece3d00c937ce34685bd047a08fc6f947198f1a1c6238ec7610e3911962228464892b17ac24a4e598bd61a823bcc7790b411e6e3468643057e0b0472e84be8d7f1afc3cd4e518d060e9c2e88e508ed31a3411d83088d8708ec2df44958d06125436187689c7f10b42a043058d1a08ec30183050c6e1a9a707c5e50166099a361c7590d421b0c30d87990d211e9e3d487588ed31a0c25484a70b3639623adc68d02ca0ee4707868d047e059418544958cfe1e9c3d586c30d7e1e643ad84948d831b043b4461d80ca38fc17a44958952129c2cb861d0d21124607d81208907124403f849488fb120c31a847c9cd30ed41d8802e8ae7151c2b94e678752394a732c2190ac5398e2a7855303f91dde3bb86a08eeb1b0c3ba85a08ebf1b043af4e618d1a1a723cec79d0eb5397e1dc8e5d876e00ba72dc3af075600ba708ce110eb50d2604d8349020600ba72cc6210d41395e2a88553005d39563d087478f0a1d1a3bfcdf70efd394e2f28e2a9ca31eac35f875b0f4e1b0c3cc84c70d2218742524e4f84760a22723ce470f4d393605982689c9716b42d18e4a8d431a043504e4b8caa158a724c7591c8f1ea43cc4e4583f617fc0ff4e4381e6044a720c04f03f617fc39c4e3f8e3638f63be86ca85c300f410c81bd03c50b5e16b862f05c138ee22584b881ef03e407b86449c730ae41824d758c6e190c23d4d739ae635d41c28d789ae70e1c1c88d729c6f00ec0a080829c6b06f40f04e33809e08c411981fc9c63086c10c82629c5f070c1204403880638b41bf83f7067e0f92716c39707320f92715c68d046a16fa714c5fd075216fa70ec04f1c39389e027821d0105389610982f29c4705bc64f4e21896a16fa70fc7970e1138760ff802d06fd386e0b482de9c3305d416f46f98f2e1be239cc219009e06f40ff4001801a000c000806506da1b14390c7950e711c7e33f871f0e421b0c36087990ebe129c254861d0b2e1a6270bc605083138563d4871e9c271ea43b14e118d7e1eaa707c643097d37ee3468dfa9c1b178c1334dff8a8a194c2e78dfe9c170ae416f45618a9a1582704c6870bc20eb434e862d0979381e1ad802e9c0b1a2c22584f9076612da701c68b089613e41d984be9c0319442e983130d2537fe0e6855c9bfb1a3418245958d021d643ad86c30d7e1e643d586910b2a1a826fdc23506111dde2d087ab0f3a1dda6fcc2bf03fd37de3d487a69beb12f4321830a9be712f42288453005d) (q (ReplayFast.packedGroup 6 0xafc11e8dfc9fa316cc2d586189f9f17741ad85689b6b1794134416582ca3c2a612cc251b2e09246da4fcd8c2e0ce27e5c0d71d893f2622284ac9f8f0eb425b4fc58442079a7e1c02903c53f060d28c5e9f7f13ec3534fbd827a047a7ddc07702353ede1be867708f53a963348ea49d331b2474c4e3b8bbe099a714c54f1c5113c62788e3a852b028c7db82949f73032c14980a31f6f3a3c3844fb5837a07ea7d9c42d1be93ec631b82d89f5f07742ef82629f5b0af408782da9f5709ac13381d7046e00ba7d4c651061e1a4a3bfc77f0d413e9e2258ede9f4b177c7884f258d1a3c927d1c8e311c213144754fa19c520dfa7cfc11d01ff03fc07e86449f3b0ea43028f7c9f3708e40fc8f998bfe0a127cbcf8d0d793e56075810a87df0fbc2d483e69f270afc11e830a9f23042c179871d0dc53dee1c1833b02123dec1a841ef8ae207ba7c7c13d043a0bea7c6c6f303da09b405e4f8b8062033435e4f898b5616f41f54f8785aa044a375c72b0dd5105e08382c905ba25f2208c411082d344e02480451a253e162fd86a68e1f1b1c38782949f0703942204f8187b21102773c4cf1dcd3dfe474848911bd3df62f28f289ef71cb43724aa78b022a9a7bcc3890d913dde2d485bd04c53dd617b83389ee7178c7b8c6570d393dbe1e583db0b7d3db609c80f302353dae09880eb08ba04627b4c3a907d53d9e29c84409ecb03547a74101820219127b1c0eb02113d860e081e29ebf042c00480a29ebb14e424d4f5b8df61b4c0514f59867e0d7a7abc6dd02113d5617381b903e13d4e10f81e29e8739a47a14f518442078244dc3910a2e034444d4f4f811602d27a6c3a909a6165a7a5ca6b098a297a2cac4e90b29118e331848909ba118a556cdd91ba2143c6b3442589c613a45564421884201842124f4997ba15c45d1477d872e1df27a3c1b9039d3c5612c81e08d371a6c32a836307c92a565528a951535189631284cb09a23c5435b46258c4a29827a2c28f013e099a7a1c5fd0b7d3c563558f149e830c2c16081209e2b13f478a46958c921a5279fc23b06153cf672e875709193cee2448a869d6b3ad46fe4749819a10a43a480a69e7303ec08e46258c4a3cca79bc32b13913cce79989c89e6b17f433b837d0aed3cce1958a8a9e630acc3c44625893a1aac3124f2f8cc21e22232c18508c93cb611882669e5708c41444f29846216fa793c155060123f62e585d311f93c9615c8eb51c713c8e70884a89e4339a42df4f1f8cb2158278ec31d14013c6e045802e9e33180c35346258a42189278bc5f312a13c5627b86249e270ae41854f1183ba158a312c6250d6d3c3e15c83069e1708fc1844f07847638e2312ca8914c2272418e86249df702cc2f28b4184620a6c13346259e0e3c2c27f8483150e29b450089c90cca3bec33f8f09126a294c75d811709120ac42328b410c493c3639286df02153c2e19389c89e13048424880fd060d3c1e3248a869e0b0ce410d81fb047a07146fe4f03810201f424d4f018c9239e277fc11708c93bf62de82669df711145294671822e19c42324ef9827e047a77bc327063a248a77ac21d0401392672484a89bd311746f44ef38c021a9a778c07708813bbe15c82da9ddb0ecc25b4eeb9a360634647479b8276046a3adc75b0f360c1a774c07709353b9e1d685969dcb058c76f4ee38bc61a72770c2351bf93b7e1d684cf09793b7615c86448b2b197c32485949db7172c32786909db3178426b869c9daf08d471c4ed183ae098a732c34306bd165e2f280b307d516562ca84a50b2e166c3488e470d4115f62bb857d0b4617fc7328ed103f53b562ff85769da707040ef4df382c637ca768c1bd0ac518963a886249d9f1e742524ecd86a23b2e39680649d93025c2094ec78ebe1892751c5db1d453b1604980bc9d8703ec760c13d02353afe11a830a9d7b3af425442978d8e1c3c14b4ebd9c921a6275dc23b1bf93ae626783e48dcf046437386bc9d4719542b04e9f885a0ea42074e8385420a7c041476b89860e9c3b54e79899239362e886908f230ecc3c84e238c921ea62e884c70f2e39243484797888a131c3cac3a709491e4626584b68f1f0a9c15280828f1b03ec08d478b8d8e1c3c14c478789e2112c25b47858b961a623c1c54d0ac215943148659043e16fc12981de882316c4208477d867e0dfa3bdc0311d3d1de63458e82812f012c04b440380a2100a3b9c5d91d451dae3418e788ec31794726473f82d6388a0e8c03503a1074e01a81d2839f00d40e74353806e0d4a1a8c03706a10d5601b8354814f00c405340a38062028a052c031014902a601880a88233011408c410b8066042a0f7c04703dd07c602381f083db011c0f6410d806604321abc03706ad07ce02381f2821300cc084436f80920dba1b8c04906e10db6024836c86e701241b946cf8f521b3a19ec7a906791b363d486cc80231df400847358efa1cd237ec77d0df91b563be86d48e1b1df4386473d8efa1cfa35dc78d0d751c063c687008dbf1e3436f472f8f1a1cf2383c72f0e0d1d463b587508e9b1e143bc41bb8f0a06ea3a1c7850f051cde3c8878e8e271e44389472d8e5a1cda399c72d0ee51cc6396874c8e571cb43a147298ec21ca2387c7610e1d1c0e3b087028e471e5c39946ff8f2e1c8a35cc7950d711bd63ca872a8de71e5437f46258f16) (ReplayFast.packedGroup 6 0xe0c19d836d06a21c8c39d504b8c0a412a74ac4ff1e313a4e74a8e9314b613245144e959d2a3a4a202c405081616fa13dc27b04fe16fa1e5c0e10796024405a46c781da0b2408540a78492029a179c6c70e3a0bca0f8c70303e1414603e808106c600ac0894e1f8262042470f848aa09303ec7485047876612f20e9c2070372074a81dc6570caa078a81ccb150ae22c7a814cae90a2e2baa813c0931cad40665af851716b91c5e2db87169fbf145c5df4f0da0762e1c5db82cb16312a8e0618b068e2f09a482082668daf18245ba4317962204c45bc401f8bc618ac34e86330c7e16dc2a685510486135c26a8365003e0c5c36b8b710e2e05c40bd8b4b04d2099c56c904101121c6416a80a316ea2db406086171f062bdc1d0839907fe2de45b98b7f08f619ec22c8aa28e2f007c36b8b6f062e178c315869d09ae2c44786871705860b2c1638b6715762db2786c54d0aa20d945b885b70a9e090c0b9826715b21c645ba86171737258c80c8a770e4f161453a4719877e033405447178dae05f400f8b11169603b42f1862b16de1904121868f0d620c644b187250e4e266c36f870d05be042c12c904f00c601745b58b6904de0a4a36bc5e30c561a742db8179066e099a18bc01f0bc618ac34e85b704861a3c36b8729062e1c64134826720820cdc16187168e3305cc0bc8b4a862f007c2f1862b0d3a1a3c38c817916de1b5c394824305fe0c5a38ccb9b0dae1ca400f8ad9066a1c625cdc6d70e52178c2db809f04ce0ccc38cc5e30b6e099c1349041058618ac320801f0d3a090c34782db02ee1c5e18c8b6e803f15342f1862b0d3a135c2a883650b6e41242a785530486007c38b8269043e41047ef817105aa043c38c8b57178a2b8c5db8037071e03248228133042e1b4c364804700822e6c759827d03f91c662f185b70e2e09a400f90410d1e18ac34e821f1fbe0b540b882c30a9e154c121829b063207f439287270e321b54813904516aa3c345a8502795c22b74786c133042e3c327efc6410c560ccc16d49638a9e258c80c4a478b02291a4b1c5890b0629fa38bc54d0bc618ac00f869d09ae15441b286410d1e05cc0bd82591d7e1c5c4b1499b8a9a153c4cb899b0b0a266238bc62b0c820b7c2a6854f0aa6090c199829b054a07f48198717176e2d545c3888105960bfc4b74717825a40ec813871717123f7c5a7502797362d447efc0ed208d1c5e7a386f90e2e3c3617182f292c718ac32082df0a9e15342a883650aa62c4c58e855b06660a6c1528b1903fa40ec58a82e312c52e9e1658f46803f15342f1862b0d3a135c2a8836509aa16dc82482430d1e099c1318173015605ec827801e954f04d40968b22803f007c5539021174e048c09a8127025a2c8c587849b09063f7c1d0846f204d2e9e8148ba716322c7458a8b1715760e3c02380cf05861b243928318974f40a4786806b0442395c5d38bb9173203a481c4f0d8a9a154c0f182c320a23c3407680eb165141460268e5701d23c32827c5b70a9e154c718ce3103fd2a9e814854f0aa62ea45db8b5716362f1410a80cf04422aec09680ed071e0b0c08586e11cba011c0ff8b9a803f40a4320854d0aa618ac176813305b6078c00f82e1010201f41028e57093603a45538ba916362f145cd9039819e0e3c02386ca95531b840844aa782660bb4814904f058e40e45538b17008e0e54067878b0c0e2aa2827c3190e4a1c6436f82f5021619ec591504d81aa412e04580bca09300f401c8268a08f04b481d8f0d9e1a0c6238dce5d0cf61c6c17a50458192410e04480a2a08315342a98f52a07f050c24d501381a603145834aa98cf64062553cbbf17960b1c5914aa38a9a153c5548aa71545269e2a6854f0cf6404a4d0c9a7134140f6165897ca07740ec58d82c5162540ee16382c9171140e65cd82c7162940de29a8f80a06b2f2428b8bcaa06708441058b82a0630e4c1c78bd2a05f03240688ae89ebf1b747af502d87be0d92815d00d14a940a601980371639409e2d685b5081d409616a8abaa047011c0218afa9fff18247ff5021842a082c5cb50018736400280fd01f16f22dfc2858b74a03f407c5f1850d17d1407e28b850f17dd407659185171641406e58f845d161d40662a6854f150e405e53c8581150140565198a2f0b0628b2809c9a11336269e2c089a69fe726642c1899e957715342a98ff2956f2f0433d8bec956b2adc55a858915752ade2c18585156d40462ad8b70a01f033c3c5500d8a9a153c5288583149d402e319863f09020fdc23f4ff9a0122df47fc8b78a013402428b851517d940265f3851317c5401e26e9005888a129a801c54d0aa20d8a800c54f0aa211ac1bf4fff84e21c3a7fec3d3073a0d827fdc2e716553fe62888b749fdf00ec7f74ff780ca1cb41ab4885873a03841eb844091032e1c2ad8bb890ff15342a7887f110216044424f8181c23e027fac2e105093fce11081e29fe32db45b382c916212f865f08bef08ba2d1a7f7c0f5011a395a7f6c6550d393fae0b0815d005d3e9632c8fa49fd313a426f8a0a9fcf28242718a129fcb168c2d582888e7b1cf43ab4fe385c23f547f0c5df0ac13f7e09f84711fbb0e6c24b48958cf6156c44a4fdb867e0d8a7ecc3b308293f5e10e81fe9c8704e47214fd5837a077a6d1c2751b45118e22284629213194432789089fa7))) (q (ReplayFast.packedGroup 6 0xb3289fc4d11be539ee3018e7aa27b1714348513b80ee0aba89cc379069541be24d8480a0af0aa482b4faf85363eba2bec56120de15f2266c3ad099a445c31684b686fb0df47014fb78e720a127d7c2311f5d0df633b837d1f6e412424251378cbe3962708ce111d4944d67ed83e4a22f178488b508d9f7e16c484651339c0a05b470151318b66099a7e3c4cf1f8d24f6277893ca25f0d6c1a5512d8bb2099a895c29b0671431626790c4a253059c0be512784360aba47ec8fd0d214496315854d1c6a0b62891c0db1d8913ee2688f728897112c27d84bea24316f425e511f82c6380a88ec03d00760b7a88dc4fd1de53efe33a8fbea23318dc3534a938f4639322b9c4ef152507ae0f58572a22f133434e51158bee444e2178618a22317e43614f4d8bf23d32887c39f0935443634486030d85442e0b18f0ea213438475451078bae10bc7b45105885e440e1d483e8a2030a7487fc2311c1d3ca61ce83669b6f14546db4edf8bc6007c7944569807e00f42b4445388a63b7a87ec3ad07d543ee0b1823b1e253cbe2a38f2ea1f316d432250eb899643aa87bc5fd0aed43d684e8644a1e7013c028857ea1e317441d383c689e3132c0b184f0a1df03b408550ed8bba1592875c3b309e612ea874c35b0ac142ee30283b309e612e411c90ba9cdb181473650998bc242623c4c605081d16762ce8788a1830aec86050e78bf619cc2bc50e581ea044a1afc39f06bd13de27b8ef2a18308cc86043e787de0e5c1f350e3807a00e413050e1816202b405e509f8056059a798c6651e613a7633b8e9c9abf037c05a4c8783ae09a2640ccd9034e319262fcc5f19a6069c6b54acf98ce336c0d38d829597427c0c8818d190d2b265648d5f19a2069c62e4ac9990233f40ca8c3e83b319640ec4ac5959e2b142c18ac887c3162456543cf879e0f842df50df8b4616c41f250dd8306037c75841d98bba15840ec8562a1a31584868835ea1b7050c08950d78b12435a0fec21d03f9436630282849d9316cc2db85bd1d9142ee85d84b6a1af161456150d59aea3a4424250d386be1582725cfd51c95434604090cf83be158a703c3ef07d600fc72d41d983b2381a866c65f0cd22952767cea5088a13a476787aa9f63189c7d84ed184663b42865c31d139d43267de811f02720b6a863c4cb097311447f584b90976114c1dc802e88a311441db84b6a18b0eb405985e507d939261d384c71c923b6a861c3471d1943060eb81c8a17f153c4248e56a17718fc2df508585723afa82bc5d9046a098a7a9c5f904620a742ec828505c2098a7a6c2310bb216fa75ec42d1e9936d62f28db51ea6099a3d2c3a7098e3af2383c7070f491c9e2c48726a09f04b482b4f438a9e3d0a75ac68d1d691236098848c9d9b0e0c7664fe98b4a413a7c8c12f1f211a6e2f0869a913704d444d4eb780a23ada7f3cfe91fcd3a362fd90ba974f04bc84246c7809a3a32312c12f0d8d029e06580a686df0e3c1b74207840e2e9a2a5c12d021107be10581ee8a93136c312433d8a920cf20ddc54b03751b362a586cc9fdb17747f64f4f81aa3d3a168c22105a1418e09c9062a0b3149482c504b8cea3a527a3c2071e8d1c5e2d287169f0f05047c34f15843e3c5247ec5c511f93ed606a904a843308647da4fdb872e3f6a85ec39f20053e163398f849c8306f47204e35807a38d285dc6730aed32060c681911901427615e909ca173396c709815b06153fb626b8fec9d0302cc2a683ad0ef20fb42df815d02c20d6c74050b789a2425285ad0b514e242e453485c3216d42e685a8a710b82195434e86b114da171c26b8a2aa16f1ac453650b58b8a29b485a86ad14e542d619589c29d13088c74450b38bfe15ea858c21f03bd42be1af907d06c542b61d084968e7b181405e448b8e7a122a855c08100f6096478a8025016942a6022812b0d913c7e0ef8f1f03c10746105855b03720742853c6050825429607681310211428e2ec8618a1430364762508585920432386c5a30b66098a378c70d0de1026e07090848133026c04c85bea13f34140ca8c40a13b0aec017509b8bee0ea42eb85be9d1b04ec7464edd8d1a3b7284cc4d71ee1425e0af815b1cad0a2e06c809685070a2c2d98282a12b176c7f650939dc2178c317869ca12338e432b85ab0d39423e301823b066e0a221f3c3e707d617747ed508d889613ec25b508b846e02727b1c1251ec54226747906aa10f156c527508587ae02d217ac58305e9420e1eb835ea10302441bf41018206040283fc0870182029283ec5dd0ac5095e12b85bea0f715c41b950798736020a836c0491d313d5e36c873108451d4e1dd80a48a670224836426b8a66051c24d426184c216ac13546eb82321bac1b8448d891a3d5c3a9507782920bea83ac1ff1c8a15da839c33b06d941c60bd8266a0df0cfc1cb835ea0db03341df80a4a0d7022405250698cea13fc77950678dda06c2832c33b08c20db2831c0f30239003600680a49ef301247bc50618026006c041505f870a108a7afce8f1ebd41761a083609d9b012419d8ecc85a30b440f1505b8efa02462fe8578811f023c04885bea0b30e8409f846f0925415e01981b10dda1bbc36e86c9000a04227eac2191fa9415603c8081016a009c1af46cb80661b2a1b7c33b0ae20dba7a7c3db1e9d414e1fa84010b7d3d9e1d08f6686a3) (q (ReplayFast.packedGroup 6 0x46c654791af8b1229f2745c3a11d15351e6a38d57049230522cac4450b29466e21684109dff0ecc77f51738c020ea420c4e5f8bee014402583a91cbd17ee2fd867321e543ee034806d092d286e1cd83a1081d229650d911f114922a60268051090922968b98a1b114a22a427784e7153922a68a48a1a914b136c45488a521f5435631b90d4943745cc510919b09ce286a8cdc4cb22e6288470284ef141945ce8cd84db1de60ecc31a9172a337466c8cfd0691419466e27286af143545e613d8096a0f3014483c5161823641ba8abc3a907ae0cfc209512181ae44168a883389dcb058c7728643060d43ee0b1875aa1f3112c2d88fbea1eb04f479c4f3f88661502785c0bd1d8a3c2a77fc60108313b6e1cc837e87730bcc34585b5077243d225fc68b21f212fa752c0ad07d929561188a54986b32540c68c349d2b17548828ebb068218bc2b04c7d98fa063467a4e7d9bee1e9c22284e922ae3a9252ac6031cf91966046802e8caf0bcc01e803b05b9118e1b484628b1b31940d28cd886fb0ea48bc420d841a0a4c38586fb0d92001c0e742f3a1f63bfc32c86571db60df452a8f3f0586191c313858d14da2804425884f098a0bcc1908a531d2a24d287dceff06fa189c356911b14c13c9e49a831b1391188e0aa8f270c46129a87bc31d13851966357837c8caf195c32c837d0d5a458276dd10b06fa1abc32c86570b1a458476d858d06fa189c71c85b30d4e3cfc1be8a550586191c77f884b109e29b426282f309fe294a77fca550b123cfa76dc58d14aa3cfc2c48a608b1f0fdc1a5458d8d5a0df2179cedb0f461b043cf87370e9e138433184890b1a163c77f82f30cf93ae60df824086fb295479f8589233e2a2c79f8eb90c8e29548cf90fb21ee44841be8f35208a2962890c583150943de79f8a550b06467c54290f7233e466c53350f78c4e17d42bb836914aa43ec75c837d233e29cc78087a30d821e7c39b874f0992218442e8f3f0b1e163416186471e6a2964331848909ca19f41798467822e119a75ccf3f14aa16248cf8a8b21ee3ae48cf8a671e7e43ec52a8583233e189c5428a730bea15dc26283691db61e7c3a784631e6a296287bc6b5233e295479f858915153ae679f8a550b06467c542862721ee295479f8589233e2a2c32c8fdb1d7143ee8cf865715213ae61d985d7085e3ae23c3c4cb0f0d0df68cf8a3706fa1abc515437da362448479f86570c5a140c4fa837d21f63a4c5148edb02aa1e643d391ae86fb136c27084e514520df451351b18cae28d2890c657146a467c32b91b1146e44843578e92a24318b489051b1a362467c51b51b1a362442c51451b19e7e3e1426d8edb0f321e9c8d7814d1e1d46be253844520d2289a8d6c32d065624428d5c4ed14b546968d289faa35317dc2075135a26a429a128c2510196093a4dfc31f137d469e1bc840ea24313040b191211e25469618f89c2a3471624473519fa33e464a8d0c32d1271467e196832b1e0e2442648c1931921464e1958325135924960b983e49233246418f8924a2e7058c25f4a5594aa0c948c9910193960ca449b4a5594aa44045374a55a2e62a3c79f862f0c4e446c779906914c6136c52a84c5088a3b6c3cc87a7094e05340aa83071405464e7838a02a2e7195c54651018d5e2a3a3cbc4eb0f2d43ee313911a9e7f19644e28f3f064e24ca79fc659138a3cfc52e910114fa0c7c87d89fca20319644e286271e7e446c52e4f3f8cb23cfc53e831f1e0e27f279fc65923263cfc26286af14d13cfe31786591e7e189c88087990f4e45cc8cf51018cb2464c32391010d21467e253844520d2293a79fc14d02aa3cfc4fe51018b8a17442e98a77145a4404472519d86f212128cdc62d0f210bce28d851902660344179479189e61e428ccc5f9232f0a8c30c519588de120a8c9c6590cae29ea8c8c0d70179463e7ed8412a31b0cac4d850178e4e405a8b0ca8922c22a32563c5850b022b1a8c5c601081d46261cd837ea30f03ec714c09302cd18a62fe86270c5215e4714821b038609e40fd5185873e00fc02580d91d11460e160830aa3030ea421783e49d8f1a0c3b584451d8d45068a0879ea08b13ac3d44e6b847639aa549c75f15253a6e74d9044a24b0e9c3a651118c824492882c68d222143a62ee90e89dbf175c88242d18d0e3b7a0e0c1c105a13e5e0238f96882f0bb420b517f80f211028bec3a709860f1a2bec5850afa2a128bdc27d0af545e6217840e92070c344814eed89fa3bb28bbc1c3040545d61bd8576a2e7136c78c49998b0a160c4cc51718bc23dc22b4c5db0ad13ba603d8ee8a2df0c6c4854ea3869a3a8a71fc4f51c7d45b652d848914950d8619f8360853b0a7430c516b8bee104a8b4c41d0b8e182a889c5d70bf20a8c889516787fa16fa8b2c3a907d93c862fb8f20a2c70ecc25f4e6d8d1639b28b0c58914f5457e34583b31cda12f40ae8e56845715142e6822aa2bb0e9c2618e7684571a142f9822b0e99411e3169046a2b7162453451458d0e45128acc4890a31455e2cd84aca2ab01c408890dca2a7101c2df515180f201dc17d514f9c6e060a8a6c0f521b5452e2fa857a875f02b41d783eaa28f177472d9147005d38ee11a8e3aa293058c875514786b60f928a2c6051dbd15f633b857c81fb03f40905143822601f40f144538242124422951418e26) (ReplayFast.packedGroup 6 0x10c5e88b9d160609c4040839b1cc62f5413e867b175618643048a8684e300cc0a28bd3052e021c5dc812f1cba010c581804917a247642048bd517b2142c0238b9d010e2ee4097854d05ea0b845c582c904e21fcc0d881b716e10bd608386410a9e18ac39c82dc852f0e041c8838524062f520a2c087052e05145ac82f516e204660c5818702310bd619b8bab1c4a2e2c0a28b5901da021c5dc812f084e042c371871d042e1ba417a824717890bd62a6854f117e0bd446046e99c4a1ba217ac087177204bc17a4e25828a2d640768087177204bc213810b0dc61c74083854d24020b845d58b9d05c638925d3c0890196028a213c08711362ee20a2c0871772226c04381070c8218ac0a28ae5084e2e2c16e8bc50e2e093445c4427828a021c08385b70a9a16942a99201084e099c0f24145828a05ac5b8489b858e2f12374c5b70b4a098a213c087052f041c51e42718dda1b745d3408784e2021c5b88145832e064c08ccbd907fe2c0a043c2971756051413881191d1e16d431f85a50c5605ac0b68bc515ca0fb45eb869d0496032c051808716060ffc25b853f1d250a5e0a281190dba15342a9829715ca00e40468f1517162f14165816b16e204b408580e901d6395c0268b38852f04647478427052e2c0c04380a3048647b43638b8a852f109c14b811923e62e2c1988b71025a3d7c363c24d1789109e06486e8852f0b0c55d8426828b0a5c5b881191d1e2d640a28ae50d8e0cc45d546c781963d44821429796b204b4363414596b20a5c44d8bab028a1b1e5e280ed02321b7408582c305962aec5c54145828a09c4070803902321be4098812517aa2ce41d08e270d8e2e741108b8b178a091c103489b84e200e407681190dba088c44d810b026204945ea8b3907421b1a44dc5530a9a3c54213cb8b05962f1214bcb7116b20a5c0c38b02852f2dc45ac827107fe062c5ec427182321be401991f1173a011c83d8f6b175608248528b71025a0a5c13682711606413421390a523e22e747b58bab0412011c818803315ca3d4474d44279ed62eac8f88b9d0066011c08c86f920f608248528b71025a2f4c818829704e22c0c13686090d921d2c762807b00ee226c2138bd50a06126a14bcbd30c1240c414b50a59ed62eac08c86f923e22e7483d86dd1d1e16d42d2918915ca05ac5ac91c502f22f5c1f28e6f214a47fc7495189813e3d4482180a916b247ac0b68bd69ea315342a9824304923d445c54f6b82321be48f88b9d20f63a3c7b58b0323862b9404380a3048647b48c48b8aa387154c2a68f15171647c45ce81190df21b745e282cb040e090c8e1808d16b203b4085812d0dd1470e2da85a51abe0f940b9817916b22dc407691fc9ed7046437c91f1173a41ec36e804b23e62e2c7b58b71025a470c01c808b1cae03a45e292078596042a8e1d1f1173a046437c907b23e6470c5c551f38096088c08c8e8f0a9a154c01e8abb03c23c54161824315ca3d7c821812516b2409c59c4f6b82321be48f88b9d17163dac8e1cae523132f1412682069ed7470c7b58bc4a0f72f4c2a6855301a6031c06680d117562c0c5728b711e2a470c5e28b8b1ed7090c1034119a3e200cc5ce804723e62ce4092820b240e1b1408c8f6b17a504665ce91f31672481c08c873b07420e645ea8bd108ba41ea7b5c0d301a22eac374c33116e104665ce91f316721ba431986410c72153c315811917aa402c75b8bd105d23daa08ccb9d23e62ce437481490232115c8c48bd90a4a124a08cc0eb024a0ba408c5207967240c41c48bd107ee0fec5ec81a7160547ce5ce833317560824023803323e6482436280cf240d48260969207866a2dc28c4c4570a9e154422d846117aa46245e85205808e082c36251f3870247cc1c49203a3b22f42900c6410c560b6c82051ff8a7a2f528e1c5b50b4a470c7b251fd825a042a8fdc0c3019e2bf28fcc5830b022a1a4d5c9ab030a061c57951b58096013c1464ffb8a9e154c10d81fe944b3fec5b649ab9656066457b49038076154c2a8809301ea00ba462c8c5144a240c4d546578c82195c31591b49ff73fec5b451f5a3ea2dca8fbc39507262f8a7fec54d0aa23ff28fac57116d147ce1c7839517a947c62a785531fad47be125824d170947462a6854f23a229f28b7c55b1721425e2db8641212d25ce8b78972a3db15342a991bca3d72b941e08bd2a3d32dac1238b6e918b2314189831112e5479e5718bc5077e2f228f2c54d0aa2400c1b284d3236d2af651d8abca3c72b645b5824916cd47861388b6896532ca457a818d1695477e5b38b6d058a2dba8eec21b1cc5476e10980cf053147662a7855108e20dfa8ebcb830ab62e728eac4c9146d474e7008fa911b547465428583151d425e84b830aa02340445b351cfa06a2dba8e6c4c31565472e079808b1cad28f6320862b05b528ee51d84c5147928ee55784c914753a962da85a51d4947062a98551238147261648b90a38f0ad418782cca38b169431581790d39470e0bc83e4a3833fac73751bf89ba2ac2566c5890b022b328dec21f03c11b5e36b8b6aa377099c0f051b99726156c5eb51b78b6a15342d28551073a0fae1f583649d372dc45728b59019204b474d51b59f5a02ac72b511d971a156c5e8502781f6409a4d4c2c7059236524d2c9a9133a160c4d24f2585e6447479251b39516)))) (q (q (ReplayFast.packedGroup 6 0xcd458082db0c322bfc16389a687d71fcc1f5852d0cb2466a1f5c2f507d61fcc5858af10b6e15342d285530c560cdc19a8a3d16021a7457e8e0f15fe07941638af9048e230c45d84c511790fae01f85a50a9e154c2a8862b1cde3fac0b18b010d3a013c0288afb160a15c419a8a3d0ff6228217ac90307d5029e05b808715ee240c17a8b67042200d4025803f0a9e154c5ba83930e4e42f45bc8b1d16d61b5c5ac80d3014e1bec8548b2b01e6395c04591e31fae2da47a382c31c85029e069820f16961b4c3a580a716e22df2053c54d0aa240b41b28ad9077602240534b71a17a2de42a685510a222cec2144b1d8e4e42f45bc8b75009600fc2a6854f0aa615441c08b69163a033456c902d01162df4017851101e62cac1998b6d0cf60b9c53789eb0a8210248fa4b1d85ea2d9c1c08b690372036439390bd16f2083c5ba8393042200d4025803f0aa6154458e8ad9011600bc0798b2b02562dc258ecb69008e2d2c5ba839316ce084401a854d0aa2022458e86c51d1e1d4e3a98364963b42f45bc813706662db2393cb7507262c443938ad9019a2c745c5812f02622db48c28b7897170bd45b3838116d206e40238211006a00fc2a685510d8a3a3c5c58b4b167641aa5c5c38116d203640258093204e2cac5b8c2e91f2d2c765ba872715b20334588839305ea2d9c1088035009600fc2d685b70b4a1b5c30c91e304ca1f0458e9027165604942a6855116761dea58ec7c115b22c445a590430da62c74364472796221c9c58ec13116e11c9e02585510aa600fc045802f01d22c445ba82f516ce153439380d316d60e045b481b9209a09b45c5810b0db61bcc0f78b1c97170ccc7f8475796ce0e045b481b901d2022c06a8b1116560ba47c68b6f0db6481a393c5510a9a0d9417a8b67042200d45ba8393171639743ab86c90e960eec1ef90bd16fa0e4c2a6854f16f214442148727091d2e2e2a6804916392dc685e8b7896b32db433d8b5885eb0bd45b6821712062dd41c9854d0aa6154485e8b79026e19ec5ac8f1523da2b6412183651fb603341dd8b7300921dea5acc5ad0b4a1b5c30c8a8685eb240c5ba854d0aa615441108abb204a07841618b11217a2de40988b59205a00cc12183930b6e169456c8267019a3d7c90282f516d12d662da85970fe526862a789a113352cee1dd836496730b9c7c84b1d9fb62dca05bc0871206021c05b85ad160716d432c841287d705d40bb83ea95cb16b42da841292070e74801489b86221a623f9c54d0aa20d921f5c5b50a9a16942a883ea8cb315347ed411997c2046422c845b167504665ee84611685041e02680fb0cb1021e08c81070a4e04640838539010e0e162da85ad0829021e3f98b390096021c58e890307091fce44d8bd30096021c58e81190fe62f5c0838503007603cc72b808501162b948f580cd014a1b64398905f17a222fe1cd91d89137046429c8106870b2d6444d818516e1046644d8b71117e2d6408c8384917f0e1444d8b71020e021c58e820f160606542948bd8870b2f5444d8b710fe62f5c0838503010e2c745e9839101a20e145ac820f02de2c0c57291eb1eae41fa1c2c89b16e222fc0438b1d00760e1245fc14d11361fcc0c0489b836e041a1c2c385030e2ce4581804d23951fce0438b1d02ee2dc40b88b59020e062c2908bd8820f021c58e8f6d117e041c38e85b50b4a18ac59c87f311362f5c34e8e9320160f9238ec6330c7e01340288480820f22fc083846f16721c7445f810708de2ce43f98bd7010e2c742da863f02d21ba625e85b50b4a18ac3744ab59e962a0a509c5a50c561a7214bc29714dd22fe0438b1d20c62ce43f988bf1cde05a438e48bf810e2c748318b390fe62f5c2da85a50c5622fc5b886e982ea1ba245fc087163a418c1c28b388fe7021c3f98b1c9137021c58e803b23821fce0bb871d870a2dc2374c3ed0d3a3a4a363c04b1e35189630b8f82884f0e8481f4385810e2c740c2818d16b2083c58142978a9a153c55a427181e6395a083c1070b4a18ac34e85b50b4a041c13883ed17ae18fc25b8e9284e32f640838bd704e22d6425085b50c7e12dc0438b1d0b6e19040ba8b71178a0c2c28482ff142509c60438b1d041e2c0c5ec8169032a2dc2107c04b120505162a785511db5041e0438b1d020e05dc5b8410797b2041c0c58b58820f021c0b88b1c810f05140438bb9020e084c1078bab24022e2a0a2c14517a6021c5dc812f04e22ce4075842702161b8414b86fd07090a5e0228087177204bc01986e120623972138c14517a6021c5dc812f0066013414b82710dc21ba438e8b0300861b1437c87f317160b24312810b16b203a400781cf0cb21b1c57246598aa6154401c86588fe705145e986e9052e021c38e8b03020e190431582db010e041c9008bab00862ee409780330a9a154c17081e5173a090c7ff471d84e21b840268087177204bc38e8b8b007a409c5ac80ed1136042a38ec2710dc21c745d5814517a61ba414b804d010e2ee40978033059218940858b59000a003c81386c500721be45728249039d1c760268087177204bc083920117160b24312810b16b203a4813807102351ba606980d117560cdc5b84271828a2f4c37e8271070b034c063907b17562c0c5ce838184360bd613e8e6284e305145e98297010e2ee409780330b5a169472e8049008e) (q (ReplayFast.packedGroup 6 0x4340838b050002156c2db86410a9e10cc21a81af23e22bec580830b06de15c439d89ff0df2074c18681d0835f030c05b8b09000202a42a9854d1e2a2be42ad86410c562bfc14b84170a262bc40bd8b0a821b030c58280010ab618cc31f854d15e604341d084331612120422e81af153504360618af3000202a42ad854d0a9e0434584900b08ba2a842b88ffb15f504360618af30002156c054805f017e15342a78ffb15f60dbc2b88741111a1c0c7448f5515fd042e00080a9018602dc2a9854d1e2a2be42ad86330c7e05141cc83f70216043423f852f0c2e3e02086c0c3015202dc00085530a9a3c5457c855b028a0e641fb810b161a4764584850d0a9a14d4534410b961a15345858e050216041c57a84a114b9042e586819115e502de1fd85a5015202dc31581730d3a00040258fef0c7e16d41ff84b7020e00e40458e5701d20e042a9854d1e2a18cc2a78485021a042c5878b2716262c5458f855b0ae21184550410d968a06445f9410b80ba0184000854d02121b6c37087210e6a042c52e8a7b098e0d5a085c001069a44741b791d6816f154c054854d1e2a0ffc1fd80b703160e0400086330b5a16dc320854f16a22d3c5ad836f037215c43a086a7061627fc38191d1064607ba05bc18916c502a606789a123f603445d780a903220ffc5da40a99662041c1ff8b5303162ed2031c205042a084403140a7960a40045864087821a002636e90668003021c85e810b0002002410591f11745002604380b70a9a15448168008806715342a990211e2a40ca004c001041600240858087016e3ff405380a91742145c01940a9a3e2042a031c5b70a9a16942a991bb170900ce031805f040a15342a991f1162a2b748198abb03c20b0c1218f5f20cd0026000810b204a078a000c10b010e02dc7fe91f7014e15342a8800117c603440048033205a0d94575817107762d7c83586d90e6210a43048333176100ce0008b1d17ba00240538087016e3ff45f180d1154e2c8c0198f7908450026043854d1fb6042c1768753134e000457580a7010e02dc7fe8be301a247dc46187f30776400c0048b5f030a41ac5a186d30d923db45534009810e02dc7fe91f700021d4c575810b05da269c46187f30776029c5f180d10a9a154c0408171154e1b1474780a9048607845c8824d206900060858087016e3ff405380010a2e00240678333175d002605380010216021c05b8ffd23ee2c7446181350a9a154458180330d8a3a3c36e8365010e02dc7fe80a70a2e0eec1ef8ae9014a00242a54b03814e000428b810b010e02dc7fe91f7163a230c09a82ed0a9a154481683651666269c57483bb154742243624001810e15342a88b3b016e021c7fe91f702162c7400044238dde06c405340019186029c09a82ed010e3ff401f854d0aa2400c1b2806d07be40bc4d386c500ca3a3c398842317b62ba48358b5d014a41fc0008b0708ba409c59e49a7806600d40188aa315a5230e8f8899a8ea7021c05b854d0aa240b232cc0ed0d95042e04380b70cb2042c0538ffd0a9a15441b283df15d62ba4570867b0a2e134c53746598b6e15342d2854f0aa6081410b821104162e1c5cc8e3103c1042e04380b71ffa042c3a980a7019200c446191f70cb241b45dd410b8ea6029c06480311186021c05b854d0aa2042c4d38b2306ca3f6c1dd8bdd1ef21b4c5814b33964205c45ae49a78cf629bc043854d0aa2134c1b2410b8ea6029c04f88c3010e02dc7fe91f70cb2042c33d91e514dd042e0858bdc8ea7029c4618087016e3ff48fb854d134e40743a98bbf02163f6c5ee410b842e029c0648031010e01247bc86d300621b1436e854d0aa61544801836501020eec052877b0012090c08581e123911d4e0538087016e3ff44d3901d019200c446191f7007e145c5de82170ea62c745ed80490d8a1b742d685b51ec62cf4026902708252c7632c80868ea7029c04380b71ffa032480c87530cb22f6a3a9c089006215342a88f790da61d4a4d3c0a7019200c44618087016e3ff42a6855106ca3f6c1dd81712032022405286d3134e3de45ee851717b5269e4d382171fbd2c0e052907f01122c241078b5e95472b6c8128ae0934f085c1088bbd204a2e3a481c54d0a9e16242c2888c84e3013413846f183621bc414940b7810e240c05b49a1819e032456f499f826a049c5a140b78b5a021c5818087014e06b401f804b016e395c04580930301266e0248047173d02de05b8087200601ec2d685b7004647c4199828501791fce3f9808683c747c481940b7816e078a461c1350ff704cc5df4727840a398c81946fb81a22a8a0f1c54d0b6a021c2d6918e816f02dc0f1459794d6160c53441e3810e1fcc320862b0aa6153480180810b6a165c0f082dd236e438478682f50b5a16948cb40b7810e196405385b50a9a154410783650b2e1fec72190090c6618fc240854d0a9e405c81580b714de1ad454340b78df602dc33d8bbb08ba2cca05bc1851685029e04380a7016e078c39347fb8c8215342a9862b05b2078404090028e4f16b42db854f0aa61fcc8018081236e438419b81ff05091bee5af867b16a9078e05380871ffa16b42a685a50aa605dc8018081066e0cd451e861903c60fae78682f58a9e266c4d091f90b12267a05bc0a7016e021c17a83eb217a3ff45848af10b5a19042d2862b066e) (ReplayFast.packedGroup 6 0x42c5b3405f801e02a431f8641020a02fc09c863f0c82041402f800f007201742da854d0aa618ac0bc91c5097a028406380c5028a14ec0538f151ff6386405b819916c102de000834d0a9e2ad474983bb1d4a395c028903900a200040758f7b0fd22f1c1658b8c814f06645a940a18c8216dc185863f0b6a05e425e8001238a02fc02e854d0aa62bc45858af501d6028478a8afd202614ec74983bb1ef6067405340a1817e05e45858b01238a00e432085530aa218ac70c81d280bf003c01c85b50c7e16dc320854d0aa6154431580a11e2a017c0868105035e05e48e28e19097a0c2c05b8af116162c040e9caf905961fa44b58979130a00bc18884c7015602b446e40b78c82003c050805f021a06bc31f85b502f212f431585530a9a3c5470c91c50002031c0a280b716462e445e581d18ab640f20a2c19916b902de2a9800f0a9a3c54000809f2016051405b8b132036421a05bc001069a153405b8bc7171a447481e40b781d6117405b41af815204e64d58b4a821b154c2a68f1500020d3431580a90c8205ac5888b6716de042e16f82cb202225f202fc553001e153478a80a900ba017c31f8641017e04140b58756814318fc315800f013e02a432085a501422dac5bc8b11018a034c0758af716ea0fec05f900b16e604140ae845d02e61a7405b40a1801e16d431f864102f205ac8e284bd020a02fc050810b16121174086410b88ae031c0628baf1762051422e8bac81430184085810d018e03145d7900b0141043657e8b05021a404a085c63f001e027c030863306d2120405080c515e203ac58480d3016d02fe01c85530aa21b1a05bc05d00c200042a68f7b149e387c2468a571496130c2e6864b0d22395487840a197622c5c5d980eb1c3e295c2628a4a801f02a402e80010b6e169405b80cb017e042c8058145001e2eb45b58b311762117409c8177162e099c0758f7b0142237a09cc001069a16d42d283ed02722eca007c0a9035e003c7fd833116560ba45b4400f835e02dc06080a9001e0e041988af6801f06bc08580bf20160514054805d00c2017c00081d106622de45b491f516e60cec22e83710dd61d0400781f083a306bc0548331165506be08580bf201605140548ffb035e0cdc5b6854f16f247d433d89ea835f3fec19b8a248217042c05b40bf816e02fc085c0cd01522dd40658337175d02fe0e880b70196030457e83fb017e051c1d0810b035d074619b80be837300041a6855b23ae22041738b2e835f18cc31f83ff090a124a05fc0b7019603040548af716d60ffc1fd80a9070247d45b9804b16560e8405f8001069a18cc31f854d0a9e2dfc2428461154221ac8088e89043e48040a18e8a821702dc06580c1019a02a4000834d0b6a16942a7810b037206bc29d81450a5e14945958af716d62dcc5be8b7f070211841e191f507da28e20d7c0cd015206ba0dcc1af0c6618fc29d852515ee0fec24241af8a7a2dd2085c6330c7e042c27a847e821702dc06580c10152000408581af03a2074c0dc8b2b0a5614dc08c81391689074e000854f16f22c245d8852b0a6e0e0408c8bed1e920f0c51c41d180020d342da85a50a6a0fb20dcc50301960304054805d00c2000429f8af716d62dcc1c0833b08ba47d42458370835f042c05b80cd015200041a685ad0b6a16941f48b75167a2f6c5f1845d035e148c20741af80022f9c09cc3c3144d042e05b80c1019a051459e8b0717c610240d78be8816f02dc573810b027202a456c853d15de2b54319863f15d611fc0d7c45b205504e60548ad90a5604e2086d00b0289042e0548ad900020d342da863f021605dc0b486e915d9042e05b8ae702162bbc08681450271043605b8ae702162bbc0868ad48273102457480c715a104360548ad900020d342da85a50c56043456b816d07da2bb434e8e051d2504360cc840915a1042e05b8ae715aa02a456c80610c66136c0858ef32266474427391aa82172b4c07586330c8218e42a7862b1d6e0e6c575845b021902de56a81a9016e2b540858ad102722ba40698adf07022b7456980eb01522b6402f833124022b847868b3882732bbc08583ff15a10436806848c821702dc569800106762b540548ad900c2031456f810b0ab62b6c1989200821700041aa872d0dca3d8a05bc0b715d2034c56f80a9066e2b6205bc0a915b202dc5688169033e2b5a05bcad5041e2b5c0ce810c8153032406180b7205e2b44054810b15a904361ff8aee82170ffc0c88aee8153032405b80a9205e030c568838115ba0fec57385710216012c813810c821700042a6854f007a042c445410d816e03240618ad1205e2b5c1ff818b15dd042e2ad8ada820f062456b40b78152034405f80b70df6012c045838117922e84083810b03122d72085c5530a9a3c545c78001069a16d42d28fef1642081c12189250169041e06880b70aa602a42a68f15171e1bec1c08ba10372012c01c808b1cae03a402e86f70dfa1b8408581071679042e5e4803904e2481c590410780be02fc1748f8c816f030c05b810b0152154c2a68f1515f200e42d685b50832043482c8039016e154c054854d1e2a030c57c810b021a013458280010ab6018405f86410c56041c0d78afb043647c40418aff0272105c57841af80020cec2ad836f0e761c8c1aa4107807202dc2a980a90a9a3c540618af90216))) (q (q (ReplayFast.packedGroup 6 0x1e7c3cc876f0e0a1c4c70a8dff049e09448e382cf06020e3c109812f0cb101c635891b280df004c31e8e130d85016617982d880ab0bcc15e82de807f04ec3c6403d84760a1201dc013009a2082009c059103e0454009403998b609d46a540198b7a0fa200ac6512279004e009820710bd004e01d8013007a1f6a009c0750026005414780550076006200ac1cf00260a3c01d8071002a00f487190690f6604743e883131c021e7c38981cf0c9a00ec038803900e60bec3e582b305de045c166824917fd00f603a8013051e0a4487183270f69006610787de802f0bbc5434013807a00fc00986270ce6159c0f79017150e096c44740138c02004c01d806f017a3bcc26d911b09ee41a40f1883900e600ec00b81fb039e1944175844500ea00643ea8327101d01d60f7803b0fae0c9c409401984ca006403a85c5052a1e843cc87430f4e12941d2859b0c16106c840841285d700ec3e9832710190a5689e8265898a20f2106c193034a333a0e7c207100a1abc3f88055100620040f790690fd61394132867322361fb471187e3041a073a132c80103de1ff42c287f883df214c10381ef0d5a20120f7c6ad007200f43b982070f92015410388ad062601c4037803d00e601d440d82fb05de362c0e681ef1131096e2c485831139083e14890e30f8d083601e803f21d9081e01d87cd065220220f7c5d503dd07c61798e0a83df00f401f8564822b0bcc75040579cb2391c89e403b8076078c429864900ae0454404831f103e3c1c3f38e010626073417782b322810456421820703e21e646fb879f0e6e1c540f7803b03c6214c324803d007e159c2b286270c5a168c2ea865f1012211c3f3884d0af20bbc159913703d219f426d82eb090e045422d847f1071081e01d8f07103e0c7c40441f183c6015c2e988530c921a4c18881f103c6015c70087e683e33c1c40f41ef90a6210c01e803f0b0a15942ea884c80af015c3dc41e390b20156429805510861624358884c83a70a247228282839f1fd42c487fc835f0e9c2638ece8343011437341458c42396209cc24b1b1104363ac876a8217171434b40c79cee167c31140a78ba21e92050c1a103323372030cc69033a30e202ecd3d0596356a01dc03b103e016618e88088077217c78386ab0ed2058c357803b02da136477d8071002a046c03982fb1012214c3f388590f720bbc1898cf5031e356a01dcebb0c6e0c14301823b007600e400b807303060cdc8478285081215dc0ff40578536438a02ac6550ad1014e027804b0b7a16c41464007808e010c6778c4b00ba014c02b8c0700b201542eb85dd1c6a339402d8cf304921f043dd80070ab6345c1ea8d0a80b70364893405580ba344c02a85d5014e016c68b804719de016402e80550baa38d46728057180e0efc2ad882c80b7011c677805900ba01542ea8e3519ca015c6038d13073218541b08cf31a1609242ad87ba80ab010c6258d130142015c6038d13000e20c402a8057180e344c41883bf1eb2342a02cc057180e017468985e50bb201641cc80551a2e001c418405980ba177c2f280431896344c1b08d0b014201742ec85e500ae301c00383bf1061015e0218c4b00a6413202ac399072e345c1df8d0a80a7010c625804719de09f4679826d00a6015402b805b00c21ce4672805904863414130820d059632640b78175018d01660238cef00c21ce46728043189609f46798059048e3412063ccc90312337202cc05900c202de3de87c10b0a1f1202cc04719de018439c8ce50086312c13e8cf304da01742d4800300aa01645a48b470c0e3d342eb8f65180e092414a4061808e33bc0218c4b04fa33cc02e85a91a262d245a380611e9a175c2ea8e351eca339460382490f76156c053cd0b072e0d82030cd13008e33bc0218c4b1f0a09f467980610c1202861fd8d1680c3205419588a680bb010c625805d0172010c625805d01b6345c06a8c0701b233cc03c804719de344c0fd82010432070c2ba8ce504ca186412480070f8101760218c4b1a262d245a3805d0816025a003c0070c1233ca02ec0431896011c6778d1316922d1c1408404800f181c0218c4b008e33bc6898b49168e036410d827d055e001c2028e33008e33bc0218c4b01b209f45a38b491a26001c2ba8096800f181c0238cef0086312c13e821b01b20abc003833319f9001e12e8c070086312c121800300aa01647ad8d13000e2d245a3824300c21014129805c80c3090c12d805d9a0a339416281ce801f02a4000863f0c8215342a9862b001e0174595817502d62c3c0828b37017e2bcc0628b311e2a2cbc70c81d080bf2ecc0628b0a80bb003c0548001069a16d42a685a50aa601740ba817b16fa017c78a806116ea0f9406383bd15ee02fc08789750666477a030c0a9001e01740ba805f02de2d2c4d585530a9a3c54000834d02ea4044320816f0b6e0c2c5b785a50c5605ec34e854f070202fc1fd91f5021e27fc4cb830f1581017e007805d02de02a40ba86410b6e0c2c0bd85a50c561a745b580c501a62bdc5ba80bf07f6043c5b785b70b4a017c1318b6723d222e4475830f11a5017e2a6854f204a0b8451291f5138d017600780a900ba0184000805f02d62c4407581090db61c840508b6b018a034c57b8b7507f60ffc5b9906516fd02860548b6f1622003c000834d0c8215342a9862b1e2a) (ReplayFast.packedGroup 6 0x200c39c82de909b013c42648598b12160447f47df84921f7a062c0c501962fda429c4ff0931002e125800a909b1ba401781bd05bd0496098812519b1210e0938135192d026e830809a9073154c2d286411e3e0aca043c12d010d20c606d88128e370e5438d40039d1e000c05147f181c211022d7c5d7230111c6238884308e216bc5f5851717e2063c77c8b4888e316bc41887f117d6145c5f88471031e2d223f8c50d0a1e2f942388191167d1fb63f887ec8b5f16bc5c08b77107220c434586890fa611c40d48b2c908f04fc24c48438d16140c34485728b5f16bc34485a70d0e140c19b86190d6d20fe2dc85af082920f62d285b507d120e65c0850b16f520c62d785b9081d209617982d30c89208610a821704163682394c27d03f7086c0fd46e3a1de0bfc37187290629207e244853a8ad30b042b44341868246b4038481b865a0cac48743cd8b0a29aa1a0c3411fa608ec84a86550bb61534346881f0ac20f3440d481f8a9a1a347ce43419fa61da411d90950d1a05cc1a0829b0f650d0632a85db0a9a15848688341103716fc72590cf053e436240ac4df1e461e3a399cebb0a963f4c39941a7833e06240cd8c388143018405081850316312a030c1a7014201820d3cc4d1976069c69545d58baa31dc5fd824d18d5204e1ce84409023171c3a38ea30789203e3128e52901b08c42a685df0b7d01be320806e90130e747c148078b5e16e42094805804602f200bc017139102860c380a08feb01f489d432386461fd2401c1c503fd20066b683c3182110de34f87f9086d1ff60408440886f10dc47a47f98ff2137c27188ee8ff323dc26e88f28cd719ac333866913a11fd63e288da8fe7284426e8a18891f0e4424745738fa615cc54f84eb155d10de27488f0886710dc21980828fe31fc426f84e313111fc64c784e913151fb64ca899109ba26322b9c4ed0ae51fae61281398272091c1268c20827304e460e47e992e20c7c4b247e791920c7c46947e3849a1f7e2ad88e48fb701ec04082ae8faf092461145d58baa31b41248bfc80e7261c4768073140d1f564e4832b063a01c451047d389ce13942708a988fa316ac2d191b48f7b0cac196890486470c8c3de47cd864e1f2e190832d13691f26494832b12191f1e664818d18ad1f1619688b08f830cb448347bd91a20c6c459432386460c7c45747bb8bee3f621dcc2bb03c10ede1db83b883d717c40f547b3846a38322beccb30592365a038c0710d661aac84a86550d62176c3d984d714ce29cc51b8a8f151604542be8a5880e31aac03847b98d5629f23dac6ab151511ae23584828f671aac43187028dfb13cc37e470180fe3bc2149c4e309be2a5a104c5ef0bd63c5a07cc4bd01f2044a0f6c973063e0ca4483400b84de03241048fb90526002c385870103d91e9602c82bb03f51e3e32f84df0d411e162688ee28ef341a408e477382c61c123b6c21f00b11d6e04780b48eb31a0c892475787ae02b438a475387560d2a3a0c5dd0d1a16fc11f90e9005d172e1d38ece8b63172c3a085b08e670b0431c471181be0aba2c9c5930e661c423a0c76d006a00dc327855c84e30b1c7c84013802609c239dc013212d1cde00991c08773004c1dc4735802641e2398c01322bd1c8e0098f208e2b004c8a3470580261d6a381c013227d1bf600990c683b3004c0ec46fb8026437237cc013217512e600984b88def004c85f46eb802642e2374c01321391b9e0098e808dcb004c6f946d980263faa363c0131f551b0e0098f428d2f004c75a444f8026113a338c0131d05196e0098eb08cb3004c759464d80261e3a1a4c0130691192e00987788c7b004c7434639802639a2312c0131cb5188e0098e56805f004c01740838026020a30ac3bf18091756125824717f1173e1258247183116ee48c8329064626c22d8c64f0f09166e00983a11cfd15d606c91208ae30ae479245698c864352243c5bb090d045626181148a971a34735453f8ca2471a29ec5d3113514ee27586708a6f0bcc70d452f824a3e52295c38320e5016e13e805a8a4b113489c452389fa3bfa27bc2f31ddd12861798edc89270bcc828448d85e63eb216fc2f305bd0b6e17982da89170bcc32d4007808a001a243c5ab1d91121617990c888530bcc70c44238c9a3cc220bc0371d99102e1188e7a880b004c12c8f15011a357c0b99146839f0efc0e7439b80a2012c2088863073614041d990a708150e6e1cd8e05107d0e6e42084170736130c412439b90c60d5c02580510736108c2028e608847012c02888630822136c214841308460e942de84850f561e74254814d06111216738832b102110a62fb86b6884719dc879441780a2012c1d490a710c6102e19687ce880b01a4028804d00da189c316906e8737168c2d4841286df064c0d28cd686cb03ac0928f7a86c330546bd83bf1add0d5e1958325100d0bbe60083c11a0d0bae0c9818f18950b762888d7c85b303ec7dd8ec485ab10348a942b385e60b7214ac13d0236047c23c80fe84f71034145426584962e9a12dc0d91d8a0ea413d425180622a8a107c22105aa3f0c7c342078c92298a0f7c6490ca2260a0f1c3a10c49073e064906a827731e41378c72822b10743b584dd0f4e1d8c8ac407585363cac1418e410e1901ce0388a7d0b9e090c54882fd10c2474c1868229056a073432985cf0f42)) (q (ReplayFast.packedGroup 6 0x418c04c817e96ab29642448a8e969b375c6b4850d1bb523ee6eb8d690a2e374a283c50711f614342878dea8a0f35fc6c1850b1af50b7628382dc887f2d545a6443b887e10ec0414b5396a6144c28a8dd096b3145c6144aab846600ba47dcdef0a2e37c216ec8fb05ba3602283c5050a12141c6bc48fb8a2614546f64293852623ec5554b558a0a14246b34b539ace14446b24b4d9ad6144c6ec48fb89ba23ea491cc69034a337246ec60d1699105e00088dd082e2e3245bc325124509261648249116d2d3e53184c314652a86000834d01662a825a6c6110b7d026648c896501f602625a3c3a10c3129ee5a38a7a9693063c0c98c48968f063c0c48cc696730df47b28b38967f063c68b4b3b831e326259cc5f708312cde0a1910e96670e3c0004b2389a21cda510c04b00a2104215ec2bb057a09043914a1f8bae4452491c32d124525561928a1e920f28841908954915b0de401744958b8a1252194c31d06521f223e3c8ad1645066631c8788830f380c26c40a18142318466a81991a4502860508c51031a3302050c187030a310a030c0a100c21f1c0c889069663084410b882105c23612597c3a923152c865908b8103462d32596c5dd1ed12b2e39b8e928df32b2c62f428189961be2050c14d0141025604a828094d329a41c24843825a210a594c39d21050eae1d5912e86fb17dc1be41e38a72078a292c3b10a492c9e2a68e948dcf177c373425181920942063c4e1018d1be634586f88dd716f43754b23987a066c6274b21832e06245b24acf963a065c567420d841a30f40c78c5a963f0cb419287c8963b32446c14b1787fe26aa58ac9311272131449741f583ea0a12557c049155d2c462f0886a93cf469453948f191e2279a587cfa103864202586c2e505c633b255cc0eb1ef52a560598e9294870ea486f840e91f70a4c5594437886e1fe447d49f19b1e371c6e6855b084925666c18ead08490f061e08def18620efc6f04281850238ba2ddc5bb12b2288c18d89f092b316ec4ac49db9daa42cc71a8fb0884b2a5421291bf1571271e4e38a4290030c7c4ed436190020d821e0c3c1184e0ef461543c187820f0c6ee4b0b8b4616ac1424af99ab218246be480195f22002581c2470496302257fc21f15c107166588cab058a329a048c05101220dec0e24afd8bd619ac3bfc77f0c1517262e185c911c92b861dc81e6948f291c570818b0322331a523cd2919b606746c14a43948e290a57dcc0b1a7635443f18d4e90b306dc24140c590b22392060c0c501812be61e083bd181d0e2e0008e9907160e0c5ed4af3a1861152578cabb03052ba61a1845495cf0ea485349ab93562ca2535d1e115ed031606780c490fb1794133485f94d621f40c3885e90fb314c0c28c44906f222441b84c310f922264158889098e21ca572c06d00d2126254fc40722f129ae66b8c630332349209dca6b153e04ea570cd39030a347256fc18f0326310256ac40904fa15fa569ccdb034a319a568ccd703363492563c19b1a3d2b061d983a909b12afe04680b4803316ac00c4abb895e136255acaa302f620f2557c0451a212a8e2d285b507c92a862d285b507d90ee616d83b905ad2a7e13a8da48c47190431f862295371ba416d46658d5e120a330c6630cca19844e84a998a9e2dfc5b68b7316562da48fa846105ce2742482c08112092a5e15d82b294fb01240228cd493d301ec03b8496920b01f424b48f5920a23d40c881851a59279e10b8215042236122c0c58113ce16144f449af8b0226ba53dccdb033634a2535c273027529a68008ae4900709bc1398c588c3b04cc30e421b8436200a51fc5a50b6e09a251cc25504ba16fa512c5a50b6e099a508c5a91df927ae2d19130938f16242c28a3e934f3e143018fb6934318e42094999971e1f8c57448c18622230212fccf505d236a212bc25f04ad265e30389990b12265a02ec05d193632741628c9e932b26844ca8cad059236424d0c995058e0b1465243e1958e0f8456049959b1a32a41658dc09233009448c498f854a0ce2429c3a110a5263610e8802931706240c78cbc931301240228d0c92e70814100882092e335640d48cce92cb009c84f45818b0216244f54929831e3472482c6091209164680891e311c9162e000826115be2ea43f18b848b0f162c2c88587157d234610b88d0924b249467b82e319d5249617282e91b55247617282e91b59226617282e91a99069e44c81a6923300a40b34623820a188a39fc16f0e7d243e0cd8d20920b24140c2818b1a2d236e02288da920f065461b41c5838a00ba1b7c36f1889241669a819119850e2e01b80d10715069e0d38c4d034a32ea47fc2e319991cfe02e873e91eb32f40c58cf28de3033c3784099813200ba478c2051fc620821c5c38b1d31237e12388e491bb00d42ad838f1fed236e0238043187523461088d8e916322c466f82cb19e9017602e82c7059234fa39fc73f193a0b1464d48b1858e0b2467048af831e30fa456c19f034a32f2453c5ab047208c478f489d831e331244dd061016922660d38193031e30da447c31d1239030e0ed82f705ad03060618c5b0182302a446c36f18c5222e4458db71b75222e28b85131b7122060c9818f1865026e1ce809a818703240618bfa8137038404d486ba2ca1102092c12d02490e5e02883970105217e0c68cc28e73) (ReplayFast.packedGroup 6 0x429c04a857f06ca0314218832b064a26ba191c6e7209a0834323860911190aee15e86b7212a0af409c82dd11f605740b081ed0d6e0ccc25a86e5064645141b282bb1ee23f945858f651c6a10ac4728589119a240418f88d886471b943c942bba2a202d415d865a83db04e416e84b502c2057447d86e506ee3b9c19c81ed212a177438a90fd07ca00b40b7835d08a62a6c0a588c50ce2249a0f6c33906ee04e416e84b50dca0af434581ed16ee178412d913483db3b9c47d86e7065245c488b85e10b760c8c0f686290b0a0c344ff4431934a0c34511858513fd0dde15e867d06ed0ca6330892106460ca418887cb12190dde09c83390dca0af43c9829b06ca10c48aa8671202e0ddc4ed443185361bec83188fb05ba1b943ea84310f4a03144e389a504fa1074186892513691f5630284b50faa10248bd47d58c0a429c1bd86d9047207e41464431851e0b7426d89c7083a10c23d2c9c70c8e107444647938dce16ec2c487cd122d1b9e45b89068cfb425435b44cd96b230521c4c3891bc50d964e48a8b063e280215dc8fb16c6044c1b3807d03ce133433e84bb06ca0aea33ec8e50a3f162447444cd93922a2c18f88d7141a3cec25d442b89760d944458d530a22351a1b2c5cf0a2e2c0a15dc88b15f5082670682611ee608cc8a14139857a04e41048e090d6d082609c82bd04120ffc1b2420984120ccc09c82bd06ca13340c1820901ca057409c82bd07fa10ac28f82bb0cfa0eb434585dd0dce16fc08982390fe90aee15d811100b2087c041467d875a10ac016867d07fa136c0c1828f02ba106c3728363022643141f687f50b560a340fc8073086229fc4738e710f561afc4aa8e010fd119f684a85e106c60fb228fc2bd0dca04e410484cd07ee12cc36c83ab0a3d19864e7831d140d191e5a485130391147e1fe83f70836060c83184db051e057435b9171222e450c31385770a3e191c2188f368a3f45c40c190631df6147c323cb55039226b46b3451f8faa16ea266c20902c204e437282bd0d1622140b78975005a2a6c1b283db01662214147841b09b60ff41fb8f6f047206fc0e185650af601cc45b84318b922bf2104c139086210ac104818302ba2d4c19c44bb8976307c1268d868977092c1238c1a841304e415e820906cb133435b42ed996e346c6ef83651bcd082609c82bd110a106c372868b09b60ff41fb89751ede08e40e1833905da43d435b91170c8e15ec5c085bb0cc219f43c986c10a3e07260c78193188d04e61d9813909760ffc0bf9063034d04e615e870102ba04741d9841b03920ffc20080db07f612e425b88131d8a18b431a82390aee39b42e08139051e08241688b5515fa3cda168cd81031e346a09cc239087e1c0408e8285037a159c1688b65027208262738b55032e06a466c413982723dfc5b442019a92328c0e88d7083930af4380815d04123e0c4048333010225d40e4897d0fb60aec302823900b206f414641c987661a2c14d8233039206f43d28113030609742df85fd0401072611983b30d164304089818304b209740e485bf0c860ff425b4209857a1c040ae811d0dca08244be86b71ee23f945bd4b8196aa0cb45874b7ba12a0c8c2dd87d5120e0834148893a8fab1f541948589138925d61d984b90db212cc2c7420986720af4380815d023a0ecc372888f110a1fc44ba8399097212dc70b84190c5a168c2fe870d1dc63f8476882e104122b3c2738b72841308245b989cf05d334741748dae8413248445b85c5041125d615e815d0672223c44283b30d1612cc1fe83f706961b6411985bf0bc61ada447c1831f0e09823e4c88f0f910826104866b12421a84327897483db1ef40f6896896ef0af435b4b73a3aa2a425b2c0e1157d04a60948cd8961f24dc244892c92fb1c045b181130fe2060a168c2d10d6d193e327865112f925d63d589750d7e3ea473c89f48ffb1c048a887fd05f51f6e3ed8f82935b26944d68b0f031a2d366ae82c51a892c3e63782c518fd26b667c82c519c50af637282bc838f3ae412081c700b1192e1ce839906950af615e864b1dce175c87e80b1075e0eb43459113213617dc2eb83e5209a023c120848722ae38b45878627215d192e21782bc897b0c44189896a857b0af40c0864b02fd0ede02c8fb10c860edc25e408f8b7e023c75c464b8c961f068318f65034d192e2fb83b30bb2192a15ecb4d16ca23ec5bb82bd21ea1f045aa91d50fcf35fc0c78d188f831f9c188832b13590af65a68b6505ba1f0425a81610d162dcc2fb82bd06712dde3588b7195221f16192832b13650af630985bf057a3ae402c47c196ca17dc47d8b4d02ba1ac45b188c50f820ccc5bb8b710f892dde2fb892116e318647f28b0b1eca02e410e914e8f832d345b28b7116e623ec35888c5064a1f04189832296e32d345b28b7116e70a8c19c4b7191f61ac449088c496cb2d340ae8b651f992da66178ddf0fc636725b2c4350872196c5a9c1411c6e0bdc0894b4d8bb20aa45a685f70c312d365a686b121ea1a2c1d984391e9a3b145a98b1f16aa47545a48d7e96a72484548497f93fe0c3c4bf49758f561afc73c8974969b0aa419c492792421f1619287c106261f12490c325065a249a48bc94f122e0c7c490450795423a4a256c5eb1c2212b216ec2dd0a0d23ee5a988fa887f10fc5a64b6380f601fc089865a96b7))))) (q (q (q (ReplayFast.packedGroup 6 0xdde52b848915190d8e501848913ed03e607c8ad086bb2d2c0cf8af686a325dc244898286530184693819b19b10bc627b896515350af615e819b033e311a176c80d04623fd212dc0d304b610743c542c58196084c15d41bf837e46f2003c0071a4e067c63242bd98aa069466242bb84961b44132429386c62cb473242798326067c694425b81a6084c3bd41e783ce0d7212acd3903363472107cd1b033634da0e1c1c304f209020e4c1c90b1908260c4819318ad079e0c481e684030a8c85041e7831e065c66440f98312063c66140df881a03643098a9e810f192c7c0406183122272003c18903263152002c007000a1cec030862b0b4a1a742b98501179e2fcc28389fb1f460c445384061800a001c2b9850117e62dfc2898bee800f1cdc002c005000e29bc358909522b629b2003c00700c21b942b94061800e037c043876902fe0604831904d00c1021e00386e501be001407c8007010e05bc35b86e5220e3a4a09cc68d05363aec19c8261142227ac40681c0810f037c00281e7027237646b58cb3010e375452684911a0a1be422e83fb1b9d021e09a80d10722021c0d8904f0dda1bbc36e87551ec6123c68282f121ea37120f3c0070dca00147838b15065a29ca09cc0070dca04e40028fa314e20c4c4bd41398306001c3728a9481f337c45378a7314e212cc2ca8a4c81cb0a6c05e40e196922b4a06fc0070dca1402067c613067103261ea9166804b0324012831311a903264c9896d062222f2012c8f9061a2872003c9e7000b001409c8007004a06040bf82dd0d62032406791711c86291a064c17f0bc612ec5234025800e04e4002802503021f4c0bf82dd0d62032406f80cf22e2390c1a840df82fe1a1c2f182550976414c0d340c982fe0b743588885087e425417680c9019e45c472180df022600a40f280e11a6e36040c28d1a81bf0bb403e81e701be03862898f7f048e352206fc0f9057a2392067c3cb01c21c043f88f65016a0e6420c80230b463dc408940c982fe0b7435880b31dc63dcc38087f1022602041cc802920763ddc3869145209a1062003c139000a009406f82dd087e1ac484a818301ea001c10780c901ca0aec104824b086e3dfc6f840c9841e060c07a82dd087e42541ce836706c63f6c8b8802d0226390c8a1812302822abc3e988d10062360c6f88d9f1b9a03242294007830603d416e843f0d62425400380e50412096c06740e581ea0394149811322e23dcc7b890911f061f6c2d48200852701fc5888700819f033c21f86b1212a0824176824b11ca468c474425b8a1214143fc8c1304963552100c3991c52385a07ccddf0ab63672003c18301ea0b7421f9095073a0d9c1b191711db200b408984930282450c00385090a0a2d343f64007a2e2060c72180f50bc21a1c07c825b000d03e60678113028210fc84a82ed049608247bf81e11b3a372c16288b881bf04e416e80050d62221421f9095004a05bc1948333096a0b5c06f895913e20ddc28687ed058a366a06fc33305ba2214343849105ba05bc07c83fb08020fd406f83bb04020a4c39f87ec86ef378465c81d11b3d0ca6194833921ea04e416e80050d62221484a802506ee45c40598fc512b21f4c494432982720b7400280250672164c1fd90f502de0b743588885212a0ddc1dd917101660a4c7e28329076e10943f681cd0ff1164e87a80f889773dc472140df81be28e455f44b584b22bfa21ac12b086912ce8b68a6288a70b1438d4435826e3342218c133024e33e2215c4bb1b261f5c6d843b7993635046a18ccb024a2ae21bbc0e1157e3dcc3fe400586ee0014831817e83db0ab40f64323864632321bbc005004a04e43e98a7b06a30d441aecd2b033633721a8c1890a2634da194cd8119ba35dc6b8845d06a10c8e645851718cd0bb66de85131ab10af66de82471b390806149820081f31f4c00340058272001407c82dc8527142428982ec83db0ea42fb85af05560e5c20940f9885e1ada002c00502720b745b2818301ea03e4149815f03da036c1fa80bd1d761ccc7e986430c2200bc3258440852704e400282dd16ca060c07a80251c520a4a15dcdbf1b7614346ab42938272001416e8b6501f207b40c1420f986230b42868c1483db418c56740f9804a3a4a067cc170a2630ba003c6471245001635b8025000a140416e4005885e0aa42ec8025000e04e421f80cf000a1a340ad82351fa61c8a002ce93000a259459440cf830603d444740058552181c121816f015e001407c843505ee0be404140059b7e360c6f88de11972085409a80cf072a00dc14c878b0e16001436f8108827300942804007804a3a4c2ec85010c1a001c715849107ea2b3a003c0250a0210fc74982a90c0e090c00385551f4a03e409c8dcd1b7e360c6f891db04260e542c940f9852603e43f6830f0fe5001e01285010c1a3a4c15485d90c0e090c79487d31b9a2fd46df8d831be23784099821316b6033c1ca8037000e1e2a09ccdcd0cf637c207ccfe705260c3c3f640958c0a2032012c09502fe06045bb8e09004a0ccc3e08141212a3dcc1078f7701f1009604a8b771c1242540c0817f067204e47b28d5f004a3c541db8e43034d04e68238ee2818b19ac3504095827223ec16e86e5057a058425a84b303da43d419982bb1dce1adc84a9171222e178431390fd07ca3f6c19186050e62) (q (ReplayFast.packedGroup 6 0x92c23785a50b5a1864000834d05123b7c36c428982e62c5a125c089008e0ce4144804701121adc19c814910a6092c159c6a102f9092e0448047049616dc2d282630112011c8ca80ad0f490a2632f8a25015605cc8ca862284970e847c0408989b6011c2db86410a9a16942a9873b011205e4133824b066a0b6c0f282519e1a1ac417a424b8b6e169413381ad098219042a6854f0aa60cd416d81e51e1a25ec2c5870d0496106c28e87650ec61afc6fb82510d5a474473889ff1182268a128c54d073a2612125c5ad0b4a186417a40898112092635886f081130ce418b80470b5a16dc2d2808902e62aec35082670da20eec1fb83ff0cbe230c1448727082d022612483ff01110926023817d0b5a16dc32085a50c321adc12482df0cbe383c05584d90c463efc7de4249808e16942d686190d6e05f42db8249015a3e3c142904d01110926319911b09b1073e37386b681130d740c4819315e9011e29a8531036e134c8fb8503000215342a7845b049205c40238333039e2dd456c862916960efc8f68089138e090c3a441cf8c1a47dc2818641015206c437685211d1e1bfc0e7824b23da016472189ab0702082c3f485328497090c38b867d05862b5c17f8314839f2d5c0c58bce81a718a4000834d0a9a479c32882b3105a0942023c2490e7605c422d84d50a061fbc0238ad916de2d2c36b8b6b058a2db2023c60d0b6e169413380d323ee06c43768e8f039e092c88888210a66011c56e8b9704ca2d42125c60d0b4a16b430c85b704ce034c8fb8001069a15342a785530c56390c0f288f10fda14cc1f082f504960c3c3db47ef8b4a16dc133850300020d342a690250b16164410a85211eda16942d6861901a623d43f6d1f70a9a04ac29989631121092622d84cb0c82092419982db24023c3435a82f484930c5c8fb8503000200dc1a685b70c8215342d285530c56034c13387ed05b6079447885210d5e092478685911d321f4c8e884ed0fdd1fb62d285ad0c3216dc133865f0c521f6c29081970fa51fa6000854d008e2e645c1889517451bc62a6854f1735116e320854d0aa605ec22d8f1505be1ad42bec33307d5116e26985210a061ad422d83859eca0e1222dc0d302f60c5c8fb8001006e090c7f480330afa4134136845b1d321bc40238b968afb034c18b91f7000200dc2be90231d311f8e32f82da8fc3000401b80a91d311f7e5b78b01032a2f3a3edc3b700020d342a6854f23ce0acc4e38a408afb15f422dc31723ee1b5c22d8b6a8faf222441b8e97099220a23eac119107510a63e98bce8493190416d8717076e00041a68ba916362e2457191e704922eda0e8c0010c8215342a98f1502ea10a45c981d116491f4e000854d15de1f8c5ca42b38002156c5c441b9809e0134320854d24020acc78687e103721fda105c21704162e62128c00115c62d5c1c78250839f00045e48ae3039e2d5a056c0ad02e6188a3e5c4cf22511f0627391d08c3b16dc2d2826300020d342a68bcd17662e4c8dc88de8b9f000401b8b7d0c3a2f02125c54d0b161c3430485ce848f091c1258ada8db3154c2a884d90db205f23d2cf6514d104ce096813316311e4e786897a8087010c1c0899a8eef40640c28e430eab2cf428b8b428e7f062480c473196ce40448f488e48e33013402589aa8e1f1f8c3874629947e00042a686288e1f2e4428b8b8e8e1b00042a68ae30fbe2e22385cbcb0a1a2f3a373c6330c7e190431584d909fa12fa368c0a916d6032c56c46a1957605cc1db469d88ee047a33ec00120861c645ae4671a0522b62335caf7160e145c584465f80020d342d2855304423c7a069c0a916ea034c5b5438387060002299c001006e1b1474c8e8f16ea2d2c2998ad88ca32dbc09a8bca8257267c095460d8c1a1fec5bc40438092010c5824317954e0c5a323cbf317ce143c5be462996ce2dbc3f18ad8853b16b42d2829c8c1b04dc09a8b6c82572de40958b2a84af01b40338440811f095c04745978b2e29ba23cc483000911be2d685a508dd11d623c8475094101160248045131229f428b8d0e8bff0aac21d45f39dee27222c9ceb9152e0902237c46f0b2517863458e208b771024240459593162b1c6674593968e211a21ac435121e334a2c6cc7d1ab5124e03f808105f510d60c78189197d10c62498db287070e0c1c68bdc825310d421881291ab9124e3048dd284e709cc249457d94d62daa172c2170422362a12fc25f05ca0b8c67444ad923a2c3467d427384de09ca22ccaad095a1162092c8430249142e1608104842700bc227919c83ab43a401781d520f9049609282130256324a21ac1350869142610c8e411c9d141e2838c9f0262359a283c135025a32ba282c8ff19a112ee69085171a6109ce1398c70896b16142c48948895b14342858d648927368c63b448f9fe62a1a086c4dd083a043222dc84f10961c3a22ccdd50a2e35aa113c6810be6089c3bb40578cbe192402b4453888a12b221fc5470be21d6221bc64922790a9e153910487c30f845624425827a3e7a206c5ff03f215fa143c45b08b23442053c651014d01be2fc828700dd07de0fb8f98880315f46e243d584e609d46d3419d9a420674669425b834606a465d42139086049465040318062084c125825a8797085459843b780020d3441e439d8c9e23f20efc22103bd0e4632091ed05bd) (ReplayFast.packedGroup 6 0xdc378861717660854032872d06aa15641bb902b0f521cdc2594043803a006c2a686f710ae160c42240258a9e15344e38a4123f22912009c6b50de1003e2a6854f2029000e001806d001e09ac00180250d62004a012c0030e3a003c028804f00d616dc320854d0b4a153c2a9804702ee05e40b6830b066e099c0f082df0b161c3412380250f7e3dfc7a440138a9a010c009400f800601a403680470936000c03585530a9a003c00f81e1008e01f4034806700da1c7426b84d11082226c314808504ae1aa42804085800215348e7870f0ce1003e001804700d201b424d8003009a012c0428003008e003c2db864101121ab46fe801d003601b412b90370f950226023800300fa1adc0448e5f1575022638c8002801f000c023806b00020d342d685b70c8215342d28553001e1864044817b02e22ad418582a90666078405f40898b4a16b4001800f0c320ccc0dc400f8006011c03e804b009a16dc32080131bfa003c1998089010b05c44d5400f809a04ac028800f009e01040258001006e408436b838b0eaa0634335407d80a20134319863f0a9a153c4548ae5023221c4434858310d9011e0018051009a18cc31f8521115243ec3ea40439206258c44b40138a9a153c44991f9113d000e319863f0c8218ac0238013000601f40bd817102ee12fc021801f23da10a431480850666109c02c86ab1c8611fc2b94085803e10a435880010a9a1f6c14b850f1331010e009863300fa011c2d68043000605ec05b40438c2e010a03ec00302ee01f400f80030026011c26b817b02e2027421386b100020d342d28553052e021478f808122fd02763688001069a16b42d285530c3240c416283151e3e0814781901f0c1a21fc299408580020d342a685910b160994385407d800605dc03e80030026011c0008037069a18cc31f85b70c8215342d285530aa218ac368817104ce12fc05b8427013a409478f81e51c6a183410282c3021e13640178659077602141fd8b3308f6266c3629063015a1b2474786ef014a2a640d8850d15d502762db85a504ce1534125858b08521c3412388e5013a238a05bc6410c5618fc0098633000605c425f8047076e1362056c001006e2f0c38d8bee813b0004286916e80fb05ec001c07d066e000a03ec0030c82153403e801f02f20a242c582df0e1a091c19a8f0d117101f60018013008e18cc31f85b70c8215342d2862b00fa099c144858b05be1c3412387d30e7605b401284bf066a3c3427088ba80fb05e4001c00300fa007c8f683910666094203ec07d008e004c00186330b5a05f405b92010c5204cc3538629147e00041a686b704020a8c30b91dd0e4e40c481187e10fbe1f043e9407d8006027430b8003013a1ac40238013000615342a98f1502e601f404e80b71e1a1904315863f0c6612fc16f85b509b225ec056901f117e2ce205bc333000502762a685531e2a190416f857c80fb011c320862b0c7e004c3198173097e007c2db80030a9a154c78a876109b1010e35386b68007000401b85b70a9a169402182670da20a24125858b0e1a091c472838f00c602dc2ad860715b62c4c14c812d0e12000c80740438026011c319863f0b6e19043158173097e01f4021828880fb1904315863f002618cc0b984bf008e16b42d2807d0c320f6435884d880fb16dc2d28263002616b42da807d206e0f641cc8f65083101f62db85a504c6004c31980470b5a1a9c35b84d70709010e00f8e0f09b1004e03e833700fa034c1fb8b330086011c04e80f3084e05ec0b8860d0c2e04148f68243003e0a6c0e791dd00260eec105800f0ef6041c56c410581a60274079864100b205c47218b1681e7027403e80d3147a480430b83ea802716d42db801281a701f419b82490e7601f40238001069a0274044817b02e22ad4069904123da0444246864d09b21964000834d09f2102424183a281a700041a6804700fa1cec04e8089156a05c40bd80bf030e120a05fca3f0c52190402c80bf05ca034a05fc777004902261598a3d02e602248ca863f0c82041405f89aa811348047868001069a15340798089239e0bfc39f901112dd03ce320920105b61e4a04ec33300f9022680c8b4a80fb011c044809d02f605c4268817700fa0ffc32c80f3135501f600f86330c7e15342a986ab062a07840f2808100fa043c32c85010812458218ac5a50b5a18642a68314858b16942d686190a9a409418a4265848e02da04ec08902ee027205bc54d05890276044804700020d342d685b50b4a05c404e8427090640fc55a8b4709b2112c35b409d8672011c044817b02e202741fb83830da216dc2d28267000200dc2a690251186092c2c582150e1a091c05b860705321e2c38481351d1e2d7c1328aea816f0fdc461838302e205ec02386b7016e0eec18b81078ef6041a05bc171008e1b9a04ec3390b4a16b430c85b704ce153481281410b161f6c10a82470d6e02dc04e812b01e61de205bc54f016d0c5e7b6812a813b47dc3688001006e1b142998e8f239e19c48f7867c8027004c1ff809c849716dc2d2826300020d342a687308113092c35880470112092c00f85530a9a3c0c0f08ee909ae3d9c3d283158b161f6c12382c592c62392125c0890b5a169412582c5168e09aa162c5b70b4a05e4133864105120b7c19a83ea851319042a685530fc60792125c089008e))) (q (q (ReplayFast.packedGroup 6 0xd561d984b702da458a0f5c66f03d50d4e0c0914d0305073e1d381ce85131df4144434d89ee164a19dc2f30dd202fa18bc5e50466032a12bc04b00a228848b98256862b229426e8a1685ff1df41e98b2e85eb22d4188896685db1afc042414589be1d743d7814509490b9e344840b04620a6c09589a704c50b9602b854085ab22340c7836e83cf181472740898112079a162c51101f1061668281851ad503ce07984731df10aee27b81691e1d0ace1c38e1e820b0f640828f80853b09844f58a1105d9041682683f5020a3d9214ccdcb058e32da0c5cfd30166179414b82351b6a1bac0c58dfb02be00bc1ad83e9053a18b414c429d86b617942b0429987f20eaa14bc2c102b63afa14ac5d10c9e1a62079c0f31d210a2e1d08f5c84a3082c2a0424f8ba60944383824e85131064418840e84f73b5c1a041039386040c1958a72820743dc4fd86ab14e21ab40818a6c84d73dcc2f19070820741a453786490c0242d4526826b14b613ac3d48a2b0232238c08183cc84d729bc27e8f850799040e53789c3149a045c52d84450ce63c24135831312f63c3c07f810315e509ae324867f0d262cd43cf8327084624c4783897a84cb096c3558a3684b7289c4db8a3304b61ac4518425b84ca122412d42658cd216241328a2b09c639643d6874f145a42dc29d8a2884cb135484a8a2c84b71acc51540c7898a031a0e7c1cf0ebe1daa129c75f0d821d4480384650a3509462e9869284972cfc6be4249849247e44a8858912a509264a684b5129508de11b8aaa8073200c01c42479abe05f2113d19b0e7a3a7a10ac21d21b1079e3e687c880c7018c0f340d38bb2034a108c639234e00ba105c6b500ad029619680a484130c948c64205897a234c18788b880af1abc02b40ad8ed23aec7e9815b02be22b42b44057815a015c26581e186562702056c0570996299a02bc4d509a6130405680570f8a0814276801f064a280202bc0ad09a613542608057146a0e9c2768a89151a44dc3d5879d095205343b491a080af02b426984c103c228c451984ed00ad02b626a84d3098202b2102ca3113ea055404e41e189da007c79b40ad952228dc5458a8f015a39343cc87a70f2e074652c85851e6a2a120e7c5470be216820dfc801142906e6302803c800300042f041b1800211d20d0c0010849037e00080de833b000441240c9800203220ccc00111b9023e000808e8133000404c419580021cca0c5c001101d051e000875a827f00043a0413580020a52099c00104f504c600083ce8257000416a41278002152a091c0010e4504660008e66821b0004886410780020a2a082c0011e990406000909a81ff000425040f780020402079c00101fd03be0008f7c812f000404b40dd800203da069c0011c55032e00085be817f000432240b78ba6089a056c649151d02a61d98788814b0cac489409d89da1252048c091190206540c88c4681233bac6c040898d3e2c7a042c1ef227901f60d4819719ad01be0ce818b032232fa032cb3b1945018e0cb825a80bf017c0d181970356313202fc2091a56067c634404989860432023c4e908a5010e11d806e806f28840cc403381fa1212012c253037d007e2638e511cb2186c1d3862115261292009c3df0ead003e31b8090800717f456a40018086000c50986f1001e000c39b801300020d342d78e92801f004c00786f1003e051c2d685a509360cdc5a3400f8066000c00f800f02d205d45b086f10c0e0cdc0018aed179a2ecc0318046801f004c2a780030a9a1cdc2cb800117da0e3401b8543164a1bc4098800f004a2bb41df8be70c2e2ecc03180cb00922adc42a8a8114f2298c79e86cb0ab219b40778ec680930cd400f402580062fb4592813100021bc41c6801f006e15340b580dd004a2d8430e80ed0512042405586dd1fd22e94902805f066a02f432b8f52808f032c15d4033800600041a6807c804b007c00181d11799007e0218013000600041a6801f004a2a8c1d0903f00060094000834d1542007c55183a1002616942a98f0309363c7c0a488391e1a16bc17a4025804a004c001854d0a9e165c023800f0986019439b8084804b000c5be80a9003e004c000834d0a9a153c2418ee91e06115c2cb808901061cd41d08bdf17ce191c024833b232a2d14093803315460092019c0490002000c1c780370a9e154c1df852b15da1c8435e81ff006500960008003071e2df4054834d0b5a15342d28553004a18640528f1f21560274121829d15da40948ee820b0ef50296000838f000600dc1a691b917260d4c1088eca813b000c2a690ab030502260008003071e00dc2a785530246050c0a4813f164a2f045a280eb042e068417381ff1749007e000834d0006007c03ec5af0de1007e009854f0a9a165c00f8047001e130c032807d010b29742c18a5e80fb004c00f8b23008d01965918b4e808f000c565401f801e011c00f80010006004c2a7854d0b2e3fe45be8bed0a1a2fcc1fb8bdf0676012409a80a9071e00dc1a685530de2185c5d9821500ca1cb41aa91b903ca197c1618ab70b9d011e00080030026153c2a685971ff22df45f6850d17e60fdc5ef833b009204d4054838f006e1bc430b8bb3042a0194395872d06aa011c22b8f3d0b060dc2023c0010006004c2a7854d0b2e3fe45be8bed0a1a2fcc1fb8bdf06760e3c02480a9026a) (ReplayFast.packedGroup 6 0xc9412d80f9015504b634385e3013e015408780511ee205c40bb817b005e02848458f6d0266018a041c11d046e020a08ec5fd22e903e620e85eb05760e9c767814513ee08ac1c8892c8157096c2f582bb0b96293a02ac09f21320e0c04f805505ae077427b80ab063e0c94055809f0bc63dc426084fb071a030e2a285eb0b8e107415d83a7028a1d1c3a1875922fa45a41128f4481570c9404f805505ae021e0ee80c280ab027c02a81dd03ae0704055808681871aac3dc80b78b122a3a055c5e3013e0bcc1928687066602ac03580bf0cee405a055c027004602ac0504087813e13ec35585e31ee213542b98086815f0aec3b58a58810f027c2f18f7109aa13ec35585010bc6027c7b884d509061aac26084fb21320b0c19282430d1e040c1328ed7066a0be40438b5506c617ac15d83a71d9e26fa043ccb71bb2360418c812d0dc61c9469b86df1e7214bc68d4055813e0b7c32181f100aa1aac2f18f7109aa4264192860713ce0cd419982f904c2098c7bb8173046e021c0578265023a107407c40af813e0b7c32185e306663ddc02a8263046e0be405b8261015e012c755863705e61a1c1ba8d75026a120205bc09f0186027c2f18f7103b605ec1528260813f09ec1d2809f0bc602da13dc3a5013e09ec7708dfb1ec207040b6898e874b424c04f43a3932e260a1cdc4a9074e0e0a19dc4e10205027e19d86ab013e0c9415d90b72361027e355833b064a281c547809f07063fb48d7409f864a178c1c6809f064224ea04fc4c3083a0e9c2e3829b1e5a027c1e387450f4e457206ec0dd01ee05f21c8c7430e8e171c1e3860b013e0a3c796433b84120cec3c2838f8caa0e3c18f433b86760e3e2c4832486770aec19285eb071a1e3c15d87af06760c7e18f89fc86770c947f690950706130419d838c863f0c7c4e2438d8d66040a14cc2991bb10e2e280847722d50c96358832514023cdc0384325864a1ed21c3c5b31c710e0e1c38383144d0e1e1c39069146d0e0e1c38a370d560e1c51b8a33146a19241c284570d5e040c1c58585227a28bc3cf86730e9e3a3488d846307050e2e2608e851d250e161c28a30870f0cac4db4385936e1ab41958a368703130c19dc3a7083a204215dc9c1070207860f0892f064e2702103c335057507860f08ebb1e0e25e44e08a6700e21ab43578a6514c629848348a4b01fa45b41038665022e0cec680831311c10cee3478e9306763bec4fc8321125d081e2e2820714c61a443cf874f0707040c525916d0cc613942c28a5f1d1a27041b4846687030c744fc433b9dae062a077c04f01dd006e00d833a8317006c0c54237803608da108c01b042102b600d80ac86e3006c2ff436f803626821b5c01b08f1075600d81d48427006c10942f180360bc2002c01b00090d7600d843a8133006c04c43578036381a0cac01b03290d2600d84328027006c009431b80361dca176c01b0df904fe00d813e85ab006c2cd42b780361012157c01b0e05048e00d81228503006c38a425780361c120ecc01b03b106be00d828082a7006c25c415180361baa086c01b0dc9028600d86c68107006c361406d80361a5a035c01b089d01a600d864c80cf006c1a44053803618f2028c01b0c71013e00d8624809b006c71b402f803600ba025c01b01050126289851118c5010600d8570803b2264282401b803a006a010c5eb0efd00761ae8051009600740298e1680370d5c00d401d8082013c025823b07fa0a3200dc86300d20144027801d0036012c026806d0bf6008435786ad04ae148c27f81670932069c15e83370506012440c87dd0636208a024c153091221b42c2886e80431abc024804100ce0074010806d0d5a110412b90691dca1a8c22a80fe80931ab402485fb0082106c034806700a2013c025804d00d601b422082570a46180426d8119055e1aac17d8339035a028445188170ffe1f0c189825e814304340a880a11106161453741519142161445540a1898a0282086c8750b0a21ea050c51d05da1d92024c0530fa20432020c04114420144025804d035e054442880a10d4a29bc15b887b09fe104c43883a9106a107402481ad05a90ade028804b0a45028643180410142014402582b715ce0d763e7832710150ade1ab868f07361364033805102c639d42438308835f02840208a2102a21a3c35b86a50c92136c028804b09fa13fc20983a90fae06bc89e87a30d820adc41588731c46219a15bc5fb056e161441742b7883a16148ac886c835f20cc43b8e2310dd054e44385851105054605080410d5a1a3c028804b07362b048b540a190ae216c35880a1004201b40a885db0caa434a0a8c8510b12211205bc23504d205cc6fd40a1804201b476c83a90d35010602080a10d661ad445140a180820d742c2836e80830dbc020858510ad0106510836f06e2136c738804109b613cc27a886f10ca397c7288826808328841b783710bde01040d784f30d6a21da020ca2109e601041d28051009645ac428404194420dbc1b884db1ce21eac3ce87ad0cce1a042a3852d0a06014402580b7106620d48b586490b7a20a43d88041009601342228fc9029a02840a9815502a2217c1b584210e96207479786bb056e3c4c3f240b780a2012c72f8ebd15ce1f0c05b87d886e31abc431436f9092014402785fd0af50d7635988aa81430144025804d0141)) (q (ReplayFast.packedGroup 6 0xdac1a482e4802f07743d98235225a098471d887d038207c41f086b70a060b0c0f683cb05c20a5c0db91491eda04e40c090db05ca448c06088db0122005c56440918252161c4e38ac9159e0244263867b10f238f20f8c235225a07c40ee87b3036e1ada0f8c235225a07743d9818303db082c35b41c1846a38ec13081c11bf907764f581dc83d30e8c24741e19d8a448c4f4825083bb446477041cf828243920e6c5d707d1072e55e8a3b239a29220c3cb7100a7131c15d401b830e1ad40a18053073e0aac16a82ad0e6a0aa419b84830c1e184c2088df5100e45ac292846d08d2051c1da801b06a5061e3588187028605ec029839f1dbd061e35a848302e2061a0dfc5d7220506ee00e89250a2a12b20d1c1a309da13bc47741a391ee13ac479404980920c8a0cec67901fd031e114831109c2055438f80c706021d7c30f87a30a79066e0aa84e10d2a05d638f87990f4e031a04bc5f7012d0566075827081930ea406440438bae010a09fc37103d9013e027813e82af057c017413395e205f2093c1330d1e049c189830f118d05164b08313119504ce46789b3061a259a096c9b30642246a04fc2af013d049e17a895c81e300fc078410f863a0c9c48f41019a06069464240f98f7a25a2078c30705821e6a076c0ed1a0a066c69940ed834606a465f40d3a3321ada066c3430525030e826817c816f03dc0b340a7826a189c10e8ec10d3a00a483a40a38c0e1c02050c27d214101ce7b68175034d00d601a832b064e251a01ac915065a2792013c5dd014100863468101047e08f4035842f0bae3f6c1bc84771bea3b7c017817b02e6142a008c021140e1554039801106423bec49d4021893a027c5488987004223b418981cd0d1a194c0088027016e2a2a013ca1f02020a3c112824e8043062c008c011140e009c2aa8a8f0b12160c5458a850bea034c82b82a905c2428c1f8914a802328dc0088799130e155407c810e802300442ad89870396155c01a8027048615543d38a37074e2184010810f098e0c3c07c80a70f2a1e840ab8159088e028a010c861130e009c0088a371c2a156c0e58557006a0ad412186530aaa151434180ed00421b3c22384490946127c08783a7056a0c3c07c83010f4208bc051c7470d760f141e486d3019a028a010c861074e1e9c24e86210042131c07c84ab0f42055c0ac8747078a0f241c980cd0186410a076c861130e009c0088a37074e1e9c2ad81cb0aae00d415a82430ca615542a28683093a111401086cf098e03e422f84ab0f420cf40ab81590e8e1aec1e283c90da6033482140c38da61cbc35d833d0ade0dca008ca37024e1e9c061822d045e167c2cc8987056a194c2aa886110ba043c263830f01f21e843cf876f0e26157416782cd069e04bc00880f101da12aa008c0111551043e24e80208187261c2aa849d0706030c3cc810e8187030c1c185cd074e21744308449088e261c15a86530aaa1514341849d1c2a1dd401084c7061e1a64180879f02b21c4c29f82cf042e04bc08486db0de61ae4366856d05c609dc0f940c3930e0ad432985450d06049c06186ce824f261c2aa849d0f3228dc087c02101f3131c1878294818728dc32e85550a8a1a0c24e83a70b9a1dd42b580c30043008454840c38b9a1a0c2a283a70eea17a44c387a7056a194c2aa84c7061e0a5425585b10f421e7c0ab81590ede1c4c2ae82cf059a2184542834f025e04242bc86db03d206ec35c40278aaa01cc4c38555093a28dc03880c3004e136447681cd15220c4c6ca81e51f26053419d80a681872a3c2c486b51515008604f802100e502be08184e109ca292a024c0491912145463240ab8a060e9c0138381028902861d48126813f1acc0108071013e040c05085c30a8a07842f5868101560e0c013841d074e05143a687470e860f1c8b482450a3d02ae0388ed90c5e3aec2c491008143078404f86b3004202841c19099068201c419589c4814301c408185eb004e10741d3814510221d0c53c88e522d22054148814d0ed224ca04fc0710d623cda043c23f02be0c2202ac0550d56281202ac6af00aa021c8348a0a810f1ab42648055010e10748348a0f1e0216143d189ff0d823e1426d83630a31021e8cf805594061ab4357810309123c0426487a30d82015428c841d1401015626d83150b0a3e144ff40278986040a010c5e3013e3dc402a817b1682027c84c8383013e009c0ee8087064a17ac02a810f0bc63dc40bd802101420a3c0b8908509aa130427d8103018645a40df8743074e0512043c087004d00860138021010f0c94043809e8043015404f802705a607742f18f7102e2421435584d5098213ec84c82f3064a1a1c055844d017e197433b81030706171c0618021122e06fc14783a704d6051453a8225087d00860ee85c7083a030c01084df037d009e2f1809f1ee201540bd808304c2009c1998fb0810708cc6434027813e178c7b8805502e2421408786ab09aa13ec84c83250d0e0144041812d004e02bc1128133033a03e4055c0ab07190676292837906ce3ca403d848681f303e4081413385e63c4207cc383140e171c3428acd15622a9456181cf129d02be04f85e31ee201540bd86ab09f64264192868704d609a4065828f03ba06742f4806b071a02ac13291690f021e7405740ab813e178c7b8805502e2421426084fb2132) (ReplayFast.packedGroup 6 0xa426d802c8077093c1b5402d8d6a0aa415182ad066e040c12786fb0c2e184c23882dd012e006a014c0cf0d6a185c01483370552093c37d86ad02060a9c15582ad01be006c024827900760382014ce030c260ab4151868b012e183c3568103054e0cdc01480cb000212c458e402982c2058c30982a90c1e0ab434581470c2e0ccc08186ad05460cdc0e3824103863ae414a802d1d3a00a41af801b01b6159420089a481bf0aa419b8f6503f1033e35a82a3066e040c24186ad06d62d54127868b0c2e033c14e80df000d033e00587ba80ff040c7bf82f706220d8a01dc07f01f617dc108803b09f211dc7e680cf06de201c100407f80fe1e32108c5f701f600ec7e680cf082a1eec41f805104033f4c04c41f9840206020cecfcd00ba265428a80c0831b01742c68c35059222c40c68c6c81b70d4c267813281b304340b1854904ad030e10f81f8802f05cc881824e8017002c78580d90672008c0618093209a005c06d8fd3033a077e464832b064e22ca0cec7eb03be38e42d985bd081e056c017821106f60d1c0ce40c381ce3bca005c0c3209a008c89190a106720c5408780890d5a3e142f98ef515f2063c6038cef001633ca18acd05031e35aa061cf6d05b2030a170c60705c10c3639483388617024c07d8fd304221242177c9ed13a239f44ee41f58b56168c0fa42cb85de0b2a180c4db063615ca17fc4e7127907c615f81f0841302ec10442f9914e4362177c2ef07860ef460142f7855e040a17ac2a10172079a04dc3d720aa026a174cdef032e35ea172d0f902da4232058c43d01620d5a171c163049d0b86105813c85af0c8449b42d58d5e29ba167cec323063b020f8c64305821d4c017419f83e2347c0f8819f18b50b366ab818f19e1039e35780e683bb334c35181a91ad5039e08180e703ba0b34167848913950b3e16684e50c6e3aec33a86a3060e3c2468d818f034a36047e58c8e84b7132426289b883bb19d433240e78d4618dc1838163029a37f42d58fd30ce63aec10186751e123b8412d82cd0c4e1ab416a84c102e205b407384f7067242c42b1839d0f321e9c80382ba81cf0ccc33a8fd30c6e37f411f830702b600bc166825b1d763c24339820305aa05b40b98163049e0aec26086ad029a16f42d586371dc20b3433a84dd200e1d7c3d387a30ec60b5c16783e901ce07741ad835903ae242447e42d78836448c28c81dd161d0b560b182bb09ba131417442d3898a0aea167c5bd0b5619cc33a904d05fe0fa212dc6a3059a19d431b8ebb1e12139408b832704b619942448d1a859b19d431b82cd13aa3aec1938940859b19cc33a8a510d5a19d4166858513a50b3635682cd0cea1614193893e859b18dc75d4287859a34641438d1c859b0b346f884611bc90b361438de884a7094c4c8830f062628640c588f68597345430a8d08858710741c140c7898a031a0c2c3ff003101be03781851a65061e2798f3e80e301c40c3413380e204ca096c0710259049e0388126856b01c456042af80e20dda153c07116e50a960388b14839701c40e5429d80e22aea14ac07111890a4e0388e92851701c47d1428380e226ca13dc07113bd09de0388a9084e301c449c426b80e2278a134c0711235099e03889f284cb01c450e426380e227ba12dc07112ad0966038895a84a701c4559424f80e21362122c0710bcd090e0388a8c847b01c44e6423780e22a22118c071150508760388a56842f01c447541ff80e228120dec0710915041610b8cf081cb0b0401740d3993e32bc28b8cac80bf1164081402b87260e541c4402991f612bc22c40238046017c0318f6d02fa05fc826808b01aa00ac05a8231053606f419c821d1f7a3b040148f3503fd00ae038820b07b20f8c06940239642017c0318f851eda05f40bf808b01aa41a43578121023e00ac03f810506fe2cbc05a9069006604847de82a70046039419c4233843a41da117c0710c0e1ada0e2c95f063a25aa060c0c1038908b6331848904a508ae25d8d2e802300444ce422989ca37b20f6c1ed19a2069462e40718d6601c2112c1550735088627682ba842f06a40d28dbf025631e2007c00f0aed0826292802e83f3096438841f38c06393a0f8c1930312313a0f6c193115d076624681d8827b01c435b40ab8c0e0b9204fc1f9005d01c604f813d00e202ac1c78ed881570e0c04f80710d3e02ac3588364815701c404f91a5027a01c42c4831f216e02ac15d414391ca004447b40718d5601c4330413d8d562a3c04f8208800b081c7e686ad027a1ad40a180050d620be417b835d221613620ebc2f905ee012a0a1c2b902860c2c0eb813d0d1a1e340cc83f107e611f20a1c61703ae3c3c11e823f00d616f40f6815b005e192c0a141ed9e1e0ae47ba81690a6e088416d41dd87aa31d41378c7a83af0be40eb41db8d1a048c11f802e83af044427b413d87420ae409e82db02920b7c11081438872012a09ec143051504de111876c814f04f4053412f826e04bc65a41bd85063ed414241578462099c2d3829c818326a46c782cb1b85024600b823502d60c2200bc235002e18dc6fe401793d638ec130868d002e15e42bb82e1037a0bcc84280ff01ee0d1c0ab401783e2077411a912d142227ac71d82610d1a005c0f482f3210a076c0eb80ff01ee04440b8816902be00bc035834706d6024429c840e8123)))) (q (q (ReplayFast.packedGroup 6 0x1abc0098103161e0ca2015d0691e12199401286af002606d4785802b02062c3c15e402b804a039c19a833720d23c247e9866522361abc009807302d205b41018973054a040c58784ad1b9234646eb81591969009635780290c060c1478387691d760b040b18025066e423c19a816902da1e6c0b58409007a0ffc0ab8fd5209619940158103008a2abc21880c106a237246dd8deb185a04bc018404582060a2c2158511132a0d42012cebb010e010416086430ed208ec78383050c061abc009869f0d1a00a402c84070812412c095834b0cca03f40078025008a091409883dd07fe021c1608fd300f6040c0e7830d00ed011652a829b131a0ce2012c0870582003c2ba840907fe00ac0b1862f1fa60bf42ef804f0abe02d403d8103049e0a4c0e788fb008a009446883390252086c256832f11921bd41268f8b1b3101660438ebb0c0608ec14681f304360b040074041857e039201cc9bb13b2131c1354025899a30b200bc2c50651004e00b833301ce004c17980ff0572442c0208e3900b2123457485ab0ac20092009c0171fa609b40fd8333066e1abc033801300da00e40ad90a105c6062c3fa90b10236439c0f481ed00ba063416388808073005c13683371bf60c1c18487f5058216cc08d803880db004c0338017010e3f4c19b86af04da02246fd830702fa01b4388862f05820752044c15b05c600bc0c585dd06b642c42b2401380ce005c7e9826d06660cdc357810d0306030c00982930df60304770825d0c5e158c0fd90e703d1004e00b80871fa60cdc033817f02b600bc0a6826d0666060c08686af020607ec14780290bda039c0c581510fea046c873801300ee106c1ed86011de613fc201878309b61d4c2e484430c161e043ce82bb094e0c9c262823c80ef0a0403b40138026026c03bc1bb0b0101b619b8dfb048d019e0738ef3002e3db413683370d5e1a9401c90a121ca1fd40b1817102320a4c07040398d1a0c240d385ab020d005e0148017052200e4036806680e7056c7e9815f005e039c08e406d8d5e09b46fd80911f961a9408c816b04c214240b68e73052604ea01cc03900da039c35385b3059e0ce2036c0390d1a0ce409a862f1d860c1a01cc06d034e005c13680e702be056c7e9802f023a080c01c818f032609bc61d406d84da4134014801705220ce40e08067864e232200bc067002e08340cf8ec30671005e033826d00da16540b186af00ce09b4826806d0b2a039c779801702b63b1403b811300f641a40af868d1fa604cc6fe802f030a2ba41ad807280f7101c204815b02be1a3432182bf060600bc0c1813302560f741a5406da0d2047c09080771009019e136806701ae3c2a033c06702c60b9478487c680cf019c07887c680cf005c357815f02b600fc0b6816b1fa600bc033806d00f60d141f3829318f20694678407b9fa609b4746820302760a4c0c583ab051607942ea81a504ea339a036c6af02da05ac0ad815f1fa600bc033803f01ce1a34071806d10260cfc8b983ab01920c0c039c1bd017d01b6071806d0b4616a42c786a680db01b4435810507321d4c149406d8b5616f4325886a80cf3f4c136864300ce430c1a18dfd040616ac09d83ed0525005e357826d01ce0bcc07f82b922160e1c7878e3900da1a9c0ad84910b562ba4103820d1e1641341ff807b002e0b342608293019a0fba007c637001d0126262819a8077088c10a402d828a09ea014cf37151600a411b86af005a1314081402d950e1abc0168029046e1a543cf874f0206272440f906914a500b679986af046e00b4188830f0052055417e81031302239c270803b070a392453b8faf0be500ee77d8f26805b00b47998a01005208dc01d8f070ed226040a6831311ce062c17383850bbe392453b403b93920c9c49a402d9e6e2a2c01484eb09c21abc8348a9c8053272478e80d9057500861bd857e80370c5c0a940018002006c0b88029099e1ad435683370042140401140218042000400d817b0d6a040c30786170052175c151802d020e06fc318863b08e22cdc2dd402d8042000400d8171066e069a010cf6d003700a400084cf0d6a183c35685d705460ab419b801b0d1a3f4c0a88f0b019608fc016817d060e0f7c0f887831d520084280402d80361a3430780290bae3f4c0a880cb047e000415182ad1e16185c0b9815b039a00bc19f916a803700a400084cf0d6a040c30786170d5a175c15183370036428401680990b720e2c238402d854600a400084cf066e0aac35683330c2e183c35a801b2142175c1568ea9056a104c00b846b02960e5a00dc4cf02fa41341e891090716069a000c2ab055200a42eb8617075e0ccc15182ad017a1ad4081833700020b7400d802d030605fc356904901123f4c0ad82b703f606740dd80f880030a8c15680290bae185c1d780bd0d5a0cdc35a860f066600041d48f69027e104c1c5846b029605bc03940018052175c30b83af0d5a0cdc35a836b0206183c19982a905461a2c7d3810d075a43f4000808f02de0d340ce81c4805b07641dc4029805200b47e9868d0c2e0aa415182ad066e3c2c01d860f0c26051c0c0815b03b60de41b7403b805a00a435a911f049d00a601686b500521a7c15182ad066e00ec0b18165017a3c240d3402d80521a7c1518088805300a4016868b09b60a8c15685f70c2e184c04b8fd8805b) (q (ReplayFast.packedGroup 6 0x3ce406340278b6615e200cc00f1e09004600a8529009e015c0db800f007a02a40ef801101ae0c4c00c817f1eda10d200cc015001e006401080c28023004478740219d861e3400fc097067100460db804f00ae14a400c8fd3010e056c017803d001e02a40868e39003e004402980e1036200ca00fc5bd0b56056c7c483e5016205bc1ac81d709ed00660a6803d001e02a40868015209a3b1416c90a10aea38e47c480450022014c00c82910599004640d892b064e26f2007ce75003e000401e822f0042136c015801f0ed2053475d82c10c8618dc7e98333053600040558f07007a149c294800f090218141b7805b000600442e2809504be1e646fb82ef0b0a39c45474011803e3aec3b4800f05823f4c0108529007a18dc015860506de024c020800300020a6c02d8f0704160a7c769862f066602ac0138a8f005a00ec7e78010805b12b42c289ec804f008400f8ebb0c6e00ac3218527001e12041608fd30a5218141b7800301563c1c0f784db0ed20534158829b000219fc19585eb219a0314018802d0f5a39440138047144d003e01087690812003a010c0ab003e0a7c14d87691d7600ac19b815f008202947e982c10c6e084c000805b04fe00847838ed30c5e00f4117803f006e416c2b38039044200c418a4039a1ae2a3a01bc001045e00fc170829b066e029402d83330b8a0a841478037044e106c0f1803900760a1c25689d68077014c1c1403984422bf2015c01f000200f4117801f1d761a3402c823b00563db414d8337041638fc37d40118062094c0a18313002100c619588c9138a0c4c2c48982805712447a0401f803e00ac783801504163f4c11d81b7067201e401d915120ee124c0ca8251009a3d3c0c1402b9fa63aec160876902be00bc0b1801f01563c1c11d803d002a00c40b5816d03723f54015808103ee08bc0338043011e00e40ca80ad00da0c0403a80c8805706e475d803d1bf208bc01540319fa63aec160876902be00bc783823b007a1a3419c803b092608bc1d880ad0372026404f809a803f01ec3b48ebb0582190c31b8fd3047600f400a816302be1404017860503ce1024203820900d600c400f81b309023aac8b0403983960cac12d803880d708ec346813100d501ee75d82c10c863f4c783823b0d1a082c2968015067201e430282f501761024203803b05f600bc1a58141030604c432d400f8476181414681e702b6057c75d800f043501967538065031e22c203cc0a1067101ae046823b016a357c7b280791fa6074a018cfd30ed2056c0af8ebb0c6e3c1c03d802f00d63db486d8030815700f411e832b04ed02a60608267064e0962050c03b03a502560f7869280970d841e08191059500fe1d990eb0f0e12440db87910c6a13cc265845121d605840ae83b30f0e0bb405281e10c0a06bc06680a1007e14e4054809f210100fe27990eb07661e1c0db80a50f22013c0f08605019a02e417681af0142012c11c85c10c6a1abc8a480ab08360fec206803f02960ccc04a828481430a7c0fa403f814a012c026811106720a3c01f80a1003a065c18a8afd0529007600e8127062a06a466940cd836e132c1d984f31436061a04ad0eb09e606dc05280a105da132c1d9815d08a2013c0b0868b0672060c4268233209a02ac7cd842d16ca025480b40c7a1420292060c32d065609a202ac055063a272a02ac0c1018e004c02a8efb0705031e00982d71405030612180130576031c46c82d502aa131406080be818f090c15d80c70026280a063c0c705a9030618888e8814b0304066409183de1a42044c10305a60aba03ac77d081e024482e40598c5e03ca004c009021100fe14d90a0805315cc28080cc803f00fc8c1879a802b3b5c00a868d046a016414b8fd3011100560c5802900ea007c052914902c6043412b84c109b600543d186c10706040c009841d0a32447c5aa40a5803e0364067801313c2162455880a5064e2512067c07503de007c06c80cf002641140e840d980262a3a023c4450b3a011a00fce73057601d4276801f019d01d603a832b047901d60098276805300a400982971dc2021c0db80d700ea0a6c09c81b91f6a0ce4007898c81af1ef44b483271215033e0c58382819b0bac49140cba0d21992064c7eb1d5e239204fce1d06f6027a061cadf1f82334a060c1a9032e06ac61c40bf89c205d408540bd81d6117428882b2814b177c0ca402b80ce1da475d808702b6003a014c6070055009630380248033181c00c40138c0e004a000c00100510016002802880af181c02b409d8c0e0a2204dd1a90051010e02180288133066401440978c0e1fd2048c37d0051016e303805a811f2c9c0144089824600a203bc607206d01ce7e8802880db184401440678bf200a202cc5d9005101463568028809f1ad40144045857623b41c18217098e027201ec6ad002500c61bc84808057004c09e4025804a00ac27682bb09ce13c4081402b802624ea012c0130056250c2728947004a45244a2402589da0092015c22122920bfa012c4eb1285006600c87991bee00a40098937004a24ec2769136804b004c0528944803300a421b893680273f4c018815b00a2021c01786af004a039c7798073005641a4784866522361804009868d054a040c58782490fce05cc12785dd21d20d6c065862d06960fdc00c4031805641a47848665004a) (ReplayFast.packedGroup 5 0xa400f802b005a4134260801b0706171c0098019007e001404281c50f420c3c3a1891f0bda182c14782610432439c4ff8585021e26c2016c29b02ae05e40b984fd004500ae742801e80371a241d684cf0c0213f400d401f802600ac01481ff0d3e004c00f8efb063a0c84134402b80aa1abc0158103005a0c3c00981c4805b1714009802d0576131404887a3045a004c4fb402d89ca1384504402b80563cd402a8585046100ae02a8f35002616144bf40298052004c10240298026049c009831d03fd009668081a5190500762808013003a0724012802782060d8c1908b0e804b030c0e48013081601fa00ec48313d2241401288591df2007429380a4803b00fc00080270126059c76280f50a4e14c429c801d00523af47d985dd07722b840e2802b00b9007601f8001004e2594049852702ce03d448c835f1d7a0ce417890b104fa071400e802b832e0192014c383009644ac05a40278a4e018a012c025009e120a012c0250cca0b82012c0250292125c856839f1fba120c2938a42804b052424b83350cca120c8568527092600fc19983830066000403882e90c120b32010c6890c0643fc19880b30bca0bcc04180dd01dd007e13b80198d5e040c357801920d2199400f80a3023e13f410e82f709ca346c08b823c803f1abc00c800520d2199427e821d05ee08a200cc2bb20d208741c186af0032090c08a831d04c90066135811504c50056193812c802304dc7ba400f819608ba002c00509fa3f1c31a911a800b014416181028003006400780051e1e0c1c160801100020ce48a88ec11e16069a008c019000a37ec78783070582003c01e80a903be035c189843502363b0400f400580320044007803d000a3b1489190a1067208bc8a880731c71001600c800f000a1e347618339002a025c0004005807a003c0548fd300320044061801503be0c4c06b8e3902c600a411f815b1c7216cc008803d005e0de41b7822f00090066008800f007a00d407880a9040e021c06b9191003200540b1816d03be0c4c16981008033003c0438307061218dc0208019023a45da00cc03d001e02a410380d71bf6077c1898087232203c419a833704be09cc4884011836e013c008800f004600641289123014a005401040198022008c0078027018e0ce400880a5001e008c063804f00323f4c00581fd032e06a40128ccd04de25c2013c0112092008a00cc04f00320044007803d066a0ccc00a8023004e3b0c0524027804600fc0059123032e06a401285fd1e6a0c2c6678291034500660db8015009e00440078339003200ac31b802706120084063402b809e0054007809700220c1c6fe80270cee))) (q (q (ReplayFast.packedGroup 4 0x376a002c00320d23bcc19a80330c6e0b6c0b480ec8007006400190690cca1abc01980051de618dc31a8355015e0cd416d817702d20954044820e800b41a400c8033000618043578f8500463bcc05286370c6a004400580051f8e3bb4258809d02e20b6c16f8739002a01f4125401586660be4891400ba0d200640198003014a008c0498f850d5e199400980af02ce2464005848d1fae295403f82d0800741a400186a300321abc08184fd00aa004c34486650066005c15282d30029005e013810305e6005c3b387650e9e1afc21b8271043a0aec29d83210505005e26d801b0a3603dc0304003a0d2199435180190d5e040c27e80550026005c246803300060b4c0ff831d0479000e08184db00060bdc10e82bb00361d9c3b2874f0f3a14ec80281550505000e08184db086e1e643d187a70d82000c00d807f22da3bec112401b89b6146c0d6801d1c520ca2001c4370f461b0408184db06c6161428d89ff035a0ce4001801c802f006417986890d46068419a86af020613f4009801d07fe02ec05b8017065229ec03f8021049d006600f802b005e006430084fd0a463f641cc8076803300bc014801f005600b4260801b0026006401f860109fa148c7ec836901460e640e2808500d20c3c3d08261123e1dc410c90e713fe16140f589b0805f) (ReplayFast.packedGroup 3 0x53c7bd400d800a1a2414d8a55014e0ce2004c01d086a0ffc2048e2901d203d4092800d19a6325467f8d0101a2145c004400d831e327c6b28d631ace35cc05e845d1ad23d8c70f81730db61b8420e841f181a1c8436a800d06d9003e0028003001e004478c8315032e0772008c0050006003c37c806f0d5e002c891805e801f41a400284910045002e357800e800b001400184ff0cca13f402a81b30026002c08f83371b6200941ff86091ba1002e0db810305ee02248b6836302aa02fa002c003000a05a400580ec800b0014005c1b320d2047a002c003066a00140db801301da41a40b686651d0a071405782990112)) (q (ReplayFast.packedGroup 2 0xc8654005940e000e028800f09fe004c001800500161abc27e80090922003400784ff0026000c002800b0d5e13f402a800702060bdc8b6804906c50036001800b000a003c27f80130d5e13f400490630a0e0ffc204918702fa05fc06a808b209a003405a810307760f7c11580d30312358c6b38d6106c6) (ReplayFast.packedGroup 0 0x30002464a001c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23940 : (runProg 6 (evenMask 217) (s23940,get4 s23940 0) p23940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h31 h42 h52 h64 h78 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4302 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),(R (R Z5547 u42 42) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2013 103),Z6756,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z173 68),Z4655,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1167,Z1167⟩,⟨Z2239,Z6989,Z2239,Z2239⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z430 65),(R Z5191 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,(R Z6062 u94 94),Z1472,Z1472⟩,⟨(R Z2450 u79 79),(R Z7252 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3501⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5378 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,⟨(R u52 Z2667 52),Z7480,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4404,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z5583,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2051 u39 39),Z6826,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u57 Z2921 57)⟩,⟨⟨Z244,Z4704,Z244,Z244⟩,⟨(R u96 Z1216 96),Z5802,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2299,Z7077,Z2299,Z2299⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5229,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u31 (R u15 Z1567 15) 31),Z6146,(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨(R u128 Z2483 128),(R Z7297 u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3595⟩,⟨⟨(R u15 Z720 15),(R Z5409 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1862 68),Z6426,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z7567,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4564 u42 42) u106 106),Z88,Z88⟩,⟨Z1070,Z5694,Z1070,Z1070⟩,⟨Z2082,(R Z6907 u94 94),Z2082,Z2082⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z335 4),Z5083,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5855,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z7181,Z2348,Z2348⟩,Z3337⟩,⟨⟨(R u68 Z586 68),(R Z5282 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),Z6213,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z7403,Z2502,Z2502⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1939,Z6518,Z1939,Z1939⟩,⟨Z2753,(R Z7691 u94 94),Z2753,Z2753⟩,Z4175⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4587 u42 42) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),(R (R Z5764 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z6939,Z2207,Z2207⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5149 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1340 u94 94),Z5986,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2405 15),(R Z7205 u94 94),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3417⟩,⟨⟨(R u78 Z634 78),(R Z5319 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,Z6278,Z1761,Z1761⟩,⟨(R Z2607 u116 116),(R Z7445 u94 94),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨Z913,(R Z5487 u91 91),Z913,Z913⟩,⟨Z1969,Z6642,Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z7812,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5551,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2021 103),Z6779,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u52 Z2878 52)⟩,⟨⟨(R u1 Z180 1),Z4668,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1179 u95 95),(R (R Z5784 u42 42) u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2248,Z7022,Z2248,Z2248⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5202,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6082,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2458,Z7268,Z2458,Z2458⟩,Z3546⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z5382,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z6362 u94 94),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2677 52),Z7509,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4484,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z5664 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2056,Z6870,Z2056,Z2056⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z254 u14 14),Z4720,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1223 96),(R Z5811 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2319,Z7122,Z2319,Z2319⟩,(R u128 Z3292 128)⟩,⟨⟨(R u4 Z554 4),Z5234,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u31 Z1571 31),Z6170,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u128 Z2488 128),Z7303,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3603⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R Z5416 u124 124),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6454 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2740 117),(R Z7578 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4572 u42 42) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5707,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6913,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,Z5864,Z1302,Z1302⟩,⟨Z2362,Z7185,Z2362,Z2362⟩,Z3353⟩,⟨⟨(R u68 Z592 68),Z5298,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7408,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3690⟩,⟨⟨Z859,(R (R (R Z5469 u42 42) u91 91) u106 106),Z859,Z859⟩,⟨Z1949,(R Z6546 u94 94),Z1949,Z1949⟩,⟨(R u53 Z2757 53),Z7723,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4600,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1127 u94 94),(R (R Z5768 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2216,Z6943,Z2216,Z2216⟩,(R u57 Z3011 57)⟩,⟨⟨Z387,(R (R (R Z5154 u42 42) u106 106) u124 124),Z387,Z387⟩,⟨(R u31 Z1358 31),Z6006,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2413,(R Z7217 u94 94),Z2413,Z2413⟩,Z3424⟩,⟨⟨(R u78 Z679 78),(R Z5326 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1765,Z6298,Z1765,Z1765⟩,⟨Z2611,(R Z7449 u94 94),Z2611,Z2611⟩,Z3762⟩,⟨⟨Z917,(R (R Z5496 u91 91) u124 124),Z917,Z917⟩,⟨Z1973,Z6662,Z1973,Z1973⟩,⟨Z2806,Z7827,Z2806,Z2806⟩,(R (R Z4276 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4352 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5558,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u103 Z2025 103),Z6787,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z208 65),Z4679,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R (R Z5788 u42 42) u106 106),Z1186,Z1186⟩,⟨(R (R Z2289 u106 106) u124 124),Z7031,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5212 u42 42) u91 91) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨Z2465,Z7274,Z2465,Z2465⟩,Z3551⟩,⟨⟨(R u15 Z712 15),Z5396,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1836 4),Z6382,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2683 52),(R Z7525 u94 94),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4499,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5668 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2060 103),Z6878,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z269 78),Z5059,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5827,Z1235,Z1235⟩,⟨Z2330,(R Z7133 u94 94),Z2330,Z2330⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z5270 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1649 96),Z6186,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2492 128),(R Z7357 u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3621⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5428 u91 91) u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6474,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2744 117),(R Z7647 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3926⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4576 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R Z5756 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z352 4),(R Z5101 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,Z5954,Z1316,Z1316⟩,⟨(R u78 Z2384 78),Z7191,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3373⟩,⟨⟨(R u15 Z612 15),Z5303,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1734 u42 42),Z6242,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7426,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3722⟩,⟨⟨Z887,(R Z5476 u91 91),Z887,Z887⟩,⟨Z1959,Z6602,Z1959,Z1959⟩,⟨(R u53 Z2761 53),(R Z7754 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4218⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4612 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R (R Z5772 u42 42) u106 106),Z1135,Z1135⟩,⟨Z2224,(R Z6961 u94 94),Z2224,Z2224⟩,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z396 1),Z5158,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1409,Z6030,Z1409,Z1409⟩,⟨Z2428,Z7234,Z2428,Z2428⟩,Z3472⟩,⟨⟨(R u78 Z685 78),Z5336,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1789,Z6318,Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z7465,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3789⟩,⟨⟨Z941,(R (R Z5507 u91 91) u124 124),Z941,Z941⟩,⟨(R u103 Z2004 103),Z6680,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2819 53),Z7843,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4360 u91 91) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z5565,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2029 103),Z6800,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z218 65),Z4690,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),Z5795,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2293 u124 124),Z7050,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3183⟩,⟨⟨Z517,(R (R Z5219 u91 91) u124 124),Z517,Z517⟩,⟨(R (R Z1526 u14 14) u32 32),Z6126,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2475 u64 64),Z7283,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3583⟩,⟨⟨(R u15 Z716 15),Z5404,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1851 68),Z6406,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7553,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4554 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z5675,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2066 103),Z6902,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u103 Z317 103),(R (R Z5078 u42 42) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1268 121),Z5842,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2344,Z7167,Z2344,Z2344⟩,Z3317⟩,⟨⟨(R u68 Z574 68),(R (R Z5275 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z6202,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u128 Z2497 128),Z7392,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5446 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),Z6502,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z7674,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4150 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4582 u42 42) u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1114,(R (R Z5760 u42 42) u106 106),Z1114,Z1114⟩,⟨Z2194,Z6933,Z2194,Z2194⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z366 68),(R Z5112 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1336 u94 94),Z5970,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2395 u106 106),Z7197,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3380⟩,⟨⟨Z619,(R Z5311 u124 124),Z619,Z619⟩,⟨Z1739,Z6262,Z1739,Z1739⟩,⟨(R u52 Z2574 52),Z7431,(R u52 Z2574 52),(R u52 Z2574 52)⟩,Z3733⟩,⟨⟨Z899,(R Z5481 u91 91),Z899,Z899⟩,⟨Z1965,Z6618,Z1965,Z1965⟩,⟨(R u117 Z2783 117),(R Z7760 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4240⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4637 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1156,Z1156⟩,⟨Z2234,Z6978,Z2234,Z2234⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u65 Z422 65),Z5176,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1432 96),Z6046,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2438 103),Z7243,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3489⟩,⟨⟨(R u78 Z693 78),(R (R Z5374 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u103 Z1802 103),Z6330,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2661 u116 116),Z7474,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩,⟨⟨Z956,(R (R Z5543 u42 42) u106 106),Z956,Z956⟩,⟨(R u103 Z2009 103),Z6717,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2836 117),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4306,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5548 u42 42) u106 106) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2014 103),Z6758,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z174 68),Z4656,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1176 u95 95),(R (R Z5781 u42 42) u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2240,(R Z6996 u94 94),Z2240,Z2240⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z431 65),Z5192,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨Z2454,(R Z7253 u94 94),Z2454,Z2454⟩,Z3505⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5379 u42 42) u106 106) u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1822 4),Z6350,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u52 Z2668 52),Z7483,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4412 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5585 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2052 u39 39),(R Z6843 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z249 u14 14),Z4716,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),(R Z5804 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2308,Z7079,Z2308,Z2308⟩,(R u128 Z3243 128)⟩,⟨⟨Z546,Z5231,Z546,Z546⟩,⟨(R u31 Z1568 31),Z6150,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2484,Z7300,Z2484,Z2484⟩,Z3599⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z5410,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R Z1865 u116 116),Z6430,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2737 117),(R Z7568 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4566 u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z5695 u124 124),Z1076,Z1076⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z339 4),Z5086,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5856,Z1288,Z1288⟩,⟨Z2350,Z7182,Z2350,Z2350⟩,Z3341⟩,⟨⟨(R u68 Z587 68),Z5284,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),Z6214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7404,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1942,Z6522,Z1942,Z1942⟩,⟨(R u53 Z2754 53),(R Z7693 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4176⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4588 u42 42) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5765 u42 42) u106 106) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z6940,Z2210,Z2210⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5150 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u31 Z1346 31),(R Z5990 u94 94),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2407,Z7210,Z2407,Z2407⟩,Z3418⟩,⟨⟨(R u78 Z635 78),(R Z5321 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),Z6282,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2608 u116 116),(R Z7446 u94 94),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3758⟩,⟨⟨Z914,(R Z5492 u91 91),Z914,Z914⟩,⟨Z1970,Z6654,Z1970,Z1970⟩,⟨(R u117 Z2788 117),Z7818,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5552,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u103 Z2022 103),Z6781,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),(R (R Z5785 u42 42) u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2264 u42 42),Z7023,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z464 u42 42),Z5207,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1498 u94 94),Z6086,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,Z7269,Z2459,Z2459⟩,Z3547⟩,⟨⟨(R u15 Z709 15),Z5383,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1831 4),Z6370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2678 52),(R Z7512 u94 94),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z5665 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2057 103),Z6871,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z262 78),(R Z4724 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1226 96),Z5816,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2320,Z7124,Z2320,Z2320⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u4 Z555 4),Z5257,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u31 (R u15 Z1572 15) 31),Z6174,(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨Z2489,Z7304,Z2489,Z2489⟩,Z3606⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z5417,(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u117 Z1903 117),Z6462,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7582,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4573 u42 42) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5753 u42 42) u106 106),Z1090,Z1090⟩,⟨(R u121 Z2121 121),Z6914,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z346 4),(R Z5094 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R Z5866 u124 124),Z1305,Z1305⟩,⟨(R u78 Z2378 78),Z7188,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3355⟩,⟨⟨Z595,Z5299,Z595,Z595⟩,⟨Z1706,Z6234,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7411,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3691⟩,⟨⟨Z873,(R (R (R (R Z5470 u42 42) u91 91) u106 106) u124 124),Z873,Z873⟩,⟨Z1954,(R Z6550 u94 94),Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z7724,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4602,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1128 u94 94),(R (R Z5769 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,Z6947,Z2220,Z2220⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5155 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,Z6010,Z1365,Z1365⟩,⟨(R u15 Z2414 15),Z7221,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3430⟩,⟨⟨(R u78 Z680 78),(R (R Z5330 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1779,Z6302,Z1779,Z1779⟩,⟨(R u52 Z2618 52),(R Z7450 u94 94),(R u52 Z2618 52),(R u52 Z2618 52)⟩,Z3763⟩,⟨⟨Z935,(R (R Z5500 u91 91) u124 124),Z935,Z935⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z7833,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4354 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5559,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2026 103),Z6788,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z212 65),Z4680,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),Z5789,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2290 u106 106),Z7038,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z490 u106 106),(R Z5214 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1518,Z6114,Z1518,Z1518⟩,⟨Z2467,Z7275,Z2467,Z2467⟩,Z3566⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z5401,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6386,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2692 52),(R Z7526 u94 94),(R u52 Z2692 52),(R u52 Z2692 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4500,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2061 103),Z6884,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z274 78),Z5072,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1239 57),Z5837,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R Z7134 u94 94),Z2334,Z2334⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z5271 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6190,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2493,(R Z7359 u94 94),Z2493,Z2493⟩,Z3633⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5429 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6478,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2745 117),(R Z7648 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1103,(R (R Z5757 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5105 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z5958,Z1322,Z1322⟩,⟨(R u78 Z2389 78),(R Z7192 u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3375⟩,⟨⟨(R u15 Z614 15),(R Z5304 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1735,Z6246,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7428,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3726⟩,⟨⟨Z888,(R Z5477 u91 91),Z888,Z888⟩,⟨Z1961,Z6606,Z1961,Z1961⟩,⟨(R u53 Z2762 53),(R Z7755 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4222⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4624,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u31 Z1137 31),(R (R Z5773 u42 42) u106 106),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2225,Z6967,Z2225,Z2225⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z415 65),Z5164,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),Z6034,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 Z2429 103),Z7235,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3477⟩,⟨⟨(R u78 Z687 78),Z5339,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1790 u39 39),Z6322,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2639,Z7468,Z2639,Z2639⟩,Z3800⟩,⟨⟨Z942,(R Z5508 u91 91),Z942,Z942⟩,⟨(R u103 Z2005 103),Z6690,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u53 Z2821 53),Z4287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4366 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5568,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z219 65),Z4692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1210 96),Z5796,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7068,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u128 Z3196 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5220 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u31 Z1564 31),(R Z6130 u94 94),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2477 u64 64),Z7284,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3585⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5405 u124 124),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u68 Z1853 68),(R Z6410 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z7557,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4556 u42 42) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2068,Z6904,Z2068,Z2068⟩,(R u121 Z2940 121)⟩,⟨⟨(R u103 Z323 103),Z5080,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1270 121),Z5843,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2345,Z7173,Z2345,Z2345⟩,Z3321⟩,⟨⟨(R u68 Z577 68),(R (R Z5276 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z7399,Z2498,Z2498⟩,Z3644⟩,⟨⟨Z833,(R Z5447 u91 91),Z833,Z833⟩,⟨Z1924,Z6506,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7678,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4167⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4584 u42 42) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1115,(R (R Z5761 u42 42) u106 106),Z1115,Z1115⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u68 Z367 68),Z5114,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1337 u94 94),Z5974,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,Z7198,Z2401,Z2401⟩,Z3412⟩,⟨⟨(R u78 Z631 78),Z5312,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1744,Z6266,Z1744,Z1744⟩,⟨(R u52 Z2576 52),(R Z7434 u94 94),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3735⟩,⟨⟨Z901,(R Z5482 u91 91),Z901,Z901⟩,⟨Z1966,Z6630,Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R Z7763 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4640 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z5777 u42 42) u106 106),Z1158,Z1158⟩,⟨Z2236,Z6979,Z2236,Z2236⟩,(R u52 Z3072 52)⟩,⟨⟨(R u65 Z424 65),Z5177,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6050,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2439,Z7244,Z2439,Z2439⟩,Z3491⟩,⟨⟨(R u78 Z696 78),(R (R Z5375 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u103 Z1803 103),Z6332,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2662 u116 116),Z7475,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩,⟨⟨(R Z964 u91 91),(R (R Z5544 u42 42) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2010 103),Z6719,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2843 117),Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5549 u42 42) u106 106),Z970,Z970⟩,⟨(R u103 Z2016 103),Z6760,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z175,Z4659,Z175,Z175⟩,⟨(R Z1177 u95 95),(R (R Z5782 u42 42) u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2241,(R Z6997 u94 94),Z2241,Z2241⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z436,(R Z5193 u91 91),Z436,Z436⟩,⟨(R (R Z1495 u94 94) u95 95),Z6074,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2455,(R Z7254 u94 94),Z2455,Z2455⟩,Z3531⟩,⟨⟨(R u15 Z706 15),(R (R Z5380 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1825 4),Z6354,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2671 52),Z7501,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4476 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5586,Z1023,Z1023⟩,⟨(R Z2054 u39 39),(R Z6845 u94 94),(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z250 u14 14),Z4718,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1219 96),Z5806,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2316,Z7089,Z2316,Z2316⟩,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z548 4),(R Z5232 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u31 (R u15 Z1569 15) 31),Z6154,(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨Z2485,Z7301,Z2485,Z2485⟩,Z3601⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z5411,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z7574,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4568 u42 42) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,Z5698,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6911,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z340 4),Z5087,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,Z5858,Z1299,Z1299⟩,⟨Z2351,Z7183,Z2351,Z2351⟩,Z3351⟩,⟨⟨(R u68 Z589 68),Z5291,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1698 65),Z6218,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3671⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,(R Z6538 u94 94),Z1945,Z1945⟩,⟨(R u53 Z2755 53),(R Z7694 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4592,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z5766 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2212,Z6941,Z2212,Z2212⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5151 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u31 Z1347 31),Z5998,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R u15 Z2408 15),Z7212,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3420⟩,⟨⟨Z645,(R Z5323 u91 91),Z645,Z645⟩,⟨(R Z1763 u106 106),Z6284,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2609 u116 116),(R Z7447 u94 94),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3759⟩,⟨⟨Z915,(R Z5493 u91 91),Z915,Z915⟩,⟨Z1971,Z6656,Z1971,Z1971⟩,⟨(R u117 Z2789 117),Z7823,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4338 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5555,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2023 103),(R Z6783 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u65 Z206 65),Z4676,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z5786 u42 42) u106 106) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2266 u42 42),Z7027,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5208 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1505,Z6090,Z1505,Z1505⟩,⟨Z2461,Z7272,Z2461,Z2461⟩,Z3548⟩,⟨⟨(R u15 Z710 15),Z5389,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1833 4),Z6374,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2680 52),Z7516,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z5666 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2058 103),Z6874,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z263 78),Z4730,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1228 96),Z5817,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2321,(R Z7131 u94 94),Z2321,Z2321⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z5268 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u31 (R u15 Z1573 15) 31),Z6176,(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨(R u128 Z2490 128),Z7340,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3613⟩,⟨⟨Z758,(R (R (R Z5421 u42 42) u91 91) u106 106),Z758,Z758⟩,⟨(R u117 Z1905 117),Z6466,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z7584,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4574 u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R (R Z5754 u42 42) u106 106),Z1093,Z1093⟩,⟨(R u121 Z2123 121),Z6917,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5099 u91 91) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,(R Z5867 u124 124),Z1310,Z1310⟩,⟨Z2382,Z7189,Z2382,Z2382⟩,Z3357⟩,⟨⟨Z599,(R Z5300 u124 124),Z599,Z599⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7412,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3696⟩,⟨⟨Z882,(R (R (R Z5471 u42 42) u91 91) u106 106),Z882,Z882⟩,⟨Z1955,(R Z6554 u94 94),Z1955,Z1955⟩,⟨(R u53 Z2759 53),Z7727,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4604,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R (R Z5770 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2221,(R Z6949 u94 94),Z2221,Z2221⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5156 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨(R u15 Z2417 15),Z7223,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3470⟩,⟨⟨(R u78 Z682 78),Z5333,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1787 u39 39),Z6306,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u52 Z2620 52),Z7462,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3778⟩,⟨⟨Z938,(R Z5502 u91 91),Z938,Z938⟩,⟨Z1975,Z6674,Z1975,Z1975⟩,⟨(R u53 Z2810 53),Z7834,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4355 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z5560,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u103 Z2027 103),Z6789,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2901⟩,⟨⟨(R u65 Z213 65),(R Z4683 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1205,Z5790,Z1205,Z1205⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7043 u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3181 u64 64)⟩,⟨⟨Z493,(R Z5215 u91 91),Z493,Z493⟩,⟨(R (R Z1521 u14 14) u32 32),Z6118,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2469,Z7279,Z2469,Z2469⟩,Z3575⟩,⟨⟨(R u15 Z714 15),Z5402,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6390,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2721 53),(R Z7527 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4504 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5670 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2062 103),(R Z6891 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2937 121)⟩,⟨⟨Z277,(R Z5073 u91 91),Z277,Z277⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z7163,Z2336,Z2336⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5273 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6193 u94 94),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2494 128),Z7385,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3637⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5430 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6482,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2747 117),(R Z7649 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1105,Z1105⟩,⟨(R Z2131 u106 106),Z6927,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z361 68),Z5108,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5962,Z1328,Z1328⟩,⟨(R u78 Z2390 78),Z7195,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3376⟩,⟨⟨(R u15 Z615 15),Z5309,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1736 u42 42),Z6250,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2560,Z7429,Z2560,Z2560⟩,Z3727⟩,⟨⟨Z894,(R (R Z5478 u91 91) u124 124),Z894,Z894⟩,⟨Z1962,Z6610,Z1962,Z1962⟩,⟨(R u117 Z2780 117),(R Z7756 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4226⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4632,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u31 Z1146 31),(R (R Z5774 u42 42) u106 106),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2228,Z6968,Z2228,Z2228⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z418 65),Z5165,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),Z6038,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2432 103),(R Z7238 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3483⟩,⟨⟨(R u78 Z689 78),(R (R Z5353 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1793,Z6326,Z1793,Z1793⟩,⟨Z2658,Z7469,Z2658,Z2658⟩,Z3801⟩,⟨⟨Z944,(R (R Z5522 u42 42) u106 106),Z944,Z944⟩,⟨(R u103 Z2007 103),Z6692,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2833 117),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5570,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2044,Z6803,Z2044,Z2044⟩,(R u57 Z2917 57)⟩,⟨⟨Z225,Z4694,Z225,Z225⟩,⟨Z1212,Z5798,Z1212,Z1212⟩,⟨Z2295,Z7071,Z2295,Z2295⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z543 u91 91),(R Z5221 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u31 (R u15 Z1565 15) 31),Z6138,(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨(R Z2478 u64 64),Z7287,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3586⟩,⟨⟨(R u15 Z718 15),Z5407,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1857 68),Z6418,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z7558,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4558 u42 42) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,Z6905,Z2071,Z2071⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z328 u79 79),Z5081,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z5852,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2346,Z7176,Z2346,Z2346⟩,Z3323⟩,⟨⟨(R u68 Z580 68),Z5278,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1680,Z6210,Z1680,Z1680⟩,⟨(R u128 Z2499 128),Z7400,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5453 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,Z6510,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z7679,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4171⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4585 u42 42) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,(R (R Z5762 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,Z2999⟩,⟨⟨(R u68 Z371 68),(R (R Z5128 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z5978,Z1338,Z1338⟩,⟨Z2402,Z7199,Z2402,Z2402⟩,Z3413⟩,⟨⟨(R u78 Z632 78),(R Z5313 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,Z6270,Z1750,Z1750⟩,⟨Z2585,Z7439,Z2585,Z2585⟩,Z3738⟩,⟨⟨Z908,(R Z5483 u91 91),Z908,Z908⟩,⟨Z1967,Z6634,Z1967,Z1967⟩,⟨(R u117 Z2785 117),Z7805,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4644,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R (R Z5778 u42 42) u106 106),Z1161,Z1161⟩,⟨Z2237,(R Z6982 u94 94),Z2237,Z2237⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z427 65),Z5179,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u103 Z2441 103),Z7245,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3493⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5376 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u103 Z1808 103),Z6334,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2663 u116 116),Z7476,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨Z966,(R (R Z5545 u42 42) u106 106),Z966,Z966⟩,⟨(R u103 Z2011 103),(R Z6721 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 (R u103 Z2844 103) 117),Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4316 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R (R Z5550 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2018 103),Z6761,(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2859⟩,⟨⟨(R u1 Z176 1),Z4660,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1178,Z1178⟩,⟨Z2242,(R Z6998 u94 94),Z2242,Z2242⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z440,Z5194,Z440,Z440⟩,⟨(R (R Z1496 u94 94) u95 95),Z6078,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2456,Z7266,Z2456,Z2456⟩,Z3534⟩,⟨⟨(R u15 Z707 15),(R (R Z5381 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1827 4),Z6358,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u52 Z2672 52),Z7507,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z5663 u42 42) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2055 u39 39),Z6860,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2930 121)⟩,⟨⟨Z251,Z4719,Z251,Z251⟩,⟨(R u96 Z1222 96),(R Z5808 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2318,Z7091,Z2318,Z2318⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z551 4),Z5233,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u31 (R u15 Z1570 15) 31),Z6158,(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨(R u128 Z2486 128),Z7302,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3602⟩,⟨⟨(R u15 Z723 15),(R Z5412 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1879 53),Z6450,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7575,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4570 u42 42) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z5699 u124 124),Z1087,Z1087⟩,⟨(R u57 Z2100 57),Z6912,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2946⟩,⟨⟨(R u4 Z341 4),(R Z5088 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R Z5860 u124 124),Z1300,Z1300⟩,⟨Z2356,Z7184,Z2356,Z2356⟩,Z3352⟩,⟨⟨(R u68 Z590 68),Z5297,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),Z6222,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7407,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3675⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5468 u42 42) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,(R Z6542 u94 94),Z1948,Z1948⟩,⟨(R u53 Z2756 53),Z7708,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4596,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1126 u94 94),(R (R Z5767 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2214,Z6942,Z2214,Z2214⟩,(R u57 Z3010 57)⟩,⟨⟨Z384,(R (R Z5153 u42 42) u106 106),Z384,Z384⟩,⟨Z1349,Z6002,Z1349,Z1349⟩,⟨(R u15 Z2411 15),Z7215,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3422⟩,⟨⟨(R Z651 u79 79),(R Z5325 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1764 u106 106),Z6294,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2610 u116 116),(R Z7448 u94 94),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3760⟩,⟨⟨Z916,(R Z5494 u91 91),Z916,Z916⟩,⟨Z1972,Z6658,Z1972,Z1972⟩,⟨Z2805,Z7824,Z2805,Z2805⟩,(R (R Z4274 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4342 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z5556 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2024 103),Z6785,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z207 65),Z4678,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1182,Z1182⟩,⟨(R Z2268 u42 42),Z7028,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3158⟩,⟨⟨(R u78 Z472 78),(R Z5210 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨Z2463,Z7273,Z2463,Z2463⟩,Z3550⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z5390,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6378,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2681 52),Z7518,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R Z5667 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2059 103),Z6875,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z268 78),(R Z5058 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1231,Z5822,Z1231,Z1231⟩,⟨Z2325,(R Z7132 u94 94),Z2325,Z2325⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z5269 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u31 Z1575 31) u32 32),Z6178,(R (R u31 Z1575 31) u32 32),(R (R u31 Z1575 31) u32 32)⟩,⟨Z2491,(R Z7356 u94 94),Z2491,Z2491⟩,Z3620⟩,⟨⟨(R u15 Z767 15),(R Z5425 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 Z1907 117),Z6470,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z7627,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4575 u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z5755 u42 42) u106 106),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6920,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z351 4),(R Z5100 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,(R Z5869 u124 124),Z1313,Z1313⟩,⟨(R u78 Z2383 78),Z7190,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3359⟩,⟨⟨(R u15 Z611 15),Z5302,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1718,Z6238,Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7424 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3719⟩,⟨⟨Z885,(R (R (R Z5472 u42 42) u91 91) u106 106),Z885,Z885⟩,⟨Z1957,(R Z6558 u94 94),Z1957,Z1957⟩,⟨(R u53 Z2760 53),(R Z7751 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4216 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4608,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u31 Z1134 31),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2222,Z6954,Z2222,Z2222⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z395 1),Z5157,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,Z6018,Z1398,Z1398⟩,⟨(R u15 Z2420 15),Z7224,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3471⟩,⟨⟨(R u78 Z683 78),Z5334,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1788 u39 39),(R Z6310 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u52 Z2621 52),Z7464,(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z3780⟩,⟨⟨Z940,(R (R Z5506 u91 91) u124 124),Z940,Z940⟩,⟨Z1976,Z6678,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z7837,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4356 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z5562,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u103 Z2028 103),Z6790,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z214 65),(R Z4684 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),Z5794,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7048,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z512 15),(R Z5216 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6122,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2472,Z7280,Z2472,Z2472⟩,Z3582⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z5403,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R u68 Z1848 68),Z6402,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z7528 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4508,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5671 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2065 103),Z6901,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2938 121)⟩,⟨⟨Z281,Z5076,Z281,Z281⟩,⟨(R u57 Z1244 57),Z5839,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2342,Z7164,Z2342,Z2342⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5274 u42 42) u106 106) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6194 u94 94),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2495,Z7389,Z2495,Z2495⟩,Z3641⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u117 Z1914 117),(R Z6494 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z7673,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4135⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1108,(R (R Z5759 u42 42) u106 106),Z1108,Z1108⟩,⟨Z2189,Z6929,Z2189,Z2189⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z365 68),Z5111,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1335 u94 94),Z5966,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u78 Z2394 78),Z7196,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3378⟩,⟨⟨Z618,(R Z5310 u124 124),Z618,Z618⟩,⟨(R Z1738 u42 42),(R Z6254 u94 94),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u52 Z2573 52),Z7430,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3729⟩,⟨⟨Z895,(R Z5480 u91 91),Z895,Z895⟩,⟨Z1963,Z6614,Z1963,Z1963⟩,⟨(R u117 Z2782 117),(R Z7759 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4636,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u31 Z1147 31),(R (R Z5775 u42 42) u106 106),(R u31 Z1147 31),(R u31 Z1147 31)⟩,⟨Z2233,(R Z6972 u94 94),Z2233,Z2233⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z421 65),Z5171,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1431 96),Z6042,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2435 103),Z7242,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3488⟩,⟨⟨(R u78 Z691 78),(R (R Z5373 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1797 103),Z6328,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2660 u116 116),Z7471,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3803⟩,⟨⟨Z950,(R (R Z5542 u42 42) u106 106),Z950,Z950⟩,⟨(R u103 Z2008 103),Z6716,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 (R u103 Z2835 103) 117),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4382 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5582,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,Z6824,Z2050,Z2050⟩,(R u57 Z2918 57)⟩,⟨⟨Z228,Z4696,Z228,Z228⟩,⟨(R u96 Z1213 96),Z5801,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2296,(R Z7072 u94 94),Z2296,Z2296⟩,Z3211⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5225 u42 42) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u31 Z1566 31),Z6142,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R Z2479 u64 64),Z7295,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3589⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z5408,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u68 Z1859 68),Z6422,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z7561,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4560 u42 42) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5693,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,Z6906,Z2072,Z2072⟩,(R u121 Z2942 121)⟩,⟨⟨Z334,Z5082,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5854 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z7178 u94 94),Z2347,Z2347⟩,Z3331⟩,⟨⟨(R u68 Z581 68),Z5281,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z6212,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2500 128),(R Z7401 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6514,Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z7682,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4172⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4586 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1121,(R (R Z5763 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2206,(R Z6936 u94 94),Z2206,Z2206⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5148 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1339 u94 94),Z5982,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2404,Z7204,Z2404,Z2404⟩,Z3415⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1760 u106 106),Z6274,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2605,Z7441,Z2605,Z2605⟩,Z3739⟩,⟨⟨Z911,(R Z5486 u91 91),Z911,Z911⟩,⟨Z1968,Z6638,Z1968,Z1968⟩,⟨(R u117 Z2786 117),Z7809,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4651,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,(R (R Z5779 u42 42) u106 106),Z1165,Z1165⟩,⟨Z2238,Z6987,Z2238,Z2238⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z428 65),(R Z5184 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1450 31),Z6058,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u103 Z2444 103),(R Z7251 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3498⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5377 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1815,Z6338,Z1815,Z1815⟩,⟨Z2665,Z7479,Z2665,Z2665⟩,Z3826⟩,⟨⟨(R Z967 u91 91),(R (R Z5546 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2012 103),Z6753,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2845 117),Z4300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23940 ok23940)
