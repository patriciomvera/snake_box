import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s19752 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 11543642156) (lf 548869) (lf 548869)) (node (lf 1482805) (lf 828759092217905164) (lf 1482805) (lf 1482805)) (lf 69825498701903) (lf 3211553)) (node (node (lf 1400971) (lf 963869283820683316) (lf 1400971) (lf 1400971)) (node (lf 105015844126878) (lf 972878680487821332) (lf 105015844126878) (lf 105015844126878)) (lf 909387) (lf 3539303)) (node (node (lf 981886983952547978) (lf 138552156323916) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 13893198019) (lf 140753058463776) (lf 13893198019) (lf 13893198019)) (lf 1728691) (lf 1089590)) (node (node (lf 3959808043) (lf 9371909873022863589454) (lf 3959808043) (lf 3959808043)) (lf 103367511432038939215151174) (lf 2056379) (lf 963886877416013908))) (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (node (lf 134152768102564) (lf 972855590743343118) (lf 134152768102564) (lf 134152768102564)) (lf 1004422578034032798) (lf 3522871)) (node (node (lf 7600842263877932630150) (lf 16643981366) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953868501719538221060) (lf 140752387293204) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8389533805) (lf 3424627)) (node (node (lf 12013838499) (lf 136353669906516) (lf 12013838499) (lf 12013838499)) (node (lf 122609439662223) (lf 1153040263003439142) (lf 122609439662223) (lf 122609439662223)) (lf 2007221) (lf 1116994970222804999)) (node (node (lf 90673421238059478307651620) (lf 119854284406874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076798001593970114710) (lf 141304358953183) (lf 138547391594592))) (node (node (node (lf 581639) (lf 927837187193028654) (lf 581639) (lf 581639)) (node (lf 66524279119913) (lf 7969786151448175050766) (lf 66524279119913) (lf 66524279119913)) (lf 134156258181284) (lf 3260743)) (node (node (lf 1543675923) (lf 139646433230902) (lf 1543675923) (lf 1543675923)) (node (lf 127007486173379) (lf 1153043560464629782) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 3539325)) (node (node (lf 56628540203047) (lf 917600) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716463577138528272) (lf 1153043562209460272) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 17114783959) (lf 1089632)) (node (node (lf 105015240155303) (lf 17181925436) (lf 105015240155303) (lf 105015240155303)) (lf 136903762026697) (lf 17249042680) (lf 13825720398))) (node (node (node (lf 1187973) (lf 12080382004) (lf 1187973) (lf 1187973)) (node (lf 12819325099) (lf 101158828113940) (lf 12819325099) (lf 12819325099)) (lf 1908841) (lf 3342681)) (node (node (lf 711652314142883974) (lf 963872581281824826) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7047159881) (lf 140749299908640) (lf 7047159881) (lf 7047159881)) (lf 958515) (lf 10604306544)) (node (node (lf 3825606697) (lf 9298113888429124780108) (lf 3825606697) (lf 3825606697)) (node (lf 48933972254741) (lf 8560289153779092930622) (lf 48933972254741) (lf 48933972254741)) (lf 141303956185273) (lf 927853682350473292)) (node (node (lf 11215841098488869093392) (lf 127550328307724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14967070931) (lf 3162383) (lf 119857371545690)))) (node (node (node (node (lf 155659) (lf 918828889500385324) (lf 155659) (lf 155659)) (node (lf 33538930286629) (lf 140749299908620) (lf 33538930286629) (lf 33538930286629)) (lf 69825364418639) (lf 3309861)) (node (node (lf 9887797121270329483268) (lf 1144013269855240244) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1597507) (lf 118753161871380) (lf 1597507) (lf 1597507)) (lf 614443) (lf 3391851)) (node (node (lf 12819095695) (lf 119860592590926) (lf 12819095695) (lf 12819095695)) (node (lf 1679437) (lf 1153018272636338212) (lf 1679437) (lf 1679437)) (lf 8121131093) (lf 117653515976709)) (node (node (lf 11611234443) (lf 9372081009808703979598) (lf 11611234443) (lf 11611234443)) (lf 122610110881991) (lf 1711436586065756220) (lf 1117009263874179079))) (node (node (node (lf 1597603) (lf 116559910174766) (lf 1597603) (lf 1597603)) (node (lf 34638441930791) (lf 7305586271203111387150) (lf 34638441930791) (lf 34638441930791)) (lf 53332690018337) (lf 3359035)) (node (node (lf 2214731791) (lf 954876376337989686) (lf 2214731791) (lf 2214731791)) (node (lf 13758963909) (lf 1044917583901622294) (lf 13758963909) (lf 13758963909)) (lf 8389500973) (lf 3375481)) (node (node (lf 88253503491431971867082756) (lf 14362083414) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1071978770998050958) (lf 8560118009296671146032) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147479) (lf 13691314252)) (node (node (lf 1062946280693907620) (lf 1144034160576168026) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769431) (lf 141304358756543) (lf 138547391594608))) (node (node (node (lf 1630343) (lf 95665028595758) (lf 1630343) (lf 1630343)) (node (lf 136901614280873) (lf 140747018305550) (lf 136901614280873) (lf 136901614280873)) (lf 1892455) (lf 3342673)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 828752495148040224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 15435956326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107603027) (lf 140749836877880) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466164312) (lf 15436144742)) (node (node (lf 131403384938639) (lf 999917871176597592) (lf 131403384938639) (lf 131403384938639)) (lf 1117012018962530456) (lf 3383707) (lf 1294432))) (node (node (node (lf 1253521) (lf 138550545711156) (lf 1253521) (lf 1253521)) (node (lf 68723570860077) (lf 127550328406036) (lf 68723570860077) (lf 68723570860077)) (lf 13282196226605859799080) (lf 3473755)) (node (node (lf 963857191810515078) (lf 102262098362426) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14564270277) (lf 1044936275599491104) (lf 14564270277) (lf 14564270277)) (lf 974899) (lf 94566926254124)) (node (node (lf 11879653543) (lf 981896876469731404) (lf 11879653543) (lf 11879653543)) (node (lf 14564368595) (lf 1153043564893814872) (lf 14564368595) (lf 14564368595)) (lf 9445854497302812360888) (lf 112159112429644)) (node (node (lf 97318457376912) (lf 1044917583901540364) (lf 97318457376912) (lf 97318457376912)) (lf 1794253) (lf 3178773) (lf 126454441312358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298140892434703007788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299797) (lf 1044942872669356044) (lf 64325524299797) (lf 64325524299797)) (lf 140202699612367) (lf 3408175)) (node (node (lf 9961593105863934074886) (lf 13690830902) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 14161584323) (lf 140750239547412) (lf 14161584323) (lf 14161584323)) (lf 1941707) (lf 3285391)) (node (node (lf 999903581552427150) (lf 136353267253326) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 129756131049668) (lf 6789194543922755797030) (lf 129756131049668) (lf 129756131049668)) (lf 7852433461) (lf 12483338298)) (node (node (lf 12550758563) (lf 981902374027870294) (lf 12550758563) (lf 12550758563)) (lf 118211661586583) (lf 1153060609606975724) (lf 117656804786262))) (node (node (node (lf 172037) (lf 126455514972206) (lf 172037) (lf 172037)) (node (lf 34638307581975) (lf 792711602964267022) (lf 34638307581975) (lf 34638307581975)) (lf 843875) (lf 3522875)) (node (node (lf 3288473613) (lf 981902372551442486) (lf 3288473613) (lf 3288473613)) (node (lf 1630279) (lf 7231916392896497319958) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 3187075)) (node (node (lf 12148056227) (lf 139652339056726) (lf 12148056227) (lf 12148056227)) (node (lf 7583948877) (lf 1153025970023153712) (lf 7583948877) (lf 7583948877)) (lf 8523800631) (lf 14228168788)) (node (node (lf 129754184655012) (lf 17181925388) (lf 129754184655012) (lf 129754184655012)) (lf 12691792317210438565960) (lf 9445881521099734106302) (lf 1144050653250650119))) (node (node (node (lf 335889) (lf 98963563135028) (lf 335889) (lf 335889)) (node (lf 136351858458776) (lf 1153043559927758862) (lf 136351858458776) (lf 136351858458776)) (lf 108203214782563847118798886) (lf 3359063)) (node (node (lf 1243039678052057092) (lf 126456320278586) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4899528773) (lf 882796790993436704) (lf 4899528773) (lf 4899528773)) (lf 17114718415) (lf 8925921287)) (node (node (lf 1384489) (lf 16643981424) (lf 1384489) (lf 1384489)) (node (lf 14295916739) (lf 140750239547452) (lf 14295916739) (lf 14295916739)) (lf 141303956299961) (lf 16644087928)) (node (node (lf 8781505959783715651726) (lf 792711602964119564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1794139) (lf 3260681) (lf 16912728188))) (node (node (node (lf 1646745) (lf 8486421107193269551156) (lf 1646745) (lf 1646745)) (node (lf 34638576148527) (lf 792724797103849492) (lf 34638576148527) (lf 34638576148527)) (lf 16712016041) (lf 3375457)) (node (node (lf 1302675) (lf 113263388508236) (lf 1302675) (lf 1302675)) (node (lf 6107537483) (lf 140750239547424) (lf 6107537483) (lf 6107537483)) (lf 111830139851395718072385586) (lf 95666437881902)) (node (node (lf 12416524453) (lf 9371981929517390020684) (lf 12416524453) (lf 12416524453)) (lf 16443449557) (lf 9445854496202495295672) (lf 1135019265344110668)) (node (node (lf 3959857203) (lf 96760244731916) (lf 3959857203) (lf 3959857203)) (lf 2072781) (lf 3293461) (lf 11543167020)))) (node (node (node (node (lf 1138823) (lf 98967723868206) (lf 1138823) (lf 1138823)) (node (lf 101167217918116) (lf 78067473219598) (lf 101167217918116) (lf 101167217918116)) (lf 122609976598687) (lf 3309873)) (node (node (lf 113810124955787) (lf 14630469686) (lf 113810124955787) (lf 113810124955787)) (node (lf 945866985711370435) (lf 1044943972181000212) (lf 945866985711370435) (lf 945866985711370435)) (lf 2056395) (lf 3457393)) (node (node (lf 158336117121040) (lf 119860995244116) (lf 158336117121040) (lf 158336117121040)) (node (lf 6375989263) (lf 8560118003799113007142) (lf 6375989263) (lf 6375989263)) (lf 16712114357) (lf 954865384510095418)) (node (node (lf 33538393350181) (lf 117655261151318) (lf 33538393350181) (lf 33538393350181)) (lf 8191327264458147414166) (lf 14093884496544902398014) (lf 119855828041818))) (node (node (node (lf 1613957) (lf 139649654702126) (lf 1613957) (lf 1613957)) (node (lf 93696104730988573316399126) (lf 140747018076174) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15637979301) (lf 3227973)) (node (node (lf 401425) (lf 119854284357686) (lf 401425) (lf 401425)) (node (lf 98531217785703672605851654) (lf 8560172038198548529174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211047) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 136354072559706) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7584096333) (lf 1153030368069730352) (lf 7584096333) (lf 7584096333)) (lf 17114800375) (lf 14630469637)) (node (node (lf 34637770711055) (lf 140749300326448) (lf 34637770711055) (lf 34637770711055)) (lf 136903762043093) (lf 141304359002361) (lf 1294390))) (node (node (node (lf 1187975) (lf 113261777895476) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 1044917583901540372) (lf 1531963) (lf 1531963)) (lf 1108016365787996358) (lf 3178841)) (node (node (lf 1252030384766599174) (lf 139650460008506) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 598085) (lf 828759092217905184) (lf 598085) (lf 598085)) (lf 13577312605488510992432) (lf 113260301951054)) (node (node (lf 7046766631) (lf 139654620758136) (lf 7046766631) (lf 7046766631)) (node (lf 14430134419) (lf 140751984590908) (lf 14430134419) (lf 14430134419)) (lf 141303956283609) (lf 16912539772)) (node (node (lf 62125695688749) (lf 101158828015628) (lf 62125695688749) (lf 62125695688749)) (lf 1558312547387064394) (lf 3244301) (lf 981902377114878038))) (node (node (node (lf 1006739467) (lf 927840486801653812) (lf 1006739467) (lf 1006739467)) (node (lf 105015911243935) (lf 882802288551657492) (lf 105015911243935) (lf 105015911243935)) (lf 893003) (lf 3359079)) (node (node (lf 1532051) (lf 13690994764) (lf 1532051) (lf 1532051)) (node (lf 13893214411) (lf 1044953867785797664) (lf 13893214411) (lf 13893214411)) (lf 2023635) (lf 918833289090400308)) (node (node (lf 15637881001) (lf 9150539936938691559502) (lf 15637881001) (lf 15637881001)) (lf 52232775721031) (lf 1007675) (lf 113258758144078)) (node (node (lf 12148170915) (lf 17180131340) (lf 12148170915) (lf 12148170915)) (lf 53332690034767) (lf 3227927) (lf 116559775957036))))) (node (node (node (node (node (lf 90119) (lf 136350985551916) (lf 90119) (lf 90119)) (node (lf 33538930286643) (lf 882802288551657484) (lf 33538930286643) (lf 33538930286643)) (lf 52232909938767) (lf 3244321)) (node (node (lf 1663115) (lf 981883681256456244) (lf 1663115) (lf 1663115)) (node (lf 139650796044462) (lf 1044936275599491092) (lf 139650796044462) (lf 139650796044462)) (lf 909355) (lf 3228009)) (node (node (lf 10671546511) (lf 139651667968076) (lf 10671546511) (lf 10671546511)) (node (lf 14698537163) (lf 6789194542823244169252) (lf 14698537163) (lf 14698537163)) (lf 1126035163149123762) (lf 1105974)) (node (node (lf 11745468587) (lf 981897974907617358) (lf 11745468587) (lf 11745468587)) (lf 103367511432038939215151126) (lf 2072701) (lf 1035944471454072916))) (node (node (node (lf 1597579) (lf 837765194645454894) (lf 1597579) (lf 1597579)) (node (lf 34638441930803) (lf 1044913185855012878) (lf 34638441930803) (lf 34638441930803)) (lf 1144036915530088606) (lf 3227961)) (node (node (lf 7600842271574581174406) (lf 16912449590) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11953868503918762827780) (lf 140753058463764) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 7584194637) (lf 3473779)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (node (lf 1071978770998051014) (lf 1153043561538371622) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16443416757) (lf 13690830853)) (node (node (lf 97318390292645) (lf 1135026961187078234) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 141304358953151) (lf 138547525812320))) (node (node (node (lf 1171591) (lf 9298122879135705120814) (lf 1171591) (lf 1171591)) (node (lf 1405154423445291048) (lf 1153018271159943182) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 129757942939812) (lf 3342663)) (node (node (lf 3422740499) (lf 139646433361974) (lf 3422740499) (lf 3422740499)) (node (lf 127008023044291) (lf 1153049058022850582) (lf 127008023044291) (lf 127008023044291)) (lf 7449927759) (lf 3359103)) (node (node (lf 88858040197222780681601030) (lf 16643981408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716473472877395984) (lf 1153049059767681072) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 16577781975) (lf 786439)) (node (node (lf 105015240155279) (lf 140750239850558) (lf 105015240155279) (lf 105015240155279)) (lf 136903762026649) (lf 3293443) (lf 14228373588))) (node (node (node (lf 1253509) (lf 126455917625396) (lf 1253509) (lf 1253509)) (node (lf 1126004372998078634) (lf 4026794004) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 66528037642343) (lf 3359067)) (node (node (lf 7895918115861830975622) (lf 9298122885732774887482) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13490512069) (lf 101159096746016) (lf 13490512069) (lf 13490512069)) (lf 1007735) (lf 11543814188)) (node (node (lf 7046832169) (lf 8486466156383682871372) (lf 7046832169) (lf 7046832169)) (node (lf 12544308436063486623812) (lf 1153043563148984382) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141303956054201) (lf 927853682484691020)) (node (node (lf 97318524526761) (lf 17180033036) (lf 97318524526761) (lf 97318524526761)) (lf 14698586317) (lf 3211535) (lf 1144034162723766362)))) (node (node (node (node (lf 286731) (lf 927836087681400876) (lf 286731) (lf 286731)) (node (lf 33538930286613) (lf 140749836845068) (lf 33538930286613) (lf 33538930286613)) (lf 122610245099727) (lf 3227943)) (node (node (lf 9961448974183116652550) (lf 9372080995515052818484) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4765294659) (lf 127550328635412) (lf 4765294659) (lf 4765294659)) (lf 109412288176133264657432618) (lf 3441003)) (node (node (lf 14966579343) (lf 13825212494) (lf 14966579343) (lf 14966579343)) (node (lf 5167947789) (lf 8560118002699601379364) (lf 5167947789) (lf 5167947789)) (lf 8121131061) (lf 8926265398)) (node (node (lf 11745452195) (lf 1135023662652194900) (lf 11745452195) (lf 11745452195)) (lf 122610110881943) (lf 1711436586065690684) (lf 981902375437156438))) (node (node (node (lf 7158066364012550996100) (lf 117659421818926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638441930775) (lf 1153003977508569102) (lf 34638441930775) (lf 34638441930775)) (lf 6510338081) (lf 3391803)) (node (node (lf 3288473615) (lf 963883575726948406) (lf 3288473615) (lf 3288473615)) (node (lf 14295834821) (lf 140747554947094) (lf 14295834821) (lf 14295834821)) (lf 2072813) (lf 3408249)) (node (node (lf 10773132748219717271556) (lf 14362214486) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071978770998018190) (lf 1153022671488221232) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447) (lf 13825515598)) (node (node (lf 1062946280693907620) (lf 9372081016405773746266) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769429) (lf 140204310257855) (lf 138547525812336))) (node (node (node (lf 139271) (lf 1135002771931267118) (lf 139271) (lf 139271)) (node (lf 136901614280857) (lf 1153029266276384782) (lf 136901614280857) (lf 136901614280857)) (lf 65427989127239) (lf 3375445)) (node (node (lf 1466515) (lf 117660227125306) (lf 1466515) (lf 1466515)) (node (lf 8486466154191170060422) (lf 90163980304416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 136354877866086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107619411) (lf 8191327247407931654200) (lf 6107619411) (lf 6107619411)) (lf 13872496543863466164280) (lf 917509)) (node (node (lf 7010555477762724118670) (lf 140751984681048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9150562459341049888920) (lf 3178761) (lf 15436333158))) (node (node (node (lf 1384593) (lf 139650057355316) (lf 1384593) (lf 1384593)) (node (lf 68723570810925) (lf 17180131348) (lf 68723570810925) (lf 68723570810925)) (lf 16712016103) (lf 3490139)) (node (node (lf 12416393367) (lf 1135009369001033786) (lf 12416393367) (lf 12416393367)) (node (lf 15638012101) (lf 140749836845088) (lf 15638012101) (lf 15638012101)) (lf 811091) (lf 11678031918)) (node (node (lf 12416524455) (lf 9150566957436944203852) (lf 12416524455) (lf 12416524455)) (node (lf 119311307530437) (lf 1153049062452035672) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302812229816) (lf 112159246647372)) (node (node (lf 97318323159184) (lf 140747554865164) (lf 97318323159184) (lf 97318323159184)) (lf 2072795) (lf 3195157) (lf 95669054717996)))) (node (node (node (node (lf 1138821) (lf 1135001672419639340) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 1044953867785797644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 122610245034143) (lf 3457327)) (node (node (lf 96217938927759) (lf 13825065014) (lf 96217938927759) (lf 96217938927759)) (node (lf 13624729795) (lf 972885277557686292) (lf 13624729795) (lf 13624729795)) (lf 1941675) (lf 3375473)) (node (node (lf 19327623184) (lf 138552290541646) (lf 19327623184) (lf 19327623184)) (node (lf 1695823) (lf 7969786164642314584102) (lf 1695823) (lf 1695823)) (lf 16980582645) (lf 12483354682)) (node (node (lf 12550758539) (lf 9150566962934502342742) (lf 12550758539) (lf 12550758539)) (lf 122609976533143) (lf 2089087) (lf 119855693693018))) (node (node (node (lf 303109) (lf 11677859886) (lf 303109) (lf 303109)) (node (lf 93696104730989123407855654) (lf 828740400520101902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906709701) (lf 3244349)) (node (node (lf 139277) (lf 117654187327542) (lf 139277) (lf 139277)) (node (lf 56630687899719) (lf 1153018271696814102) (lf 56630687899719) (lf 56630687899719)) (lf 16980484269) (lf 3219847)) (node (node (lf 11611218085) (lf 14630518874) (lf 11611218085) (lf 11611218085)) (node (lf 7583948873) (lf 7969876242132420296752) (lf 7583948873) (lf 7583948873)) (lf 7986798679) (lf 14228185172)) (node (node (lf 1433647) (lf 140754333843470) (lf 1433647) (lf 1433647)) (lf 12691900403601495457864) (lf 9445881521099733975230) (lf 11544018988))) (node (node (node (lf 598033) (lf 102266661453876) (lf 598033) (lf 598033)) (node (lf 1116994424494424216) (lf 1153049057485979662) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 108203214782563297027211302) (lf 3408215)) (node (node (lf 10182981059645083369476) (lf 12483166266) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 598087) (lf 891803990382395424) (lf 598087) (lf 598087)) (lf 17114718383) (lf 1294469)) (node (node (lf 2751782949) (lf 16912449648) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 140750642249788) (lf 14295916691) (lf 14295916691)) (lf 136905775456473) (lf 16643981319)) (node (node (lf 8781505959783715618958) (lf 82464848642060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12765696389844703002698) (lf 3293449) (lf 17046945918))) (node (node (node (lf 1646761) (lf 918833287546896436) (lf 1646761) (lf 1646761)) (node (lf 69823216705591) (lf 1044926379994693652) (lf 69823216705591) (lf 69823216705591)) (lf 1117020816129196200) (lf 3408225)) (node (node (lf 1302667) (lf 116561923440716) (lf 1302667) (lf 1302667)) (node (lf 6107553867) (lf 1044942872669356064) (lf 6107553867) (lf 6107553867)) (lf 2023669) (lf 12080685108)) (node (node (lf 15637749925) (lf 1144026463994773580) (lf 15637749925) (lf 15637749925)) (lf 1098997070630109380) (lf 1024123) (lf 963883578881130574)) (node (node (lf 3959873587) (lf 101158828113932) (lf 3959873587) (lf 3959873587)) (lf 138553096569036) (lf 3326229) (lf 102266124582956)))) (node (node (node (node (lf 1204359) (lf 810743597954924590) (lf 1204359) (lf 1204359)) (node (lf 134152768102578) (lf 828740400520003598) (lf 134152768102578) (lf 134152768102578)) (lf 140202699579551) (lf 3424565)) (node (node (lf 113811198828687) (lf 786486) (lf 113811198828687) (lf 113811198828687)) (node (lf 1613893) (lf 1044953867785797652) (lf 1613893) (lf 1613893)) (lf 1663147) (lf 3482023)) (node (node (lf 2617548835) (lf 14227865684) (lf 2617548835) (lf 2617548835)) (node (lf 52232104501263) (lf 140748628918310) (lf 52232104501263) (lf 52232104501263)) (lf 2072821) (lf 963872583764852794)) (node (node (lf 26941055082509) (lf 1135024762163822678) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571222) (lf 14093884496544365527102) (lf 126452897726560))) (node (node (node (lf 122887) (lf 7600977388355065577518) (lf 122887) (lf 122887)) (node (lf 1515577) (lf 7969732108252646506510) (lf 1515577) (lf 1515577)) (lf 15906414757) (lf 3260741)) (node (node (lf 11879456911) (lf 1135026961187029046) (lf 11879456911) (lf 11879456911)) (node (lf 98531217821735768226848774) (lf 1153029266813255702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523751535) (lf 3441021)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 7584096329) (lf 8191327243009885143088) (lf 7584096329) (lf 7584096329)) (lf 16712130791) (lf 14630821978)) (node (node (lf 91277957943850287122169894) (lf 140749300523056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 119311441764505) (lf 141304291885304) (lf 12483543098))) (node (node (node (lf 1253511) (lf 116560312827956) (lf 1253511) (lf 1253511)) (node (lf 94905178124558541550665770) (lf 90162369658900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1108016365787996326) (lf 3211609)) (node (node (lf 1252047976952643590) (lf 7600977394952135344186) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 7047028805) (lf 96761050169376) (lf 7047028805) (lf 7047028805)) (lf 974965) (lf 113260301967438)) (node (node (lf 3288670245) (lf 139654889193596) (lf 3288670245) (lf 3288670245)) (node (lf 8043744303020015894674) (lf 140752387293244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905641238745) (lf 17046741118)) (node (node (lf 62125695688721) (lf 4026695692) (lf 62125695688721) (lf 62125695688721)) (lf 1827035) (lf 3260685) (lf 117658348159062))) (node (node (node (lf 1171595) (lf 954862084565925940) (lf 1171595) (lf 1171595)) (node (lf 140200551866543) (lf 972874282441244692) (lf 140200551866543) (lf 140200551866543)) (lf 892971) (lf 3408231)) (node (node (lf 1532043) (lf 126457528238156) (lf 1532043) (lf 1532043)) (node (lf 13758980291) (lf 140751984590880) (lf 13758980291) (lf 13758980291)) (lf 2023603) (lf 954862085975212084)) (node (node (lf 1400875) (lf 9298113889528636407886) (lf 1400875) (lf 1400875)) (lf 52232775720983) (lf 2072827) (lf 113258758275150)) (node (node (lf 12148170899) (lf 972867685371379724) (lf 12148170899) (lf 12148170899)) (lf 69825498701915) (lf 3277079) (lf 119858310889516))))) (node (node (node (node (node (lf 155655) (lf 138550008840236) (lf 155655) (lf 155655)) (node (lf 31339638579221) (lf 972874282441244684) (lf 31339638579221) (lf 31339638579221)) (lf 69825364451415) (lf 3277089)) (node (node (lf 9887652990688889487364) (lf 98963563479092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 139650796044446) (lf 140749836845076) (lf 139650796044446) (lf 139650796044446)) (lf 811083) (lf 3260777)) (node (node (lf 12819095703) (lf 116562057658446) (lf 12819095703) (lf 12819095703)) (node (lf 13893197963) (lf 792723698397610020) (lf 13893197963) (lf 13893197963)) (lf 2007157) (lf 112159112134710)) (node (node (lf 11611234467) (lf 9371927887421373104206) (lf 11611234467) (lf 11611234467)) (lf 103367511405016791359471638) (lf 1711436586065756268) (lf 116557158940756))) (node (node (node (lf 1335443) (lf 112161863598126) (lf 1335443) (lf 1335443)) (node (lf 31339772796967) (lf 140747017977870) (lf 31339772796967) (lf 31339772796967)) (lf 1144036915530023070) (lf 3277113)) (node (node (lf 1187857) (lf 17046683702) (lf 1187857) (lf 1187857)) (node (lf 13758931139) (lf 747680004065984534) (lf 13758931139) (lf 13758931139)) (lf 7584194605) (lf 3506547)) (node (node (lf 12013854883) (lf 139652204838996) (lf 12013854883) (lf 12013854883)) (node (lf 999912930287337614) (lf 828759092486406192) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523817079) (lf 13691297868)) (node (node (lf 130304007577765) (lf 1144034160576036954) (lf 130304007577765) (lf 130304007577765)) (lf 53332287348821) (lf 141304358887647) (lf 126452897808486))) (node (node (node (lf 1237127) (lf 9150566940944269787182) (lf 1237127) (lf 1237127)) (node (lf 1405189058262908968) (lf 1153022669206519822) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 134155989450916) (lf 3211601)) (node (node (lf 1237139) (lf 112162668904506) (lf 1237139) (lf 1237139)) (node (lf 127008023109831) (lf 747687700647411744) (lf 127008023109831) (lf 127008023109831)) (lf 7449927727) (lf 3383707)) (node (node (lf 127005338427555) (lf 16912449632) (lf 127005338427555) (lf 127005338427555)) (node (lf 1728595) (lf 972878680487854136) (lf 1728595) (lf 1728595)) (lf 2039929) (lf 1106016)) (node (node (lf 131403519221903) (lf 140754334285892) (lf 131403519221903) (lf 131403519221903)) (lf 1117012018962530504) (lf 3416479) (lf 14362591318))) (node (node (node (lf 1384581) (lf 12080513076) (lf 1384581) (lf 1384581)) (node (lf 33539064504365) (lf 107756703186964) (lf 33539064504365) (lf 33539064504365)) (lf 62129454243881) (lf 3391835)) (node (node (lf 963853893275631750) (lf 9150566947541339553850) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14564270279) (lf 972878680487821344) (lf 14564270279) (lf 14564270279)) (lf 974947) (lf 11543830572)) (node (node (lf 7046897705) (lf 9150548943038434689100) (lf 7046897705) (lf 7046897705)) (node (lf 12544308436063486623764) (lf 8560181070686570725444) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 136904835801273) (lf 963882479369502796)) (node (node (lf 97318457409704) (lf 82465519747084) (lf 97318457409704) (lf 97318457409704)) (lf 1794261) (lf 3244303) (lf 10604118112)))) (node (node (node (node (lf 548875) (lf 9298086849239174463532) (lf 548875) (lf 548875)) (node (lf 31339638464533) (lf 17180360716) (lf 31339638464533) (lf 31339638464533)) (lf 140202699612375) (lf 3457325)) (node (node (lf 9961593089371192508422) (lf 12482723894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 13356277955) (lf 17180360724) (lf 13356277955) (lf 13356277955)) (lf 1958125) (lf 3457387)) (node (node (lf 14966841503) (lf 126457662455886) (lf 14966841503) (lf 14966841503)) (node (lf 13758980293) (lf 1044925280483246116) (lf 13758980293) (lf 13758980293)) (lf 8389566549) (lf 8926396470)) (node (node (lf 12550791339) (lf 981902372954128470) (lf 12550791339) (lf 12550791339)) (lf 119311441649815) (lf 14020088513050675347516) (lf 117656670437462))) (node (node (node (lf 1089541) (lf 119858445107246) (lf 1089541) (lf 1089541)) (node (lf 31339772698647) (lf 738668406630514702) (lf 31339772698647) (lf 31339772698647)) (lf 6510288929) (lf 3440955)) (node (node (lf 139279) (lf 1035941170838618166) (lf 139279) (lf 139279)) (node (lf 14295867589) (lf 7305658333195195957270) (lf 14295867589) (lf 14295867589)) (lf 1941709) (lf 3424633)) (node (node (lf 99517413499043) (lf 136353804124246) (lf 99517413499043) (lf 99517413499043)) (node (lf 8781650092016033906830) (lf 855780690384879664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800679) (lf 13825531982)) (node (node (lf 129754184655018) (lf 139646433362016) (lf 129754184655018) (lf 129754184655018)) (lf 66526426865737) (lf 140203773386943) (lf 139646903238768))) (node (node (node (lf 335879) (lf 1144009971320225838) (lf 335879) (lf 335879)) (node (lf 101716906541208) (lf 1153030365788028942) (lf 101716906541208) (lf 101716906541208)) (lf 57731273252903) (lf 3424597)) (node (node (lf 1728659) (lf 119859250413626) (lf 1728659) (lf 1728659)) (node (lf 8486466157489772093574) (lf 1044925280483049504) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911055) (lf 3506559)) (node (node (lf 1035923583082487942) (lf 138553901154406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14430150867) (lf 1153040264211398712) (lf 14430150867) (lf 14430150867)) (lf 13872496543863466033208) (lf 1089648)) (node (node (lf 8781505959783715651750) (lf 140754334498910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1117012018962432152) (lf 3211529) (lf 1294448))) (node (node (node (lf 1646737) (lf 7896125296833490157620) (lf 1646737) (lf 1646737)) (node (lf 1423171021246464044) (lf 792723697592205332) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 136904835915977) (lf 3539291)) (node (node (lf 14563877015) (lf 1144016568389992506) (lf 14563877015) (lf 14563877015)) (node (lf 15638143177) (lf 127550328635424) (lf 15638143177) (lf 15638143177)) (lf 811059) (lf 11678048302)) (node (node (lf 15637749927) (lf 9298140910026889052236) (lf 15637749927) (lf 15637749927)) (lf 14295916741) (lf 9187586568371679461560) (lf 1117004866700378188)) (node (node (lf 1466419) (lf 90162369658892) (lf 1466419) (lf 1466419)) (lf 1745101) (lf 3227925) (lf 9297942734051098345516)))) (node (node (node (node (lf 1204357) (lf 1144008871808729132) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 140752387293196) (lf 101716973740197) (lf 101716973740197)) (lf 140202699612319) (lf 3211569)) (node (node (lf 113810124972175) (lf 14227767350) (lf 113810124972175) (lf 113810124972175)) (node (lf 14161600707) (lf 1044942872669356052) (lf 14161600707) (lf 14161600707)) (lf 1958091) (lf 3408241)) (node (node (lf 158336117121040) (lf 139651802185806) (lf 158336117121040) (lf 158336117121040)) (node (lf 6375989319) (lf 8560081975002093977638) (lf 6375989319) (lf 6375989319)) (lf 2040053) (lf 918836587491065914)) (node (node (lf 6862972516324592599178) (lf 9298140915524447191126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 135804116066455) (lf 14093884496544902529118) (lf 119855827910746))) (node (node (node (lf 565253) (lf 136351119769646) (lf 565253) (lf 565253)) (node (lf 93696104730989123407855638) (lf 882783596853854222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709669) (lf 3350935)) (node (node (lf 3288604689) (lf 1035945568885194806) (lf 3288604689) (lf 3288604689)) (node (lf 56630687948871) (lf 1153022669743390742) (lf 56630687948871) (lf 56630687948871)) (lf 15906480301) (lf 3375485)) (node (node (lf 12148088997) (lf 126458467762266) (lf 12148088997) (lf 12148088997)) (node (lf 7584096335) (lf 8560172052492199690288) (lf 7584096335) (lf 7584096335)) (lf 7986798647) (lf 14362386518)) (node (node (lf 34637904994343) (lf 17181925396) (lf 34637904994343) (lf 34637904994343)) (lf 12691900407449987498056) (lf 9445881521099197104318) (lf 11678236718))) (node (node (node (lf 598057) (lf 837768494254080052) (lf 598057) (lf 598057)) (node (lf 136351858360472) (lf 82465519747092) (lf 136351858360472) (lf 136351858360472)) (lf 128108608413863) (lf 3424599)) (node (node (lf 1243039680132456452) (lf 136351925076026) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 5973286983) (lf 999890383049900064) (lf 5973286983) (lf 5973286983)) (lf 16040714415) (lf 1294471)) (node (node (lf 3288670247) (lf 17046683760) (lf 3288670247) (lf 3288670247)) (node (lf 14698602707) (lf 140750776483900) (lf 14698602707) (lf 14698602707)) (lf 136905775456441) (lf 16912449541)) (node (node (lf 8781505959233624260750) (lf 2147647500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1558312547588464722) (lf 3326217) (lf 927853684028194892))) (node (node (node (lf 7379454317793767374980) (lf 9150503893848021368884) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 69823216705583) (lf 828759092217905172) (lf 69823216705583) (lf 69823216705583)) (lf 909421) (lf 3490145)) (node (node (lf 1532063) (lf 117661435084876) (lf 1532063) (lf 1532063)) (node (lf 6107521091) (lf 140750642249760) (lf 6107521091) (lf 6107521091)) (lf 2007251) (lf 12080701492)) (node (node (lf 12416589993) (lf 7896161339924160348238) (lf 12416589993) (lf 12416589993)) (lf 1761367) (lf 1040507) (lf 981897977390645326)) (node (node (lf 3959840787) (lf 107756703186956) (lf 3959840787) (lf 3959840787)) (lf 1826911) (lf 3162391) (lf 112161729380396)))) (node (node (node (node (lf 1335431) (lf 11677384750) (lf 1335431) (lf 1335431)) (node (lf 1098979476296319140) (lf 78069352267790) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 140202699514015) (lf 3408183)) (node (node (lf 6420178585566483398790) (lf 15435874358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97926090784102505085681668) (lf 140751984590868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1126030764565676202) (lf 3359091)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (node (lf 122609439695047) (lf 8191210143922015158310) (lf 122609439695047) (lf 122609439695047)) (lf 16980549813) (lf 102263507648570)) (node (node (lf 33538393350157) (lf 1144031961552781398) (lf 33538393350157) (lf 33538393350157)) (lf 9076770979996205891734) (lf 115457101795695841518534718) (lf 8926396512))) (node (node (node (lf 188423) (lf 918829987938271278) (lf 188423) (lf 188423)) (node (lf 66524279136309) (lf 1153011674090078222) (lf 66524279136309) (lf 66524279136309)) (lf 16443285669) (lf 3342661)) (node (node (lf 11812348046) (lf 7516979254) (lf 11812348046) (lf 11812348046)) (node (lf 127007486189767) (lf 8560262110191096102934) (lf 127007486189767) (lf 127007486189767)) (lf 7584211023) (lf 3473789)) (node (node (lf 56628003282983) (lf 139652607492186) (lf 56628003282983) (lf 56628003282983)) (node (lf 7584096273) (lf 8560262124484747264048) (lf 7584096273) (lf 7584096273)) (lf 16712130775) (lf 14630838362)) (node (node (lf 91277957943850287122169870) (lf 140754334122032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 136903762043081) (lf 17249059068) (lf 102265185501242))) (node (node (node (lf 1384583) (lf 117659824472116) (lf 1384583) (lf 1384583)) (node (lf 11585104751532957909034) (lf 91262015504404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1108013067185733798) (lf 3227993)) (node (node (lf 118208171548823) (lf 918836585008037946) (lf 118208171548823) (lf 118208171548823)) (node (lf 729161) (lf 882802288551657504) (lf 729161) (lf 729161)) (lf 958563) (lf 119857371717722)) (node (node (lf 3825541157) (lf 9150512914241415659596) (lf 3825541157) (lf 3825541157)) (node (lf 1744981) (lf 140753058463804) (lf 1744981) (lf 1744981)) (lf 136905641107641) (lf 17046683655)) (node (node (lf 62125695672361) (lf 107756703088652) (lf 62125695672361) (lf 62125695672361)) (lf 1794259) (lf 3293453) (lf 1144031963700510806))) (node (node (node (lf 11476787339) (lf 8043744285419708792884) (lf 11476787339) (lf 11476787339)) (node (lf 140200551866527) (lf 1044931877552914452) (lf 140200551866527) (lf 140200551866527)) (lf 909411) (lf 3424615)) (node (node (lf 1794235) (lf 13691125836) (lf 1794235) (lf 1794235)) (node (lf 14698520779) (lf 1044957166320730144) (lf 14698520779) (lf 14698520779)) (lf 2056403) (lf 98964972896308)) (node (node (lf 3154485291) (lf 8043744299713359953998) (lf 3154485291) (lf 3154485291)) (lf 48934106488855) (lf 2089211) (lf 1117005966212005966)) (node (node (lf 12550824099) (lf 140748494503948) (lf 12550824099) (lf 12550824099)) (lf 53332690001999) (lf 3293463) (lf 11543511084))))) (node (node (node (node (node (lf 548871) (lf 139649520484396) (lf 548871) (lf 548871)) (node (lf 33538661834773) (lf 1044931877552914444) (lf 33538661834773) (lf 33538661834773)) (lf 69825364451407) (lf 3326241)) (node (node (lf 9887797105876965343236) (lf 1135006070466150452) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 139650795946142) (lf 107756703416340) (lf 139650795946142) (lf 139650795946142)) (lf 811051) (lf 3309929)) (node (node (lf 14966579351) (lf 117661569302606) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 8560081973902582349860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8389599349) (lf 116557158711350)) (node (node (lf 12550774955) (lf 1144027563506270286) (lf 12550774955) (lf 12550774955)) (lf 122610110882003) (lf 14020088513050675347516) (lf 116557293158484))) (node (node (node (lf 1597587) (lf 113261375242286) (lf 1597587) (lf 1597587)) (node (lf 31339772796951) (lf 675618011578810382) (lf 31339772796951) (lf 31339772796951)) (lf 6510338137) (lf 3309881)) (node (node (lf 1140973581) (lf 963882476215304246) (lf 1140973581) (lf 1140973581)) (node (lf 14295802051) (lf 792716001010778134) (lf 14295802051) (lf 14295802051)) (lf 8389501005) (lf 3252619)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (node (lf 1071970524325265550) (lf 7231952435987167510576) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147495) (lf 13690830855)) (node (node (lf 96768634470564) (lf 1135026961187209306) (lf 96768634470564) (lf 96768634470564)) (lf 66526426882133) (lf 141304358887615) (lf 1117019159478976519))) (node (node (node (lf 1368199) (lf 9298140893534214635566) (lf 1368199) (lf 1368199)) (node (lf 1405189058262892584) (lf 972855590743670798) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 134156257886372) (lf 3260753)) (node (node (lf 12013723795) (lf 113262180548666) (lf 12013723795) (lf 12013723795)) (node (lf 7896134315035445444742) (lf 792723697592205344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 3408255)) (node (node (lf 783718705347707014) (lf 17046683744) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5839167571) (lf 1044936275599523896) (lf 5839167571) (lf 5839167571)) (lf 66527500640313) (lf 15436128358)) (node (node (lf 105015105872015) (lf 140754334302278) (lf 105015105872015) (lf 105015105872015)) (lf 977398781112287384) (lf 3514795) (lf 14631026778))) (node (node (node (lf 1646725) (lf 136351522422836) (lf 1646725) (lf 1646725)) (node (lf 68723570860085) (lf 122052099178516) (lf 68723570860085) (lf 68723570860085)) (lf 13282196222757367775272) (lf 3440987)) (node (node (lf 963857191877664902) (lf 9298140900131284402234) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15638012103) (lf 999900278654697504) (lf 15638012103) (lf 15638012103)) (lf 974931) (lf 918828890909671468)) (node (node (lf 11342766245) (lf 9298122895628379537484) (lf 11342766245) (lf 11342766245)) (node (lf 12544308434414017740820) (lf 1153043563685855302) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445854497302812360920) (lf 112159112298572)) (node (node (lf 97318457409680) (lf 792716001010696204) (lf 97318457409680) (lf 97318457409680)) (lf 16980336845) (lf 3260687) (lf 139648580960352)))) (node (node (node (node (lf 286739) (lf 9298113870836938735660) (lf 286739) (lf 286739)) (node (lf 33538661720085) (lf 140750239547404) (lf 33538661720085) (lf 33538661720085)) (lf 122610245099679) (lf 3359023)) (node (node (lf 81605370723237347941498886) (lf 102261024309302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 13624713411) (lf 1044939574134423572) (lf 13624713411) (lf 13624713411)) (lf 2056429) (lf 3539307)) (node (node (lf 122608365592727) (lf 13825343566) (lf 122608365592727) (lf 122608365592727)) (node (lf 15906480325) (lf 140748494700580) (lf 15906480325) (lf 15906480325)) (lf 8389566517) (lf 136347495350279)) (node (node (lf 11745452171) (lf 8486484176279750525014) (lf 11745452171) (lf 11745452171)) (lf 135804250415255) (lf 17249050869) (lf 117656804655190))) (node (node (node (lf 106501) (lf 11677728814) (lf 106501) (lf 106501)) (node (lf 34638307680279) (lf 747675606019473422) (lf 34638307680279) (lf 34638307680279)) (lf 1585320401457315872) (lf 3473723)) (node (node (lf 2214731789) (lf 113257214492726) (lf 2214731789) (lf 2214731789)) (node (lf 7822338331541218279556) (lf 6789194535126662774806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941677) (lf 3449251)) (node (node (lf 11611185315) (lf 138552827412566) (lf 11611185315) (lf 11611185315)) (node (lf 6510207053) (lf 140749300006960) (lf 6510207053) (lf 6510207053)) (lf 8523800663) (lf 14227767301)) (node (node (lf 129753983303844) (lf 1144050653250650224) (lf 129753983303844) (lf 129753983303844)) (lf 66526963769417) (lf 9445881521099734106334) (lf 139647037456496))) (node (node (node (lf 598023) (lf 12080037940) (lf 598023) (lf 598023)) (node (lf 136351858458792) (lf 1153040261392826382) (lf 136351858458792) (lf 136351858458792)) (lf 108203214782563847118798918) (lf 3490133)) (node (node (lf 1243022085866012676) (lf 12483035194) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1646665) (lf 792724797103849504) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 139653412798566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1153043562746331192) (lf 14698586323) (lf 14698586323)) (lf 141303956299993) (lf 1106032)) (node (node (lf 8781442908838841073806) (lf 78067473170444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1117012018828214424) (lf 3227913) (lf 16644292728))) (node (node (node (lf 1384601) (lf 918833286473154612) (lf 1384601) (lf 1384601)) (node (lf 1564735) (lf 1044925280483049492) (lf 1564735) (lf 1564735)) (lf 16712016073) (lf 3318163)) (node (node (lf 14564139161) (lf 1144016568390123578) (lf 14564139161) (lf 14564139161)) (node (lf 1663051) (lf 17180360736) (lf 1663051) (lf 1663051)) (lf 679987) (lf 918829990421299246)) (node (node (lf 11879653541) (lf 1135019264605683788) (lf 11879653541) (lf 11879653541)) (lf 14564368581) (lf 9445854497302006923448) (lf 1135019265209892940)) (node (node (lf 3691421747) (lf 91262015504396) (lf 3691421747) (lf 3691421747)) (lf 2072789) (lf 3277077) (lf 98967589650476)))) (node (node (node (node (lf 1335429) (lf 9372080991117006307372) (lf 1335429) (lf 1335429)) (node (lf 134702591025317) (lf 140753058463756) (lf 134702591025317) (lf 134702591025317)) (lf 140202699579599) (lf 3260721)) (node (node (lf 113811198713999) (lf 14362001462) (lf 113811198713999) (lf 113811198713999)) (node (lf 14161633475) (lf 140750642249748) (lf 14161633475) (lf 14161633475)) (lf 1958059) (lf 3441009)) (node (node (lf 158336117121040) (lf 117661971955796) (lf 158336117121040) (lf 158336117121040)) (node (lf 5302181903) (lf 1153018272770555942) (lf 5302181903) (lf 5302181903)) (lf 16712114389) (lf 927843786745823290)) (node (node (lf 1417261) (lf 9371927891819419615318) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 14093884496544902529086) (lf 119855693824090))) (node (node (node (lf 1351813) (lf 138550143057966) (lf 1351813) (lf 1351813)) (node (lf 93696104703966975552176150) (lf 1044913185855111182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16443580613) (lf 3547567)) (node (node (lf 270353) (lf 1135024762163740726) (lf 270353) (lf 270353)) (node (lf 98530627489893313900199942) (lf 140747555176470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 3391869)) (node (node (lf 12148121765) (lf 14630649946) (lf 12148121765) (lf 12148121765)) (node (lf 7583932489) (lf 1153029268558086192) (lf 7583932489) (lf 7583932489)) (lf 7986667575) (lf 14362402902)) (node (node (lf 26941189316623) (lf 17181925408) (lf 26941189316623) (lf 26941189316623)) (lf 12691900407449987481672) (lf 9408965512754617893054) (lf 12080889908))) (node (node (node (lf 9740205152083120275460) (lf 112162266251316) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 1116994424494424216) (lf 792716001010696212) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 135805189808295) (lf 3490135)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (node (lf 7047028807) (lf 1044926379994693664) (lf 7047028807) (lf 7047028807)) (lf 7584161841) (lf 112160790323276)) (node (node (lf 3825541159) (lf 138555109113976) (lf 3825541159) (lf 3825541159)) (node (lf 14430134467) (lf 1044953867785797692) (lf 14430134467) (lf 14430134467)) (lf 136905775325369) (lf 16912523388)) (node (node (lf 1450033) (lf 96760244633612) (lf 1450033) (lf 1450033)) (lf 1558312547588464714) (lf 3195149) (lf 116558836662356))) (node (node (node (lf 1138699) (lf 9298077846437966217268) (lf 1138699) (lf 1138699)) (node (lf 69823216672815) (lf 96761050169364) (lf 69823216672815) (lf 69823216672815)) (lf 893027) (lf 3514795)) (node (node (lf 1794207) (lf 119860458373196) (lf 1794207) (lf 1794207)) (node (lf 6107521035) (lf 1044943972181000224) (lf 6107521035) (lf 6107521035)) (lf 2007219) (lf 918833288956182580)) (node (node (lf 15637815465) (lf 8486457150283939741774) (lf 15637815465) (lf 15637815465)) (lf 48934106587207) (lf 1007707) (lf 113258623926350)) (node (node (lf 12550840499) (lf 127550328406028) (lf 12550840499) (lf 12550840499)) (lf 53332690034775) (lf 3211543) (lf 113261241024556)))) (node (node (node (node (lf 1204363) (lf 95663954509870) (lf 1204363) (lf 1204363)) (node (lf 134152566751396) (lf 882783596853755918) (lf 134152566751396) (lf 134152566751396)) (lf 1144036915530088654) (lf 3424567)) (node (node (lf 7600770206283894702214) (lf 917558) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11953832472922519257092) (lf 1044957166320730132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941613) (lf 3391859)) (node (node (lf 11476967587) (lf 14227996756) (lf 11476967587) (lf 11476967587)) (node (lf 122609439694991) (lf 1153030367398641702) (lf 122609439694991) (lf 122609439694991)) (lf 2007253) (lf 102263507779642)) (node (node (lf 33538124849165) (lf 1144031961552912470) (lf 33538124849165) (lf 33538124849165)) (lf 9076798002144061472918) (lf 141304358953199) (lf 136348368306272))) (node (node (node (lf 319495) (lf 7822347324439237607470) (lf 319495) (lf 319495)) (node (lf 66524279136297) (lf 1153012773601722382) (lf 66524279136297) (lf 66524279136297)) (lf 134156258181316) (lf 3162439)) (node (node (lf 1204243) (lf 138546787385398) (lf 1204243) (lf 1204243)) (node (lf 118211393151171) (lf 1153040261929697302) (lf 118211393151171) (lf 118211393151171)) (lf 7584210991) (lf 3506557)) (node (node (lf 56628540153895) (lf 15435874400) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644405983100600336) (lf 1153040263674527792) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 17114783975) (lf 786437)) (node (node (lf 97318524510351) (lf 882806688678707256) (lf 97318524510351) (lf 97318524510351)) (lf 136903762043033) (lf 17249059064) (lf 13691502668))) (node (node (node (lf 1646727) (lf 119858847760436) (lf 1646727) (lf 1646727)) (node (lf 12819325107) (lf 96760244731924) (lf 12819325107) (lf 12819325107)) (lf 1108016365720617126) (lf 3277145)) (node (node (lf 118208171532435) (lf 927843784262795322) (lf 118208171532435) (lf 118208171532435)) (node (lf 860233) (lf 1044931877552914464) (lf 860233) (lf 860233)) (lf 958547) (lf 10604290144)) (node (node (lf 7046766629) (lf 954875277631717452) (lf 7046766629) (lf 7046766629)) (node (lf 48933972369429) (lf 8191327250706466537534) (lf 48933972369429) (lf 48933972369429)) (lf 141303956185305) (lf 17046757502)) (node (node (lf 62125695672337) (lf 118753161543692) (lf 62125695672337) (lf 62125695672337)) (lf 1794251) (lf 3326221) (lf 119857371414618))) (node (node (node (lf 13624270987) (lf 963869282746941492) (lf 13624270987) (lf 13624270987)) (node (lf 140200551768223) (lf 140749299908628) (lf 140200551768223) (lf 140200551768223)) (lf 1007727) (lf 3457383)) (node (node (lf 14698373279) (lf 136353133035596) (lf 14698373279) (lf 14698373279)) (node (lf 13758980235) (lf 140752387293216) (lf 13758980235) (lf 13758980235)) (lf 2056371) (lf 1116991671687872519)) (node (node (lf 3959791659) (lf 963883576398102606) (lf 3959791659) (lf 3959791659)) (lf 52232641372183) (lf 2056411) (lf 1135020364855738446)) (node (node (lf 837768498751226002) (lf 1044926379994693644) (lf 837768498751226002) (lf 837768498751226002)) (lf 69825498701911) (lf 3178785) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p19752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc1ea43d98aee0f62601c0451845198e25a866297c7134c60146b78afa1ada5e0c16717812f0e0238bc2844301241104bd389aa2f4a5d7c4c717c52a062c08a8096f701245d742e782da0b9a0a3c047028d052602381488297011c0a5414f808e053a165c04905950b2602482c8858f012416342cd80920b322d9c57d0b6516c62be85b08b6b15f42da45af8afa16ba2dbc57d0b6d0536023814c8143010c05040e3808a038a072c04501c903a602280e881cf011407340a38086028a04ec0430139027e021809e81c301140704139806e04e2157c039055d098e2c0826293fb15cc5bd45918af616424d5c573135506660ce819913f901f604e807d187b01fc24e4c3b80ae033c2f585cc9873254c41b81d9100930de16582950a0530d60c981910a0630ce1ab8359005530c6577842d16b130be2608450935715dc2ba89aa8ad714f428b83b90ad515c61a683728adf15bc2798570985b03bc1264c2b8a2e0db42814c2985f20ca2613c5170782159a2c6c5730b19309621884c50a6a050422844e98ae613a22c3c5730b0d30660c381aa982f14e45f5460d8d3618325e2cb0f151a08345a44b7785e62dc228cc0370a322e122c4c5730b1126760c08b76932f0d2c20283d489d3161c5e284e88c5310142ca458d8b1a18a24c6c1ff0a05261e2bc818104e2096a358c037170918be309862e8c930ee41cb45e180761ac42f0808c8b9f1a9c2e780568c0f192408a86350c0d1ae608b8c19076917d635885f48d3f1ae434f84f0930b26143f982670fdd2616134826b10a517462e880568d67045460b85f88bd71acc2f549838c0604624c0c0c101b525fe4bf83f707f20fec4c0497f92fe261c201899c92ff1014203897e8813260c204898c87fb265c1fe898492fb0ffc200897c984703b40704c218d92187e357861e8d431abc35084f08cbb1a9c32e4c1f8bfe307635885e09837045460cc65d182f1a9c3014c15982a235a2ebc6b30bad305613988a28ba3174406886910bdd2eee1db80571776197a609cb710a1a11e42c24beb8afa134c5f54c018afa14fc26585b0979715e413986748d8730042d846558d5e1952318c6370c6119fe34d867e8b2f15e41398bca89d31b0c31485750b2e13a412d4c1197161ad2607c34b07ee0f4a606c07303d5302e29684c10b29302615a844e980f1814602cbbb00ad188e30186a70c45189e33786269807160413d85b48b9312ec2e44c0189f6098a5ffc4bb0b291a36346848a8d6f15042d745c58b8a1ada5edc57705e2129c5ed4be581360ca22e4c5770cca17245f24bfd8b02063413d84d304c613ec2db4bfb896a06b2331c1870359172633185950b92136c35a858497f31b143314be58aee0f5c1ea848117c9166e2ba859a8ceb14c42cc46658ae61b0c36385c90b8a1ad43328bf88b8f171c33a4bbd80ae2ef41234bf987ae0f5423c84df0b090f261d28382878b0f1403883c8873f0d441a9802a83cf160413e85b683cb079c03581e487330e7c27c839897ef13242ba853104ee165a5fac305060200aa5f9c5750b0a2f445f8c5750a5a13042cb44538862114a5f7c4cd058a150c22f4bed85f22f7a5f5c27b0b612fa60b68167088119ae2e3866a9707101c2ba8be90b0a1ad42e486630d862e0a5f4c40705e6131c2ba84db09be16545c483d285ff1ae433242fb85fe0bec0154be78b2a2e265c48664852f140c0418297019a00aa5f2c4e70b292f8e29784090b292f8626c86938d6e1ae434a460f894a2f3c26c860f0d8a1a4a5efc4b517592f76178857517b71b1c2e286650d86172435a858509be0f4a5ecc4bb17af15d42cb4bd58a3612ac2204bd38136063413c81d097a32f14361467d8d5e19f25e7c17d03b206ea128c25109152f3624586690d361a325e5c1f304b52f260c081f304b916562ba8594978f198c5e2c6c50d69184e34d86129787051c267814a9783011c0a384cf17312efe1228057177b18945ddc6910ba1088614682c88433086427b822082d3011c0b481c1028d2ee62f586b30c012d160578112950307dc1314203840608141038b4484072a241018a8087c30f8456c816515bd0f860b0816315d10dae066836b07c20d6a5dbc2dd05be2be2173c45505ce2e825dac52104352ece024829305f20b1a5d8c2df05b22bca5d7c31d05260b1a5d6c581030e12725d5c4cd05f21272562cac515ae054c5664ac582b2057c5624ba982aa058c56b4ba1808e2e82563c16302be2b1a5d3c04702d601d25d2c28109a60a125d1c183096a0bf424e4ba1829600a41654b9f89ae2c02533ca6b0b52299a5cec57d0a7e140a5cdc25500e211ca5cbc047172d2e660b38047023a052a5cbc14b002e01d231fc6b10c7d16362e486b50b192e560c381ae972715ec255851b0b2118b6316858d0d6a1724314869d04b6121c278462d88ee11ec278825b0d421abc3164b9180d20f1a5c7c347074a0e025c6c4d506592e2e3628628971317143634b87857e00aa5c2c1f7043d17962fc86a70bc92e0e2ba84c705e6165427383d297032dbc3384b7f854a00aa5bec2ad088d2dee28784a904d6161a5bcc6c70c571ae43154b7783e2096a5bac2eb08e52dce2ba86630cca17242e286b50d8e161423a85948d1308f42a642518d721a22127c25100de093a5b8c57706920f4a5b7c6c50d852db6034806f03d5) (ReplayFast.packedGroup 6 0x3ac2ae85571ab30394063c0c9018e140a6a3c2f909aa351a6abc48d092a0c42303c0b70c0e0cfa6aac2431aa7189c2f8405581d605ac129405180aa014460d83b09a7b0bb469e432b8a42111a192c3250655354626585b69a9f10b45b445df8c6a177a6a6c4731a9701bc1e64cf980d20f320a1c06f19f1003e06c800f028530a62688c289a93134c13f85b49a8f12d46714be189422f826a2c42b1681350e03981e89a8319fc3454d378196140a69ac0c101a117760608d348253059c0a3405380a6015409486090be2177406780090109002e029800b001e34da69fc38d01c934f62b284729a770dd41e34d398bb2021269bc08519f6034269ac6991a6717dc698c5eb01a134be00480869a5b11ac36245e380f2178a683c0cf1a0e036a695c1fb005534a603c808e8bc702342f185d7010d349e5eb8d2596f2096a5c3cc331a1e0e5c06f8b8697c32f842c24d0597ea3412095c11b0255348e4c288691a43201413288d69a3f10146514d1d86b6140a68dc52907520fdc1c04d198a460e7c1b94d1788ea2f5a68ac3f71675344e2ea86a88c5b07cc3164b33816e02b4518466f85ba0b6459944698b9a19bc2344d1188ea1612687cc330735343603482548d8b0b8c3624cab8b0206346554d0b868e0d92684c0cf1a0f17ac2fb4d05899a1272681c3eb126d34060f78cc499ff06345404cfd82be301262dc50d18b533ee2ed85ee99f301a40f44cb784f632da67bc6cd0d7e166c2cc847509b6161267ac2810b6133ce259859099e3148c2814cef899a150c162845899db099c34d4ceb8a1a1622674c51d0b21339e1f7891e99cb149c3504ce383061272670c0af01112026253880899bf0d241ea4cdd89a609ec2db4cdb826e087a61ac1f7186a2a0266cc4df1895335e2c28bd10b31327617c84cd19393356290843e991714546454cd3890a0f4a668c5390b65333e2548584935f14c429589ae999b04dc10c4ccb874e0e0a664c4a718b9331e09b8440901312a44044cc5886214d435046658cca1662661c52306e50c3e187849c980f301c0894cc18a5631a21e4c347079132fe2838c4a997b126c0d64cbb81da039a65cc2f9084132de269818d0d490a5e2d385a3052e2eb265ac523043532ce0fb821a996317ac2e54caf826e32b625784469957135424e4b818a5e0e942cc8b81085d32a60c38262994f07dc2814ca58c7a19343508365040a1532651c5250a0e2dca650c6c70b8a161264fc19103260e7a648c3491921322e29d8c8a993b0b1419142ad88d60ab264dc291055d326629f84cb0b5d2dce5b983d308f212042c28bd10b29325e28886a09923143462c8b7307a61b1c6484c958ce619c42e28b6f0b0a11d42ca4c9396de0f4c648c4810b29323e2b3845907460ac41c04c8d88c20ac422c4c8b88d62fa2642c66b07a92fa622c845d091a133c5f48c85028d32265e88586990f048409c464f8c9e1afa642c11d0881320e14682c69903132c29f82e505da116263fc0e1073931f60b6814698f70bfc1e94c798a1a312a63bc29d0c6a015a353c6a70a9231d633c86a8855312b4154843e98e71a7c3634c5589563152638c07b013931be2e286aa98db031407580e098d719343334c698a0e0eac62c86ab0a99319e0ba824c98cb07440e9818b0295318e1c086550ccd186630c85cc98c3063413142ad895a0ab2604cc090d5d317e36382ff0d5d31765e3858698b712a42c34c5985fe17143564c578a3e10fa62ac51b087d027e03d809e98a7134c628c5390b5d313e178868e989b134c35b4c4b894e1612624c4ad0a3e0ab6156843e988f141c622c4a7185e310e5e38584896312c42c84c4189a21ada61fc3a916d130be1a58c2385e20f4a609c5130ad1303e17983d298130d8c5eec63d0ccd2f3e28483ab0a912f261cc839706b203825b8c3a90a91267629c899789a216ba4c0c65507010c9624a83248d8b0a3416546c3874e1522357c2f116e118b62b9862c80fb010c03e46ad8ae6304a307c1d90c1d1a9e2998c088d4b15f436146a389422f7234ec431185d1a6e2bc899c8d3300f44c046918aea265a347c577181d1a1625f8bce8d0712d40d7467584e22f221c3c5750ce90dae1c3836a819f00c4067444f8862113a095c033025504a60198128853f00d414f429d806a0a72150c035054102160178084810f00bc0434089805e022206dc03d01b5036601e80d8811700ec045408f8076023a046c03b0119024601d8090828700fc0a140d580620352151c0350545034e01880d281a300c406842b980820ae215bc041056d0aee02082ba8b3315d42cc4451886211422eac6c50ba919e636286788ca31b14328463b8d2218ea2edc6910bb519de34886848c2f1a4430b45e78d22179a323c6910c8d190634886408c731a9c34146378d4e18e2305c6a70c1517e635385f88bdb1a9c2f646218c6e188232bc6770cad193e33b864e8d1b1a6c34646878d361a62326c6af0d59186e357861a8c7b1abc32646358c6a18f2330c6350cc1190e31a86428cdf19bc34346198cde1862304c66f0c1113c635284f08d171a8c27845d58d3a13c2245c68f0915174e345848a80af175402b45cd8ba6015a2e5c5cd00ad170e2e580568023170c008425b8af2096a12ec57904b916162b985848b1715cc2c5459d8aea16721ebc57707ad0f4e2bb83d287ab)) (q (ReplayFast.packedGroup 6 0x106c6a842338d3e18741194d9f9b3e0aba6d6c51f0889177e059830b0546177c0444dab807a173a6d4ccd5027130f6039806d03d5072628a8440831f063c0e48c3c9b4f042c04f405389aa0c9a003c0350c6e173c003829c8017002c02945e18bfe00242f046178c2e18126d2c083010212726d1c1f9005504a608e8128994f16046534cf989a609fc2d844e383f207ec5fa41d380da33e20e5c1d3092e072a0dec4bf0379122e27284e309151b3e367859a8d4f14cc1d386a69a6703046994bb3864a1b146c88bb3099a0ca269bc2af1b220a3c1914b91858e2e4416540cd819a34da6d0c0791b412df62568b7c9b43029c0434d9f895a11026cec28b1b11366e17280749a77071c6384d318ab2153c06341b186ba34ea0d3c1a7092606c268cc2ed079d006e00f801b002a009468c465b86ea0f121d9c3b31a62196a6ccc56504a9365e077825482d705ac09c4d958a2a031a6c9cd81019d364614682e3055d363e17483c69b1b02cc18580869b17150420b8a3e9b130b4c15b424582ca036412285fd8c4e17f2699cd330b95361e03c80a70119361606080d11b0317ac30081129ab70b941634d538c02046269fc0c10e41331e26885b4989b005400d8074803304840ff40138026006403a4217842e08542814a53820e294a620cd5301a9308601e8c0681c7031c0714ba1851a1b141638b91899a116a529c38b1975294618c808c837306e40454a4d82ce36022e8c0310ba1292e0848c70947f13442db4a3d84fe051a515c41719b9289620b8c40838b2e4c1f941bf837e071424e47b1820e039a071c0ed0716038a2e6c5cd0c4e090a3d3c6b301b11e260628c028ec701b45c8415380420272095c15302551d4e1a683b90a2e0dca000c641180a000415b4721822a2ee4068470f85c60c8464146ff806a301235cc339066a1d8a31cc04300b207540f44633919e09cc44d4625861602cc04445ed8416033a2e5c0c101b115be01b81ae88af30142a38625048d11562f68632887b172c2f580d4886f17ec06d440980e201cc12b43cb814e30121c8c0950651034e2d485be81930fdc1a583d480ab164c4bf8408809f12ec2928bd6809714846634005807a28ac4d98041007e293451f804b08aa115c06480050ace15a41c68d5a800b26cc01f8a3f0082293402584570192031c002814f149d0016002803f147e015452289b30082293402584570192031c22a8a530892013c026854708ce19dc32f843701a60392173cd8102d712bc21f404b807e28fc0208a4d1366012c0a58025024a03241c88ba101c9032628f80c8829f03b469f404b807e28fc5cc8a3d00822934039806f0096293c1c682cb004e0392025c03f147e05ac522816d14a600141d185470ade1bfc1068a24800b032401f8a3f0082293406b89b30a4600141738393071a0e4452781ed024a07dc025814b029e05b40b58c4d14a629142a3870f0e421ec43d3853104e608e46108bf08097010452680c905ce148c1c6804b14710b9e01f8a3f0082293417383cb01d603b45d08a45149e11542a38a5287970f2c0648523007e28fc0208a4d136618e2173c0050ea5034e064835d009e03b451c8a4f085a0eda002c3cb0192148c100835d007e28fc0208a4d000a26cc2a28a2501a617cc330843705ce18e407580ed0add10de064835d008229340278375071a0ecc52743cb8082293417282e300e203242918373069a0d4c07240c98192010452683cb071a293c51286b9149614542908437087a294a35cca25008229341e5838d149e0e4c528837506c2109c003804f07620a8431d865e87970f2c5278041149a00fc51f82e714a6032451285150a4210f6064803f147e015452285470f121bfc1b0820d149610f451e43cb8082293406480ed05ca14541e540c9807e28fc0208a4d13660324076838d05ca18e60728027018e115c16540c9819228e21cac30306510e461c883950a050326527803f147e010452689b301920e441ca8503024a012c0a5816d02d6294c2b38a450a8e1d4a025c041149a0dd4527842d007e28fc002804b08aa360c52986390a8e291402a8201144a045c30085eb019d18e6025804f0d710326527803f147e01045268d850892115422b8d8314a626cc216803f147e012c027804d019229142a381170c0618e423340c981d6015407281fb0192140a6c2c03f147e010452686c517320b9c2224ba180e201bc5d04d8388aa115c2b34d81823a04e268dc34b1a3535fe0fe819104c531f622f8c7d08b135f62238173087d20ee19c8335107535ee25682a5088d35e62988bd699e7144c6794cf18a860d346784d778d521532664c52f06962dca617ccc9185d35d62c28bc7181d35ce268841d03cd31be2c28c6f0a9135c61628cef1ada0e8422f8c0302da00940a34d6f881a16da353c4bd0862118c35346798cf21ad26b6c2c50a860e5a314c52f0c51260e2e789829a5706140c48d2a9ad718c43678bd696fb147c5be46158162078404285d70c290d7e30d864d0d42084c1af854c8d2f152c32686968d171a343454d6999360abc14683969acf19ac35f858a9acb05fc12d41a9826e12bc0d44d6396de2f5a6b0c4bb07f61a8c2ca421b83f6086a6afc50f04ce161a663c4af198d30d62c08c348d0314342c24621984a050434086210471154e2ad85530a05357605481129ab7) (q (ReplayFast.packedGroup 6 0x60c0d444f182fe09a471e8c1104b504464e48533119e226c278894704e607cc2958509163a250402789c302212c762a285be8d5b2f2c36486a108fa38aa304c543058a35b43c483a08a6724cc1f586ac89e3226c46781f309e20fd46a8893f0f9214cc4948e0b01ee20bc499894102821824711453389e20fd46a8893f0862226c0f985791a26118c4a044f191361f24299893309e210546b78daf105e24fc4a082710282118c5b08b1d0d4f05b40a645b5828237ba299c3490f92226c0f98533180224fc30486531a2e16cc2da854109a21a9a68bc89b0a56106c20e89291c12242a299c7c9113607cc2bc89410a66354449f84310c12118c33d8d13184a24a4705882e8a67226c0f985790b42106c20e85a5125214cc48544f18af215141ae83c509e224a2356c7c901ea251435689470a8a16ec44d852b0a12233c0f982731386345c49983491995345e07b87c8999715cc34f86a10d8e1aec68b46ad8d5a2d7e46789c981ea1f22356ce4d12520d1c4a28573113614242a281f30d5a0fd471b8d5109f624fc66286bb1c7a16243fe826719b62182356c9c91266226c0f98e4d12520d1c4a285730a122d7c29f893f198a199c35d86ac96bf151472687c91c6e107471c45339bea14cc33349c9913607cc7268929068e15141ae83c5128a15cc28484f107ea354449f8cc51c7d13c644d81f3074e0d1c29585090f9210544e48b5f09e2175432b86a9199608ac2a64e4d8a8a150471b841b0f91392e2928bfe8a3b147461a4e2b8aee16543648e2b0d8d344e28483471a25381e1a38e069c0b175432586a91c0939260ec84d897bb1a8433383d286cb0d945ee83d29c8f026c26a8be509360742345c575086213043454c8d87d624ca299c3470a123234299893e9c8b16c42d984d1084126064c086c89c87125c0d64d179a2e16123edc4050fb539066218b769c73151471c86a6991b14a41d383470caa19341c08c8d0d8538fe35d8c4b07d223e271ec26918b51a6e133869a9c772f1c66f46a78a122504494893f0d4e242a71cc5c11801388e33d8dee890f0484281440d81ee10345d28e2284a318ac24382509c6f17042d94e35806e087a6b7c4d31add38ce2088a3e9adf15046b74e31858a150c2668c7c97cf2f9c3574e2f8cd61aba716c40716ed38ae35082ff19a538a62028c909ac7358c35a4db19712303a088cdc10d8d0286088807b01411a6e6d8869a9c4f2d645a98361151910362a0840d0b65350e0368d42974715f42698ba29c4b03d42104e23881a1ada0f3c5410836079a710c1f71c2d387e17c83109a1303046844e1d84fe386e20e8a3e9c130e9c7044e19858631f270bc27b18c1385626584589a2714a468986c299c712cc6714e0b8a82134c7054e13883a3542705c41b1c1519b61a4866c9bab00e401b844686af329c1ab8dd501f604c46194e118a820e5a707c3f916ed38362698e0b84fe16da704c2b50701130e21884c305e61a32672c43119c9381e1d38e058d8637ee6fd8362850f03d41434e0388d633ba700c3470a65121e24384ed04b537fe230823b0ad936e628a8db89bfb13541944dfb88c20a6c21f4df98a7611626fbc4f709f615b26fac40316ed37ce023804908bd18b6295862c9be305043424149823a05226f7c4b908c6149c2284ded811a307e60f81149bd712b421f4d099a1203626f4cbb902290d9e018803506cd379e23185270a95263625684428a6710c42994027804e00a44c64de586062f926f1c0930179378601482a51b711b0e28486c29b8714246e146098a1218226efc4d506061272361c5290d8537365b68dcc8cdb19b46e745338a661a82304c4310a4e3702008c60900213776265853f08b519b62bc86670cda1a84318848704b90d7e284835e9bb70ba41574dd98922126c0d74dd5865637542204dd785223752665c5291995375617582ae9ba7009c0804dd1819a040266dc52119b531d60a08c749a1b01ac6864b7f8a422dfa119c4310a6a05041194dcf86920bc41ec4dcd82ea09526e5c46b1b9314ec22d4b7f895a10fc5bf84409b8f09e467f4dc58a2a11ac64582e388821114171828d095a0aba6e1c529074e1532161c049058600aa6becd7d08e610fa63ac5270972118c2288c750a9537062bb83490d3d36fe12a821c9b7b02ec0f54b7f82622dfa6dcc4471afa04e25f2c4d517c931ee314834b080a31ec3634db788c2136204ac0950649357e2418bd6852b00a414a8db88d2f1a5c26c4c8999122f5a676cd5f182233b26b2c1f104ca35925c3c419170d126624c8db69b6b12846da463980ba18e2000c04100012e061ff8b80986f012461b4d6b8a6235aa2efc2d90bbd34f60bc8d3c9a9b0bb46a646218a6a1882604c3491811183e25f860e9b7707cc6dd4db9899636e26bcc4bb1af129460568a5097430b8c5d045e3814e178a6d7c53f1b5d28ae2a08a2a9a53029c6944b3381722cca404c4a110110ab628a82ac8d3b14b434e46758af219d21b5c29106d5001601d80049aa314fc6a84caf8a4232ba641c2e319052f0608e8bc084430b8c1104d6b84e635ac2cb4dbb82fe09cc12d4db98a7e31f26dbc0cd010604026dacca11af1368e0fd8da285f703e417d4db3826e1a0a6d8c6310d8216226bdc521026e1a0c6bd8189030a00ac0fd821e9a4f0f5c5c4859c88f711d423d8d269b5f) (ReplayFast.packedGroup 6 0xf64284835d0a5615140f98579199604441e2823912a6170420789cb129a1a7c09a86ab0b7508e629583f107d608e424287af0cce1a3c33989368473142429581f30af21a7c30e86530d560fdc4e18238826b14844c5853f0996142429581f30af21a7c2ea8d130ca6192c23083631c2a116c14d82b1088a0e04098813507ea354451e87d099970f64495892f02220ce41f888f498ab0eac3364be985fe1a3a5c6c041007a0e125b0c63d0c9a18b24c5c3d90a120d74027852b0a8a07cc2bc8931068e0e9c1e285bf13961a8434f85d50d761aac3258dc306c608f414d886b195e14844038b611c7a12ac4ad4987895637524b8c065006e018c12a8218881b18ac33a43d987b225c412c840d0a8a0fac2e0497b81362e324b8c04f0fa603dc1ec47ad8f5e199a23bc3f111ed0f661ec8477126e151408887ad0b822894445c33512111eb61ec84770f591ebe255851b0756142431e864d13151eb61f88673867223da30ec5790a120eac35085d50d76192c354858906c62f3c49d823f8536118462a42398a5614241a483ab03e615e46e085d50c3a19cc355864b047208fa23bc5090a560d242bc81f308ee160c2a285890d76272466283f5022217041fc8a25193224322c4c5850b12312c66784a104ce1d3c3a68865100235ec47e4477822214ac28483490a8a07cc2bc87ad12a61f442e0841b1c16326441b847712991eb6295850903e615e41f8851b09561eb4218897b0f5d222619c88648f5f0d746b188fb067225223d6c3ab069214246e08be888ef118c58e43d9809e24f44b8835d009e0d2408883f30f5a11dc242895b0d021ad45fc83d88f5b15e40f9852b009e0eac1a485091b82175435586b50a9a08f43d78681199e12843d647af895a1eba40ac1f3130d1ebe1a48509009e14ac0f985791b821754355864b0a9215341b18461047a0a6c66a888a8f5b1ebc3d688891af620525f4c5d50d56192c4c5cdfb179d25c6027893d02220eac284804f0a5607cc2bc83f10a3612ac4b8897b88c22f3c5f486aa92e30d241ae843f05360d8c32585d50862358c4a4833912e125860608d0686ab060412d425d8a86357a027c35504e609745e5804f0c2f25041fd89368aff246c1fd8918872f24241fd890a86ab0fac139852b04ba013c0f989610a120d541cb8ccb126d0e5e1aa825d12f50d561aa89610a1209cc295825d17ae11d40f9861686ab09cc295825d17ae131c4898bf1129a25841ae84b70a8a15fc1cb835492f72f2c4a283fb12752586139825d009e25842958bd708ea2f2c0f9897b126e0fec4c58c5f87da246a4c5c3fb128a393447c497b87ca185c49149618a0e254a3f6c4b30b7e33a212ec25d0d13164c71144838b7e2e4a12ec6c70b8a09cc29581f304ba141c71f84830d121fe46658c4b0ff60fa43fa46898a0e39341f687f48907120c12e86890a0e1b1c2e286c90c9a09cc29581f30a4212bc0258dd508c215244b087ed1c9a332c3998d7b11e5258628383e9189623e41d588f28fdb14842578dd50e7a312c6bd88f68d13120c12e8e3704ce141c36385c504e614ac0f9885b1996312c42f83e910ad120e12e8e3704ce141c139852b03e6120c11d8ccd1c9a0fb442b44838a0e1b1c2e286c90c9a152c230804b1892312c42b425d928a09cc0f9852b0d8e09741fd862b0905097649d825d07ca04444c5425d84ba24ec13986c70c560f9434481970fd91a26364864d12f6248a2ddc52b125e1a24434457f8a8a164c2dd892f18be248a12ec93b07d207cc13986c90d8e18ac32683e50afe05fc12e457f8afe25ec4078961030612bc6ef497b8a560eac5e784610a1214ac2a68805047a012c434496192c20cbc4bd423f86ce14ac2a4823f0a99185e6a08584847f151c21780b705be08fa095c617022500460198011025508e601f803d047139366258d418d6a2dbc5c58d409c7f09a471b4db1883235b211fc23f180d35be2bc817f094a1a32356c1f30af20fec1a486ac8d130ea43444ce38af6338a62fc66d07561424295854503e615e41ba83ff068e0f146b78bca8b3b317c2ce4d278b2e101c6d8448384ba120c2448d268fdb07cc12e867502fe1fb271cc4b319d10e5e16283969c6f14ac283847a9c130fec6114e0787de216a6afc2c5074121e62638878991305fc6af4597898e101c2ce447b83e609cc23d85870b2e32226afc4bb1ad5068e0d181a5093935066af825c963b10c46a08c248cdb044444d462d8a12381a088c62d02222e4a316ce091c6e251a088c62d022219b458e4e378c5a0444336c27d0f9118b671b89330c5a044446781f30a5609bc28483f10cda23e271bc3eb0c5b1f244a288cf0e8a1d04088826f0a120d7407b8933069218b4133826910c21ff46bd83f29c472c745c94e09822214247048944991311ec6444ccb8692332a2cbc6b509062e2c2cb4e0984de14cc4a04e0588c6183e0a0860e9beb06042c64ce389aa338a6b1c5430c1116362c6825a9997332c23b847d1ac616126b7c6c913961a8268bc1f309e10b0e161845e99a72724608c4a10b092fa617f834907b212146e04b61874e14247024609887e36445f4440b82fe35aa1aac355081618224e4c6bb0d6a1a845fc8cd2938714ac1d38dc304560e0a207c43113850e5e2a1840f06aa0e841cb845901ba34624e1c4631a2514ce25d8db48353)))) (q (q (ReplayFast.packedGroup 6 0x1db436cc33912a10d3e1f686d7006e00e41a787670a36147c22387a1092212bc3ce85070dd2333c35a8b6f0662392c3bb83f517ca1b7a1a7c6d70a4a1b641f680370072146c28f8447095e0d3c3b786e70ed2141c66786bb0d6a19345b78549084e392a1a7c34f06721ea21a7c5250072141c65f86bb0d6a19345fc854916e20e8c1b98345069e0d34704878a8db300dc01c84611b591b5e660875b0dae399436c8e1d0da51b66031803900ce13cc57146d79cca1b5c3cf877d066a254236bc3ef0eae1b5c1a683e5006e1b643bb87730eea0fdc6238b7d0ec11b6636b84f907ca1b641fa8e0d0dba1b7a36cc3ef0eae1b5c1a683e5006e1b643c68793188e2df43b346d987de1d5c1f2851f0dae0d1401c8507006e111c24f8d75066a1e5a36bc51f1cca018c01c806706e60f3470586d90dbe0cbc1f686d69ccb14e43698e1d0e5639f43a04dfb8942162a571c4f90a820f341b94ac99592083c5714cc199821d6c6fd86d28dbb0fe436e4dfb8a7233e470e8e0d1bf616e41fa8cff1cca1cac73ec3350e9939963c987770f3a1e8428684a11c8133063a88cc119fe1c4408887009983330467fc06700c60194030873099831d6c13d8cff17fa03f41fa8e6f1cca1c0439d86f319821d42737c51b0ead2e5e5cb81cc97e712a4737452798aa149a4c3c4a117e5146e28d89868797060c259856e83c300bc01d83ca836f06dc0f04e7b841a2a2a58ec5351639330611e8cc0853b003414e40098bae17ac00480869cf302d408c4e7785a6301273ac2d7180937a66f480d48bcb17942e54e71817639c26d3c0bb1b4d39ce732891a92fb09a42c3405592fa0152735c5f51cd50ec61d88c55076939c60e18a4a98770dd434c440f814e103a349c0c1187504ae05a812b03c118be26c86930c5d39be0bf858c811702a4736808a8c2b01e430a4e6d983a39ae2ff811281a303444aa4e69821a075271ac3ef0b7925660c889588c4702d431140d19072076440340098012034261ac5211c6a30d2733c4a11705399633689429cc712bc23581c89a6f0bac69b4d778a4a0fec2848c55192635da730cc550a99397e1dc85669a3f0d2c68f4e5d8a0e149a66cc2ff0b8a336461149a1899614fc6f9499985ca0c8a4c8c99107fe10144d0499193320fec4c84e5b83de08f41af4dfd8a2a37f2714cdcb095e11ac09481c89bfb11ac11c47318e621ccc03a4ded80f237b26cdc0491b351ec607587b09a4b19741db41bb898a06ea64bc2f91bf9165e0f8850f0b190c161a48c9681330c1404c832c8917122c2cb4bd79c521ad2274c4e917ae13846924bd797ae136c2744e5984d236ea72bc2731af118be2508586837709c440a81410c5e06ea72ac4a119d9394e1a58e51880a14bc5b94e4f8a4200dc10e43fd92fe0ff26dfc52100ca00dc0318dbe9abf357c44e42398a7e132c1ec823908b50e16294854d0a92089c1c24db3883636ca726ce4d113d38fe71f88ca9c9b04444694e3f8222225a71ec8d70222228a71dc8d1030220c25b8c52916e106460c888a49c6f04444484385870a118415883d891cf09d471b48bb91ce013c45d4e3784ee2232714cb6f17ed324e5fc8c929c47383c5c4cb891a81188e08c8623048538560ef81dd0b99342e1d28d0a88f709a423d4dfb882a383262ecc5d16ed37be1a383a506c51ab629886ac9bcb14bc7144d278a62349a2cdc4bb0b3506f60be81d9037937860f98cc49bbf38ec3404dc38a6211ea6e0c4a10d0136ce2e08c989ae313346b84d639b9e2f1c63c4d5f82222342637c38b0789149e29384a108c631ba33cc4a11bde19e42c24d41898e101c2ca4d2b89a20c8a621c2e50595139e25384e709b6310c6114cf797b633dc2cc866b09ce3822689cda51ba133ee67d8d3499ab01ec0804cb3897631ea4cbc5390b72265a634c41d13392eae1ff852f17fd272e1fd8c908d870fec5f3462d869a0ee41cd460b86460c9c04d84228bf314e42db400f8bf2182c007440f80f2022a073c0e701c214f406341918322388c4ad41918322103c481832f128d103e20783e91279103e20788070a0e251c66786b517f206447078d06881f06442c488d90a56061c1f4893d07da251c49283f918d236cc2074287850e32a20c8c9150a0e162446c852b0322240c62586bb0c9a255431686c30476270e2908cb28d872554283854b1bce11844a78cef139624c2316c5070a56103c2a5854d1bce11844a789c319de24c2291c5231965064648a85070d861aec326863d032211844aa8cd508c612b4492894f19de24c43168dc30a42103a361c585094225520c8c6bd0d7619fc32684ad0b12236417c8cab0b1223642c08839184a253c5d581911c6224c43618d0787da249266ac4611891332e1a58403181d33265dc80d48b6732bc2d98cdb054e34aa652c0c10ba12e96178868c9397141c2a689c38752251a4c5cbd5149a116a34fc26710d516262c4804f07da251c4aa833912050a7e16d829e8c3b12b46f045d387f63322209c4131bc90a5e2c082968b77142c65245b3895e04dc0d745898222013c4924485998a174a207c23d10d50f6629f8e14826b16bc5d285b2822304d41a3834907b2249c08883e911ea0b8e19c892a847304a41714135826a31542c183d906ba15141e282390b82272a11cc509026a14ac2bc81f30d421aec2c4413598aa) (ReplayFast.packedGroup 6 0x1d54378873e86cf1cfc1b3874b07d20ce439143678e7e1ce43a583670e5e0ce437746f186720fc439146ef87da1c8a1b3c50d06ce193c608436786920d9a375c8c504ce215a374c22d1a11005600a8d9a8b6700542d946e7802a3862161c0150585147600a851c86af00541ab46e3802a2dfa17dc01505f5138e00a84e28dbf00546bd46dd802a368a36bc015193d1b4e00a8d048da300545c346b1802a343a34ec01518650a5e00a82968d3700545fa439f802a0e7a34bc015174d00ae00a802a80eb005403a4307941a066c587408381060c1a345c0f50f7d199600a8c9f0a02098c13786648adf01042b743058aee0c12004c0af001119e60fb8c348b2f099c2cb464987f633da320c50d1c8118e62868c5c802300fc008447b808211ea04cc419013118be254897c87230be41c8462b8a0e19e210fc521194d086e290821a8237148410f40118236004230dc57713911866296868a8bcf150c6b840cf8a1e1a6a043c0470c7100de1fd8b72801b29442158c1e800f030406740038616001c2ec80870006003401b456f816e39da21bc0c106fe0f2c21b454b8fa21eec13487b28a372f5c6254519891a124419341b782aa18640db44f39b822f445d5421d8a42087224fcc1b076111ee16b80648797179c320808d001a0ada150c28b05a20a8206fc34d0a7a192204cc01509aa150c162845f12f602640a28bf51866037c1d0439b85b20b7c5b2435f806200bc4ea432b8f9a0cc43df41a18a7a145c72f417d894a05f40ec81a084d703ac0738521049906ee0828c6c80cb00cc67e406386720cc446f4061899e372c5268dc4807308ac2e54037806a0c2c16c8c76802f123424b81ae802b005c3888015007232bc37180611cde09a401b8e6f04d20e6c73780150a421d44283874d0b0e12fc0ec83cb0d7900de00a80170a4200dc01c844508d606ec3a64061802a00dc01c849f0655005e1af8015802e1c9400a846100c500563a6839b002e1bcc28d84bf0eae1c9428784a1002a1b8c13581d90c5d005600a806100ca07a401b8039096a11ec0d54017802e1cac198832f0f3911ee24d8310805b143c6084017805a1d6c00a86eb0e9a13cc00b81d703b21b8c257847a89e71d34379851b002a1d5c37587110e0213a6250806784e233b200bc74d1cde1bcc0338017073614e4250826f19da1c446b986d2802f39bc37980150ea21bac250850f002a005c03284bf028e1c0411e852b18ea1a5c3a384611bb9019e01b803900ca019c27484f30a7e14e4239844489d3362c3798e6f0a1e15cc51f8e3307ea1d3439a873b0e020d2c0f7853719a511ee01b8c1888b70e241e34443965e28240cf8b088377005437586e303b2005437587470e221c040c081ba827704ec5a3820f15050f8e1798bcd1c1d00b628d802c87971a1c01b80391baa111424f8db6869f14845c2402d805a1d5a09dc2091cf5018e01b8039131900b61cd83cb005a018c030806500ce1cc43a684bb0a1a36d438040ff8a1a14ca016c015069e00b435a8b6f07da1bbc5fb8704805b0d3c3a684a109763044287802d0d961a1c1f68015006e00e437786f71b5a32bc2308e490dcd00b601c834f0e9a3044283813b0ea6136c5ff802d07c603fc5d58764827700dc5be876c81ff1e3429780150de21d345ff8bd9027609d407f43cb84ee1c021d6c26909d10e6e00a86ea86bf1484358425397fe08de5e88c10802b0eb400a835f04a614640c182370dae1c043a687110eae395c5e8839a875b0f2c129439b806e31e4341872484a700541af82370dae1b8c380839b0a361d5c129853108f50e6e2868e6e86c312ec26c435f846e005436b806300c200dc01c806500ce1bcc288856f0a361454222844708d61d5c3a681eb091a124c3a3898704de2e5a1a7c74106721d3211bccff069e146c11b434f806e2df4382870d06721c2a11bccff0e9a08dc36b8039002a1d4c0308065032e07ac3ab834f1cae1d9c3888bd30da50d3e36b80150d8e18ac2e28e5913fa1bcc129c5190e2108de00a8517007200dc5be8447095e1b9c19c86e8842700f4652413b87fe1b7a016c02d0f1a0fec3c540ff81fe1c72016c3ff080a1e4a00ac0150dfa1ad45b786bb0c9a187c34e86d71cde1d44283834f006e00e40168445088613cc27a848d02761bcc37e86bb0c9a1b5c73787510a0e149410987690a99084e737876f04d60194031801504a61bf435d86d70ea2141c292857500721c0430d823d03de0d7c1098361137d04ee29287070f061bec3c2845b047a07bc725813b0a9a0fd411b83a301ae0dec1cd8780805b1bf435d864d1cde1d4428386d70a4a11842a587690de6005637e86bb0c9a1af43438e6f0ede12a436b87510a0e14941a780370072019403382010a421b741958445095a1184239854b0a9208ec1d18e4f09f6140401687190e3e1c541d3871b0662005438b402d805a013c38386d10e1a0eb425d8e1509b11a76737876f09521d442838ca10d3a1bf64b88e6f0ede27f4379469d8dae39bc3a8876f0a4a0d3c2ba86bb0dfa1aec32686bd0cfe1b5c737875117e2141c292854b0d3a08a438046fd886200dc01c846108c61114290870d0f0a1bf41358e5a8edf1b8c2b7c183095e15ba3b4c23d0e011d9e3958baf0e691d861788c7a8dbb07dc6df401580c600541628db118fd0d3e1f6834f1286)) (q (ReplayFast.packedGroup 6 0x71c22c80b5015628da22cc0c11b262e7a0c7ca69151606cc0b089e1033a04aa0b3ccb504322f0427d8b9902ce05840fc821b0a4608041ae818f0e8203542f88627048e151422c83ef07ca0fb421d85c10b6228f464c8ac3072603a221dc52b0b12064446b88cd119e3584462418f825206cc5e084fb17321164023850109fe29640a78cc3051a1b7421d818f02c22a2c4f08a23033a1852114c26f0452072c40e474787de17023a0cd5501a91cfe534821315511cee25787398a2a10fa2e1c03d0062084c2e1835d0bea30ec1e347358e6a15f42bd85bc88030fe4200893c8e6b26dc21589cc8bfb00fc01d8a2e82ab17f439a816302aa2c6239ac5fd1622056459445fd82ae05940b08b1484db082c1364243845600e42fe82428e630d246bb46fd86921bf22dac977115225e42da883e8e5f254419c833512b91cae266858104c61b4c27d8df2814f297456a8ad3014e2b42392c3390fe9110e67d8084814f0b44053431b8a0630ac6eb40a78636029a183c2d9000506662218199060d1c7e3858e2a8e3b0504315471b853200aa38cc34b18c6332a38bcc991802043414046ff83061be6257849c8daf337c5e38c5a875b05fc1d64437897605fc1348d6a814f029c21b411f823e04e20e8c07b01020742348c2c719060d441b943b386fa03041d94121888e36e401281211a39007e010801e824b04940a5468b8a6214b429788b489b70ce426d43b785ba0eda33ec0bb00e91536253854d0fcd19ce575842d169919c625d8878803f007c0ff4665899a11f22eac1ef0a6238aa2ccc04702da01d22a6c7db0fbd152642483311081136e198880a896314f4316406380c6237419a88da894f129c3f183f70fb9129e1ff83fb0fb109de13b88ed118209c44264277894e208c13b888e894f09d4139881e88fb14ec235898a80ab25fc02a43fd80e601bc1e3405580aa0ff44d2446985b611a2227c50f04ce370a110c2211c210e0e28985b909610dde294867d0c9a339422783770a910ae62848e60845f08f4295854c81b30c2c4f540c38616278a01bc037128e00dc1f6890307ca00dc061822f01b20ae4100850f127a236434f83f7185d0ae606c822f018600dc1f28501127a2364435823704d2336c4034237894e359c627422f806e03d43e940d987de00dc4ad40c3869a24c401bc34d07da0f9406c84db0baa00dc061852f10da19c443e40c3806e136c1f2885f069a036426d85d5006e0fec1178d6101862202117c34519261ad41f686f910e612842c586650dd5030e06c85d507f6136c01b85010ec235845ed84c90b3209bc40d8c6110aa2f2c428403781b2175406183e507de26ac1a68501068a0fb42878037070608bc4c9896b07fe129c6258cd70d761ad41378b6f0b2a11f426486a1108a07c463088e4806f03642ea83e507de26ac1b4834d09f20d1427a83ed006e14b4297823707f6139c15c8962846f0ae44c740378a1e00dc33983ff046e25a462586bb0d6a2dbc2ca847d0d4207bc45c4237846e2eaa339c50f006e249a2eac4db01b20f941a6834507da24a42ea888310de1d8425d88848bab143c7288932857311ac15c44db8ce60d3426d85d501b20fb41f289330e8a23e444d840517b62f2c33288ce8ce7136c1a689288bab14c429788b289b703641a6834507da0f942ea84db0a6214bc4538c4b0d6a2fe470488b08ce30fec27345d581b20f942ea89370a020fb466d834507f6324c35a84f911fa129c5ed858b0b2a302c25b867111a619946f987488ce32f2c13487f08bab0364280834507da12842ea83fb1926358435a858b19b61a2c3fa865184d223122eac3ed07ca19ca1c1c4db0a5e264c117c3fb16e6174c273896481b30f941f7834d07da0d1428080d9070608bc480438387fe0fec4ca42b98b7a159a117c3e507de0fb41a28501069a0364117866b1c1224ea117c34d07de1b34497852f0b32165460584b707de253413784f90a020fbc6f98c150dae098a06cc99b134625bc29785d505e20ae433586cd18f61664264826f1096318460a40c387ca0fbc06183ed068a14041a680d90baa0da41b6835d045e1b1c17f82b90d220e0a2eac3ff080a268a1c1c96d0672269a15cc9a3184625ba117c525045e268c20286290b321324137884b18c223ac02788be845f14941ff85950b321324137822f108e318445d422f8a4a0ffc2ca848118160ea45d78c9307a619c4333842f0caa02dc68d838305a6044c2ff86010c7e17ac15c8d3505162a4a06cc99512ce266c704866b0d9a166c388826f0992210c63088e3009e22da061c3e507de26ac1a68717124e0fb41f280c30a0e1b1c2e28c4b182225a2061c5070a4a0da41b6834506ba03641ff80c30b2a1ad468840d987ca24ca061c6510a0e14941d483ff171a0e0c64a83810b2a1664217847508fa0b4c05b85850baa1aec11780c30c9a34cc06c8b710a9a2a4c2fd81650dfd1c5e2838d1f069a14941a28037125117b606085ec8e2b08ac3d347118a4a0fec2ca470d8b722892385c48108fa2f72383c8e7103a09cc410470591fa076441247018a2a140a37ec59b07f6321237dc59b07f638ba0e4c4af03911bde0538c1f081d1bce28a85688de314ec647459b87f61b342cc86cd0a620fec2cd889e8293059c0a446ef8aee2e920c9c4ad0b0212745ef81930c3a00aa1b3c74b06ce) (q (ReplayFast.packedGroup 6 0x273a0cecadf154e0b7c1094131806228cc5138a37007a001c0b282df1961024e0498a7d14f6275c52b8a6d05c200bc057803d02be2eea049c0d51772045405780a913a1017619587c0801706741b68caf012601740d480e3033a1404125800b02f2075c08d846f026201d421b839e835306740d4809300ba0d4c280800b07ca15543a581d709a616c460b811b0eda06da0d4c0370339015620f80550351072e175828d08d60b220cec00b012601742aa85210aca330c1f6819d0afa0c6c10f82eb049605e43a581d703960b04153876900ea10dc36e41cb8aaa14842b28cc30afa087c1f281a799f2134c2198d12833b1d2c049805d0016159466183ed03ae06743828439034d06a65b38aa115822da416983b2833b15542b28cc302f2075c0d4821f03ae10e408d819908d60a9c09286e50dba03cc03d828503950176005809302f22e6c02e800b006e132c280811b0eee10d427e8da480bb002c049817903ae148402e819d05da34f407783bb09f607ec0fc8215028e0dbc1e68447091a31f41618015086f01ec05e43bb833a024c3a5800b06de0eea0cec05d0016024c0bc874b07de0f941f68cc308722dd408d81f704aa016c2d9871703390176005809302f2365c02e43bb81de0bb41e68d3d04020d7467889c5136a26dc06a85ef0c76185415089c707121cd202ec00b012605e46618b75099e10cc1dd84ff1b4a01721ddccc3001610e408d42c189a231a467a422183b220d20cec19d12b210ec292889b114622646b08890833b25644ab880311aa10dc450405d833a01745ba419d899e1dd2071c6ed03b21b92049cccd196a002c049874b01c615ac10c84fb09fe148c290820106ba188c21a83e507da136c0ce82811a26134406884a708461c1c5b1419d98d20344141870715e22a443a08a0e81271d2c071821b196a002c10c817309f6148c0eb809309a616c40ce812507ca06da0cec46b001506565428ab51416110c52240938e96038c2b5821b0be20f0c072835d199a0f941f6809309aa107c02a8ac104422a82049c00b0be2086429082ed02e6075c2918cb509f6038c1e1846b07da0f9421a84ff1a260654021809300e9065663280bd021a005403a83250ed1038e00585f1043205cc17685230e9611cc0718717001608640b985f105da3334071847307da065426684da832b1d2c2918cb5001608640b985f105da33341f680e308e603441f2843503f213ec27f821b1be60a0c6d287070dce06545a886d30339038e2908cb509f60864005852302e617c4176847309fe1d2c1608cf91932038c1f68ccd07de0d742a5860a85831d2c0eb85f100160bb410c8173196a13ec23984cf1be60fb41f28435199a13fc291852106ba344c6d286dd07760f3416080ed0c172a341108ab687770eec6f180748583067427d84cf1be60b04271860a833b015420f8781033a28523c0c7fd0fee0cbc3fa477d8a0232d23bbc9a102620e7a3b2c4390431017602e87648eeb13ec6f98765854e1b723a5c00b0eca1d2a3b9cda50db91dbe6d2839e8edb11ac5cc47058c461c9419c8704848f310412347698e8a1ca4197872c8ecf0ce4198890a8ecb15843a345499076152441e475b825a0e7a26dc75b09b61fd23adc1d90e0a0cc4413474b80160fbc2f886258abe17022f8c00b076f086465a85010872330a19bc5210a05088605c80890426077439287fc81130cdc19d88f88017002c1ae84d70402285c5518b9f01aa17bc2ed80b504420ce40448b5c8443135c5cf86151545059e0928b99023502ae2be80e50b46031a005c00b02ce0fbc3ab400b84020d7400584d7173e285c55180d50c2a17bc61885db033a0ce46704051885a0eda005c16707de16f41108051176e135c290820106ba02e453480ab0e7e002c021807b175208545cc811d073e2e72028c20106ba135c05a805101aa17bc2ed85f1067210b45ab8a13011306740444051816a2a2c52c8a9b13c2067401e842d05ba00bc73c89830c0201442eb837506fa0dec042862515322a7c3a5870f1529088626b816707de06ec5cf820106ba285c3a08aa2837716f40758459037603141a68d8b01c2330c0838daf04411d460858cd48337011c3a840b1807628a2005c9f701622b3455489f702b6066c00582128b870b6c2e147578ac61702055caa915da28dc4fb80ab033a110e03c84428ea72bf457c8aa906f625823a8c6dd0056047408d408d9cda02323a6c1011afe0e7c10f474b944601e44f0416789ae059a3a0ccc91689189e0208e748c471ff40ec882e8c2b03542f8cbb91cf116be2b6835d0b5e34c40e745af93ca27d416d821288b30314072445785c2115a114c201031d059e100835d02ce2ba454180b5031f360406a416782ce063c0b0820106ba08a43a08d35045a17ac56b89ff0c022d12114c03d02c229cc534822913c208b405a802f06761732114c16114e629a41168622839f15b41e183b901c9063e0b3816104020d740c780d50be217ac3138601048e15141f785c1142e2d145cf41b78b5e0434080828100f6020604081ce831f086c2918a7314b229a4545803f016a063c60183e5153604044f0807b005e067416e81b71445063e53981d7020a040c54781b50451059e0b08cb509f60864291820106ba2f0409483ef07ca0fb40b3818f0e8234d42f88627048e15142e0843b0b62) (ReplayFast.packedGroup 6 0xb0c518405585922cec0068a40808b06dc3e4403b8856353a00bc09102ea005c02185b31b79005e00b803b19b6079201dc055002e00ec04880a507ca1484100835d0366011402c837309f200dc5f5811b086a073a02cc52106da140c2aa808680ab00ec04880a507ca148402c805506e613f427c80370ace01b45f58cf909a612640d18dcc80ab015402c806d826e079202ac091007605d402a80c501d609540d080e480ab024402c803b02ea02941f28055026e373202ac52106ba15140d085670a7214ec0b386c500aa014c26a8325093639a42114059802e046a022c9b5136211cc4d94017807602440ba80a507ca0d7427f84fb0a0207e4661806d010e092c02c8017008a09ac22c810701e6037c36881ca80b307940f480590b65021e0ba8dcd04aa016c2d94017842a13fc0ba8087002e376437f40878a8a148427f84fb03ee069c0f5843300b2021c0e5828d09aa1dca043c50109f60e7402a84e300a501b629085670096373201dc09102ea0fbc2e085bd0aa215f40448337031e00ec0218dbd00f61d6a01dc0890122063c1f785bd0afa17042a880a5066e0db42b0817507da0f941ae803b00da021c0f281e9025a01641cf81a501e6134402e4087869a0d4c1a885bd0afa17042a2852106ba3884269818b011e075404385b70336069407984210a960c4c5438a1d13b60c2c2f1408f89a606a42be827f0932068c164819e80db2edc4ea8a1914ca01e41858d8d0bb218dc151403b811206a4048818f07de16f42be85c10aa2029419b835304960d34072836d06a215840ba83ed04020d7403681e503d2350c094812d00b22e441cf81a501e613442d2843b03522edc053803a80db02240d48091031e0fbc2de857d0b821544052833706a6092c1a680e506da0d442b0854502ea0fb4290820106ba06cc71084d3037e03542f485f3183a19841238049034a07ac0368c3717221a440a2816903360c4c18d8077011e01442a58a46848f08040c584d307b2059c0ea85a904fe0c9421d41bf8316134c0d981a9069a0d4c1a8857d04020d745db80d50bd217bc60e85db037e01240d281eb00da091a0d2c1a5025a1dba123c52117221a440cd831300ee023c4e78d8d146906fe269820107b2059c2fe81d5037e16a4053418b8926062c0c18da8814f1d4c0ac89ef145e029c552418f81120fbc2de857d012217042a8833706da15846d6403b842606fc01d8a26811302441f785c10aa216f40ba83e503f607dc10a80891b7a39c43a880170b6d02261f78091014a17042b081bb042a15141ae81a90112063c1db81b30592091a1dbc04b03c90b262168c1b00a1091e4ef84a71441067e2a58a88831f06a41af8bb714b627545318a1914d229540cf807902be36ac69c4089812205d41f785c10ac202940d4821503f208041ae8089028e063c123408987de16f40d983ed012205d42e08561014a140466181a9037608540fb85510a8a1484100835d00960a9c22081eb0926016436e80f305920edc0b38449087a035404485f30cc2014421f815f0a962d5a21fc9fb058628ea044c0d50be619842f7867700a202242338213157910f60d48545176e03542f78677087a10fc0af89f7058628da21fc9ed058628b221ec4670e7d0ede26981d5174216a431642c9835208041ec851902ce10ec123cbb7158a17f40dfc03108790246052820106ba0edc1648cb5043214046618439048e02dc0df800501222a7454289e3154600bc21f41bf89fe010c05d8dbd00f607a40d286dd051e06fa21fc16508ad02461db80a506ba080465a85011986086421c8247199a0d7410080b703ca06cc048424795f629ac5758b0102ca151c123409181aa17a460e8de9066a10b40488a4e876f02941f785210b8216f429c83b70ad910ee0db8de8886f1484066419d94be2b7c10b8ac703390eee52f8acf15be05640ce42e180f60424080429d80f22942114ca0113ae281c50189e702ca170a052c36f195e02920bbc0351841030e021867c814b030c07780a502f23662052c3ef01861d5c052836f001608041ae8a7f01aa17bc31d85db14122d0c59b82df06160a746c640c3814a0fbc00580c30c4a29fc052800b06de030c1f7820106ba03542f7863b0c4a282459b82d906160a8a061c0a506de002c1ae8285018608a4098ca7d13ae29d421b8a7881870a1456e8bb107c2000c4f840a582ee07ac05280c30aca3432061c0a502ee07ac1b782e101860dbc1b4813085c31484247843e8263148428182151b59030e2ab8d0c814b05dc0f580a51b7a07940d9836f07da0fbc290820106ba148c65a821b09fe13ec098862505c22a344f18a970186177c328890085c3063c4fc84731471073e67c84d31a2504c61ae81310876063c5d88b0115d627e41708af4826306cc1ae85c1039e04c41dd8443094e286c50f84371445129e37b83350672178a221c9d913ba274c4f08165006a0b6c6104131839e06cc1ae818f06ba04c4221847381aa0b0e2f485ef183a176c1618d28888727dc4f981650b5d10ee5428aa3152e278c21bc16505b6000a1ddcbb114c2275453482e114c90ece5bd83d882ef0dbc0bb816f1b590cae1188d32863716f42e085391c350b860b28002859305bc0ba821885870cc46d042c18a4209242b64285816e02cc4f841a9816e06a20dbc339066a1f520d4c0b3015a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec2a5827b0412053402a405980060f142b18763004e0ff40f580b90a9e157c0098e0d041205340d2815500a207ec02ac059037609541058054802f017400183c50a9e1d8c1fe80ab002616dc2468495002e03b403a82e90621005e001876300260f142a785b709a6009c02e80a1013e158c6a881a507fa05340288497092a156424681e30abe07ac2be831101720ba41f4801701be367c1ad818f0402067412ac15504a9005e2db80b91aa2134c0a6805102aa125c5408263190e07ec00b421b820a32ea02ec05d00060f142dc818381ee0fca009c18300060f142b1855f0156004c1f4821b084203cc3714013804e000c2d083c50abe158c2ac85b903060a143b183fd03d615f46f5836b0a06321c0a2818b09ae004a146c3db07e50a1607e8e248053140c014835a84ab02e41af825484d708240a681a500a206760aa81fa8317062c0ce424791f20cd447841838006060c1e242298b32071c05e42178012354a0ddc1bb15d907de71e892281031b745da401b9abe247200bc15500b22ccc00d8017006202020c1c5b900ba10541f940ab80be016c1e3402780060f140fb876307fa15642a78229004e07a45fe8e0d042d009e00183c503ee1d8c1fe82470bf208a41f484b50ab2153c2b1855f0afa2fec0db80b90cc606240c18185015603341888d13149628f41748bb3174205541e3805b00560a44013820100a20d9c0fd825580360202114c003078a157c114873a81030164040803d0d2508a600183c50abe153c2dc83f307ba03f42ac857d0452376a123c4d303d2069a0fbc003078a16e42ac855f07fa1d8c2d285a10b520f6c1f984b504aa0c4424d81b71bb207dc17c81e91b4e091a12ac3f3096a15f46d280cd05d20c341e3849d00b60614152802a83f707ec19d83331215091e5cc81d48453012c013422189960f646ee8d511ab634ec19440b1807a02c210bc4d30afa12d45d18d12842703b422c420999020f646ee82c70052051a0fdc367180d07de64083b283c715f4066859f093907860398d4a839f12bc6be40d581de03520dfc271033506ee26b8ada836f124465e41a7891a390a0d2c2e50599068e0a18d430799067e1108802833b2c14592820d14ed04ee09d8943067221d209dc13b10ee0ce4443413b833a397443840138276004c537419d8672250c4418c4710fd066e44883391135063e00c8700831726146904177866a224a0bac72d02cf0cd43a2415b930a03aa0a2c859066a2182098c72f1285046e46a894b114220d4138862081ab10241e6400380061d1a00bc01714b629841048a628007000c2a780d481d7240419c894481ab03b41dc85170afa3562055c0ed0155023e0478548817701ec3a8831f1afe1c6a058c0410161028e5b680d480ff02ec06181e3013a028c011807f059634aa05cc0b90509037e0118dd281ab074c60683cc814f097c28140938f6a07643d94091864a0b9403b408f811e0cc4449891310b213a4463408f904a240444888c509d2215a044c2f9064d021e169839a8103023c553407789a20ca419283010595019605b81150c0618142e7856f0735014601e80508007000c3a3403789a63192001c00b0a2e157c2b1803706de019404080b9000601da040c16302b605840438b0a8007157c00182d901260d746c28088800702040bb800309ae27a2040c0810122024e26b8ab8812300bc610408989ae2a52040c4d7142101de1b7855f1762157c2b1836f00ca02e401b807701120202047c4d7155102261f0800386ba000a040c4d713ed01de26b8af280cb0dbc01b85630abe145c005835d050a01dc53a8b27155e2ca469a82db007a17bc1098065010e2c0a03bc03706de002c28b855f0ac601dc1e083c306ba02041428229011204c203bc08700ed022610980031561021e0a882e702a9020616c82df166901de0ae8165160d016652f84d714d1015656c84d715d1007e00f8100806f153c2af85170afa002c1b4836f006e36b2028c041007e2ab201bc16f090e05aa00dcbb105be0b4c5d08af6802f2b24105820d1595004e585820b1619002e0528013002e002a009c01b002602941f781bb006d006e00d8017014a002e005820106ba0a14043401b9c6a0fbc2e0801700160294009857d0a720a142a283e504020d7400d80d50bd6180401b82490ac210dc028810b021235440b3811307750146021807b06ba08042a2801b0a7204043a6834f1c4216a409483bb010237a201bc07b008632d428086dd054e330a00dca7b0592297a009c0a50016005c100835d01121484052801306e600dc1a683510a02006c005801716660fbc100835d0b82151404785610496039408d8051033604a45e0807703a206cc2d4805514be016406a405196660eec337805113ae29e45388a7d02b2000a028c0d50bde17cc330805114822cf45898a0502b20782047c521014a004c3be83728027002c00b80a504020d7400980899666021e59f8ae114fe10b46f4401387de1704044801700160fbc1f283ed014a0db404385210b7a15f42e085390a0607ec10f8545017a2ccc100835d1bee0b0412581bb042e0674009831b055601d435c8092802702f408082ab0025021e2de85c10b52021c044c5610ec9021e290857d0a72140c2a28b3304020d746fb81bb042e06740498081885610b459d406d85020204080405993e2) (ReplayFast.packedGroup 6 0x29618286ba814718cc4a340a18942172204fcb6d19c6050a04ec20d1611024e5958ab314fe090c598402387da008a048c9430cda257a047c2d3180d021e2158114810310ac3e4407f822617fc30085f50bae34bc06d407d8152045203dc50717c1017e0598306801b02dc00640598aee130a00cc47100310156277838480a3097c14b40378a12149a014c0af1bd9009e4a3890b080e24ca012cc9b1b220e82010cb31156608ac595401f88020e5c48a40198266072200ac031177d004e093817c8007006400f80210026000c00a8c99004a331c04881c303ca350c0a1807e8043004c65d8027002602e400c8003002a32641e281d303c235341b78029013e31c403d8cc709a22f8c0e38d9702aa008462183e501bd00861ae832300a20f7c01080870ba1009e001801519320244012c0130089008605f8100802700641e280190006005464c8d4d0032000c00a8d490346000c109836f06ba02e400980590052044c30085eb001234d406c8aba80330054001857d0a72314401080190a42009c09a821f019a00946ab829101fa0d6a013c02701de00540018c51004200dc6c78d56806f000c00a8c51091a008407b8120804f00540018c51092a32644ce81a500322ed428085390a4215a410c8439053204dc5e089c319a200dc629828103ca03cc04080e3004d00de2be80ed1ab100660128021000600546288d5705d200646298036803300540018c51092e12340d68025070626740108d5705d2314c29c8055078e03bc00c84390de5015601280150006314424b848d035a33440108d5700aa0ba46298c9904fa0ff41e3814d01de024c01340558a7215f40768d9501c900de0a183c6804f2cbc53f8b2b041601f2012c0150006314424680ab0042060c0018015004900861f680a5002a000c0108025933a0112010c3ef002a000c668827d133a314c047401d823e127200ac01d002a007e1f683c4803b00842088015078a00942d5801d004e15f41b48371003e140a010c01d0041009600a80031802353400e83c5014a01540f0802707b60da41b783710842037c6218037017600940b58444806f146462b401d802a0f141f78015021606a4001810d1802105420e83c5014a0d740f0802714a60fd41d180d500be065c05180370039017e0ca8131027608f40cd402781fa005407a842109a20f141ae81e103a6294c001857d06d20dc465b81e9004e16ac0534027996e30046bf86a50296061c0498b3115662c5c1958a7e80430f6c2104019828a062c61c8985178900561ed8539002a15f401080190006108472284d10142017c04e802681631fac40287f319da1fba04ec4d10ab6159429c857d04c22fb44e1830f0139028600180210389016e14a835a803f032c00f40218afa0054010805b0b5a006429c83db004f156c23580cd05c2009a02dc25f06d2154a00fc0a5003d009e21080df1a26310c28c4021803202c200ec02102b6136c59640198a720054001810d0b62125c2468cf9082a0fd400c8d5706de0ff43b181e9087206ac1f88199024612844024019800610540e28539002a156c2be8003019a33e41b4836f0aa603d400e81e5195a32bc00c401d802a14e42be836901ea0f0c08582ed017a0294238801c8043018c0df8548802b016c29c80030afa005402f80a10b5a00841fe876307b610840928515004d04962be8261095a1272091c1990ff220146ef87fa802b0f6c010876307fa048c2d6805b0a72000c2be842107e6144c2c88c13004e12440778c17002a31c419340278ad212640778015064e0334170402187b6000c091805b06d2145c29c857d019a140c12f85390a2e0f0c61385ad08420b8424c80df02020c9c0108b91188605a401387168247016c058c5390006028202dc05b14a6042c20e8003021a30040d280b10a7216c467c81a91aae0ba41b783c707fa03bc0a18013029a067202dc539000604342d8848d082a016c090c3f30157144c2c8405b8a72000c2be85170ad20da41b7805a81430f6c7224037980200da04ec4ad0c3a048203ecb1715661ba4595406d8246051a02fc2fd1971014e17c805280bb2d0c58b844d1671016e380873b1b5a08540b88c8680b3282426b8a1680ab017c02d83cc805329fc26b8aa2804f02f411486970ad1008e3df83390f91007603a8c4d003a07fc38040178ece091a009cb9f15c1000e02a802900261344013857d0006005c3b183c50c4a153c2ac85f904de008c036807b019a04041ee805900b9008e66e802280db0e5424c832880bb15f4281405983da0162011c239004501663e187d10f6613c43dd402389a215f4048807d013a12440118c431a5500a60098003078a1564013876307fa07ac00b862500aa16842d4841109a215f402c832100f631c41ec80291ba101660098003002e0a3417c83c50ab2009c3b183fd03d601543ab8625015616842d4841109a215f419380cd05ca016406f8101172200840e8814680b315f406689c31afe064a014c57d01f206340e6814b024a00a202ac003002e004c20e831b021203dc61483f2802f16e41e24013802e086c0018763002e169c02e83c50ab2153c2af802707fa07ac009857d00b2027c1f480550932037c110806d024a140c066835a80db03340364055804e000c1fe876303d60f142af854f0ac616e400b805900aa02e413d826a80ab)) (q (ReplayFast.packedGroup 6 0x2cfc50480af005e0ce4001837500fd00be035800900422cfc5a082ab168600cc5598a7f165e00344dd89b90fae1f841a48cdf0cce00bc1ba838912c22ce41ec8211040e1fa422586a0805f2d0c0358033156600f40108b3f01de2824057800d078e0f141fe842105d20b940ca8545166e1fa409282b300b900260108b3f14fe2824057800d06ba0dbc59b82d90616085c004842b0c8a2d041ed802f0842108c1898003068101ae5958a09015e29fc0358ab3018204ec597406b801a00843c48b3e8067008459f800d137a00cc0108b3f1ce631bc6a2403381da1574073402f80422cfc1ba838b0bba2aca010c00d085a1f22006c02f167e0b74570842d141202bc0108ab3001a290c0858b4106f6127a017c00d148600bc570842b02162d02017cae100422acc05b8a7f00d600845598a7f01822b8405b800d148604245988715165603bc0178b4106fe2ce408a82e5036100be006810b148500860068103148500365708021021a2d045048079001900860108ab3020e2d0459880f715c202a401985ff0c0230742eb8a0900f2103c6c38085037206cc1898199162e007c087814880432b8405481130bfe17d406b806f005e29fc0608d930b960804616802080df2b84054806f1682041c559808b06ea29fc046ce6b0d31022e5708a0900f201bc5a0810d1662041c55983db015229fc59780c10462022c0468d93162e06cc189820f083e2c24600814880df2b8459f842900fa17fc60e829d141100ce6ae8ae0805f01bc5988a7f005e2cfc019823b02a2023c5a081071566024c0608173041a2d0a047c02f15c229fc0188b3f02a210a43a1808f0206290c05481170c060b742e7408f805e2cfc570842900de00cc11d8021113501be53f802f167e0414086810915c22acc5a08a4306f610a4054806b8d661a62017ca0900de01cc0178ab315c229fc0d88b44805f03c40a78ae1167201040a88a09005e02bc047403396562b845048171161200cc035807300de1a5c0bc8b4302a20b7c0578b17007e301a120c6030482349215ec1650c4d06c62ff86010bea17ac34c81b11a690ace14b8b08855703bc2b28d18855310b454e42a7885a2d2a136c26d08aa17b2151c2a3030e04bc34142a381f20bec25a80fb00560a94188429990ae0cc44324297973204745e18df8846308c42f281b880530c6401440259b2200941de8398852b246c3368943025b16e45c940838b02061c24e8b950252020c22f40518966061c2908a811c7201440968b94844f102c44d4091852a23fc1f7809107d623d411383f711ed089e47a83ef01220fac47b8529068e1ebc33383d4844704fc47f88f511220fac47b83ef11e61424202852f0aea024439880e30446089c2cd8657079104fe47a829511f214bc1ff889111fa2ffc3648655171e0ac436685c70d9619fc25d83a50e461c9c64588fb085e0acc19e8c0708ca04fa14ac3ef11e50a4e2dc8cf2813f14f4289858100561a6c34e82bf013e039c1ce42918cd60322087cc01021e3262146c52f0c5210141a5898084d709ac41440ad815a0c5c1e54285905a33b442f418f831e2332140c899105a309449a419d833a233213ac3491a0109ae410881d022220d2131c43109090986299889884bf145423584af0c1109564488e57118909364a78d011149064e462819311fd092e2038b8916ed09264918e2d1225029e2be85a3014d086602581370ac208620b4c50718221aec32685730972118c0b4862a827f04fc228424587fe30fa06cc4c901b101562708054848714841ab4239847238aa11ecd7f0e5504960198124847311fc385412b82c204aa117c4030e3108a625483ac844b09a45f942218f9e31543e1421b8f6e1f3c11e87b880db05b40364215863a117a04ec1590c4d024e049809d14fd083611585470489082e1a6839c833f067c4a842098732012435840dd81ba09320ffc89b128e24cc693890a83f70efc1de8074804f11ac39c401f803e009a0f5c50f0a6506de2988e22815702ac00b8940834f061c25981a7036e127200ec173095a00720f4c0ef078d078e20e831b198d0786605894881b309d406c835483a725240a0883283a30d2c1fb861a839b142c11741c98b761b220e2c6a309ce2ffa0dfc51508de0aa204ec09d165506ee1a58349122d06b634383608357338c6bf869a835311ac37841a58a0e30420d1c9171c7e24b20cec8991232044449c40bd886202f20cac4cd057a11b46fc41939c6e23ca0c7c273113106360fb8956831704dc73141838a1a143c42d40838526020a0b4cde7044a0dda0adc4cd1b91055631886c11bf502ae00b80aa827305c409c4127824e248a01dc155007605320aac03b15f505362138afe82971edc3e882670f7505161bc82d5076904ee1058d92826b1a2c2ca4133913e09cc3de408d81520232098c131122e0eac496413187520e9449041278ff209a446440bb849602ea092c15f08d1048e0a18c6682432514467826710c103960728950823f226c2c488ce820325444778589118503f64a8889f047a2192027c959119a2264027893881e726b4474804f11790396726891e81c70fec1a4871e81bf234c2c4889e81b318c436740d58086012419240cd86920d92065c6ad113d02fe139889e817b15d42968c73181502ee1248074817311ac39d40b3928202ae487832f11f9) (q (ReplayFast.packedGroup 6 0x124021833506721dfc044877080ef0fb403b407980860124192872c80ef1e441d2878680d7010c024832502ea1d3a033c3f9181d012e67782ed17de05b42a184cd1be6012c12e80ed00ea0c9404a80970bcd012e1a6835909ea33bc5f78543099a37cc1918c9d1a6e124434d811d088d00d60f280d10011006e00c841d132e006c01a803f81ea039201ac3ef0031006e01f801907de00d420e84d103ce006c4cb8339032500fe20e804b0032384c00d827f03ca09f4001899707d600fa025c04b013609fc20e8e47187a01da025c01903ca000c00d841d132e0fac07a803f87de0a54135819d0262068c68a81d90e4900d600c801d87de0a5200dc3f10033004444f803f010a107400e8e0b0036004400c80e51b1609bc41984d10d6e1504469891f019e07cc2788865006a200200cc01b0022021407284d1083a00fc042801d1b1609bc2a0801b002215f406a801911a6247c68b8800807f00444a9401d8036078c13f801d083a32646fe85c0803b078c13f826f0036004404288d3113e247c4a9892b106625242bc81f30a1a0d1c58e80cf044a1184432804b1001006e00e801b1c0636ca00dc41d003a3264008801b12a6021446984d1125600fc28389511c520ab44a0880111fa09a411b83e5126d00fe469889f106609c40f989530b8238a41568809100209a46fa401d8022227c4a4801b03a60214469883303c6227c00e82b1083a0424192402d87da23f200ec535098a114c206867a803710746a4827f0635006617c839100321be2008c011005a228c0f9801b128a107426885f904de14e470685790afa019c17c839107d212b424e893b00d6000c497834b07ee00fc61c801c807f145441b88a30eb20fb436f8e29124621a44a68511007d00760f28b3b074a248c0058c49003a2df2035c83711461d64701894d003220146f8840d0c21006600c8189030a07ec368406781d60046250841d09a2006c2fc826f0a723834016857900ce138427681f103ea07cc40e84bf0302304435e860d0c261a340cd884f0e060fa436f88990fe20bd417b82690d0a00440be4067805a006c03d84a1083a13442fc826f0a72383404280670a1e206403c81550149019e20e85391c1a13442fc826f00ce1284042806b012633b403c8df481270fb419c882480d7107429c8e0d09a217e4137806b094215e4042828518221aec35a8b8b014a37f404940a599da01e41aa4093903a20a440c8275106101ae250808509a215f418183e500d6060c2c6808d02f61be4058407b805a006c20e84d10bf209bc04680930d7a03dc03d40938016370439980930ff102360bf826902aa096a03dc539083a383403d800b09421374286873310521fe448c84bf03021bbc36f88f280f7107460886bb0afa14e470684d10bf209bc03d8579011a331400584d11bfa1d243ff8093809632bc36f8d36811f14dc0e8408d8fe2066c38186de80f7002c290834509be140c07b8c11044a07e435e86b5171601ec44a8349113101ee33f807b0cea20a203dc3470692249c3fd8e310502118402540678942107429c8e0d0af2226c41781f300ce2184005891b0a1a304435d807b069203dc499407b913633146fe893e807f08cc6ff8b1c803700b4042801b007e07cc0f189451ce6250c137827f0942141c4178df50016048201fc89b003700b420e81e30b8209fc64c8a250036228c40e88a1007e227200dc5c1144a000c20e8c9903c609fc00d883712ae24bc4a6814108c60ea459086a716d5006e2e08a25083a078c13f826f005a02142508c9900f638ec4a5801b0b2e002c431407b80f624b438e882a80f712840f98c9902d220d4033814110ce01ec0258caf08c21a9c362811b16460dfc58f407b833e0794004402d810a107401685c11932289446b888d11aa23440b488ca805b01ec0f1827f04de021446b888d104200b43f9808d011e0ce4462408f98920ab4230860f11a102362508821111a23246fe868111a2022e35e86131be100b604281e304fe134404588c51c52021446884d1096a15f417c849d031210741c880850e2600b40df8caf017604dc15286dd043900b6042888d0a6a10c446b885307d20fb40f7802d119a0294464408b867201ee04288ce807f118c25f84a10a0e18ac608807b1cba00fc0da813d0d76076c1d483af19da193438485cd1bcd021613e81e280ff1444700406b80f2099c469806b07d21baa03cc05d10be01be07b814a80bb01bc42c886902420fe443282990942190402e406f80de21a409088530306216c03c869f0d5a213a03cc869030604844328c110d6a2fe403c8a250192217203cc86910b601e46b186ea80f31704434818310b6219460886bb0afa0d242b988531a46351c42781f3198a37f4431406f90d221941f686eb00d70ce4090405d87da216a02bc16102ca136201accaf00960bac2af8d688067095c39d8138805f0b9422d402198720022006c28b006a01040af80570c8618d414f82a106720cbc1ae81251b12151432d400995c2003400483db01022d02004c06b001200cc5598021167e29fc0778a09015e0034017842b022a39cc0d883bd0fca000c2a6402f80d600240198ab300422cfc53f80ef141202bc5a0806f005e017400181151ce60ef40d8406f80d600240198ab314fe2824057800d08460dd4046405d80d600240198ab30042) (ReplayFast.packedGroup 6 0xa42ff8a490bea042434c85cb16a20dd411581e91691003e5a48001156e2a340608d9302262f1400785ff0bea172c11681291635000601c8a8d15de0104000805b00be292403e85e10e41017e02f80c5020603a201cc0b715dd0006577803916b610ac02f800104262d62000caef07460d7402f805b00722d6c3368e731c4e01ac5aa82d506f2051432c865f0c7e191c15d82b7051202dc19f834300020c2423282af05d62d72035cc830d8a14546968d8302b5017e577805f16b200e45ad842906ea0b741d8865d0c062bbc01c805116b5017e577803916b610ac05b806b00be0e345aa838f06ea2704036851f018e040c601406d80b62bbc52483cb0c0a01f2035c05f071a2d54168836f16a5017e577803916b610ac1ba838d16aa0b4c02d8aef00722d6c02886070bfe0c2431f8d9d1b122d4c1448dda80b7016c01c8b5b02060c64524405b95de00e40408b5a809b02dc16e849e80832bbc01c842b16b500e601c8a53186100e601c87b100822d5401c8aef016e294c5ac82dd00d61c3c5a98e27141a016c026805e80d7294c5ac82dd15de02dc002805a8083294c5ac82d515de010405b805b00721ec202dca8d00622bbc5ac806b1c4e260c5a4815d00b501ae577803113062d245778119048237a202dc06b161d00e657780b707162d641c98b5505aa2bbc1ba8c31093d003e5a48201178a003c5a880390bea17fc02d400f836601b458d822d02ae003c3018113016a02a45978e71149101b60d98a4d0382065c095800880d72d240b2843916b9018e07783c7079e0e242b28b5505ae2d7202dc0b70225014605b8086809312ec25e8988805712b40154001816e0c54000404789a22fb2022c57707c500d62de8034807f0fbc48f809f123500ae17c8caa804b0fec3e44017802e0094259821919d1009600b87ed002e0fbc1498e7300a2026200bc4b300c600940158003030e03e41f5803f008a06bc023823d002d011e2658bad0a7e09ec0418129042901162598063004a00ac265853f07d60fbc5fe8c990b6e163c265853f0006061c07c81af0252020c0538bef00b500ae0318187096606bc03180250526093c1f78e7301ea03e412c81970af600ac70b8ca9034e350c0a180e1079e01141fa80d30092011c339826d186100ae03180251732061c07c84b30af613dc28081fd0b22029c07d802b034e01ac5fe84d30126369c0ea406b80c615ec0d384b30b2200941f78293049e39cc07a8d430286073c1e7828f175a1694022c21b00d50096022806d00c6000c0c380f907d600fc1f784b30af6069c0d781d71a86050c0b7807501ea03ec241851319e604bc07382870246025c27d8025027e128c06740258a2605bc04a855f02d600941fa80ed0d8e0bfc05d8cdf07ae0bc447940ed8976165460585311139025604a84250411033e25d854d0ec604d46fb86cb08c206b2022c06307de00fc1f580f9000601b407a80cf01260112067c26f0f921f1c37e87c280db018c001894700da240a031c0cf00c600fc1f880d792060ce44a340d584c62292068c33911e5026601f83390131033e1f7803f0526026419c8e7280db0ce401f406387d6018c06784b3007e12ec1f780d105e20ce41988c7b12360d243e4857512522184485851103e201b444d893f1cae331436440d187e200fc25d83ef11e60d2447c885707f614442ea8890819f0fc401f80bb91ee0ce4499406387d623341f788c907e200fc03180bb019e03441f8803f0976380c468852d17ce2312068c3f1007e12ec09f82f118f60ce447040cf87f6233a05dc689007e0fbc739833907e223fa04fc339013d02e61f888c4807f00fc4a0406b80d62b942138ae681630fac49e40af87e2240a04fc3f111e502661f88192811322544648589124101fe1118902807f026403f83ef052600fa03fc3ef123e01fc1f88d03090602241f7895511fa24ac357853d0cd61b34605825f129101fe681834901120fc41ba809f0d5e199c03f89510a521eba03fccf30966086443286af0cce0e942bb851118120a6c05c87391292157c2b0820300fd02261f5861712a901b65f78cef011204a403681ae814b26444d483f7133d027e11189728133340c673809f12a20264726409f8132339c14983f111fa255409986fa8133339c04c895105260fc447e8dcf0cd61b344aa83f107de0fec6058097129102666738b930a8a16fc0288003113e14ac07e88fd057231ac6e740978a76097a025c2c50095000e00182a280a3000c02840958006027a049c003035502260018098810b000c28e407b8006090a03cc0030dbd01de00186788057000c0154075800601d2035c42b054d011e0238abe80930aa45334047885a2aaa021c3ff17560782001c04300921d14001875f0e9e1284023850d0a1e1ccc00586f4808f011c39e83e906721ca2023c04707f62e0c2e982530e5a1cdc2968bef0e91000e021807b000601dc3bd400380f2000c20b841b0db5000e001806b00761b5420e872c80f7059c3a7407781aa1074370406b8ef21f2420e80d480932e4c3ac40438086160c2de806b0092105436a40498daa01ac021841b0e06160c00c89a10e5a01dc03d80490f220cd43c7407b8f2a0cd43cc40778f4a0cd43cd40498e8a0ad429b8335065e08bc03b876a8087010c3a7874506720fc4394404380d61eac3d185bd0b4a)))) (q (q (ReplayFast.packedGroup 6 0xa60038944804b001c49d4021800e049a000c00700010076003892e8033001c00c4013800e16f4010400780fa004c6738013003a001c1f8800b01a1001e0038e06803b004c48d800b0099004e1f880810052009401f801306ba0ce40724013802600e40128029003a0b8c2a08044807300fc0148025002600e44ac404586ba011201fc029004a004c01c812d0672255201cc01d067200e4028895080730ce41a48e090cd61b341fd86fb03c214ec495826f0b2602140174013800e009402383fb00520d7401c8867067200fc009404786ba011c027800c804b01341ae8029003a24a414a889b06ba39cc4a082f106920fac4a384bb0a62009446780a303fe016c6b786cb1cad016e2188e03127d009629e807701ea09bc012859c808b12ac03d402991f201144818029002e007447a8577118a05fc47e84a50976010401188f10832224412a8e0304e61ab436588fb09ba184c3468df105de2f944124045825a00a600b835d0325005e1ae80f50019004e4a48017002500761f5802912660fc447c82f1128200746598946803b0074014c3f10052001c022885680530fbc03883f106ea2e4c01485b900fe313c33586cd00b6247c5d5892480b7313c33586cd0672255429780310d86010c23582b1096e37e2014c07107e2148402d8029189e199c2558b610db100a61ba802880b7034448f404d800e2182009c53b0025011e003886a808b22244304027904e09c4449401b831e24f2003c00707e2005c011801b0155004e255806d1b22009a003c023000e02c4003801700be020c035800787de004c0418017000e1fe448f826519122252003c0130106005c00387fd1282099425d8226800f020c0098007008a0fec1a4851103e202f40238948808b011413283fb069214440f88c89017a2274023c04d002e080433240458a22005c03940078026020c00b80070ffa1fe42888072800f0f4400f8013010607c412c804d002e08040bf8265008e14441a480071216250417984a50c32016c49f806104ed001e00b83d1003e011c1a4817f00ca02f406c800709ca01a42638045094a227a034c82700c22432023c17f123e2414252804701b22474030882880270fbc4aa80af0402005c026808300262454332894f00d224941a48511100e12940bf81f10af20bc406a4083810603d4467408381ea234c19c80b8810301c4646407d802e1ff41f887f50672200203ac419119501c603883eb067224da039c6ad0fe100fe260852d17ce00fa038c3eb08ed01b6235845d149a2f52035c2651a060fac64488988027005c4038265124a0d242bb8511128e01341008e0f0cd2199c306824d100e11ac030895517aa004c41c4069896e12e423e894e80cb09cc6dd8b79070d01361f8804d11fe1b644a1404d80460134027c01700360fc4055404d807a06441f58545023e013c1fd804d07de0222031c7f303b2208202fc3eb0ff50136292850b0e6231540038205009a1204066405b898e05fc17985751aca094431886c709150156005885280a3142429280070e6207b411d8bb4809b142c292857507f60d2438881c909d613b411c404780b21b2c605404184961394022403d81ea008e3e68023001900e629283490f5a3822006c7c9001a1efc19c87cc801b0fa401c87c3007a010402680510f820be420b870d1b16011c51587d104de00343d987b50f9a1ee428687cb0116333a028c7c30f921f1c707866b0d7e0fc43e88dc10f9901363e387d30f920fc43e889cb0a621ee2020c03d0f861f1c1a487c900721f3c110850900821f4c0128ca30a4a324c3e8864b0d520d8c11f8bce80831f3c3e487cd066a1f0417c84171b1600340238a2b04de1f2c3d987b51c0a1ee201ec7c30f8e0d243e480390f8a0e941fb87cd007a1f3c1e285090a5201043dc83f10fa2370401b8c590c361f2c32986ab00a901063e787c50f921f4c21185bf048900f63e687c90f8e1f141fb803d0fa614bc6488040807b00f43e087c90f8e1f141fb80470f6612941c18ddf0fa100f619a87c880731f3401c87c30fa61eec01e87c70f72395c36385c51b820f9c3e8403d8fa61f2401e804187e21f4201ec7bb0a1a1ab43dc40398f921f0c01c83f107d21f1c3e88dc10d6a2fe435d850d0f7615e41a480670f820be420b8d8b001a1f2c6f087b880730fc43e487c50fa2370435a8bf907d203243e340338a5e0d2c64986b50b1611d423c8c7a80630e9429783fb171e0a34329848117d100860f280208003348c000402f91a602fc4aa402987e20242007c04b1ad900366778bef02da0b1402584cd065a071c0a38543179201a40a940078aee038a000c0390002001c61840018002001c5ac804d15dd0006577800d00022adc69f8a8c801b001c5ac8001156e0df45aa83751c4e0e9c0358942800f001c0008ab7151a2bbc05b8d84800f0d740008ab7151a003c0388073059e0ba417282ed16aa001c34c8375078a00e45778b5d16aa2d4c0008ab7151a00c401e802916360a5c587815f001a0192014c031007a0564603400796ba000455b8a8d006217dc2fd85eb0072027423d82bd16362c3c5a4811d000e0804019400f86ba2bbc05b8a0d0052003c0008ab7151a0304018803d01de07a41558063005e0dd45ae8b5501b617ec60280ad02a2058c52480c3165d00a60008ab7151a2d6c21580510f92) (ReplayFast.packedGroup 6 0x4e0008003003e242c0018e670006004c000c023002209640018019005200046e080250d6a00d45fc8021019224c2010c09b000e106464b400187a2004401c8001000e000c01089250afe00cc00a8419122d00a601180110072096400c80010052246a00cc0070032317c014c0230022251c00184a10d021ad45b78e5711350066011801d00320094008802907ea000c6e086bb0c7a0d242868007096a00e417c831105360d8c1d1803a8053000c6e086bb0c7a143400384b50022005420c89311bde0a6c70f4025800614340118011000e37941fd86ad002a106444b40198022001c001801907f6005420c89171ca601e40c1401d87da001a00ccd07000f00bc0034017905e205444d4013803e251a003c0d7007a004c0018007002e000c01e8007003207141fd88611136028c0f540078006001c0098019001624642bf81c4800f0d740098050800701f41f4802500060074003806100522eac14886cc800700a4001800700c20fec04440038006008c07b80250052001c030802d0dfa0112001c0030111004e07b80228007001c03084bb00061654298806a800700a436382ff0006001c030802d00260114357808300ee00ac00c4003800e0184011800301ea01da001c029004603dc012800700c20fec2cd80390cd600b402286fb0106006420c8003139a2d8c6a38282800f001c024402d867200c200ac039007600b41f483ed002a028448c4015805a0fa400a850d04a60cd429680a1124e24240258934805b0fa41f684a1127a377c4924015805a0dd400a402d87d20fb449e84f31231005601c83ed00760f142a283ed002a0284492401586760cf401b803907da06ec00f82f9094214346f28dc118b200b43ae86bb0d6a194c34a863d17f237bc1e9829b0902355c1d18999064607a41588b4f0702015c29b8014806f0fb448b8931139614c444b401f866a01041e8801f006e2452020c3d1003e01044828915139614c4449404189422e0c3208924807f1a3c4834037838a00c61f68018802f005c42f4019801a00640118011048d0066481802301ea2244462806d0032113c42b401991222314139806d003223cc2868533001900be00380aa801f003c01e819c801f003c01780311ce600dc08888ab034a1ad45fc80c8806f069435a8bf9019225d2018c3351ce500be007802300f6382c739802f066a069435e867f0b6a044401b88ac805f00f4040400f80460044488833512850026133800e800f00440114005804600bc002800701ea00e40f280630011001e0038005005e09bc01182790072000446c888d01fe2322003c0050046001c13c8068800f00bc0094005805e017c01c8013000a00240e1806104b20004011804900fa104c64b805308320ac40148045004a00c400e400580be01f412c802f0072008c02f8013000209bc003809b000a01c41f4803904b208040ef81dd00520184039804500fe01ac01285311af207cc1fd859b06761b242e386570c3e010c02e801d085e10640a6400787d2096401c8001000e016c023803f0fe201340db804e800f001c252817f0052018402280650082009202fc02f00be201c017805f04de02340f988a480bf12ec13782290016128413787f11af21b1c2e286810ff101765de808480870ffc5c083c906763082017c02300220124137802304fe00f400880f7001600bc48d890b1266143425083491aea1a0435e861306321ff40de882e805f0cd446388930fee345c482402d8a1a37043278d0a8033002c0064017927a23342278898801f01bc043400d8046003402e8019004600b40218951005e255402f8507069a022c0078c4b0b0a005c06f800311f9003e04886bb0d6a19345b78d41001e03d4079400f80be141c04883fb0e22302c23a8949001e22bc0e683a30125022e048888507f6022c35a8b6f0e22302c3388949001f1064007408b80be32fc045402f92a214944d788c2805b010c011802f00be25442838dc71066255444f851b005900be021895101e600bc08040438032010c4aa834d0a7a087c4a0802f8122017c01783ed0c9223f2021c0190772145c2b88019008600e42b540938122017c1fd8b830b0a1ad45b78c0b129236c448740438032008c1dc853d007206840bc80dd0962082c20c81ca803300640114017802e017a00cc043001b0064006891f07da02ca021c92b0072250404883d1014a017c1a5809319b2139c5ed8c45188e194c282895112aa1d8402184b70351024e006802d123d022e006808b10f5024649b83e500b9022e1f6887280bb003448f401787da2022006c35d001a03dc49b894100ba005c02f850d0196255202ec01901ee005c12c805f128214341ae8573126e243c44f80e50692383c0f986670cd6331435f89490c5e2004045826703160172045cceb00bd005e00b88d28113008c07b80248003002c000408780ba217a042cc21046900ce20280328093019419a8028800f001c0244035800e00d2008c007002101be003806e80bb001c02e4083800e0922040c007031901fe00381f680fb001c075407b800e36ca03bc007182901ce003875480e3001c402406d800e2402035c007114501a600388d680cb001c4894061800e256a02fc00712a5016e003881680a3001c1f9404f800e2042026c0071019011e0038812808b001c491403f800e203a01cc0070b79)) (q (ReplayFast.packedGroup 3 0x2400184a10016162c35a8b8b17f2008c0098e5504b6209c2448e0b007d002e000890b003a008c009800100060f440078539000a060c00484a11236161c31c86b507ea2e2c7068016800b006400f87fd0006000400980090016006400f890b094205fc002891b1bf618e435e83f500b2354449f401f803e000400c80090016000c19a87f7120a008c00983d1001e14e470683f50dad007e0008009000637ec19a86b51716209c40a8176803301e4003400984b2000c004800b0032000448283351235006612c8003001209a400384a106921a0435a8bf90032019c03c87fc803300040018259001209a400380790fed) (q (ReplayFast.packedGroup 2 0x4002802312660044445400587d2001a000c00500022d7a002c02301ea008c19a8001000e000c4638005002223641fd85d300ea0052002c0030a1a143c02a88c88003002c19a800900061284005858b00460014009800110b207c400b800f0002009a00bc50f1c16241c0478892801f0014000885903e2) (ReplayFast.packedGroup 0 0x3401e800707d20014000801b0002001449e8003003a24642868260800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19752 : (runProg 6 (evenMask 217) (s19752,get4 s19752 0) p19752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h12 h15 h32 h40 h64 h77 h78 h91 h96 h110 h112 h114 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u80 := (R u110 (R u78 (R u77 Z682 77) 78) 110)
  have u74 := (R u110 (R u78 (R u77 Z685 77) 78) 110)
  have u70 := (R u110 (R u78 (R u77 Z687 77) 78) 110)
  have u94 := (R u110 (R u78 (R u77 Z688 77) 78) 110)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s19752 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1288,(R Z6818 u70 70),Z1288,Z1288⟩,Z2409,Z3470⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z5386 u120 120),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7123 u74 74),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2728 53),Z3792⟩,⟨⟨(R u77 Z651 77),(R (R Z5596 u32 32) u96 96),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u117 Z1909 117),(R (R Z7488 u64 64) u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2944 121),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u53 Z1038 53),Z5724,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2210,(R u121 (R u117 Z3149 117) 121),Z4554⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5222 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z6896 u74 74),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R Z2449 u112 112),Z3579⟩,⟨⟨Z330,(R (R (R Z5440 u32 32) u91 91) u96 96),Z330,Z330⟩,⟨(R Z1736 u50 50),(R (R Z7171 u64 64) u74 74),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u53 Z2755 53),Z3837⟩,⟨⟨(R u65 Z845 65),(R (R Z5614 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2021,(R Z7626 u64 64),Z2021,Z2021⟩,(R u121 (R u114 Z2981 114) 121),Z4411⟩,⟨⟨Z1098,(R (R Z5819 u112 112) u120 120),Z1098,Z1098⟩,Z2241,Z3243,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5261 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1409,Z6977,Z1409,Z1409⟩,(R u114 (R Z2608 u113 113) 114),Z3647⟩,⟨⟨(R u1 Z389 1),(R (R Z5493 u91 91) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1803,(R Z7291 u64 64),Z1803,Z1803⟩,(R u53 Z2817 53),Z3879⟩,⟨⟨Z935,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z935,Z935⟩,⟨(R u40 Z2053 40),(R Z7686 u64 64),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u121 Z3037 121),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z1160,(R (R Z6568 u64 64) u94 94),Z1160,Z1160⟩,Z2282,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z4980 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u77 Z1487 77),(R (R Z7071 u74 74) u80 80),(R u77 Z1487 77),(R u77 Z1487 77)⟩,Z2666,Z3732⟩,⟨⟨(R Z540 u91 91),(R Z5552 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z7433 u64 64) u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2918 57),(R (R Z4108 u15 15) u120 120)⟩,⟨⟨(R u4 Z987 4),Z5670,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2151,Z7794,Z2151,Z2151⟩,Z3096,Z4470⟩,⟨⟨(R Z1203 u32 32),(R (R Z6746 u70 70) u74 74),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u77 Z2334 77),Z3382,(R (R Z5032 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5134 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1299,(R (R Z6828 u64 64) u70 70),Z1299,Z1299⟩,Z2418,Z3495⟩,⟨⟨(R Z254 u14 14),(R Z5414 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1659,(R (R Z7132 u74 74) u94 94),Z1659,Z1659⟩,(R u53 Z2735 53),Z3803⟩,⟨⟨(R u77 Z745 77),(R (R Z5600 u32 32) u96 96),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1924,(R Z7511 u64 64),Z1924,Z1924⟩,(R u57 Z2949 57),(R Z4333 u91 91)⟩,⟨⟨(R u117 Z1059 117),Z5752,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2220,(R (R Z3181 u46 46) u64 64),Z4579⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5237 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1346,Z6910,Z1346,Z1346⟩,Z2461,Z3589⟩,⟨⟨(R u4 Z339 4),(R Z5454 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u114 Z1750 114),(R Z7200 u80 80),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u53 Z2762 53),Z3858⟩,⟨⟨Z885,(R (R (R Z5618 u32 32) u96 96) u112 112),Z885,Z885⟩,⟨(R Z2027 u104 104),Z7641,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u57 Z3002 57),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R Z1124 u94 94),(R Z5834 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2248,Z3247,(R Z4714 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5294 u112 112) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1435,(R (R Z7000 u64 64) u94 94),Z1435,Z1435⟩,Z2613,Z3696⟩,⟨⟨(R u65 Z428 65),(R (R Z5511 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1814,(R Z7400 u80 80),Z1814,Z1814⟩,(R u53 Z2821 53),Z3883⟩,⟨⟨Z966,(R (R (R Z5643 u32 32) u96 96) u120 120),Z966,Z966⟩,⟨(R u57 Z2089 57),(R (R Z7696 u64 64) u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3073 u64 64),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨Z1174,Z6677,Z1174,Z1174⟩,(R Z2291 u112 112),Z3341,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5350 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1509,(R (R Z7080 u74 74) u80 80),Z1509,Z1509⟩,(R Z2692 u50 50),Z3738⟩,⟨⟨(R Z545 u91 91),(R (R Z5568 u112 112) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u68 Z1859 68),(R Z7442 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2922 57),(R Z4162 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R Z5683 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u110 Z2163 110),(R Z7847 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3100,(R Z4498 u120 120)⟩,⟨⟨(R (R Z1233 u96 96) u120 120),(R Z6762 u70 70),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u110 (R u78 Z2383 78) 110),Z3412,(R (R Z5047 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z6861 u70 70),Z1307,Z1307⟩,Z2441,Z3538⟩,⟨⟨(R Z306 u15 15),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u65 Z1694 65),(R (R Z7144 u64 64) u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2740 117),Z3823⟩,⟨⟨(R Z756 u80 80),(R (R Z5605 u32 32) u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R Z1973 u70 70) u104 104),Z7567,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,(R u57 Z2956 57),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z5792 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2230,(R Z3206 u94 94),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5242 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1358,(R Z6934 u80 80),Z1358,Z1358⟩,(R u57 (R u53 Z2518 53) 57),Z3596⟩,⟨⟨(R u4 Z346 4),(R Z5473 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1765,Z7230,Z1765,Z1765⟩,(R u117 Z2787 117),Z3866⟩,⟨⟨(R u114 Z899 114),(R (R Z5624 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u40 Z2033 40),(R Z7659 u64 64),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u57 Z3012 57),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R (R Z6028 u64 64) u70 70),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,(R Z2264 u12 12),Z3259,Z4727⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5323 u91 91) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7035 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2635,Z3716⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5516 u32 32) u96 96),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u4 Z1822 4),(R Z7415 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2846 117),(R Z3915 u91 91)⟩,⟨⟨Z970,(R (R (R Z5647 u32 32) u96 96) u120 120),Z970,Z970⟩,⟨(R u121 Z2117 121),(R (R Z7740 u64 64) u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3085,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z1179,(R Z6719 u70 70),Z1179,Z1179⟩,Z2295,Z3355,(R (R (R Z4989 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5358,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1564,(R Z7095 u74 74),Z1564,Z1564⟩,(R u114 Z2707 114),Z3758⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z5587 u32 32) u96 96),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u53 Z1879 53),(R (R Z7460 u64 64) u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2929 57),(R Z4226 u112 112)⟩,⟨⟨(R u68 Z1010 68),Z5701,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u110 Z2174 110),Z3104,Z4508⟩,⟨⟨(R u57 Z1242 57),(R (R Z6781 u70 70) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u110 (R u78 Z2394 78) 110),Z3418,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5195 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z6886 u74 74) u80 80),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,Z2445,Z3550⟩,⟨⟨Z322,(R (R (R Z5435 u32 32) u91 91) u96 96),Z322,Z322⟩,⟨(R Z1706 u113 113),(R Z7156 u74 74),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2749 117),Z3829⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R (R Z5609 u32 32) u96 96),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨(R u40 Z1986 40),Z7586,(R u40 Z1986 40),(R u40 Z1986 40)⟩,(R u121 Z2976 121),Z4382⟩,⟨⟨Z1087,(R (R Z5798 u112 112) u120 120),Z1087,Z1087⟩,Z2237,(R Z3234 u64 64),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5246 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1367,(R (R Z6945 u64 64) u80 80),Z1367,Z1367⟩,(R u114 Z2602 114),Z3635⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R Z5484 u91 91) u120 120),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1788,Z7270,Z1788,Z1788⟩,(R u53 Z2807 53),Z3875⟩,⟨⟨Z911,(R (R Z5629 u32 32) u96 96),Z911,Z911⟩,⟨(R u40 Z2044 40),(R Z7672 u64 64),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u121 Z3026 121),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z1146,(R Z6489 u64 64),Z1146,Z1146⟩,Z2271,Z3291,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5341 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1447,(R Z7051 u74 74),Z1447,Z1447⟩,(R Z2660 u113 113),Z3725⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5520 u32 32) u96 96),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z7423 u80 80),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,(R Z2881 u64 64),(R Z4078 u15 15)⟩,⟨⟨(R u4 Z980 4),(R (R Z5651 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2125 121),(R (R Z7762 u64 64) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3090,(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z1186,(R (R Z6737 u70 70) u74 74),Z1186,Z1186⟩,(R (R Z2320 u13 13) u46 46),Z3375,(R Z5021 u15 15)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5369 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1593,(R Z7110 u74 74),Z1593,Z1593⟩,(R u53 Z2724 53),Z3784⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u117 Z1900 117),(R Z7481 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2937 121),Z4268⟩,⟨⟨(R u68 Z1016 68),Z5714,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2194,(R u57 (R u53 Z3123 53) 57),(R Z4528 u112 112)⟩,⟨⟨(R u121 Z1270 121),(R (R (R Z6792 u64 64) u70 70) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2403,Z3425,(R (R Z5117 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5124 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1289,(R Z6821 u70 70),Z1289,Z1289⟩,Z2412,Z3471⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z5390 u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7126 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2729 53),Z3795⟩,⟨⟨(R u77 Z742 77),(R (R Z5597 u32 32) u96 96),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u117 Z1911 117),Z7501,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 (R Z2945 u113 113) 121),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z5725 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2212,Z3158,Z4570⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5228 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1342,(R Z6899 u74 74),Z1342,Z1342⟩,(R Z2450 u112 112),Z3583⟩,⟨⟨Z332,(R (R (R Z5441 u32 32) u91 91) u96 96),Z332,Z332⟩,⟨(R Z1738 u50 50),(R (R Z7172 u64 64) u74 74),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u53 Z2756 53),Z3839⟩,⟨⟨(R u65 Z849 65),(R (R Z5615 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2024 u104 104),(R Z7631 u64 64),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z2982 121),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨Z1103,(R Z5821 u112 112),Z1103,Z1103⟩,Z2242,Z3244,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5283,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z6981 u64 64),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,(R u114 (R Z2609 u113 113) 114),Z3651⟩,⟨⟨(R u1 Z401 1),(R (R Z5505 u91 91) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1805,(R Z7292 u64 64),Z1805,Z1805⟩,(R u53 Z2818 53),Z3880⟩,⟨⟨Z938,(R (R (R Z5635 u32 32) u96 96) u112 112),Z938,Z938⟩,⟨(R u40 Z2055 40),(R Z7687 u64 64),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u121 Z3039 121),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨Z1163,(R Z6597 u64 64),Z1163,Z1163⟩,Z2284,Z3325,(R (R (R Z4981 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5347 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1495 u94 94),(R (R (R Z7072 u74 74) u80 80) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2671,Z3733⟩,⟨⟨Z541,Z5557,Z541,Z541⟩,⟨(R u68 Z1848 68),(R (R Z7434 u80 80) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2919 57),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z5675,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2157 u46 46),(R Z7795 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3097,Z4472⟩,⟨⟨Z1209,(R (R (R Z6747 u64 64) u70 70) u74 74),Z1209,Z1209⟩,(R u110 Z2379 110),Z3384,(R Z5035 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5141 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1300,(R (R Z6838 u64 64) u70 70),Z1300,Z1300⟩,Z2438,Z3501⟩,⟨⟨(R Z302 u15 15),Z5417,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z7135 u74 74) u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2736 53),Z3805⟩,⟨⟨(R u77 Z746 77),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u40 Z1937 40),Z7520,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u57 Z2950 57),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u117 Z1062 117),(R Z5772 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2222,(R (R Z3182 u46 46) u64 64),Z4590⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5238 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1347,(R Z6916 u64 64),Z1347,Z1347⟩,(R u40 Z2463 40),Z3591⟩,⟨⟨(R u4 Z340 4),(R Z5455 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u114 Z1752 114),(R (R Z7201 u64 64) u80 80),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u117 (R u114 Z2784 114) 117),Z3859⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z2028 u104 104),(R Z7642 u64 64),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u57 Z3003 57),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z1125 u70 70),Z5837,(R Z1125 u70 70),(R Z1125 u70 70)⟩,Z2254,Z3256,(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5296 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1436,(R Z7015 u64 64),Z1436,Z1436⟩,Z2621,Z3707⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5512 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1815,(R (R Z7401 u80 80) u94 94),Z1815,Z1815⟩,(R u117 Z2843 117),Z3884⟩,⟨⟨(R Z967 u91 91),(R (R Z5644 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2095 57),Z7724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3074 u64 64),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩,⟨⟨Z1176,(R Z6685 u64 64),Z1176,Z1176⟩,Z2292,Z3351,(R (R (R Z4986 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5351 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1518,(R (R (R Z7081 u64 64) u74 74) u80 80),Z1518,Z1518⟩,(R u114 Z2694 114),Z3739⟩,⟨⟨(R u68 Z580 68),(R Z5570 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1860 68),(R (R Z7443 u64 64) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2926 57),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z5684,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2164,(R Z7848 u64 64),Z2164,Z2164⟩,Z3101,(R Z4500 u120 120)⟩,⟨⟨(R (R Z1234 u96 96) u120 120),(R (R Z6763 u64 64) u70 70),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u110 (R u78 Z2384 78) 110),Z3413,(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5176 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1311,(R Z6876 u70 70),Z1311,Z1311⟩,Z2442,Z3540⟩,⟨⟨Z315,(R (R (R Z5432 u32 32) u91 91) u96 96),Z315,Z315⟩,⟨(R u65 Z1698 65),(R Z7147 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2741 117),Z3826⟩,⟨⟨(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),(R (R Z5606 u32 32) u96 96),(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32),(R (R (R (R Z779 u12 12) u14 14) u15 15) u32 32)⟩,⟨Z1977,Z7573,Z1977,Z1977⟩,(R u121 Z2973 121),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),Z5793,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2233,Z3211,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1363,(R Z6935 u80 80),Z1363,Z1363⟩,(R u114 Z2598 114),Z3601⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R (R Z5474 u91 91) u112 112),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1773,(R Z7237 u64 64),Z1773,Z1773⟩,(R u117 Z2788 117),Z3868⟩,⟨⟨(R u114 Z903 114),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u40 Z2036 40),Z7662,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u57 Z3013 57),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨Z1129,(R Z6100 u64 64),Z1129,Z1129⟩,(R Z2266 u12 12),Z3260,(R (R (R Z4908 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5327 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1444 u91 91),(R Z7036 u64 64),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2639,Z3718⟩,⟨⟨(R Z465 u14 14),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z7416 u80 80),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,(R u117 Z2847 117),(R (R (R Z4070 u15 15) u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2119 121),(R (R Z7747 u64 64) u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3086,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z1180,(R (R Z6731 u70 70) u74 74),Z1180,Z1180⟩,(R Z2316 u46 46),Z3357,(R (R (R Z4990 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5359 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1566,(R Z7105 u74 74),Z1566,Z1566⟩,(R Z2717 u120 120),Z3759⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z5588 u32 32) u96 96),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u53 Z1885 53),(R Z7466 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2930 121),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R Z5704 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2186 u74 74),(R u57 (R u53 Z3110 53) 57),Z4518⟩,⟨⟨(R u57 Z1248 57),(R (R Z6782 u70 70) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u110 Z2395 110) u112 112),Z3420,(R (R Z5102 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5204 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z6890 u74 74),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,Z2446,Z3566⟩,⟨⟨Z327,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z327,Z327⟩,⟨Z1712,(R Z7165 u74 74),Z1712,Z1712⟩,(R u117 Z2751 117),Z3830⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1995,(R (R Z7596 u64 64) u94 94),Z1995,Z1995⟩,(R u121 (R u114 Z2977 114) 121),Z4386⟩,⟨⟨Z1088,(R Z5800 u112 112),Z1088,Z1088⟩,Z2238,(R Z3235 u64 64),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5247,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1394,Z6954,Z1394,Z1394⟩,(R u114 Z2605 114),Z3637⟩,⟨⟨(R u68 Z366 68),(R Z5486 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1790,(R Z7271 u64 64),Z1790,Z1790⟩,(R u53 Z2808 53),Z3876⟩,⟨⟨Z917,(R (R Z5630 u32 32) u96 96),Z917,Z917⟩,⟨(R u40 Z2047 40),Z7679,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z3027 121),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z1151,(R Z6491 u64 64),Z1151,Z1151⟩,Z2272,(R (R Z3313 u96 96) u112 112),(R (R (R Z4966 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5342 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1469,(R (R Z7068 u74 74) u80 80),Z1469,Z1469⟩,(R Z2661 u113 113),Z3726⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5521,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u4 Z1834 4),(R (R Z7424 u80 80) u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2914 57),(R Z4080 u15 15)⟩,⟨⟨(R u4 Z982 4),(R (R Z5652 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2131,(R (R Z7767 u64 64) u94 94),Z2131,Z2131⟩,Z3092,(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z1192,(R (R (R Z6738 u70 70) u74 74) u94 94),Z1192,Z1192⟩,(R u110 (R u77 Z2325 77) 110),Z3376,(R (R Z5022 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R Z5378 u120 120),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1594,(R Z7113 u74 74),Z1594,Z1594⟩,(R u53 Z2725 53),Z3786⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z5593 u32 32) u96 96),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u117 Z1903 117),(R (R Z7482 u64 64) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2938 121),Z4274⟩,⟨⟨Z1023,Z5715,Z1023,Z1023⟩,Z2196,(R u121 (R u117 Z3136 117) 121),(R Z4540 u120 120)⟩,⟨⟨(R u121 Z1271 121),(R Z6801 u70 70),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2404,Z3427,(R (R Z5119 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5125 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1291,(R Z6824 u70 70),Z1291,Z1291⟩,Z2413,Z3472⟩,⟨⟨(R Z249 u14 14),(R (R Z5399 u112 112) u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7127 u64 64) u74 74),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2731 53),Z3797⟩,⟨⟨(R u77 Z743 77),(R (R Z5598 u32 32) u96 96),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u117 Z1913 117),(R Z7502 u94 94),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2946,(R Z4322 u91 91)⟩,⟨⟨(R u117 Z1056 117),Z5731,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2213,(R (R Z3179 u46 46) u64 64),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5235 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1343,(R (R Z6900 u64 64) u74 74),Z1343,Z1343⟩,(R Z2451 u112 112),Z3585⟩,⟨⟨Z334,(R (R (R Z5442 u32 32) u91 91) u96 96),Z334,Z334⟩,⟨(R u114 Z1744 114),(R Z7189 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2757 53),Z3840⟩,⟨⟨(R u65 Z851 65),(R (R Z5616 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2025 u104 104),(R Z7633 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u57 Z3000 57),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z1115,(R Z5822 u112 112),Z1115,Z1115⟩,Z2243,Z3245,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5289,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z6991 u64 64),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,(R u114 (R Z2610 u113 113) 114),Z3690⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5509 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1808,(R Z7398 u80 80),Z1808,Z1808⟩,(R u53 Z2819 53),Z3881⟩,⟨⟨Z956,(R (R (R Z5636 u32 32) u96 96) u112 112),Z956,Z956⟩,⟨Z2083,(R Z7692 u94 94),Z2083,Z2083⟩,Z3052,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨Z1165,(R Z6628 u64 64),Z1165,Z1165⟩,(R Z2289 u112 112),Z3331,(R (R (R Z4982 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1505,(R (R Z7074 u74 74) u80 80),Z1505,Z1505⟩,Z2673,Z3735⟩,⟨⟨(R Z543 u91 91),Z5563,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1853 68),(R Z7439 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2920 57),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),Z5677,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2159 u46 46),Z7801,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3098,Z4478⟩,⟨⟨(R (R Z1230 u96 96) u120 120),(R (R Z6749 u70 70) u80 80),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u110 (R u78 Z2381 78) 110),Z3385,(R (R (R Z5038 u15 15) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5146,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1302,(R (R (R Z6847 u64 64) u70 70) u94 94),Z1302,Z1302⟩,Z2439,Z3531⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2737 117),Z3806⟩,⟨⟨(R u77 Z747 77),(R (R Z5603 u32 32) u96 96),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u110 Z1955 110),(R Z7529 u94 94),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z2952 57),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R Z5789 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2224,(R Z3183 u46 46),(R Z4594 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5239 u32 32) u96 96),Z35,Z35⟩,⟨Z1349,(R Z6932 u80 80),Z1349,Z1349⟩,(R u40 Z2472 40),Z3593⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z5459 u91 91),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u114 Z1755 114),Z7220,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u117 (R u114 Z2785 114) 117),Z3860⟩,⟨⟨Z895,(R (R Z5622 u32 32) u96 96),Z895,Z895⟩,⟨Z2029,(R Z7643 u94 94),Z2029,Z2029⟩,(R u57 Z3010 57),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R (R Z1126 u70 70) u94 94),(R (R Z5849 u112 112) u120 120),(R (R Z1126 u70 70) u94 94),(R (R Z1126 u70 70) u94 94)⟩,Z2256,Z3257,(R Z4718 u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5297 u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7021 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2623,Z3710⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5513 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1816,(R Z7409 u80 80),Z1816,Z1816⟩,(R u117 Z2844 117),Z3885⟩,⟨⟨(R Z968 u91 91),(R (R Z5645 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2112 121),(R Z7726 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3075 u64 64),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩,⟨⟨Z1177,(R Z6708 u64 64),Z1177,Z1177⟩,(R Z2293 u112 112),Z3352,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5354,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7083 u74 74),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2700,Z3741⟩,⟨⟨(R u68 Z581 68),(R Z5571 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1864 68),(R (R Z7451 u80 80) u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z5685,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u110 Z2167 110),Z3102,Z4502⟩,⟨⟨Z1235,(R (R Z6779 u70 70) u80 80),Z1235,Z1235⟩,(R u110 (R u78 Z2392 78) 110),Z3415,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5189 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R (R Z6882 u64 64) u70 70),Z1316,Z1316⟩,Z2443,Z3546⟩,⟨⟨Z316,(R (R (R Z5433 u32 32) u91 91) u96 96),Z316,Z316⟩,⟨(R u65 Z1700 65),(R Z7150 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2744 117),Z3827⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u15 15),(R (R Z5607 u32 32) u96 96),(R (R (R Z780 u12 12) u14 14) u15 15),(R (R (R Z780 u12 12) u14 14) u15 15)⟩,⟨(R u40 Z1982 40),Z7576,(R u40 Z1982 40),(R u40 Z1982 40)⟩,(R u121 (R u114 Z2974 114) 121),Z4374⟩,⟨⟨Z1070,Z5794,Z1070,Z1070⟩,Z2235,(R Z3232 u64 64),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5244 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1364,(R Z6938 u80 80),Z1364,Z1364⟩,(R u114 Z2599 114),Z3613⟩,⟨⟨(R u4 Z351 4),(R Z5476 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1782,(R Z7247 u64 64),Z1782,Z1782⟩,(R u117 Z2789 117),Z3873⟩,⟨⟨(R u114 Z905 114),(R (R Z5627 u32 32) u96 96),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u40 Z2038 40),Z7665,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u57 Z3014 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z1134,(R (R Z6168 u64 64) u74 74),Z1134,Z1134⟩,(R Z2267 u12 12),Z3261,(R (R (R Z4924 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5336 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7038 u74 74) u80 80),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2649,Z3719⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z5518 u32 32) u96 96),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u4 Z1827 4),(R Z7420 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2848 117),(R (R (R Z4072 u15 15) u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2121 121),(R (R Z7753 u64 64) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3087,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z1181,(R (R (R Z6733 u70 70) u74 74) u80 80),Z1181,Z1181⟩,(R (R Z2318 u13 13) u46 46),Z3359,(R Z4991 u15 15)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5360,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1568,(R Z7107 u74 74),Z1568,Z1568⟩,(R u53 Z2721 53),Z3762⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z5589 u32 32) u96 96),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u53 Z1888 53),(R (R Z7467 u64 64) u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2933 121),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z5708,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2189,(R u57 (R u53 Z3116 53) 57),Z4522⟩,⟨⟨(R u57 Z1254 57),(R (R Z6785 u70 70) u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2401,Z3422,(R (R Z5115 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1338 u74 74),(R (R Z6891 u74 74) u94 94),(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2447,Z3574⟩,⟨⟨Z328,(R (R (R Z5438 u32 32) u91 91) u96 96),Z328,Z328⟩,⟨Z1734,(R (R Z7166 u64 64) u74 74),Z1734,Z1734⟩,(R u117 (R Z2752 u113 113) 117),Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5612 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2014,Z7602,Z2014,Z2014⟩,(R u121 Z2979 121),(R Z4394 u112 112)⟩,⟨⟨Z1090,(R Z5801 u112 112),Z1090,Z1090⟩,Z2239,Z3237,(R (R Z4658 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5251 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1398,(R Z6958 u64 64),Z1398,Z1398⟩,(R u114 Z2606 114),Z3641⟩,⟨⟨(R (R (R Z384 u70 70) u80 80) u104 104),(R (R (R Z5490 u91 91) u112 112) u120 120),(R (R (R Z384 u70 70) u80 80) u104 104),(R (R (R Z384 u70 70) u80 80) u104 104)⟩,⟨Z1797,Z7285,Z1797,Z1797⟩,(R u53 Z2809 53),Z3877⟩,⟨⟨Z924,(R (R Z5631 u32 32) u96 96),Z924,Z924⟩,⟨(R u40 Z2050 40),Z7680,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u121 Z3028 121),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z1153,(R Z6492 u64 64),Z1153,Z1153⟩,Z2276,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z4975 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5343 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1473 u13 13),(R (R Z7069 u74 74) u80 80),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R Z2663 u113 113),Z3727⟩,⟨⟨Z526,(R Z5525 u112 112),Z526,Z526⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z7426 u80 80),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,(R u57 Z2916 57),(R Z4090 u15 15)⟩,⟨⟨(R u4 Z984 4),Z5660,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2136,(R (R Z7768 u64 64) u94 94),Z2136,Z2136⟩,Z3094,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z1195,(R (R Z6740 u70 70) u74 74),Z1195,Z1195⟩,(R u110 (R u77 Z2328 77) 110),Z3378,(R Z5028 u15 15)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5382,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1595,(R Z7116 u74 74),Z1595,Z1595⟩,(R u53 Z2726 53),Z3787⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u117 Z1905 117),(R Z7486 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2940 121),(R Z4298 u120 120)⟩,⟨⟨(R u53 Z1027 53),Z5717,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2198,(R u121 (R u117 Z3142 117) 121),Z4542⟩,⟨⟨(R u121 Z1279 121),(R (R Z6805 u64 64) u70 70),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2406,Z3428,(R (R (R Z5120 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5126 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1294,(R Z6827 u70 70),Z1294,Z1294⟩,Z2415,Z3475⟩,⟨⟨(R Z250 u14 14),(R Z5401 u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7129 u74 74) u94 94),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2732 53),Z3799⟩,⟨⟨(R u77 Z744 77),(R (R Z5599 u32 32) u96 96),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1919,Z7510,Z1919,Z1919⟩,(R u57 Z2947 57),(R Z4330 u91 91)⟩,⟨⟨(R u117 Z1058 117),(R Z5737 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2216,(R Z3180 u64 64),(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5236 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1344,(R Z6902 u80 80),Z1344,Z1344⟩,(R u40 Z2459 40),Z3586⟩,⟨⟨(R u4 Z335 4),(R Z5445 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u114 Z1746 114),(R Z7190 u80 80),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2761 53),Z3854⟩,⟨⟨Z864,(R (R Z5617 u32 32) u96 96),Z864,Z864⟩,⟨(R Z2026 u104 104),Z7635,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z3001 57),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R (R Z1123 u70 70) u94 94),(R Z5833 u120 120),(R (R Z1123 u70 70) u94 94),(R (R Z1123 u70 70) u94 94)⟩,Z2245,Z3246,Z4699⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5290,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z6996 u94 94),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,(R u114 (R Z2611 u113 113) 114),Z3692⟩,⟨⟨(R u65 Z427 65),(R (R Z5510 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1813,(R Z7399 u80 80),Z1813,Z1813⟩,(R u53 Z2820 53),Z3882⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2086 57),(R Z7695 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3072,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z1172,(R Z6652 u64 64),Z1172,Z1172⟩,(R Z2290 u112 112),Z3337,(R (R (R Z4983 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5349 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1507,(R (R Z7079 u74 74) u80 80),Z1507,Z1507⟩,(R Z2690 u50 50),Z3737⟩,⟨⟨(R Z544 u91 91),Z5564,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u68 Z1854 68),(R Z7441 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2921 57),Z4142⟩,⟨⟨(R u68 Z999 68),Z5678,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2161 u46 46),(R Z7831 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3099,(R Z4486 u112 112)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),(R Z6752 u70 70),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u110 Z2382 110),Z3386,(R (R Z5041 u15 15) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5155,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1305,(R (R Z6855 u64 64) u70 70),Z1305,Z1305⟩,Z2440,Z3536⟩,⟨⟨Z304,(R (R Z5424 u91 91) u112 112),Z304,Z304⟩,⟨(R u65 Z1692 65),(R Z7143 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2739 117),Z3809⟩,⟨⟨Z750,(R (R (R Z5604 u32 32) u96 96) u120 120),Z750,Z750⟩,⟨(R u110 Z1967 110),(R (R Z7530 u64 64) u94 94),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u57 Z2953 57),(R Z4359 u91 91)⟩,⟨⟨(R u117 Z1065 117),Z5791,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2225,(R u110 Z3196 110),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1353,(R Z6933 u80 80),Z1353,Z1353⟩,(R (R Z2477 u46 46) u64 64),Z3594⟩,⟨⟨(R u4 Z345 4),(R (R Z5460 u91 91) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1760,Z7227,Z1760,Z1760⟩,(R u117 (R u114 Z2786 114) 117),Z3861⟩,⟨⟨(R u114 Z897 114),(R (R Z5623 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 Z2032 40),(R (R Z7651 u64 64) u94 94),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u57 Z3011 57),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R (R Z1127 u70 70) u94 94),(R Z5870 u120 120),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,Z2259,Z3258,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7030 u64 64),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,Z2634,Z3713⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1818,(R Z7411 u80 80),Z1818,Z1818⟩,(R u117 Z2845 117),Z3886⟩,⟨⟨(R Z969 u91 91),(R (R Z5646 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2115 121),(R Z7731 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3084,(R (R (R Z4456 u32 32) u96 96) u120 120)⟩,⟨⟨Z1178,(R (R Z6716 u70 70) u80 80),Z1178,Z1178⟩,(R Z2294 u112 112),Z3353,(R (R (R Z4988 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5356 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1553,(R Z7093 u74 74),Z1553,Z1553⟩,(R u114 Z2706 114),Z3756⟩,⟨⟨(R u68 Z592 68),(R Z5583 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1871,(R (R (R Z7452 u64 64) u80 80) u94 94),Z1871,Z1871⟩,(R u57 Z2928 57),Z4206⟩,⟨⟨(R u68 Z1008 68),(R Z5691 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u110 Z2173 110),Z3103,Z4506⟩,⟨⟨(R u57 Z1239 57),(R (R Z6780 u70 70) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u110 (R u78 Z2393 78) 110),Z3417,(R (R Z5075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,(R (R Z6883 u64 64) u70 70),Z1329,Z1329⟩,Z2444,Z3548⟩,⟨⟨Z317,(R (R (R Z5434 u32 32) u91 91) u96 96),Z317,Z317⟩,⟨(R u65 Z1703 65),(R (R Z7151 u64 64) u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2745 117),Z3828⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R (R Z5608 u32 32) u96 96),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z1984 40),(R Z7577 u64 64),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u121 Z2975 121),Z4378⟩,⟨⟨Z1076,Z5795,Z1076,Z1076⟩,Z2236,(R Z3233 u64 64),(R Z4634 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5245 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1365,(R Z6944 u80 80),Z1365,Z1365⟩,(R u114 Z2600 114),Z3620⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z5479 u91 91),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1787,(R (R Z7256 u64 64) u94 94),Z1787,Z1787⟩,Z2806,Z3874⟩,⟨⟨(R u114 Z908 114),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u40 Z2042 40),(R Z7666 u64 64),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u57 Z3015 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z1135,(R (R Z6348 u64 64) u80 80),Z1135,Z1135⟩,(R Z2268 u12 12),Z3263,(R (R (R Z4939 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u12 12),(R (R Z5340 u32 32) u96 96),(R (R u4 Z158 4) u12 12),(R (R u4 Z158 4) u12 12)⟩,⟨(R Z1446 u96 96),(R Z7041 u74 74),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2659,Z3722⟩,⟨⟨Z493,(R (R Z5519 u32 32) u96 96),Z493,Z493⟩,⟨(R u4 Z1828 4),(R Z7421 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u40 Z2878 40),(R Z4074 u15 15)⟩,⟨⟨(R u4 Z978 4),(R (R Z5650 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2123 121),(R Z7761 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3088,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z1182,(R (R Z6736 u70 70) u74 74),Z1182,Z1182⟩,(R (R Z2319 u13 13) u46 46),Z3373,(R (R Z5017 u15 15) u120 120)⟩⟩,⟨⟨⟨Z175,Z5361,Z175,Z175⟩,⟨Z1571,(R (R Z7108 u74 74) u94 94),Z1571,Z1571⟩,(R u53 Z2722 53),Z3763⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z5590 u32 32) u96 96),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u53 Z1891 53),(R Z7472 u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2934 121),Z4266⟩,⟨⟨(R u68 Z1015 68),Z5712,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2191,(R u57 (R u53 Z3122 53) 57),(R Z4526 u112 112)⟩,⟨⟨(R u121 Z1268 121),(R (R Z6791 u70 70) u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2402,Z3424,(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5215 u91 91) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z6893 u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R Z2448 u112 112),Z3575⟩,⟨⟨Z329,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z329,Z329⟩,⟨(R Z1735 u50 50),(R Z7170 u74 74),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2753,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2018,(R Z7617 u64 64),Z2018,Z2018⟩,(R u121 (R u114 Z2980 114) 121),(R Z4406 u120 120)⟩,⟨⟨Z1093,(R Z5813 u120 120),Z1093,Z1093⟩,Z2240,Z3242,(R Z4662 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5258,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1403,(R Z6970 u64 64),Z1403,Z1403⟩,(R u114 (R Z2607 u113 113) 114),Z3642⟩,⟨⟨Z387,(R (R Z5492 u91 91) u112 112),Z387,Z387⟩,⟨Z1802,(R Z7286 u64 64),Z1802,Z1802⟩,(R u53 Z2810 53),Z3878⟩,⟨⟨Z926,(R (R (R Z5633 u32 32) u96 96) u112 112),Z926,Z926⟩,⟨(R u40 Z2052 40),(R Z7681 u64 64),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u121 Z3036 121),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨Z1158,Z6501,Z1158,Z1158⟩,Z2278,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z4979 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5344 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u77 Z1485 77),(R (R Z7070 u74 74) u80 80),(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R Z2665 u113 113),Z3729⟩,⟨⟨Z532,(R Z5535 u112 112),Z532,Z532⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z7432 u80 80),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,(R u57 Z2917 57),(R (R Z4094 u15 15) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z5665 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2140,Z7788,Z2140,Z2140⟩,Z3095,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z1198,(R (R Z6743 u70 70) u74 74),Z1198,Z1198⟩,(R u110 (R u77 Z2330 77) 110),Z3380,(R (R Z5029 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5383 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1599,(R (R Z7117 u64 64) u74 74),Z1599,Z1599⟩,(R u53 Z2727 53),Z3789⟩,⟨⟨(R u77 Z641 77),(R (R Z5595 u32 32) u96 96),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u117 Z1907 117),(R (R Z7487 u64 64) u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2941 121),Z4303⟩,⟨⟨(R u53 Z1032 53),(R Z5718 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2207,(R u121 (R u117 Z3148 117) 121),Z4548⟩,⟨⟨(R Z1282 u91 91),(R Z6816 u70 70),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2407,Z3469,(R (R Z5122 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19752 ok19752)
