import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 6789077440436839301140) (lf 90117)) (node (lf 10847144907794660253702) (lf 1008923973335646294) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270277) (lf 8855473078959908634670) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 1080990361923141722) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3359103) (lf 828744798566613014) (lf 1646761)) (node (lf 131403519221903) (lf 9150368773764572102686) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 12482936890) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 124804904779802) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 918833285130780677) (lf 891817184522125344) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1134993975838195742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8265060181606887161914) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 15571116136) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093812749) (lf 1008908577555300357) (lf 14765457464) (lf 4093812749)) (node (lf 105015844126878) (lf 126450682986540) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 9150621000632472748108) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 990896381021896716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1044916484389994516) (lf 1335431)) (node (lf 3825606697) (lf 126450683035655) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 7896044232040197341236) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 666609717308719116) (lf 1958091) (lf 1958091))) (node (node (lf 3020038157) (lf 86867055984647) (lf 14765178902) (lf 3020038157)) (node (lf 11216124826914660876304) (lf 10603888670) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 136353133035596) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 124809065988128) (lf 958515) (lf 958515))) (node (node (lf 10256777031044749778950) (lf 1035926877187244037) (lf 8560081973902582349860) (lf 10256777031044749778950)) (node (lf 1116994424494424216) (lf 12080021548) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 963872580879171642) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641107641) (lf 7010429357724455305228) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 17044242358287) (lf 112155823800325) (lf 7674737355146901635140) (lf 17044242358287)) (node (lf 13624729795) (lf 1117015860944044076) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1080977167783510094) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 5682272792713718054926) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3391851) (lf 990888684977258516) (lf 1613957)) (node (lf 3959808043) (lf 1035953265466703877) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 9298086853637220974644) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 1022398488803180558) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198828687) (lf 102263507337260) (lf 990896381961420826) (lf 113811198828687)) (node (lf 12148170915) (lf 7600977379558972555294) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 16912449620) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 1044959919260631078) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 14362386518) (lf 96768163708966) (lf 5972893717)) (node (lf 103916399648923) (lf 737324) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305367) (lf 9298239979323086733370) (lf 6510305367) (lf 6510305367)) (node (lf 139104127525053) (lf 846753699786391564) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 104464276209806) (lf 963883579015348302) (lf 14765719640) (lf 104464276209806)) (node (lf 56630687948871) (lf 123156980039726) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 138546787336276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211577) (lf 972855590743441422) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598057) (lf 3506547) (lf 990896381558767636) (lf 598057)) (node (lf 90673421238059478307602444) (lf 837756396002181150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 1080962874132348980) (lf 114912858300559) (lf 114912858300559)) (node (lf 909391) (lf 1130511268542185492) (lf 909391) (lf 909391))) (node (node (lf 5436219409) (lf 138547391594540) (lf 11140382752) (lf 5436219409)) (node (lf 93091568025198314593222676) (lf 86867459080222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 131956428636256) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1044959921273897028) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008776339) (lf 16912449541) (lf 7969876242132420296752) (lf 102815008776339)) (node (lf 68723570810925) (lf 927853678659469356) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 9298122895628379537484) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 990888684440387596) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 123151745449989) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 8265069182209072152622) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1080981565830021206) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 8560117990604973473806) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3539285) (lf 693635708623208468) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035945571099918422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 113261777895476) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 8855464099248444571744) (lf 909387) (lf 909387))) (node (node (lf 1812062219) (lf 3473791) (lf 120956345647126) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 7600869293167915466782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 125356808634426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856721) (lf 1022421579353014298) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 98961684070405) (lf 1044939574134423584) (lf 1220629)) (node (lf 66524279119913) (lf 8486529181489698734110) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 9298077849736501100602) (lf 66526963769429) (lf 66526963769429)) (node (lf 136356019618006) (lf 6493893502061884063756) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1279055281669701644) (lf 1026922978682372154) (lf 8560145037491505184828) (lf 1279055281669701644)) (node (lf 12685090993) (lf 117653784674348) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280612) (lf 1008919572671791182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7010501419716539875348) (lf 1335443)) (node (lf 11879653543) (lf 136348368306266) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 8855274923874838855732) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022407284762116108) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 1008893187010068510) (lf 120956614082586) (lf 918813498284261508)) (node (lf 16174686383) (lf 125354929586206) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 13825163342) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 2056224) (lf 811091) (lf 811091))) (node (node (lf 711652314142883974) (lf 1116991671687872519) (lf 7010609514903689986084) (lf 711652314142883974)) (node (lf 34638710399003) (lf 98961684070444) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 9150548933142830039098) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521802424) (lf 8559955859918876213260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595983) (lf 112159112249420) (lf 114362363281476) (lf 2080595983)) (node (lf 55531042054213) (lf 1080990361923141676) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 9298167932724164952142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 7010438366023221690382) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3539307) (lf 990893083023835156) (lf 581639)) (node (lf 12550758539) (lf 1080989263820882020) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1026919677798547508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 1022408384407977998) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842271574581174406) (lf 113258623778860) (lf 118757591285786) (lf 7600842271574581174406)) (node (lf 837768498751226002) (lf 8265060166213724373022) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 126458199326806) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1044959919931719728) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 737287) (lf 7231979452087373643814) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 16107044908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794711) (lf 927853679464792140) (lf 794711) (lf 794711)) (node (lf 1139548160517701820) (lf 972854491231813644) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6509830169) (lf 1008919575154917454) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768226848774) (lf 136351119769646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 1117015860944044116) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 7010501416418004992014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253511) (lf 3408249) (lf 107762072190996) (lf 1253511)) (node (lf 34637904994343) (lf 963857187447603230) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 8855446060660679245876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 9932922900) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 11678048302) (lf 120958090608672) (lf 11879456909)) (node (lf 99517816152213) (lf 1116979577060229150) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 131956697071716) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 124809335324742) (lf 16712114405) (lf 16712114405))) (node (node (lf 102265185853586) (lf 918836587491065914) (lf 990906279042613296) (lf 102265185853586)) (node (lf 16980091067) (lf 1026932871938015276) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 1080976068271882316) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 7969822179145682452492) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 125353386082388) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 1080959575597416494) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388457) (lf 8855446079352376918102) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 104463134605326) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 738671705165398036) (lf 548875)) (node (lf 1384489) (lf 1135024762902249558) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 123157382692916) (lf 6107553867) (lf 6107553867)) (node (lf 13355938164704931299370) (lf 8855473108646722584676) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476770955) (lf 9060433925) (lf 96767089967126) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 8264952079822667284510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573325) (lf 138550948364346) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 16845586458) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810731505810817156) (lf 98964972716084) (lf 13959299104) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 9298275992726942973982) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 8412643141396086767674) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 78074720927756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636831121435) (lf 1080966174210916410) (lf 108864268189756) (lf 34636831121435)) (node (lf 12752224432) (lf 1135024762163740716) (lf 12752224432) (lf 12752224432)) (node (lf 128108474179749) (lf 8265105228598277226574) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293473) (lf 118756651761676) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1089541) (lf 3539301) (lf 8560027921910960783380) (lf 1089541)) (node (lf 12416524453) (lf 1026943867054456837) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 918833286070501428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 1130511268005314572) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 98959536521221) (lf 90170288537626) (lf 81604190059559036492267526)) (node (lf 1080961229026295952) (lf 138549069316126) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8265082710607389065360) (lf 136353267253326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 1130511269615927332) (lf 2023669) (lf 2023669))) (node (node (lf 963857191810515078) (lf 12483338298) (lf 8560145024297365651492) (lf 963857191810515078)) (node (lf 11584834534455804051498) (lf 1026919677798285356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558295504352788506) (lf 1080966172667232314) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056379) (lf 82472767504396) (lf 2056379) (lf 2056379))) (node (node (lf 4228112407) (lf 1026932871938015237) (lf 114362497499206) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 6862999539014284247086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1008923970718318676) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 693632410088325134) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3441009) (lf 7674692292762348781588) (lf 1630343)) (node (lf 33538393350181) (lf 1135032459349426276) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1135006070466052148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 15234875406) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 8926216236) (lf 828752495148040224) (lf 2214731791)) (node (lf 29140480991253) (lf 7896134291938117009438) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 15033172058) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 15235219512) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 15033171975) (lf 114360350015526) (lf 14563877013)) (node (lf 1548349) (lf 102260219002924) (lf 1548349) (lf 1548349)) (node (lf 745559) (lf 963882476215369804) (lf 745559) (lf 745559)) (node (lf 210014640652350) (lf 6936714439023520940044) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2886000675) (lf 1117005965339246597) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 7896044228741662457902) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642313) (lf 1117018059967332436) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 7969741115451901263886) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253509) (lf 3219847) (lf 118757188632596) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1080950779504066590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 9150611980239078457396) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 1130494776001740822) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 1008901983103090734) (lf 120958627545120) (lf 1204243)) (node (lf 101716973625493) (lf 8412679154799943008286) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 136354877866086) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 15235416144) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813709) (lf 927843786880041018) (lf 127555160834096) (lf 2214813709)) (node (lf 1564735) (lf 963883575726948396) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 8486511192379956658252) (lf 15101296848) (lf 15101296848)) (node (lf 3326223) (lf 7231970430594467725324) (lf 3326223) (lf 3326223))) (node (node (lf 1026913085091496068) (lf 131948912214021) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 9298122879135705120814) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803241) (lf 1026943867054456922) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440973) (lf 990900779202691086) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 855765297221861396) (lf 1204357)) (node (lf 7046766631) (lf 125351037190149) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 138550545711156) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 9298240003512342544486) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 10604290078) (lf 990896381692985366) (lf 13624270987)) (node (lf 62125695688745) (lf 9297969747952281223198) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 13690945612) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085497268139327664) (lf 124807186710560) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 98966248267908) (lf 1026919677798285317) (lf 7010510435711887654948) (lf 98966248267908)) (node (lf 136901614280873) (lf 95663149137964) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509721) (lf 102260621869114) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 6124985642184786214924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846487) (lf 1135009369605242938) (lf 127555966140476) (lf 2214846487)) (node (lf 4765294659) (lf 131948912263212) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 9150548944137946316878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 666610812324053006) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3457383) (lf 7010510426915794632724) (lf 565253)) (node (lf 15637881001) (lf 1117015860944044039) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 927840484922605620) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 1044959917515800588) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938927759) (lf 1089580) (lf 7010609509406131847194) (lf 96217938927759)) (node (lf 3557187603) (lf 8412553054010376405022) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609772716176) (lf 15033172052) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 1022413883576811558) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 13825531982) (lf 114360215797796) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 13690830892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16913268957) (lf 9298167921729048674362) (lf 16913268957) (lf 16913268957)) (node (lf 208915598835772) (lf 7969687071156861091852) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 105014032031887) (lf 1117004866700378188) (lf 127556637229126) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 113261375242286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 125351037190228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 792711602964267022) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598023) (lf 3539313) (lf 7231979442191768993812) (lf 598023)) (node (lf 90671650296583557193433100) (lf 1135043453861691397) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465223) (lf 9150548929844295155764) (lf 5436465223) (lf 5436465223)) (node (lf 7584210991) (lf 1022413882368851988) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 125353251864620) (lf 828753594659684384) (lf 3288473613)) (node (lf 33538661720085) (lf 8855364983772758523934) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486509076) (lf 16643981402) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131061) (lf 15235252284) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959676955) (lf 15436128358) (lf 8560136023695180660784) (lf 3959676955)) (node (lf 4094124077) (lf 1026922976333217836) (lf 4094124077) (lf 4094124077)) (node (lf 712783) (lf 1117004865827668044) (lf 712783) (lf 712783)) (node (lf 3514795) (lf 6936723446222775697420) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 117653516222469) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 7896125293534955274286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835916005) (lf 1117024657037197396) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 990888684574605326) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3441021) (lf 6936669408524805292054) (lf 1384593)) (node (lf 97318524510351) (lf 95668115193886) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 1130512368188047382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 12080685108) (lf 120958896013344) (lf 10403094675)) (node (lf 134702322458773) (lf 1026907583170691102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 138555109113976) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 15235481688) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093861901) (lf 963872583899070522) (lf 104465953177656) (lf 4093861901)) (node (lf 12819325103) (lf 1135020364117164076) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 8486529206778466173004) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 7231979437793722482700) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 117653784674309) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1080959575597465646) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 1035953265466703962) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260753) (lf 118756785979406) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7969669061156398088212) (lf 155653)) (node (lf 127004935774371) (lf 1026938369496236037) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012101) (lf 9298194936729743179822) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1117019159478976602) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 846759197344530454) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 117660227125306) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 1022413882771505178) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 918833288956182580) (lf 936853181466918944) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8412724190796216795166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 8412634134196832010298) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 16846225512) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279055281669750804) (lf 1008908580172857402) (lf 127555697705016) (lf 1279055281669750804)) (node (lf 12819341497) (lf 131948912214060) (lf 12819341497) (lf 12819341497)) (node (lf 1876069) (lf 9150666036628746534988) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8560145011103226118156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3490145) (lf 9932374036) (lf 1204363)) (node (lf 7046832169) (lf 131948912263173) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 837768492777685044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 1022398488668962828) (lf 1958059) (lf 1958059))) (node (node (lf 5167751181) (lf 963857190736281630) (lf 127553416003606) (lf 5167751181)) (node (lf 11879702697) (lf 117658348077086) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 138552156323916) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 15235514400) (lf 974947) (lf 974947))) (node (node (lf 118207768879251) (lf 1080962875541815348) (lf 96768029491236) (lf 118207768879251)) (node (lf 1531963) (lf 837768490630152236) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 8265105217603160948794) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696870935) (lf 112159112200268) (lf 990900782826569796) (lf 34636696870935)) (node (lf 14161600707) (lf 1135030259721961516) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1117005965339344974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 675618011578810382) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3441003) (lf 96766955749396) (lf 122887)) (node (lf 11745452195) (lf 1035953267547095140) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 963869282075836468) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 1130485979371716622) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 102263641554988) (lf 104463939911706) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 918821191039942686) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 14362034262) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 15235072038) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 14362001415) (lf 101166210285606) (lf 3825475609)) (node (lf 103916399583387) (lf 15033172012) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305359) (lf 9298276008120105762874) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703836) (lf 855760899175350284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 104464276177038) (lf 113255738097669) (lf 127557845188696) (lf 104464276177038)) (node (lf 98530627489893313900199942) (lf 125356003328046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1026943867054456916) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 120955808776206) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3539315) (lf 8560145015501272629268) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 918821190502809630) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 1116991671688183860) (lf 131405666967751) (lf 131405666967751)) (node (lf 909359) (lf 1022431474555158548) (lf 909359) (lf 909359))) (node (node (lf 9731956877) (lf 138547525812268) (lf 828759092217905184) (lf 9731956877)) (node (lf 103916265447603) (lf 1008893184392724510) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839052823) (lf 136354475212896) (lf 5839052823) (lf 5839052823)) (node (lf 7852564533) (lf 15235317828) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008776331) (lf 16912523388) (lf 107763951239216) (lf 102815008776331)) (node (lf 8389107765) (lf 963882476215304236) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 1008918473160212556) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 8560081960708442816524) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 125351037140997) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 9298086850338686091310) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 1117010363385856086) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 101164599672846) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3424599) (lf 6936669407425293664276) (lf 548871)) (node (lf 1035920284480454790) (lf 1117010363385823237) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 12080283700) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 9298185957018279116896) (lf 811083) (lf 811083))) (node (node (lf 5033385995) (lf 3539327) (lf 10066591766) (lf 5033385995)) (node (lf 8781505959783715651750) (lf 810734799982854174) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298454544) (lf 126456320278586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856689) (lf 1022431474957811738) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704458261) (lf 98964972666932) (lf 12751192096) (lf 5704458261)) (node (lf 66524279119897) (lf 8855464062964560855070) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865737) (lf 927843783457488954) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 6936615359831718608908) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1035930177802911802) (lf 104466221613116) (lf 1302559)) (node (lf 104466222612656) (lf 1026938369496236076) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598382910851810972958756) (lf 1080977167783460942) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178785) (lf 107761535320076) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3424613) (lf 7231862348601457147924) (lf 1597587)) (node (lf 12416524455) (lf 138546787336197) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 9297996781644673400884) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 1022408384273760268) (lf 2056363) (lf 2056363))) (node (node (lf 112159649513604) (lf 1035914782559158277) (lf 10335027226) (lf 112159649513604)) (node (lf 132503030849681) (lf 126454441230366) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353737) (lf 123159127523406) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 1022408385884373028) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 1135006071070359604) (lf 7674692301558441803812) (lf 7895918115861830975622)) (node (lf 33539064487963) (lf 963869282075574316) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150593986187843141784) (lf 9298122885732774887482) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 81373255860236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4228112411) (lf 1008918473160097797) (lf 14765555780) (lf 4228112411)) (node (lf 55531042086981) (lf 1117019159478976556) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 8486529207877977800782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408175) (lf 7305586271203111387150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171591) (lf 3285391) (lf 101165002326036) (lf 1171591)) (node (lf 837765199679471754) (lf 1117018059967332357) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1035926877187506228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 1130494775464869902) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574514024582) (lf 5637505029) (lf 14765211674) (lf 7600842271574514024582)) (node (lf 1482805) (lf 8412634118803669221406) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 131955757547606) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 15235153968) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 1106010) (lf 990896382766727206) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 16643981356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794703) (lf 8265069198701746569292) (lf 794703) (lf 794703)) (node (lf 9335178535360133824700) (lf 120955674558476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10625756950164884619280) (lf 1008919575289135182) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217821735768159698950) (lf 138550143057966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 1135030259721961556) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 90169483231246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384583) (lf 3424633) (lf 7674737328758622568468) (lf 1384583)) (node (lf 26941189316623) (lf 86867458752542) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 9298167918430513791028) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 15234924564) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 927837189810274350) (lf 11811553312) (lf 14026940557)) (node (lf 103916265447589) (lf 1134993975838146590) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 136354743648356) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114357) (lf 15235334214) (lf 16712114357) (lf 16712114357))) (node (node (lf 102265185853578) (lf 918836587625283642) (lf 114361021104176) (lf 102265185853578)) (node (lf 139100906021045) (lf 1080976068271767596) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961617) (lf 1117004865827717196) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244303) (lf 990893082486964236) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436579) (lf 126450682986501) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 963865983809404974) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 9298167937122211463254) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244363) (lf 7305793436785970806798) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 792714901499150356) (lf 286739)) (node (lf 2751782949) (lf 123151745499141) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 125356405981236) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 9298194966416557129828) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 136348502523909) (lf 101165136543766) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8412526032412612132894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595533) (lf 113263388508236) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587504) (lf 124805710135328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83572884127876) (lf 98965106933812) (lf 14496235552) (lf 83572884127876)) (node (lf 12416622761) (lf 810743593928343596) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297449857048) (lf 8855364999165921312826) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164280) (lf 5682263784414951669772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214846491) (lf 1116994970222804997) (lf 114361826410556) (lf 2214846491)) (node (lf 12752191664) (lf 123151745499180) (lf 12752191664) (lf 12752191664)) (node (lf 134705543946405) (lf 8412679181188222074958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326241) (lf 14765096972) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106501) (lf 3359079) (lf 90169885884436) (lf 106501)) (node (lf 15637749925) (lf 1026943869269082208) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531337228) (lf 8265060178308352278580) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194661) (lf 1022425976460066828) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370651179753903570950) (lf 98964972404780) (lf 6789149501329412243482) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 138552290541646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056437) (lf 1044959919126413348) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 12483354682) (lf 104464611000356) (lf 1253401)) (node (lf 11584834534455804051482) (lf 1080962874132037676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218701) (lf 1116994970223067194) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 693631310576697356) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 1026932874152804428) (lf 990910678565584966) (lf 4228112399)) (node (lf 125907840311491) (lf 7896017207143898185774) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1026938369496236116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 7010456380421731205134) (lf 3309873) (lf 3309873)))) (node (node (node (lf 139271) (lf 3457393) (lf 990895282047123476) (lf 139271)) (node (lf 26941055082509) (lf 1135032459483644004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 963869282344288308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 16845488142) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 9060433964) (lf 846766893925957664) (lf 3288473615)) (node (lf 33538930286629) (lf 927828390697353246) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544182333624451366932) (lf 15301640282) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389599349) (lf 16845832248) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 15033491552) (lf 118758396592166) (lf 14564139161)) (node (lf 33539064504365) (lf 963872580610506796) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107619359) (lf 112156226519116) (lf 6107619359) (lf 6107619359)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1117005965339246599) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 837765194242801710) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751456828358694338600) (lf 1135032458745249876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 990883187016384526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3375485) (lf 14765162516) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1116979577059901470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 9298185932829023305780) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1080995317645164718) (lf 1130500273559961622) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 12348489760) (lf 1543675923)) (node (lf 134702591025317) (lf 8855401012569777553438) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 138553901154406) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982748852) (lf 16846028880) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4093911067) (lf 102260219002885) (lf 7674692312553558081592) (lf 4093911067)) (node (lf 4228341807) (lf 113255738097708) (lf 4228341807) (lf 4228341807)) (node (lf 15101264080) (lf 8855446073854818779212) (lf 15101264080) (lf 15101264080)) (node (lf 3277077) (lf 990895281510252556) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 136347495596037) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1008901980485795886) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 1080987063388209242) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457357) (lf 108861181181966) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 882786895388737556) (lf 1335429)) (node (lf 3288670245) (lf 125351037190151) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 7527109350565335220276) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 9298276032309361573990) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 10604306462) (lf 104463671476246) (lf 11476885643)) (node (lf 62125695688721) (lf 102265185058846) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353743) (lf 123158993305676) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 124807320944672) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 8560036937906308562980) (lf 1237015)) (node (lf 136901614280857) (lf 95663551791148) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043081) (lf 1008908577555513402) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 6493920523659648335884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636831121423) (lf 1135009369739460666) (lf 118760007204926) (lf 34636831121423)) (node (lf 13356277955) (lf 136347495645228) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 9298122896727891165262) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 7969660050658608447502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3228009) (lf 990883187419037716) (lf 1155205)) (node (lf 1400875) (lf 1135030259721961477) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 927840485325258804) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 9396051980) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124972175) (lf 360455) (lf 7231970438291049119770) (lf 113810124972175)) (node (lf 3959840803) (lf 8855274911780210950174) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 15301640276) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 1022425978204897318) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 1089620) (lf 14765293604) (lf 5972893719)) (node (lf 105016045559987) (lf 13825065004) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553499295948) (lf 8486529196882861523002) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598770236) (lf 990876589812301836) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 855771350710796430) (lf 1135019265209892940) (lf 118761215164496) (lf 855771350710796430)) (node (lf 1026932878448541828) (lf 11677630510) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 126450683035732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 828740400520101902) (lf 3506485) (lf 3506485)))) (node (node (node (lf 204805) (lf 3359091) (lf 7305766418486741418004) (lf 204805)) (node (lf 90673421238059478307651620) (lf 783713199668428830) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1008905279020679220) (lf 44535523106831) (lf 44535523106831)) (node (lf 909415) (lf 1022418280415428628) (lf 909415) (lf 909415))) (node (node (lf 5435957261) (lf 126450682658821) (lf 846767993437601824) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 9150512888952648220702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 16912449626) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 16845865020) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107160603) (lf 15436144742) (lf 103365904662576) (lf 6107160603)) (node (lf 68723570860077) (lf 1080966172666970156) (lf 68723570860077) (lf 68723570860077)) (node (lf 712735) (lf 1135019264605585484) (lf 712735) (lf 712735)) (node (lf 3383707) (lf 990883186882166796) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 117656804573268) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 918829987535618094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1135043453861691476) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 96766553096206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 3473789) (lf 7010456384819777716246) (lf 1646737)) (node (lf 105015240155303) (lf 7527055295275178770462) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 9298239976024551850036) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1022435872735952918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 837768490630152197) (lf 1044938474622779424) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1035914782559649822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 7600977394952135344186) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 16846094424) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214764557) (lf 102260621656069) (lf 7674737348549831868472) (lf 2214764557)) (node (lf 12819325087) (lf 117653516222508) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 8855464088253328293964) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 7305766414088694906892) (lf 3277079) (lf 3277079))) (node (node (lf 56628003282983) (lf 117656670388310) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270279) (lf 1116988373153300526) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579047833768) (lf 1080989262411497562) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293521) (lf 14765113358) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 990874391325884436) (lf 548869)) (node (lf 127005338427555) (lf 1026938369496236039) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 102266661453876) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 1135033558256894042) (lf 892971) (lf 892971))) (node (node (lf 1138699) (lf 3408255) (lf 855766396733489174) (lf 1138699)) (node (lf 105015105904783) (lf 6862999530218191224862) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 12482986042) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 846761398985261082) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 918833289090400308) (lf 972881979022753824) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 8855446048566051340318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 8855355991966666555450) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 639588115048153100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279055281669750796) (lf 1026922976333217797) (lf 7674701321951836094524) (lf 1279055281669750796)) (node (lf 12819341489) (lf 136347495596076) (lf 12819341489) (lf 12819341489)) (node (lf 57731139018789) (lf 963883575726997582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440925) (lf 104463000387596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3514795) (lf 6789140490831622602772) (lf 1335435)) (node (lf 7046897705) (lf 131950321729626) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1022401787203895308) (lf 1859787) (lf 1859787))) (node (node (lf 112709673787531) (lf 86870344810526) (lf 846761396367786010) (lf 112709673787531)) (node (lf 132503030849705) (lf 10603937822) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353741) (lf 13825114190) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 127558583386144) (lf 974931) (lf 974931))) (node (node (lf 118208171548823) (lf 1116991671687872517) (lf 7674674287159932289060) (lf 118208171548823)) (node (lf 34638710399027) (lf 918833285130780716) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008925627905540248) (lf 8412679170193105797178) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933528) (lf 7969660049559096819724) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080595991) (lf 112159246417996) (lf 108864805060676) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1080989262411497516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1135020364117262414) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 6124994650483552600078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3457387) (lf 7674674278363839266836) (lf 188423)) (node (lf 12550791339) (lf 1035953267681312868) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 98962086985780) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1022401787338113038) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600770206283894702214) (lf 112155286667269) (lf 7674737332057157451802) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 7896125284738862252062) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 123159664394326) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 16845684774) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 737285) (lf 7010609516003201613862) (lf 5972959257)) (node (lf 105015911211163) (lf 15301640236) (lf 105015911211163) (lf 105015911211163)) (node (lf 794715) (lf 927853679062138956) (lf 794715) (lf 794715)) (node (lf 1139548161054703804) (lf 882782497342226444) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771350710796430) (lf 113258623877198) (lf 15571058792) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 126455514972206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 1035951066443415636) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309881) (lf 9529720846) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1106053) (lf 3252619) (lf 104463537258516) (lf 1106053)) (node (lf 26941189349415) (lf 927828389891768350) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 1135006070466101300) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 120956211978260) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 846773490995822624) (lf 11879456911)) (node (lf 101716973740181) (lf 1026907583170641950) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511405016791359471638) (lf 138553498501216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 16845930564) (lf 7852433461) (lf 7852433461))) (node (node (lf 837756402512576650) (lf 16912539772) (lf 7674737344151785357360) (lf 837756402512576650)) (node (lf 8389107757) (lf 112156226453548) (lf 8389107757) (lf 8389107757)) (node (lf 6510223393) (lf 1026932871938129996) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 96766418878476) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 125353251864660) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 963865983540953134) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 1135024762163773526) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227975) (lf 103363622961166) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3178841) (lf 990876590349172756) (lf 155659)) (node (lf 1035923583082487942) (lf 1117010363385823239) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 117659824472116) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 8855473106447699329120) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 1089543) (lf 7305658333195195957270) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 7896017198347805163550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 131953878499386) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 124809334964250) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704687637) (lf 98961684070407) (lf 13153894432) (lf 5704687637)) (node (lf 1405154423310975000) (lf 9150611968144450551838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526426865689) (lf 7896134307331279798330) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440164409) (lf 7969633027961332547596) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18144022454295) (lf 1080966172666970117) (lf 8560172059089269456956) (lf 18144022454295)) (node (lf 104466222612656) (lf 1080981565829988396) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076771388835266596) (lf 1135020364117213262) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244321) (lf 108861046964236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7674584206371291693076) (lf 1597603)) (node (lf 15637749927) (lf 138547391594586) (lf 15637749927) (lf 15637749927)) (node (lf 12248998395249496195084) (lf 7600977391653600460852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1663147) (lf 846753702403866636) (lf 1663147) (lf 1663147))) (node (node (lf 112159850864772) (lf 1134993976576671774) (lf 6789140494130157486106) (lf 112159850864772)) (node (lf 16174686377) (lf 131951999451166) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 125358150811726) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 1130506871569350692) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 1135006071204577332) (lf 103365099356196) (lf 963853893275631750)) (node (lf 34638576115755) (lf 98962086723628) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454455960) (lf 1008908577555562554) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 675616912067182604) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 34636696838159) (lf 1008918475643289676) (lf 127556503011396) (lf 34636696838159)) (node (lf 97926090784102505085681668) (lf 1135043453861691436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 8855464089352839921742) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 990874390923231246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3375473) (lf 7010609506107596963860) (lf 1237127)) (node (lf 26941055131661) (lf 1117018060839911524) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 1080962874132299828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1022425976594284558) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 8926167084) (lf 127553684439066) (lf 1187857)) (node (lf 31339638579237) (lf 9150503881753393463326) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 136353804124246) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 16845766704) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 15033171973) (lf 8560145025396877279270) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 16912449580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 794655) (lf 8855365009061525962828) (lf 794655) (lf 794655)) (node (lf 974911) (lf 1044912086343483404) (lf 974911) (lf 974911))) (node (node (lf 2617548835) (lf 1026933971449659397) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 7600896323561772761134) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738633) (lf 1035953265466703956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 7010510423617259749390) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646727) (lf 3449251) (lf 108861583835156) (lf 1646727)) (node (lf 34637904994319) (lf 1008893184392396830) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 8486529193584326639668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911055) (lf 16845537300) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 95666437783598) (lf 846777889042399264) (lf 14027202705)) (node (lf 103916265447573) (lf 963857187716382750) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 138553766936676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 16845946950) (lf 16980549861) (lf 16980549861))) (node (node (lf 102264984453258) (lf 927843783054671877) (lf 118759067680816) (lf 102264984453258)) (node (lf 16980091061) (lf 1117004865827602476) (lf 16980091061) (lf 16980091061)) (node (lf 123709823844560) (lf 1135019264605634636) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260687) (lf 101164465455116) (lf 3260687) (lf 3260687))) (node (node (lf 125906229469349) (lf 126452763508820) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 8855401021365870575662) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 9150621006130030886998) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293515) (lf 7674728318260832927758) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 828743699054985236) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 123154228576346) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 126455917625396) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 9298240002412830916708) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 86870478651422) (lf 7010609507207108591638) (lf 10403045515)) (node (lf 1450033) (lf 8855247890182446678046) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 13690896460) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919390896) (lf 124806381305888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810731505810817156) (lf 1008905279020367877) (lf 1802272) (lf 810731505810817156)) (node (lf 12416622745) (lf 11677319212) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 9298086856935755857978) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 666609712812425228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18144022421519) (lf 1116994971095728186) (lf 118759872987196) (lf 18144022421519)) (node (lf 12617973936) (lf 125351037190188) (lf 12617973936) (lf 12617973936)) (node (lf 9003074085041039229124) (lf 8486466157483194499150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 127552744914956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3408231) (lf 6789149498030877360148) (lf 172037)) (node (lf 12416589993) (lf 1026943867054456839) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 8412634130898297126964) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389533805) (lf 1022431474018287628) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 98965106622508) (lf 96767358402586) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 837756397747126302) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 14362001492) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 15235055652) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 13691297868) (lf 107763145932836) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 1135006070465789996) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 138553499295948) (lf 1135009369000984634) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 6936669403027247153164) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 87421577519247) (lf 1080976068271767557) (lf 118760544075846) (lf 87421577519247)) (node (lf 918844288368394372) (lf 102266258800686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1135024762163740756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 990876589946519566) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3482023) (lf 8560136008302017871892) (lf 204807)) (node (lf 33538393350157) (lf 1135033558256893957) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 8265105214304626065460) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1022401787740766228) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 123151745122309) (lf 855774093314916384) (lf 5435957263)) (node (lf 33538930286613) (lf 8265069173412979130398) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 15435874394) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 124809335242812) (lf 8121131109) (lf 8121131109))) (node (node (lf 972878684850667668) (lf 15301910628) (lf 14765309990) (lf 972878684850667668)) (node (lf 4094124085) (lf 102260621656108) (lf 4094124085) (lf 4094124085)) (node (lf 745551) (lf 1008918473160163404) (lf 745551) (lf 745551)) (node (lf 3416479) (lf 990882087370522636) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1135020364721520718) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 8855274920576303972398) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205353373736) (lf 1080990361923141716) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3391869) (lf 127553281785876) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1134993975837818910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416623758) (lf 8855473082258443518004) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 1022418280549646358) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1135002772535476270) (lf 855787287454646304) (lf 1812127763)) (node (lf 134702591025301) (lf 9150548917749667250206) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 136355548954736) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023543) (lf 124809335472216) (lf 2023543) (lf 2023543))) (node (node (lf 1812111373) (lf 102263507550266) (lf 8560136028093227171896) (lf 1812111373)) (node (lf 4228341791) (lf 1008919572671741996) (lf 4228341791) (lf 4228341791)) (node (lf 123709823844560) (lf 9150593979034708475980) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326229) (lf 8560136003903971360780) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682161262724) (lf 136348368306260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 1026916379263713326) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063144) (lf 1117015860944044122) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490125) (lf 990906276760911886) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 972858889278324756) (lf 1138823)) (node (lf 3825541157) (lf 125353386082394) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 7600896326860307644468) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 9298276037806919712880) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 927828393717252126) (lf 990900779739562006) (lf 13624369291)) (node (lf 62125695672337) (lf 112160789856286) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573265) (lf 125358016593996) (lf 123709085573265) (lf 123709085573265)) (node (lf 958563) (lf 124807857881120) (lf 958563) (lf 958563))) (node (node (lf 10256524826167014998022) (lf 1026919677798285319) (lf 91270471270436) (lf 10256524826167014998022)) (node (lf 16711622825) (lf 1080959575597105196) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 1080966172667183162) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 6789068428839538032652) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214846479) (lf 927853678659469317) (lf 14765506622) (lf 2214846479)) (node (lf 13624713411) (lf 138546787336236) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1008919572671840334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 990873291411587086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3309929) (lf 91269397528596) (lf 1220741)) (node (lf 3154485291) (lf 1135030260326170720) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 8265069185507607035956) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 15234859020) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 1105964) (lf 990895282449776666) (lf 113811198713999)) (node (lf 3959840787) (lf 9150422816960100646942) (lf 3959840787) (lf 3959840787)) (node (lf 5839167571) (lf 16107044948) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1130512369261789222) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1106004) (lf 127554355527716) (lf 2214797333)) (node (lf 105016045559979) (lf 688172) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244364) (lf 8855464078357723643962) (lf 16913244364) (lf 16913244364)) (node (lf 1711436585663037500) (lf 84671790792716) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87421510402190) (lf 113255335444485) (lf 14765654096) (lf 87421510402190)) (node (lf 1026932878649892996) (lf 117659421818926) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 131948912263252) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 855761998686978062) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335877) (lf 3391859) (lf 7674701299961603538964) (lf 335877)) (node (lf 90673421238059478307651596) (lf 810734797835304990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465167) (lf 1026919677798596660) (lf 5436465167) (lf 5436465167)) (node (lf 7449927759) (lf 1022420479438716948) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 136347495268357) (lf 855775192826560544) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 9298086841542593069086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401671) (lf 125359358771296) (lf 5973401671) (lf 5973401671)) (node (lf 8389566549) (lf 16845881406) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107389979) (lf 16107217008) (lf 990896383437815856) (lf 6107389979)) (node (lf 8389107771) (lf 1116994970222805036) (lf 8389107771) (lf 8389107771)) (node (lf 647199) (lf 8486466156383682871372) (lf 647199) (lf 647199)) (node (lf 3178761) (lf 6936768482219049484300) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 6040485893) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 9298077843139431333934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1008923970718351446) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 7305739393590442262542) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 3506557) (lf 990876590483390486) (lf 1384601)) (node (lf 97318524477583) (lf 783713202621235230) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 112162668904506) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 124809334931478) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 12616957984) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1080950779504443422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 7896125300132025040954) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974951) (lf 1859804) (lf 974951) (lf 974951))) (node (node (lf 4093911061) (lf 102263507599418) (lf 114361557975096) (lf 4093911061)) (node (lf 12819226783) (lf 6040485932) (lf 12819226783) (lf 12819226783)) (node (lf 1892579) (lf 9150611993433217990732) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 7674701295563557027852) (lf 3293463) (lf 3293463))) (node (node (lf 10846892702916925472774) (lf 117656804606038) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 1135002771931217966) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 1117018059967332442) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342673) (lf 127552879132686) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 82473304375316) (lf 90119)) (node (lf 783718705347707014) (lf 1026938371845161046) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 112162266251316) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 8486529217773582450784) (lf 909411) (lf 909411))) (node (node (lf 1006739467) (lf 3441023) (lf 972859988789952534) (lf 1006739467)) (node (lf 131403384938639) (lf 7527082316872943042590) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 123157785346106) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1022420479841370138) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 927840488210939956) (lf 120959030247456) (lf 14161240211)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 9150503897146556252218) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 6051171644292049518604) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281267048460) (lf 1026922978548154426) (lf 7969849227131725791292) (lf 1279055281267048460)) (node (lf 12819308721) (lf 138546787287084) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280644) (lf 113255738146894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 7674728317161321299980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3375461) (lf 6936714443421567451156) (lf 1597579)) (node (lf 11342766245) (lf 136347495645189) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 8412553066105004310580) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 124803965255692) (lf 1859755) (lf 1859755))) (node (node (lf 79174300680324) (lf 86870479028254) (lf 855768595756744730) (lf 79174300680324)) (node (lf 11879702673) (lf 123155906297886) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 117661569302606) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 1859616) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 1116991672560844852) (lf 101166076067876) (lf 118208171532435)) (node (lf 34638710399019) (lf 927840484519739436) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454570648) (lf 8855401027962940342330) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933496) (lf 990873291277369356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 34636696870927) (lf 112156226453509) (lf 990906280384790596) (lf 34636696870927)) (node (lf 1613893) (lf 1135032458745249836) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 8412724217184495861838) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506477) (lf 6789077437138304417806) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3506539) (lf 7969822183543728963604) (lf 319495)) (node (lf 12550758563) (lf 1080989262411497477) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 1008905279020630068) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177957) (lf 124804099473422) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 112159112134700) (lf 114359544709146) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 918821191442595870) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 125358687682646) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1130512369932877872) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 1089626) (lf 103365233573926) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 15435874348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305311) (lf 7896134317226884448332) (lf 6510305311) (lf 6510305311)) (node (lf 1139548161054572732) (lf 936825693675978764) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830175) (lf 113258758094926) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821732469624815622) (lf 131953073193006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 1080987063388209236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 6936714440123032567822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187975) (lf 3375481) (lf 990899680093700116) (lf 1187975)) (node (lf 34637904994347) (lf 86867056099358) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 8412724202890844700724) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 124809334915092) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 11678031918) (lf 936845484885409824) (lf 14026940559)) (node (lf 103915996995749) (lf 1080950779504394270) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 126459138850916) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980582645) (lf 1022435875957178438) (lf 16980582645) (lf 16980582645))) (node (node (lf 86871821664394) (lf 918836583665713157) (lf 108863462883376) (lf 86871821664394)) (node (lf 12685107381) (lf 1008918473160097836) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 1035940071327088716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 6936804511016068513804) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 125351037140999) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 1008901980485746734) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 8486511197877514797142) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 990896381156114446) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 84672327663636) (lf 286731)) (node (lf 1035923583015338118) (lf 1117010364392734806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 12080332852) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 9298240000213807661152) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 113258757996549) (lf 91269531746326) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 810734800385507358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858317001) (lf 136351925076026) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 15234973722) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980840614172431630340) (lf 98962086723589) (lf 13288128544) (lf 83418980840614172431630340)) (node (lf 1405189058262794264) (lf 9150620975343705309214) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103971162662587912732344344) (lf 927843783860142138) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 990869992742436876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022454287) (lf 1080966174076698682) (lf 107764756545596) (lf 18144022454287)) (node (lf 12752224440) (lf 1117010363385823276) (lf 12752224440) (lf 12752224440)) (node (lf 134705812644037) (lf 963883575995449422) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 114358605185036) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 990882087907393556) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 138547525812314) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 7896125296833490157620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444023323630321834) (lf 1022420478901846028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 95666437472300) (lf 6936714446720102334490) (lf 1171471)) (node (lf 16174686353) (lf 136350046027806) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 131955220676686) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13651122103079349665842) (lf 1130507971080994852) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 963857191877664902) (lf 12482723845) (lf 7231979450987862016036) (lf 963857191877664902)) (node (lf 34638576115739) (lf 1008905279020367916) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107521051) (lf 1026922976333479994) (lf 6107521051) (lf 6107521051)) (node (lf 2072827) (lf 990874390789013516) (lf 2072827) (lf 2072827))) (node (node (lf 2080563215) (lf 1008918475777507404) (lf 990906280519008326) (lf 2080563215)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 117653784674388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 82472901722126) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7231970434992514236436) (lf 1368199)) (node (lf 24741897609229) (lf 1117018059967332359) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1116991671688134708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1130512367651176462) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 6040158213) (lf 792723697592205344) (lf 1140973581)) (node (lf 31339638579221) (lf 927828390294700062) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 138552827412566) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 1022435875017654328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 15033475168) (lf 104464745218086) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 927843783054671916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107619407) (lf 9150512914241415659596) (lf 6107619407) (lf 6107619407)) (node (lf 909375) (lf 9395503116) (lf 909375) (lf 909375))) (node (node (lf 2885984291) (lf 1026933973798649934) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 837765193840148526) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 1080989262411497556) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 7305658328797149446158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187973) (lf 3187075) (lf 114359142055956) (lf 1187973)) (node (lf 34637770711055) (lf 1026907583170314270) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 8855464075059188760628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911023) (lf 124804636344342) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845489248256140) (lf 963865986829303854) (lf 972878680487821344) (lf 936845489248256140)) (node (lf 134702859493557) (lf 8265105202209998159902) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 131956831289446) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 1044959922079203408) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214813717) (lf 927843786745823290) (lf 14765391920) (lf 2214813717)) (node (lf 138551150198964) (lf 113255335444524) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101296856) (lf 8412724216084984234060) (lf 15101296856) (lf 15101296856)) (node (lf 3293455) (lf 7010609501709550452748) (lf 3293455) (lf 3293455))) (node (node (lf 810740302977712260) (lf 126452897726548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 9150548926545760272430) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803273) (lf 9298276023513268551766) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 107761669537806) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 846758097832902676) (lf 1138821)) (node (lf 3825541159) (lf 123154362794074) (lf 3825541159) (lf 3825541159)) (node (lf 99739700883462732043010058) (lf 131953475846196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 9298276031209849946212) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 783713205641134110) (lf 103364159832086) (lf 11476787339)) (node (lf 62125695688749) (lf 9150395795362336374814) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 117661435084876) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367650955440) (lf 124806918242336) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 98966046916740) (lf 1008905281503756340) (lf 15570108448) (lf 98966046916740)) (node (lf 16711622837) (lf 918829986595848236) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 963872580610719802) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 6051198665889813790732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 34636831121431) (lf 1116994971229945914) (lf 14765490236) (lf 34636831121431)) (node (lf 1597507) (lf 126450683035692) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 8855401038958056620110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326245) (lf 5682263785514463297550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 303109) (lf 3424615) (lf 6936723450620822208532) (lf 303109)) (node (lf 15637815465) (lf 1026943869403299936) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 8855355988668131672116) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 124809334849548) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044590043142) (lf 360453) (lf 101165404979226) (lf 81605370723245044590043142)) (node (lf 3557187619) (lf 837756398149779486) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 737364) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 16845668388) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 13825515598) (lf 108862657576996) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 12482723884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15034196172) (lf 8412724206189379584058) (lf 15034196172) (lf 15034196172)) (node (lf 1711436585663037500) (lf 7010456379322219577356) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 105014032031895) (lf 1117004865827602437) (lf 14765572166) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 123151745499220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 84671925010446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335879) (lf 3506545) (lf 103364025614356) (lf 335879)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465227) (lf 8412679166894570913844) (lf 5436465227) (lf 5436465227)) (node (lf 925807) (lf 124804502126612) (lf 925807) (lf 925807))) (node (node (lf 2214731789) (lf 125351036813317) (lf 11006148640) (lf 2214731789)) (node (lf 31339638464533) (lf 8412643126002923978782) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 16107044954) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 12617277500) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 15301927012) (lf 101166881374256) (lf 1269787)) (node (lf 68723570860085) (lf 1008908577555300396) (lf 68723570860085) (lf 68723570860085)) (node (lf 745503) (lf 1026932871938080844) (lf 745503) (lf 745503)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 1135020364855738446) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 9297996778346138517550) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 1117019159478976596) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178821) (lf 7674638246268285353998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3416479) (lf 693636808134836246) (lf 1253521)) (node (lf 97318524510375) (lf 6641611579735509680158) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 9150620987438333214772) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913489) (lf 1022425977131155478) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 12080021509) (lf 882808885621522464) (lf 10134659219)) (node (lf 103915996881045) (lf 1008893184392773662) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 138554572243056) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 991351) (lf 1044959922616074328) (lf 991351) (lf 991351))) (node (node (lf 4093861909) (lf 102263641767994) (lf 103366441533496) (lf 4093861909)) (node (lf 4228243487) (lf 1026933971449659436) (lf 4228243487) (lf 4228243487)) (node (lf 827491) (lf 9298167931624653324364) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 103363488743436) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682362613892) (lf 136347495596039) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 1035923578652672046) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 1135030259721961562) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244369) (lf 114358739402766) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 120956211429396) (lf 1204359)) (node (lf 7046766629) (lf 126450683035653) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 837768492375031860) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1022395190134030348) (lf 2056431) (lf 2056431))) (node (node (lf 1155085) (lf 86867055984645) (lf 114359276273686) (lf 1155085)) (node (lf 11216124826914795094032) (lf 113260301500446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595473) (lf 131955086458956) (lf 132505178595473) (lf 132505178595473)) (node (lf 958547) (lf 124808529051680) (lf 958547) (lf 958547))) (node (node (lf 84023517438318590189256710) (lf 1026919680147488820) (lf 7010555471708161441828) (lf 84023517438318590189256710)) (node (lf 16711622809) (lf 1116988373152940076) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1116994970223018042) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238713) (lf 6936642381429482881036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228128799) (lf 927853682350473292) (lf 127556100358206) (lf 4228128799)) (node (lf 14161584323) (lf 1080987063388209196) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1026933971449757774) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 81373390077966) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3359083) (lf 6936768486617095995412) (lf 1351813)) (node (lf 3959791659) (lf 1135030260460388448) (lf 3959791659) (lf 3959791659)) (node (lf 130306960662733) (lf 8855364995867386429492) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693613) (lf 16845471756) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124955787) (lf 102258474057733) (lf 103364428267546) (lf 113810124955787)) (node (lf 12550840499) (lf 9297996769550045495326) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 16643981396) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 14362001413) (lf 990888686185218086) (lf 3825410069)) (node (lf 105016045559963) (lf 14362001452) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 9150611983537613340730) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664395965) (lf 792710503452639244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 104464276209814) (lf 963883575726948357) (lf 127557308317776) (lf 104464276209814)) (node (lf 1630279) (lf 11677679662) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 136347495645268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 936826793187606542) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598041) (lf 3424627) (lf 7969849205141493235732) (lf 598041)) (node (lf 90673421238057828838834188) (lf 10603560990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302181903) (lf 1035926877187555380) (lf 5302181903) (lf 5302181903)) (node (lf 7449927727) (lf 1022421578950361108) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 136348368306220) (lf 120957419438112) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 963857187447930910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401623) (lf 126458870415456) (lf 5973401623) (lf 5973401623)) (node (lf 8389566517) (lf 1022431477776384068) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 16644087928) (lf 104465416306736) (lf 85232590957989897410068490)) (node (lf 4094074925) (lf 1135009369000722476) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 9150548943038434689100) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7674638245168773726220) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 8926216276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 927837186790375470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 1026938369496268886) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 7674674275065304383502) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646745) (lf 3539325) (lf 84672461881366) (lf 1646745)) (node (lf 105015240155279) (lf 8855220868584682405918) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 113262180548666) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 16845553686) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 837768495797583924) (lf 882809985133166624) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1116979577060278302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 918836584605384762) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974935) (lf 2056412) (lf 974935) (lf 974935))) (node (node (lf 4093911053) (lf 102263641817146) (lf 118759604551736) (lf 4093911053)) (node (lf 105015911243935) (lf 123151745450028) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 8855473095452583051340) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 7969849200743446724620) (lf 3326231) (lf 3326231))) (node (node (lf 88859811084653856798556166) (lf 1008923973201428566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 9298167915131978907694) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 1135032458745249882) (lf 909421) (lf 909421)) (node (lf 3375445) (lf 675621310113693716) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p31134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc44cd88e31d5a24b25cec58303ee020c24f8eaf1bd62e742aa8b789bd73ab46f54eaf98ca15546204ead86a6079475683831d5d37ae3988c2b03ca3ada42fc86d10be1aba6f2c865101d1da6437876898e7203c5d3c8650f192cc659892ad1bc92cc62a885591b4928464e786bb0d662844394831f12ca4aaa508c95b0d1e17c44e786290c3e2cc42908517174e15442aa8a111b36020c0728472974f28bc6f280830ab203942398da49663256c34785f1139e18a430f8b311bee28bc2a585491b4a3794239851d01ca020a598c9cf0a8a2cc428e8b598aa237aa598ca3f2555294e1b98bca92b70f044e7861f0d26256c34849d7893615544eb495b92b600fc0208f031d6e16147724a4586b60d5c459495b81da1acc35d8727046a2914361861f010648b402885b512b63c0c76285a11dd90f064e786c30d76187c3598b590782179434986910b2a1c9c2cb823501da01040418021046a0c5c0f743c1939e187c5d383c1046a17c434949cf8d76187c35985ef0d22247e202872487832e9c5ac83c1139e31cc3988edb055e247a4e7cba716b20f0430f87310d2a294c76d83171662273c6134b3186ae2cc248fc317123e48344c383571235247e4c48357123d294e6ff8a5114a6020c25685451c152e9e5ac83c10d761acc39385ef174d31ce5288a5325552e9e76d92b118e60d4c1ab8ba6a5631cc495c839498e71b1c3598b3105fe00f41ae8a5325560e52598cb3118e52d661e086c70d761cc43598a450bca3b6c18f87291da6054417f8e6d05aa31cc6138b3186b62cc2522c6bb0d661c940a98726939f0d845ac43c18d661aec95b87270bb617bc2f887292562187c95f92c50d2a0f0428b92bc87834acc314861f258e020c912804b148a281c77684710782273a963cef30c52187c0728e5308e6117495d8d9ea58b3bfc2b58538a57f1acc35d92b7257e1ca2961c493258314d477f52bf8a424af629c8efea57715442aa8d92946f1ffc26a4a33946628dc04152b99312261c95552b7862e1cc41b7476380c61d8c40852b5901e21943fb52b39de618a4020803b089a3b9471f842913654ac635d861f0d66179434983890e4d4abe073808282d7054c041416982d6008c0b452ad8aaa366a955c2af055a020a954c66b051d4a9e3e887d5103d202e436880aa54b03b404152a382ba4852950c7d50fa120e642a8838a53f22043e3929d8ea21a9c198529b896a21ca94cc36923f71cc48fd474786d21d1a94bc0e501894a5636d863b06e249ea949c3c10b4547ee8fd83468e8b19243a251ff8c8a028c8ff529181460eac218528f883211228fac40301051d1e39887470e921ae48fa478190de1e02946c76300c51f1641087c4a51716b42fc475b8eb61e82944c64b0d214a1e3358694908b211430848758dba313a3aac75510e94a16398824506f20d2a941c2450c5d4a060608472902b220c40a48238cd21a423acc759104548fe031923f062149fe07f81668a4f03fc09845238a4601fc29344fd86d214e227bc4fd0d7e13da93ec421083e00ba93dc735249e49e637e865b0ea1169e2bc85a6a4ef15f433683d70e0e16ea93ac22d044e165a939c57d0b02082241fc75b107e1842938c73d0c2221cc441883e903b1d6440e481790ee205a937c557152d49b60158166a4d716fc2d252698afe1604017526790f61fce42a87f2a4cb14cc3288748a4c718e423e840d014610ba930c75b11021d4292fc6db0e6d497633f925b90ea21dc4275259a38e213292bc6570ea149562bd86ed0c9a165a929d10b20ca05ec7c25251818209141bf828ea49f4914440524d90da20da8e5d1cb0c21492e308881b10aa2112924c81511061fba923c815248b220c43947ad90aa1eb2921c2070cde082a920c30f00c648fe3e1876390961d8a91ec39b07b50c1601f822703a607ca17dc2fb0d720c1213dc04f045209ec10340fd81fa03ec367523b857e0d1a91cc6c10d9a13d291bc03d029e020a913c5ad07fa489a91ac1d303e148ce02883a108320f62918c66d245f10643175227809e489a916c04f0456020a088c0f9022148ae110830ca45303e40a78110a44f082c01683dca44b01441fe8082a447445c33d9110a44303e41788110814f00ec053479590e21e5290ec04f2439487e113804f03a6082a90ec20b0036020a90dc04f04520832003c011000e000403183c30eba1f8e43787e2a433128404152178eb621cc39e5215866e484e3568530a42307941af8756a41f1cbc32686ed0e89483618e831f0105482e2038082a413217c43687caa40f03dc08b475787561b8405185770b1a20ac3ab92058f461fc4901d1d30c1e10c2423c7f50c221d6442352018ce211da25ac8830f8d12be257807b096947fe23d91fd881a10ba8fdc6b90e8947e61e8802ea3a719148e951cd8aee1b8c31f91cca3ef1cc41b4837b0e8a47d630d8346a3e7194429b51f1857e0c0a8f7c815097e0eac3ad87ff09a147b60df827f037947ae2bd8594a3d31de4432876aa3cf0dd40ac91e586b208fc19a51e386be07948f0c10d204d477e18b82fea3bb100439251db8e5e1d1a8ecc3b3005d475e36f864306c21cda8eac8850f9321dc3e451d38146097a8e8c2b50661473e3978744a39b07942c651cb90ee21028e4c39b07ee1ba41dc51c7910622022fac0a3030917ce2f980810be9) (ReplayFast.packedGroup 6 0x1ca26d2c54b0a8a3692396cda90aaa37da395c72b0d621cb276ecf8120c205ec88348eb8a3e23aa769c16f02f63cea763c14d02961ca2756c5210ae5392e334841908e5291628e84f6939f42a484481a11f85268e00e801f02cd20de33484930d291f1e334849f0d29019603a8073007e00f4037807112c6019435985db0f8e20dc1a88a4513170c5c17d483780ca1acc2ed896300820f0472586eb062e20dc15988b9131625523e8c7d10faa268a4c5c6430db6262c11f89cf066e05744a349cf8db6273a4c5c64300ea01cc03780710f8e0aa41c983711315392e032896300820f0445c89550d6616f447c86db0aee190c0f28e4a915f471c41347c7855219ac1228379243a0a2a032c96300820f0401e803f00ca22bc3758317106e0bec15983510f8e24c41b988e68f8f22e43218931047e0cc43e3888310e6497c4aa48af92c6019402083c1148a22bc472891b11fa18ec36d88f384823b1a457c96300ca291402083c10dbe22bc3218ead11e6261c11e8ec786e63b1a756c96300ca291475688af11ce3b4c01f81e5226522be4738065115e3b4e1b989309d5b258c0328a451d5922be03288ae931749ec4c54a45948a23f41b088c09d8f198c51e4ebd827e49023adc75b0f8d3ab60328ebc915f1b7c02083c1115e230475688d89d8b1adc27487289103220c44092789d7b23e41b8804107821b7c498895511ce3ab6738863b139d019603286eb057e20da032c04107823ab44aa88f911ce22e431d81e5047a0d84762825b11ce0194039801b040e00fc75e826922393b163d487d510fe475a75ec03f22653ade2bb88270f6a162416d85bd060e1c9a758c6db0c761cda756c37b1132155c4a347ab8afa1eaa73fc7b90f4b21543d24e7982ea3a02739c669093611d2738c24123a139b681181751e9d1eae2ed87030f553986859903502de4362727d0231e9e05d48554e318cd2126c34a4bff8bb6295e3338692947f07948914a3d8e6e28b6922929e93db27547a08175214927560b7817b1e69273e90b87c6935b139c3674837807a00fc41b49a985921b3a4d1c88b24f1267e16d882d905a21543dc495b905621b43d148f58c461a52474d2090d5d23261098ec0908319a424d86908f57199c2da473d8e0a145c39246b38cd60aa434943c18af61ba42f28594851b0a344ad83c10e7a1a3c35984930f5520de18b83008f572104464855511a11ace2ed87ab0d6628b441b849b0aaa275241bc54514791ace31e85bd0aee1cc436d86b3106d210601d803f1081238e42a882c90833b3475b82531c7d1eae4d48545135a126c2aa899e8e7b0a3401d804112b6176c2de83c10aee18a430f87310d2a11343d5863b0db61cf441bc975119a268c4f689df06b608fc32d840f24e11cf649a86b38db618ec01e803b007e01042bb86c70d660eac2c38e311cc23ac4415886d10f21cf41a8825705b20c0c45947ab852a15dc516899914ae26ec37e865b055218f420788e111ea08fc1b98611108621044368877106e1eac3b08273077e1554057847113a9203e3c781ca8ec3196c2d146c383961fe4425878e8a2721943b08062851b28fc35989cf12b617c430f828d0d2a0f0447188e90bb616f42c186c70d8618ac33a870b1de63aa406f85130e460abc041851d029a0544736803517fe3bb41f28e4f055207dc407921b03bd393e36d863b0aee0c0417f81e106a2392e2c48e438e6e31ce415886d10f12ffe736803501be0f74016839b1dca0fac154880f9cfe0114769814304123b1410b92408a273bcc35986bb1d52037c38587291df60fc40a2856709161fdc432880f0a26144426d8bff07ba00ac1cd8ee5099e39b40a7811297ff13747764ba78296020a51fc455051a23a430f8695139e1aec35982af25564834394851d0a422e724fec4ed038524e60e58c730a2123be406877790de1dda475c5210105217643b885d0d5d23a6314804b0c3e0144238894b0aaa24e2146c95b139e23ac35d86b311d21ca4347828d241913ee5d38778851b3bec76686c50d7618ac30f804d0096013c0288e7f1ca63b141468eed09f609ac27088ee86af0d5c5ab48e991d223ae25684a925811dbe14f80b10f6620843b748e98d1e17c4315861f17fe148424d8517147e4894026804b009e0a3472588e91ce6390c73c826b08be23aa474c04b11d227f472748e99c9623a44fec4e3138123a6027861f0c56012c14688e91d8d27064e0855513f9392e027804b009a392c7388ebd09c6117c4e04bffa582124c5ff861f009618ac027828d1d9a394c76288e984d623a26f5c0f3023d2ffe041851d173b2844529c5450aa215546c84a11942236742ac8ddc942315242a58d8e93af098c14f48e392b6176c2f889cf0c3e284434a88e30d761acc394861f0c56275c52986c50c522ffc1be8ead051a082c0168029173a0f6c6f58eaf829a04a2756c6bb0d661ca451f8eae97ff1aec359872913ae28fc5ff8ead1d5f039c041851d25862cc25accb591bed2ffe51f8bfd0a8a2ffa756c9d7041a3b14729826b1d9937ae27f8b30973b127c041851d07ba11da51fc521145f12b404149d7945e275c2a28a3e94a73b744b2c3710725238e30f8a110d2a273c471896506e218ac30f8a53051e039c9064a538e6224b65298c9091c7256c30f8a110d2a17c41e089cf062e0c7c2c181f7173a)) (q (ReplayFast.packedGroup 6 0x1bac18b8728a6a70524094535184920d2a9a7c24526454d361b186df0e714d2e36986dd1bb14d263f68872a68f020403e852ca5db183497651df8dd6477a6a0c14d025d31ee9a38c7b06aa35029a3c36306ba30a29a2c22b04194d0e1e9802ea68301dc25c533f82b20cca99ec2bf05fd4cee19f8168a67301dc29653378c9e0ee299ac6030e694cce15a8336a66312f4268532f857e1b3a167c8031056217c26a82cf0e294cb6442932b8eaa1cd2994c63b0db61cd2993c091014d4c4e3819312830b1e1c0c2532587ae11b2991c36724754c862ec8724a63f1b3c98ec39f07694b6e1bc92daa6371b9442f5319862e1c9a98bc7d50fed4c5601282c8a6271764981c5b30b72184c33792652606081a988c5bd0a021c42987d24f0e6d4c3633785b2a6171b9c38185d90c9a483c910859706da0c74984c1d703dd4c1e086836309ae1cdc982c80710f94c0e0e98596a6031cdc94d8332a5ff1fcc40252c38a664b0a97ec18d21354bee888910f08b63f1297cc22d040d2ab6556855719ad4bde1b18736a5eb1b7495147d3875a1f4c03152f38c9a1bb43a145958bd61652978c24505254bbe18382fca5db207442152c58c9a4b12975c09501854ba6373922108121ca2973c75510d14b9607f92e3829604a2970c49d0ae54b7e11c85f684870a3c148824304154b760a78114a5b709141a352d983ca218a065c09501954b5e88b91130e1e43ca96ac7650f660a7a969c5c1110718f444152d189224b3e2998570a59b491c39b52cb8c861cda964c225042e214a963c7770eb94b1637691ea93ab1c1403e851d0e56275439452c38ca21d0a960c09524e54afe04a80c4a57b124420c846ca5730a9c1518082a56f16f41df87608beb071c2fa52b38b0e1344958c807105d4ab629b8742a547190439a529f86d2483a94bc651239d4a4e1df85a2a4eb3f140cb8faea48308bc0fb52218dce1c9a904c2370bed40d640188189d8b0f6c01581289d6f1b5c28487109bd713dc27a84c90251275637485f691070eac2c34877846e17ea438c0e5019111be310846e90df454c2d091b490db0e6c1ee486b82864902432c5050e21218e3718eb68edf034c3b748618096482242dc40f254516562bd859490ab1c0494947578c8a1d5a429c5792069212e35f8ec4909305f44ea483b808a37aa3b0c5790ec120ce0a792208b0f15dc2c345a38af2168a0f4c03703d1079e01b81e6875f00e41d743ad80720eb21d8c0390761047e022811e82430114090411d808a0472087c035021d02c602180b0816b010c05a40b3808602ca05bc043016d07fe02381fe83fb011c0fe4201808e08021e2c04907890f1e02483c6878701241e143cb80920f2a1e4c049079116962bc85a4900321dc400482990ee20a23f6c8830fd9209644188328fbb212c3ee479d90961e723d8c84b0f611db6425876c8ff3212c3fc47e790961f9a3f2c86510751f6e43287da8f3721943cd477990ca1de23eac8650fc91ef63ea87bc8f531f543d447898faa1e22403c825100d1fd641287f48f0f20943c3484590aa211241ec85510a520ae436886a8f6f21b43db480390da200a3f0c86d10551f4e3e987e090271f4c40947fd8fa61ff23f4c7d30fd12086410883c8f6720843d9479f90421e7a3ecc8710fb1005643780148f3321bc3cc46af90c61aba421c8610d5d1fb642d86ae8c23212430847eb9086184220bc7ed082d1d9e3f5841680c71d9c03147658eca018a3afc75f00c51d763ae8062a4d719542bc926a8b1315dc2c4458b8aee162a2c6c5770b19484632292109f0301447c04eaf809a3aba939c04b252d392e2498e4a906f192c41b428d8e5e0a323a2c72f0e89490e0279242a4e303a405352658af649d291ec0512479494633892508a4f0134293525f8e5e499291dc731247548d61139234a45300f49145227845a489a088c03d0221491604780a6840f013c1034209809e0822105c04f0415083e027820e87bb01441ee43db80a20f6a1ecc05107b10f7e02883de841b013c10641f1807e07c21a7c731069d02ae01d80aa83bf16040ef43a58afe0e9208bc03d022d044e01e8112818f012c06340cb8096032a2ddc57d0b75481e01e920682570134095412d809a04b2098c04d026104be026812e8193012c06440c38096030a062c04b018902a601d80a8815b00ec0564115807a0452094c04d0251046601e81188b2f15ec2cb459b8af6166a2dcc57d0b7116de2be85b68b6b15f42da45b38afa16ca0f7c03f03dd07de01f81f683e700fc0f941f5807e07d21dbc041076d0ed602083b4877701041dd43b980820ee21dec04107790d1e398834686931cc41a4434b8e620d2a1a6c731069916662bd85988b3b15ec2ce474b8e5e1d2a3a4c72f0e911d0e39787429e6b012c79a43c18c8e0f0290bc04f24e5472602091c88ea709541288f56802b1d4c00a52098186025c04c862ea3a30f742bf83a30d9d3cb67968fff02ea41da8a7c6270492091c36790d9898e132401750b3a1fa464c2b39194a06b196c2d24f3581ce118479a4f8187420f6a7a0c6b50d7a1c9279ac09901893c0e37485e50e4937de31f81e504b52c1e583854d0a8a2c02583cdf70aae2c1a77dc05109ed36967f4826b229d165637491dd0b291cb66d2872c9de742d4776c1711ec93b96825816f216d36a638284f90d6e) (ReplayFast.packedGroup 6 0x14c0238fd528363f8c38789f71252133c16b8fef1f96164c1dc45b180923fcc0238fd50b5e1ac437591c90dd252847f78fcb099e16144f342e380923fcc0238fd5244e3ff4029814d07f604b429480f70dd6472439086e91f3e3fbc7f183051f960b5c2c2891c80a7011c7ea80491fe6394c7288053029a13b41fd812d0056508c2d883dc80a7014c7e2405789e213cc3674053808e3f540248ff31ca6394402b84f109e61b3ca1181db00a6082c107807d045208ac094813186fa0e4a029c0491fe6394472984f309e21b3c26d8ff90ac6011c7ea83d70b5a52947fe80530e1e3f8ca0d82e305ca3f940be8f9e80a7014c02a80590a22274c6f2855d0205015e7fc80471faa01247f98a050b3e16b42d894a500ae3ff2081c78d0395015e7288e532846158c0238fd500923fcc029805500b2015c0818fe30e1e27dc096813100fe05240c58f9f0396133c3c68fef0fca0e6c2e985830771040e0a5941b025a0b0c08186ce940b3fe40238fd500923fcc4368fef2956487c9138fcb0b363ff42c289e7140a141452754aba44e52ac0a5872aa95704b491380290e5652a6115820aa94f03dc0a4812ca94b16b42d88724a947074c0f745b9845208dc2dc54a183e60c1411985b4a93f0b141238346a93b16ec97c85b2a937167411991ea8223054408854398daa50e2a4cc0ed0721525e07480ed0899525634686870c5d0716026804b0389524e29e8570a64b10642499324a92308c40fb548f8e0e4dd2a46c64927030dac9c04699a5561a5e34c86130d2d522e32584a50d2121562bc8854a9131b9c3a254878e6a52169738710a9070f5c9c4947909fe16ec757822d0052081aa40c3bf08f211b2a3fd2e70e2951f64128872a8f721ec41e867ca8f30f5c38384f4a8ef170c33e547588f216f433e54738b8e1c42a38c08f069548c62be9230a86f50dc2c4546f86e24c8aa36d4370e2151ae389882b10a151a638385b2a8cf175c3338690a8cb14642b95463860e0e4aa30c70f09a1517e41f87a0a8bb126c2b9545b91c6206aa2cc47928af14042b954558b0e10aca29c7f5105d47761de840323b9514611981f6a89f100c1de544d860e140439448578fea215aa25c36d23b5512632b8637090619f2a23c23f06615116328937aa88716f414a867ea4b3195c37b85c724b21d42947c491251d4bbe444888711c620ac2c4871303c24bbaa20c6c105f950fe31a873aa86750cc444543d857e47c417e814f022520a6414884ea7a34f44443543b8b8e1624a1b8712a873171c2c35437905221a242cc7a910b150d62df8586a86720f433f54318c6a1cd2a17c63525ed4dd63989374a4b3496433e542d8dba1cd2a15d4271d5d50a625784b901ce11daa13c10102064eb638e87190d9d048e014802302464efa919c3dd07b248cc9d65425825a508e08181010d9d508604680e3014d1dc63f48770a83f0814337828a88a7184c310844c8897114c30c844aa83b0b14123834c83ff16840ff541b829608ac190522f87720ed4327922ea6b71ddc3cc811d03fa062c13180c28a47148c296807d26b617eaa0cc5a908d60f6aa0bc61b0c5a113aa0ac029004a05b2a09c7232802191c2fc54118ad61a52a07c6f10b3911d63f4877e88df11bc23a540d81da12e2437c86f2385502e22084b8a81303ac25b4013823a004c0fe5407846e1caa1efc3fd07bd50163098621089d500e2df83aea8031c8c2fd53ff81fe3aba9fed3b5022614b437580fca4bb18d492e53fb8aca45aa9fcc31307154fde377874aa7eb087401b804502724a329f9c465018d4fc6082808f068205b29f7c1050d9d4fb61138206a7d716442fe53e989da04b29f3c4db0a494f9607c8112a7c71c8c19053e1811e02a29efc58f07714f7604680e301894a768e384b525394f6e3a893d9a3aa0cc28fcd0d9277e13d409391f8a7af08bc0f9525da4ba1cd29eac23103e14f4e0ca8137278a03d43b58779023d47d602091f4a7a320ac3894c4f8dc21b8c36a8c4ea79f15446f845ff8bfe1d429e6c71527971fb443353c998e6161a9e3c0d301a2439a9e2c08901654f0e06f80d51f7145861f883eb22c14f0601a8039006e40aa100c21504013afe7738ebf0b423bda410c765104217529dfd0d909f14c1e36f9306a77b1b0436684f884e70904139486d87ee21b29ddc82b110d4ee60e681e6971718ec3218b8aa76f190c39d53b582a204629d9c2c706994ec69278738a75f140c08684bd09a94eb6336862ea757023c0b353a981c602b20d0c1a11f794e9e3a0862ea74b1bbc1b582bf239e4e8e30d834ca743043416e539f843e4a329cec6d30e714e6e1b292cb8dba4b2a9bbc63d26ed4e662078430a72f043426b5395902a1e0a9c9cc691c1207945cf514fa29e0d1a9c8c1e1074e16729c7c0a3271b04340c3538b80ee044a9c4c66d0e0e0f5c2d95387881217f29c2c1e50dc616229c1c6dd0e714e0637791cea6ff1b9c394537d8df2217a9bdc6ef06da473a9bcc63b0c862e929bbc3ab0b194dd615f914f24754dce1a086cea6e349f4317536f8a2e4d7a9b6c49126d71064992c66d26494da632793678de247aa989c6e926254d9632187349803198c60053638e064d529a7c379269d4d863698734a6bf1c149aa52f78dbe4bda9aec73906ca2e629adc7070b754d6628284d0a6af190c1b2825aa6ab))) (q (q (ReplayFast.packedGroup 6 0x19c40608292a56f0b0ca9444c58c0618c430295511b862dfc32186450c72372c6aa8dc70dda1d149bd835106d236dc6238d1b056a057419b87cd0f9e20e440e85310d4a13146d885551b1219a42498419264a1a4423692b71b89554631f8b7eaa9f4a9c19b554d881214b20b5c23502d5552e11781eeaa9308dc2fe554789de04b2770c14f1dc155161f880e10eb9550e07580ac8e9719443a54ee19dc25312aa0c08d27ba19c4061536783de4d9c0f8553f8dd2165a05ac011016916b62d683daaa7b1864239553b8a2e13daa9cc1470a2554dea798112aa6b03a4922553381ca4baaa95c6230c5a11da2c9c59307ae54aaa98c0eb08824f82a7fc15129fe044a905c237241554be04e809b0c5d54b607682370d1e0ac2a95c68f10ed54a6160802ea7db074c9f6552787363bbaa92c0e70961548e33484192a43192c317551f8c82103c215532f8e624cbaa8ec64b0832392c130951b81ca2182a8cc40d0855545e92d8680aa2b1b9c961484b89ee1c1442584f4aa2715fc2be86c90d7a13d4a88c3f907b50a46068810285130a443118288876319341d8550f8c361d2aa86c5db0e554cde99b844eaa1721ec471858ca86b18cca1a52a985524aa2a84c3550665541e35f86b70e49533e1f5839908b2533aa82d28d102214421cec3b529ca0e7423653ef820e4fbaa81c39929c1540601c83eb251953fe00f801902a2101404154b787f6020a044c089296d53f62128488a9f70f243f480629dbf03ac76f54f985ae0c4238bd2e70e2d53de165830ca9eb11d41e354f38046029a9f1c15327c553c62d6820aa9df4a2ca76c4fb039553ae20183b8a9d30ff41ee54e782a61c8c2048528a9cb0e6c1fb83b4a9c710f425854e187ca0f0aa6fc2390105537608e830f29b71f143be54d98c3211daa6bc087019e02caa6ac5e529a7191c34954d181fe04b2a67c4e30785533607b8054a99703e4a0554c98032007c04154c7802e007404154c581fa044aa61c3e508b21222a60c445076952fe382870307b91f4e02483990fa50bd611c85f885cb045417282f50d9d52f60cc928aa97719b42da54b985da48a2a51c091012618ba113c227294552de22d80b2a96b0e642d083c4a96706e4975446b873e0eea13cc46908d618ba130c279050218ba12cc2590c0a09829f5c40327d552c63b287c5061952be01380c6a817054408941e9842607340f453d3847208c42cb40058fce4a3400283c2923b037448e520b81da482a77bc03907da4a32777c3ff08760ed2770c2f513cd21264248f1302e63c7a717ce2f02fe05cc7124ec98ac63bda759c0d127a5360e2e18dcc9b0304d4079811c98e315f4638940b0756360c6bfc5bf1b0131c62e385c11afe0eac6ea4c6d8af615f46368c710b8631ba755cec91dc20fac77748c99d5623247594e8781c602340614e2f9d0e05c471753d78af616049eb54ad82a214b263cc14901ee044a63bcc7918ed52ae073808d1dbf11040544eab843e08647554ec987e60fbc76f4e5d9cba05f40b98e549cbb39740b78e869c6b035c06f8e349d733ae4717817b1cb93ae60be8eb885e3007403380a883e70bc40f94e49808e010c7244ec1811a031a75cc17f1c453a2e7458ec9042a3b02745c22304323ae26d6c77b023d362e74f816f1d1535366d68d4d0756362a92cc63324b152960c194a18f0e1f3aa05c57b0afa37646ebcdd10b7e375a9f4c0f9022d31e62df8c789c1b1da405841f38af616040f94e099c12381c2e38e0c9c1317042e18e08a56712d43da476f808e09ac3b7528b826e047a913c049008a39da90fc6bd0d9213e27f1cf011df21c3c7684fcb817611ca729c3371a5b183c2984d238c7a0eac9594a4f9dc6133c77c4a398af615fc1dc4a359df23bc42b38ea6941b10ec502c3ff076d174e01e85d293ef16146e849e7829e04624e9c3ff01d610f425c49299c6e05ec733491f81d6502a48ec5130205243607584b08fbb1af435a8407123d1dd62ac8ad48ee715746c841f3846207ca3b1c6e30b0a0b6a2e9c0f9011e49a22c9c4070d1e163e07684b687631bb43a543ad8cae1bdc3a843058aa2151469142f99a42152469642f387fa2472004c04500123eba171c7630a1d076e3b287c52455043e309861b051d01660ed82c880ab05349f44053829a13b4005c3fb0a51002602980491fe60b8c2768ff907620be47cf80091fde47241cd85b10de2163c2c98ffc80130be47cf80491fe60b8c2768ff909b6014c0238fd5099e0024486800b05e6160c1828fcb0b0a0b5c7fe8fe30e3e506a005c5631f89002626784db0016002402a805905961bbc08787730eea1f7440983ad0a1e10942af853f1ff50be61d880491fe60b8c2768ff900a6011c7ea920705f20bd437586f11f963f8c2d88fef0ba63ff448ec22d2515174e3878585149d16c61cd83b8876301247f982e309da3fe426d8053008e3f541e783fd07f20fdc90f8ffd1fee3fbc7e585610b0a0bcc2678f9f240e1bc42b98a3485e7002c02a80590a1e0ec43ee881085c70b8c03f812d01fe03dc7db8f9f02de3f12171c2e31ff201247f980471faa489c7fe82f3025a05240a58f9f1fc61cac38789f7141a133c2818fef1ff628e41cd83b5087615ca179c05300923fcc015802901ee0f747cf85b10b261bc41dc8fef099e27dc4f3870f0b0a3f8c1798fca8b27) (ReplayFast.packedGroup 6 0x19243a1564985ce1b3ab23c03f007a0c0ab22c6ad066155960a49564ac870f5c383866d293959069088df0ac7f20540ab95a2915f0eb445795d0ac7b175c9c4563b8ab63772a27d44f077a0ffc348563987565412b1bc6630ea11dd643991c707591dce3b9855b0ee91dce3b98aeeac6b195c31a930eac67198c930d26110e558a608690729b3b58a42ae85571b3958c60e181bf012a031ab17c539233958b62aa8c3cac573f940ce90fca7634ec43a8562995ee155456a52838cd64a0a50bd195231e133c82b49cb942e15544e55627880214b2b12c3fd09ed588e2bc84112bb15476a8e8836939315544e45621821a415ab0fc9e720e5587688a907302f63e4ab0dcfe5035e425ab0cc3430c5d585e249961588321132b09c3ff07795846a9795c89e670604799560f87aa52725d4c15d2b212e965d285c117515716aa684092b89583620083bcac17211ca8c56098dda19342ce55b9808200fc2ce5105881a577a82fc4bd2b713dfe7bf910502f6417aadec80309a1518644183ab28c14df62bc937caa0b21cc40a95a3097e21e4401887b0fe656f49cc43f587ea5412ad7d5af066d581e3749572ac0b0fcc28956038ce211cab00c3ed2a0957fe2489598abfb0dfc8ec55fb8cca2112afcc15d2b69132e38884cb2871575625a8815097e0574aea55f7809e01442dd479d83fa1e743bd4e198caa3862afac8790e7157ce97184f8abe3103c21745a58caa170c37c85a4abdf193c8f555ed806a00e426b47db8fee1f6c1d755eb8b861be438955bb8af256eaaf4c0fd022d567640387ba8cef1b8431b959d110510ae1d586e10aee103c31b88e30fe6211444186770855579e05c80eeabcb18fc2c355e3a8a64e62af0c8071085577e2bc865d108957760ae95cd2bb74a9c19a55d98cba20fa432c6d710c9575e40b87c92bab14c43078334ab0f1b5cac35359897a4d62ae9c60f066d57461d59438ab9f023c0b655cd82ba568a87bd0f702f6413a729c815096a394aae5c67108d9219637d886490b32164340480190d20e9c40084d0ab934fbc0b655c780fe571603e85fcab8718e40f285c728761624353899eab8340fcacb8f1ea72b568c9ca8186905320a433e55bf8f0e1e9aadec17509ad56ee380885e8fd71f843f555b98a0a1352adbc401076956d625f84110a61492e207924aab67100c1da55b18832113aacfc3ab2b3d56be3558844ab5b50840e055ab8146191412e524ba496568a829d0531ee605ec87c55a98c8a2112ad3c18121f13eee7e181af21113e9e7d39081035e3eea7d3c199033a3e9aad2cfff035e3e6270ec14f27c938662e1867e83d71bc40f54e159c3a38542e08e189c37171c70d545b8dc20eaca2d95a3897e5682a1dc63328753ca60be817f1e5156862078530ab3f18cc2e394392b3b20a433f559b8fda209aa2dd45b0b19566620c9280ab2f03a405655958c261884224559388020ee2947c651251d564637086330b8e12fc1d5840f0b0e516c298550faa1e0d32ac7c6590cfd07ae32791eb03d6165aabcd5732af20ed2936c02724d956361bf9568ab17018c3fe8488ab131ba42ec93130b2e166c1fb839b0c9e0ed2ac3c6fb0a0a1c52ac2c15102290f5602883d5005d08261158208ab0703ac92252bf904a2132145c28b051219c495f5581897e14c2abfc04d0096070aabed4e523d60ff4a4d557b9d5e13faa4dd49b0bf647aaabcd5730102100c0f78596aaef18e412e55758b8651aa8ecc0c1038107ae0f591d8aae71674a4d81eeaae3192c33484191c9611b4a1085b108994a0633892809d0b09141bf834e9c5b38b4ab68e848c23103c30888452542206c42d556f8dde0afc9d291f72aba4f52ab6c08f01551d2e299874aa7ab0afcab680f923e24f5417f556d857e50f40f8807d0462044c17f54418d625102ab5c14b0255510e337828b288616d2ab4c2452475559e05d846eaacb03dc0954d599ab2028c5c25563852a1a5a90cc63b0db6162214dc4a724310a66a1983ad05320a6c44495630f5a011c0218274aac70eb444488e32872221c41594330b8e1bdcaaf8711028e3bdc3e1922aaac35574a0e555f8b8e4f469e883aca867195c31983ad0b8e50ca5c1c64917055576012802902cd484e331824106e621143e6881b24260ce2aadc297047a517c12e555987220e3c14a830728d751ac33f555781460d7c7a8547181560244a3853bba7760eb2aaac361047a0a5c8eb8df70f5221fa987d30f0ea128be2558a2eaaa72b9c2ab8dbca67f0ad41aa933ea88f0df41c85331856a0d4ca234d838b8e360a291c4090a45453e398914e8523066c14847d387c61f4a172c14f05c900160248004a3a301448e8459387f2164a182c6dd26610be618282f8824701c4091535381ee4d4a4eac07f13a9022606a8088a96b0fbca5a41ff843207faa09c4092825500611c9400aa8f0534aa345ad87fa16b29f5c23327d54f8e11c93e2a9e308b4a7854c1880253029dcc213277150e63199438a8330ff4a0c48558cba2152a33c64728cd4f7e20193dea78f08bc0f853c381aa4f1a9bcc0e127854b2637e92c89c1b18d49bc48538dfa214a41dc13510751d8637e8760906700f441947af81a60a7c70687aeaa83038caa04009808600222d8c3f70b613b060718ec0aaa3100451c428d8c2e0a3291ec3f7247948d601f9234aa53)) (q (ReplayFast.packedGroup 6 0x4b9c99455b98c9a56e2b59c75b23a54b9e2e092e6a67301ec99c56b1818248029fbc36d27ed582e206960aad5f19349bd56ad8f960cda973d2e71d6d5aaea118128ad5316cc34b53cb8aee4f2ca3956a784820cc2b46c7072d195a966de85451b8d0ede1cd83b69b6b141c6da56a38cae19f2330c6612b5137062a28dc098cb151463245ff90d2219c3aa91c70bfd4dc63349370aa130574a8456a18cc60904422479790261e5a581c557160512169c891d2890308fc31c884485c7120424282e2ad3f056457e569d965a155c52e54738daa51ca2fac1590be95a6e24d8570ad3301340928a2ea82708e4a09569786b20d545995695877e1d82abbc4a52aed47f6051864523f95a4e3248e30ad232cb42a28b2ea8ef0df4a3b568f82ba5682b46c3d709fd4a263349288ad171924359568786fa06fab42d057204605cc0bf900f27c23caab33d655072906160c287ceaccb1c1c33785b4acab01e403b8320aaef192c943557582f23d3aa36c67f0cfa55143885469894a1a5a2eec5b30bba129428c853d0add17761568a2f0b6751942b9851525550f3e2ee87070cce0f3c2d9537d894a15c29bac2a9288d4d260de81bf06fa3b02315c62b051d49861be91d899cb01dcb42401599a2339442e8c11002a1bdc3058c8706f6493e2ab8aa6a3e70d7c732c23d052e56aa672cce5002a0dc436b86f719a221fc2ab8aa706f60df46438bc10cc628de3a88953910a0cae3aa881706561ce2265c82b0dae15dc265495184820d64051829706621d6cabb487f897e0ae242ec36d0dde4dec8f991da9067056c86544cb8996217a303c66f28d11806b338d36882b493c99442dd821a0d5416e44118cd25472166c12506410ae642e86010c0e498439a42b78dae0eaca3640158822005467283690dae334415b82b918220434b408c1116860d7c82b42b999c2195c37b8369293e254c4a786ef269e0afc5e08b4306920a5c31c959127aa15440f68cc510664dd499e8707060e55d466f42b786d21d14b3f920f16861ae4608934919b90056399894d12a2104436b86f719a212fc2aa8cab0aae15445538cc52cca304429c8363021a4d3443d887910fe238c41c88031056135426b830b0a02142c1668cdf0af2196c9be82b705722d0c32196551cca2f0411e8845146e105420980149ccb0914a94925103f20aa42d28ce0859b20ac9c487070cda0f5ca3b85bb0b7a13dc9f6871318f240bc73282cd10bd59963998367168614e41b29196a0bf1b5c82f483381f220cc089838b2baf01dc1585591857e0c0c07c943ca6930434b3253038aee4d2499452bf87a20e92949c2531f254966020803b08a11d3e8f594e5260510466688551198a2d0c6438cd12d0e33843a786f70c1630441b6925919ba193495f837317820ec429b86ef0aae2a9c0ae86570e16564440d881f10724a84ad7840b082232aca3b80c119be48042e19292ab2312fc2aa85311956102ca3b9281091e10eca4d52bf82ba12fc1d688852bae0d645a15259990e3344b438ce10aae2a9c0ae86570c6649642e3959106e6154464d8bc10aaa331465594770182106466f9281240211e41df867d257e1d82474c8e907595a2663c84f6ad0f1d3c324937b190e1bdc608860b19a1315662a855118b55a160929630ac5f1f8ca70547781825a12121c0790172090a3a7d62f190e1b5c6728cd1097e0dcc1ba855517822a9c2a8874f1956594466280c110f621e44399685107a205466f937d065e5604ad186030816326c940849308f251dc670528989264a22b42c67127120f5c900952b08de1064147840705525032b41c1252a994cae144822d048534b699588688ccb090433243399a5a0ce2265c6d70b8e132a94dc23f06b64b2c94d8330a8db171ca369438ad034fa408b82c7069159fe1b5923b0c364e02ad4c40d2b514b4e36b92d2acfb08b4106485d90ba217c44288790bfd59ee2e185a2accb0d24a4f93e92cc94dd6377836b26e959e6a97816caae3124cab855af86b208fc31c95aeacef15f42f98f00aceb18cc14b938512b7256c6fb5673856a0b7ab38c1f523c559be4f3838eacdb043415a966b83ca4e14416c82d05bd59a61bb8750accf2d5c9088d00a5670ad411f81e5066e4acc16f556381460eac31f88e30fe61e9444184332b5616f423c9562accb07d4b31c1e506be409ab30c479250f0aa4943565f82b2479ca50d4a1030d28de05187890f5206248e995ab03c6247237dc6fb146d4f6e1b9866304824f6ab2ed52f02c928de36b84bd0a0a1fb451b555f8ff21f0a92cc5c70dee1b5c1d6955f2866496444488872cba088407088e310560ad4a1c95d10e220fb40a3830d0aaa1f0c3fc8488acbb171c2bb86f70dae222444388e31056132c42f565b8c921d22afdc4b5104d23a644287c926611996332840d107d005600a87d7075d1c3620895fa8c1712fc08686d7056a05741aa870d0a62183c30588e9066d596606081c28bff17fc39a43b387660e92185c6d70a1a0c2c38a565786de0e2a988d389262251e2aecc5792bb159562e093848b4f196c2d353358aa22bba40bc8170eaa4cd4ac05653856a090419b48438b8e381a0edc22103b51c3615a86d71032207c40e88030f6e4a8426a82dd066e1c343068842aca30d7439c52cb86b64b2ab27c229056138367068734ac9b550cacb8694ac97) (q (ReplayFast.packedGroup 6 0x28bc05e846e9b5f36bc570855115bd36be2ab855b1b5d4c46334846ca60332dc95dc555194949ae1b99432a48f097c06c825a8d871b0c24642ef85de0e4a6fac35b1679372628480149aeb2f8c5f8936d1805353e333948a99632fb49a78d2697d332149a78bbe97430d645a6452f8cae198c5f441cf839e15142974b8ba73649ac43d41cf9716073c3758ba1196233a63789570997f155466c4ba18aaa14ba5c5cb8b0dd62e846e482b91aea0eac674863b0da24e6ca828df497171bac65f82b919d22e2c6a782b907561fcc674863b039e1bac3689035248e10c43078b9b24d70d94ab1524781462e6a81ac3ab0c764e64a82873702f20604ad190351a79353e37581cf0dde35ac2aa853d2d36353a721c55515b538362a38ae899e30eac31e8cf09bdf17e434b4d3d897e0eac26b4d3b8d6e1ac427f4cf188f6582a676c3ab2bc64dda587c6b70d6255ec27a45cb86ba056498786a72601073e0e7852f8dd63362281c5bf161d0cae2818dee85df0bbc1c841cf8dd6073c2a28ce2839f1bac65f82b919d218ec36882cb0dde1bac2e5852f0abe323c67a934f0cae2f24994887b107215440e78ccd19424db467885bf0dfa49ec195926a99d31bbc3758cf88a5f33e467a852f19d133ae2ab8ae899d3155c557452f997e195c31d855f0aee12fc994887b10e620548e384b50aa20ce40e78ca12bfe2f2219cc3732d421d44353852f06711e5e2bb835b090221ec75845cb8dd617262aa8cb0849f16fc42a41e781da12ca0e7c879100621ec3f988e3097e18ec1d5842b26ee220c9cc84d709a2073c2e585c9049e05040f387970a2132767218882972b140c8b64b8b90f64ca25bbc37d26e928deab8853c85731bac37882b919d528b62ab8b0c85730ae43788cba85730ae4b768014857328b43788bc3146e21cc8e38a2d0dee0ae437886630ea20dc41bb837319121bc435c86b106ce0d1ca4f83491552255c4aa8623049252740b0802f07aa334c1e992ba96d31b4435b9310946f1bc467686d1057228dc9cd8b9494df0dec5654a37a5ea15542a8873526ca38345bb8b8b264a2da2516d34f0de228b41be8a6e945b0ae437b86f10da21adc5168a37060e1c54ac38501198e51e4656855519a528de3788a372de633a2537caa90aae334a51bc2b919da1bc431a8a3710e6471c1d696f919a615542a88cc7195a4db48ec8c9d02ae1c3251bcced0da21cd2516cced0de21b44434875525ea3274abb943119d1254e31a942c90ff4e24a3c96832d191e6e33694828e1b568c92392f48cbf1a2c31745a78cc609041b9835d145a59422d1c049008e169a209c54d15f107ee32f86f90af212fc31a85c31bb251f439a925d0f36011c0fd850d10f621e41328839107a1c3442288031056168c33e84132bda58bca36432b84d2497215cc32b19da1bc436882b910fe0dc41bd86f70cc61d44442875512a64d942ab8a6e90ff0ae419586f1168a33b4991824906ce527c35c834910fe0d948c5487f86ee33b41b382630de21adc358895512ae2d141078aa906ca451c0b0826f19a600bc2aa85511fca32b466381b507a213fa15cc32b19da1bc415c8df91a5e0dccb75927885731bc464486d10de233b419582b906e621fa15cc4bf1a761bdc3318373146e0ae24a9c6f119a521fe37c887f12a649e240bc36706910caeb7680152dde0cac1b88ced0de21b449a78d3d191659441ae8873238e575440b4d3da4f249ec44286350c821d54b288d3d2aee340a195d6ef2dda005437896f706565bc467686f10656205cb75c8850eaa594240bd2791bf10cae37b8ced0de21b4443f88170656221493c8ce6902f33b42ab86f10da2205c584927b0c8629ba40bcced0aaa1bc436886b92dd649e493d88850c82205c0ab8e851a0657fc68856f78de2339cb77934f0de25bdcb7ccaa906ea3222b7bcced0de25bdc6749375a6ea0bbcb7956f78cb61bdc36886350b864974aac82952deb0bbc1c956f385520e4ab78d34f1a5d58fe97a88732c7e4982b77c6f117855bb6378854519a55bae9a78c8aa8fb1be431a85c3290d376631a85a528fa1cd26ebc7c3061933b637786f119d937566e78dd90b8237526c1cd831bad385e2e185bf1c2d5ba603f807d0bee1caab73c5e50d2d5b9623696e387f60f72b70d2d50442088c38954df880e537a97fd2ff09a15b7e202846e9a5b0f34237479b8dae18d4696886480271de43cd8012825f04bc094870528455b763738742adb7443488984cf20455b66163834eadaf009c012957884b30a5412c56d591060eacaf152058146191490256d3815655b4124834c822b008c03b8114ada30d7c4cf5623ac4621cab67d21918e64ca2b5fc64b2d7d5b3692a82270b6959de2bd9676a5071cc494156518dba5942ad3c17b2b4d048e0348122a6ef1b849bb45a78dfa169ab0bc64b2c2d220e3708882a70b18fc9c2540188125002b65c64926f55b269128083009611ba977c6d525dd0b3e36c82ce90af215caf8499f8c7e4e140f2899eaa330eac94386b308f216f4a8c945311055b1eb1880e503855b165638af9242229aab61c12d0046031ab60c4050961113e252844f0896501420d94eb29155afe25286948c1b206440f885f2542183419b56bd892611b2b5dc22f07295ae614a95aaad6f1bbc96156b5a94649c29fbc65127ed512e377944aa5cf) (ReplayFast.packedGroup 6 0x32a49878b0f0cb633520fdc797039e1bdc15c857705961b440fd82990c7609d419c84e5177e0d74758887b10f2238c41e882b0b9e157c5bb8cd7057a195c2e384cb0cfa0cb447984571089173e37b80150a964b9c654947719a9139614c81fb0b4e1e5a19cc2b90aee07ec14c863b039e1e5c25f932910f621cc40a91c7096a0ce443c882b107a238c37b86d10a8a00542aa82750de21bbc16588f309ca2da42e78a37178d173eaff8b77193e25f467744e5995e2ddc5dc427584ea0aec2728555194d0ce6331833889cb09d466182bb8aa215646544275839e0a643cb82b904ea030415d8e4b09ca14142a88c99060b0eac97a93050609139613a845505320ae431d87970da2139443f8cc32c724bd2272c1cf0f2e0054197c54519850aee0e78797057600542a2854919850aee13a8455039e0a640fd879705720b2c368855f2bfe0aec1978eb110f621e4471883d105623cc665432f86b62d8c3758b8c857757fc2af8455039e0a640fd87970dee0ae416586d10a0a154415d82bd06b62e64192d3bb28e50af60e78299057218ec37b86d1261e195c66b42bb8dee0aec25e83251d6221ec43c88e3107a200c41588f32b0e51846b442bb897a4c0a13ac1cf053207ec3cb86f705721b4419785050aa212f413a85a717f2195ca3993cb10d2219c3aa91c71d620c943a84275839e1e5c2a48015097a141414c82b90c7607ec37b857705961b44334849b0bba198c12083730ea2222444387ad2d42202c415885f08162194ac382bd057611b423985cf077e02bc05f80bb09ca09d4139813926b61efc91545dd8aa22efa197c455039e0a640fd87970dee0ae416586d10bba0dcc5f58545097e4ca4981887b10f20cbc471883d10561c344798bd919d22fb22eec5dd0b4e2faa2eec5dd26521824439881510030574ac042998dde20042a88ccf039e1e5c4008545002a15540fd82b90dde0b2c3688cb312de328caff8bcb1722198c1208373053233da5c8c8010aaa1bbc0e78cb30f2e151400a86f1146d25be2aa86ef19661e5c25f82b912de25f46794b318a7a5a6a400c6ef19b507ee37781fb10022cc469a934f17f92cc640081fb0f2e073c37785450aaa154400a8bcd16622e449a78d7517b92e460fd8801179a15543778be317221e5c59881fb10022f3425f82b90dde25bc9a78c02972307ec4008bcd0aa21bbc9a78bf0966307ec4008bcd039e1e5c2a280150aa20ae437785c117ae2fc459895ff1ac22e44658c63d01465b525ebc5550f2e12fc3778be312fa2f5a5f1d34f17c52f5e0e787970a8a00543778bd72bfe2f2a5ebd34f17b925f615c81cf0b821e5c36886b70d6225f25e6c1cf0f2e151400a85510aaa12fc15c86ef0da21adc3588bd71a2a34acaff8d0912de322c2e0897da5a6348c4138501104a5a5427a496f8da21adc9c494790b7a1404691480183f61e5c0e782b905961b44400896f0a8a15542a88015265221ec43c88e3107a20ac4798bcd12fa322a5e6c1cf05724ca443c882b10f620e447187970dee1b4435b86b10b824b4c3b08711077e140427a887f176925f60e786f712fa2ddc5e68b6917a125f60e786f719622da4689496f83f62fa2400c1fb17d20ae43cb86d1265221ec3f990350de21e5c2aa81cf0a8a0ae4994934f0da20b2c43d88e3107a21e4415880111e718ec37b86570b8e1baca1c867f0cfa51cc90c87130752086c070850d0912557c186487f994e57fc64b4801976e2ee4ab88bc68dd75744177cc7325e907ee33181cf05721bbc0fd82ef06e232442eec6f7082a1d42177c2ef03f61e5c0e782b90dd61bbc35b801505f2152c2a28d0f1a6a21fc47942ef83f60bbc33181cf0dee0ae437786d1191a177414a81cf0572171c31986d12dea55622eec6630b8e497464842ef8da21bbc15c81cf0f2e2004abf86f105de28dc4be855512de1774686497d92fa177469048018dee14142a884bd1a6a4ca443c8803105613444329473075616f42e08d3119fe353c64541fb84c61e5c0e786f70dde1b4435c836706f60d2499181610c3618b40fd84db0a9212f400a88010de21bbc177838f146e0c5409696c683f737d41b3837b0d72527c1a4815702c2058c99186232afe07ec1318797039e1bdc15c86ef0da21ac466d89471682583c9cd8cd510f217044158713060e0e3a6fac36706f61ae4a4f834902ae05840b193230c4637d4abf81fb0de21bbc2aa930105de177451b8936a6031bbc0e7836706f61ae4a4f9323069205840b186231bea1e5c25f862d0c36098c37b86d110030e3c1c8830706260ac4a4c85710ae614f4280949710021c5251bca372d3507ee3cb81cf0de21bbc3688cc30aaa4c04667870d194e325c664957103f6332a980c55504c61ac4a4e89412686329a6fac2630f2e073c15c86ef002a152c2a28df519861bac35b86b110fe2714b074df599b623ce37b92e719a91e5e3cb8545196d1e5e65b86d105724d943cb88f32602155c55048f38c7637d447953018d7232dc49e893b260232042a8837b06ce32d440b9323293e05840b1802f07a234ec0da952a8f2f1e5c5dd536d8cc659a29b2c6ef19811e5e3778cc119720ae49b28cb72602155c550837d26ea57fc65e8b3d192a195c2078796a6cb4d3c6404b0f8ce21bc437586b70d6257dca3c83d72712145428c85bb161e08b400c94c90bfa))))) (q (q (q (ReplayFast.packedGroup 6 0xfe423284b2a95f039c1fc8465295e0f6aa7ac67b07e64b52a47c0d52a0146869da81cf29893b2e323849b0b6638c2126c24d107d38e622f845d234138d6a8284fe9c6715446214e2b8b0e0e9c5274e2999ce3a9a70fd4f51075339e06b948f1d96034470f92171c5638d46cd8e392a0a38cc2d085870af615f49818e290b0a339aa47c0d1291e3942a82c465293315f42bf9510a91f525c765546d89224ea26cdc4071b354d961cc83c28f3b1e7408e4ecb81ba3b2a987c3e525193be61f4928c9d1715ec2c08e8b278e2322775c0e529313b8e254931a9dab3a340b78e669d9f3a340b98ed49d771b8cb35450f87e2122495a850e9cef063c0444c778092011c75d4c7582863b3a636c57d18da31dca4785c718e9161e7718e771dfa554435e861d0c4a1b242bd85b109ea11b47758ef11df211642c34f41a61e3c0263bc57d18ee31b2704ce0919c539de73b8ee29dd311542a58d9c9dcf51b45044e9d8c3a18942394d9b8af615f46cd4e7b87ce54e273bc3ff1471366e34792089b2b12f426b4d919e024c3c778458789ba15842c34b718c3a15ec30a857d0be64d9434a4a0d9dd2138c73e45879dc62834aa88d911d3a366c2c3836516e1364e6c984dd09be39da6c9cee709c639ea2c3c61d0af618542be8d931b2a366c31d86db0e6e21ec47185870b7a16fc2e086911e8233d2405c04d01fe202aa6cc07f022552de13687aea9670544202852a9c1315ec2be8e08a95303ac22080ac979b15f42bf8bcca943143c6e48510901716042bf803b1015485e114827d242d52762bd8581146d526613f94b2a92f0234938429385263a94147548f8b8216fc67a5483836a0d3aa3ec04b009e0a4a92dc67f24b62da2980c6bd0af615f435a93010e4d3a962be85810452082a74ec57b0afe1ad496183ba9d273a4c74e4a0d8af615fc5064e939d261684752546da8da3c02994c63b0db6542c994547b8afa1604a54546d9d8616847755461a992044aa1cc2ed13cd50b67808ee30b0a3ad2934c16102c649a264ec6e119394f663d4825ea7774e14afd9330a76703a49bbd4c7014d4dd620493649cf339e472ac17b02e23952949c23925254d9611b8b90993b18ec64e4a4f949e39aa73cce791cad4d6e35e86b50e514d0e75a8ecb04a638f2999ceb51da20b5c735531b8af615f403d80790bed173e2be857f0b9d4c3e33d8ecaa60715ec2c093c685b70ad4371823f03ca37dc73f82daa6031ca42049208a5cf10242fb52c7a6724abe20284b6a54708f4b3a5293880e2e4292cc61b0c461a4a915c4070ae548662028a2f0a5940d620292ae9f97435c7a7825321d53dbe00a8ce29e8b44542b291bc9beb44548e08567237937a608681e52065353e309953c9a6b38f4735817b1d4d266e01e803b007e265e8198f5702f6435a4c1c3ef258d25fe01d803f22764a4c8b7439d88060e7238acdc90e2925e632086d30b8651ec95149718bde17c4041496ba22a05ec0b8907327ca432a2a7c97f1a6a260c028804b12d6145c4bc89970a9e25c24cbc6e708de15ac3a189918c2653624b5c99712ee353c37b897f1a6a260c028804b0a0211bc7398d610ad626444b592f3056e26224bfcd3513060144025899b1ac2353a2a7c54f12fd3586248846e9337266c4b58d611a6a260c025805112e211bc2b5804d12fe15447fd90a1222a3acc38689769ac335844c8896b00ce01b422a84b308fa01440258d759fee117c8d84d698da651f26b0c04b00a234d44c18e731a9f25c42aa897e9a6b15144bf4d2b87f6101423643d987f60154276802b07b1345668a85490aa237ca68acde90a8a3782686c10d1e3d3426026805109fd2fb61d58bec99e70144a5b4cf18c5a186c92c4cef81d203b4a0b4ce98a8a153457f4817857e205a0c2c359014606148f243c5856a542205ac0630a261fa43b580b50789328e1ad823f06e6300e331869a97fb0fe42594bf9846a0ac25f8c23f2d712fb6086906697d705ec7b74be981864bac9a84be38832580a5eec3ab209d216631b8659052e2164ad54bd9856a04345ebd4a1066d2f361fc83dc977312fc98d40598afa1c1c1eb866d2d1a1b3c2dd942300b110ce1aa815d266510b6219860308592e462be857b0bf12e2e32095f096ef4bd46399376947b21ec47193848d3728f434d86a127b11a6e3a8869b14792da631a8736961f073c9f6820704560bf251bc23303e125f636f835f2736043443c87b705c125beaae81f491e71b9408682de90cf045c9f493b290bf190497b480b811e00ba3cbc1bf012a070a378c4951f951bbe0e782bf2c8e523a375c1cf05fa3b8418146098aee33c22eec4192d7917361d485cd0b0d173e1fe83da8a1b075412544e582b20cda177c2ef1105115e252853c882b0d9c1bd838e867308f45c5432da2c616148914325a946029a182d11302fe3e4215ecf4502fa3c8a085c50d0216136215cd0f71ee10a6637b832484eb126c6a441fb8a0a0c120e7c1fb0f2e073c15c82cb0da209d42a285550aae154414c932910f621e4471883d105623cc54f81cf0dee0af45b48aa2857b1e5c0e782b9155a2aac67492d315390a663778ab084eb1bbc66d81fb039e1bdc15c8275154a2fa420a936c84eb09d43cb85a7177d09d63778cdb04c62fa415c863b03f61e5c0e786f70da22a941ae854d0ab615741ba80151986) (ReplayFast.packedGroup 6 0xd8422846a58d4a019449d893512be1dd497a46a58d36043c49a88f90dbe019431a803f286249ec43989591276471cac4925712aa1a941d593068e9700c4473469b8062239c2ebc93100ca18d41ae83388b37043482f433986e60ce2285c29711710ce61208c0283b70d6c34d4065927625740ed873300ca192c02083c10dba00c44738955126a0ce445c41db8062239c4af86630dee076c3a883731262043c45c88f906c2475c43d87a50bae24d4228c03111ce08f4039801b040e00f401d88c7014656ac1348f1883b700ec02088850eaa4bd42858934821f00f401f81cf06ce47c2018c9470062253c2aa8557021e2264aff8936821f251c2cd893b0aae155449a89372c7e2262018c59b0e66157c0878545144a076c018853483b7043c51282a912fe2342018c59b0e661d2c018410f8abe2714452859b0e66157c08785350cea00c4038806f00e601d467881da821f166c49d895310f620f431a86570abe1ccc01d8041083222941be80c111c211e43408295021e14e422848e1ab32229246fc539089522962a685451149231e08688f8877f0eac1df474b8c9601922cdc917118e23849a7892b0b36294449d803d007e37a22cdc8c700621ba43a589bb122e23849a7892b0b3624ea463c917064624ec01895090dce0da48e78651118e237c3d5859b1365231e48b80310dce0da48e78651269e24ec01e803b0082231c1d589751166043482789879e4605fc80d497592764d3c1b480310dce473c328918d118f00f401f890323c6231a48bc931122e258a4a0c83d2d45245e45c803105de24ecaaf88f90dc20434adc894692231b8431f966c911b120c8d447ab91c2542446c474b807e0104327859c8e2716f4337c6570cfd173632496dc8b3700f401d810d01463caa1dfd1d718e64732185c64525210bbe01e803f131507e60fc87aa83f705c40b78f2a83b7076c4fd89fe83b715242a88a14806324ec1df874b1172190c4af86d30dee098c018888d0b3624c41ad823f259621ec43c88e30f4a20ac2e6830b03f624d42eb895d0cae171ca39871324ba051c0ed41fb91c615dc0fd82ef25a619844a085bd12b24e2449b45d780760104285430b8b9a20ac11f86f7056a07946fb830b0996491cb70459b877e22e43a5895f007601049a788f923ae079443d8b7711c624d49c285c712ba142eb0b89470aaa24da1dfc95500e601c42858321122e21cc25a887b107a0efc3a588b90c861ccc2cd832311f2256499883710cde16f42eb895d0cae19fc14a96568cdf0efc4ac89470aaa1544af989368b37142c3a5803f008219bc2cd85990d72186c327893b12ea23f44818379069e055c386891092eb245c43e878711721d2c1b08931126a0de41a78157271d19be48b887910561d2c4af86d30dee16f4388866f0a0a24ea337c91710f220ac3a5895f0da61bdc2de87110a0221ec41e83bf1172190c038801b126225644a0824506f219bc2eb870712ba195c33f9443052a53c4147923909ee520c6f5450b922e21e4415887b107a1d2c45c864312be1b4c37b803f00820b2c0e78955281e166c32385bd0e261c440a38031127622344ae850b0cae19fc0edc29d03b5245e3a588b90c864d844af43bf8e9622e4321895f0da64cb43a588b90c86257c36983bf0e69237e48d934f130d0efe4af83bf11be25521dfc879105621ec41e88390e96257c93c83710cb622e432186d30dee1c4c3b083bf060e116433e96f312b9237e01f80410b7a170c2cc864712b90efe43c882b10f620e43a5895f24f20dc4037807300e201d42cf921d0da61bdc00c87110ec214041df84dd128224dc27b952902511d2e48b88df12c6542448b8f890dee233446388d90dae234425f89751166073c1b6964713be1d2c1598dc9279525d646686510dee25d41228379253125d6468860b1181245e4b18f892abe26544ba89b913ea240c92f891693eb1b5437b863f2a1200f401d803f00e601d4b6582fb13be17f418386570b8e50eca35825104a63dd24efd6cb12b926e64ba803d007e598c086893a92eb25d41b681e511f125d61b688f906d2265401e803f137237a44ba49b986d20d444dc8019002e00fc4ef816d02ba42c24dcc2b50daa1bdc31f810d0c1659ac2de85c72d1628924cac9f513721b84a22892703ca47841b48995021a56e451451e1a88a249c1af89f5007a00fc8f04f8992c6557c4af88b912763e248c6d21111f13e261d595090076010403980752d960db42fe895d0cae171cacf8f8904aa4632b01c0a3021a3c9aafdc1e52d9d57ce9c489408ec71d8c8e649fb8a8a27eaaf8c6470b39262e1b6898aabc70794aab50ed834a3e8a842d0d105b243b20d0d0a703424212adcc35f02ba4acaac3cf1f202e05c4805552b8286411aa94c0c12a5654a2abdc257116526664c395091331557e4aa950912c554f637c85c31d6d33c667895398a2e15ba678c37d28ee4874a94862d19e212e494049c98aee20fc3d08df6938b272450a854b1389348e3708d22aa230f6c27f4907920e1554488545b8c7a0794a2d4917922e151448849c98a8a27224add38506a6256aa85c3ab2399542637695b88fa31f4499849c78a2e1b9caf98728914f229c2ab855d138d229e44e8555114d4f9e1cc80630fd24f9c1e1550581ca593a1fbc0e72a090ede1fb83b69d0b05841638e84aa0b)) (q (ReplayFast.packedGroup 6 0x7aa14dc017053528be00b8a2e9487005c95b416b802e05aa51fc017241528e600b91f89453005c9df4a25802e453a50ac01721b127fe00b92b891d7005c47549fb802e4aaa4fac01724f9279600b922c93bf005c912402f802e00ba041c01701050956398816884a309541288f0693932f241b98c8e8847027421149c5802e101495249bba4ea06b40cd908a823b04e408e49318cb224c2495d6af125523a602488e880df0fc403749b98dc656e200cc23f003126ce0248e7a82171b5c085499f802a32e24cdc6e32da1266631f8eba932b1b142fe498f8086523a4adc23f12b50b6e1a982da93170a9caf3497f8dae4d62378c4190de125d63708d3c92d318f4b6a49638c7a33b24afc6d31bb10b7637282dc920f0d4c483495d87c64d92020c3fb008109f613e950492b3131c95f49558a664a3a4a9c1cf2679253e0e7932e85fb073c17e4303839e0c0a17fc1cf05fd1bce0e786f2928f1b84a8c493b8dc2558a49bc1cf25dd24d60e793d4926318e4aad492b86da55ba227c64b089d249e1ac965e8db31b64ae14923947248ba3cdc7070f35246e371899e922f073cac842dd856a0b72485c6e52741241e37192b292071b54a1d47d380721f4a47ecc710b0d23e60e7943c91db088448e48e981be4c3a473c1af026a03cc27180111b5901be2b0806e871b08bc1c648e586be309a470c8e1221606cc7e248e1833e06747f448d98dca4eba468c18f1f5923360c690a0918f0eac8d343b186d60ec2460c491257a11bcaa0940490db21b4b0b4471a512124c20c86690afe15f42c394e9074e11c4a1096169173005c9448837046e124c33484191c9611b4a8e80e507fa489435a86c90d7a2e4428e8ec709f122ce0a894ad11661c1429248b382a24ff2180c1cf0601177e2ef8a568193005c90640c59e6a032406284b70962025c3359520914b005ca6f4899831a047a008c76d0fce02cc00883c290eb052ca3d81c1025d1eae06b80df1f1d1dd6322815d047e492a1bfc0c10ce20dfc97847538dee1bf4701474b8da61b746df46d18da61b7c43a46a58ab21574576469b806a00cc78a45fd82a246822ebc217061e536c090459984da09ac8a5450b9fb23f4c1348fe689b318e411e829704b5134e82b817b1eed1336013802b02d9114607393f287bb06dc97242ef806e4e7a0fcc1cf05860c0a087c6e70b7a16fc3928703191501d626c869f09a501ce00b808302d608dc39340718c8e1794a9f406f8282137c0d794a111de20ea032c017009a2e9a020c4ed00aa00ac1ee403f8dba4b34ac0403dab2e0e4201dc7a510f61cea018c45f22c9006e71c8fed08b23faa00cc35903ca5acc998401791721d2c03882ef002e006c087803d03ca07e400c401b92460a5c45940178e9601c408782ef00ca00f4037803100e60ac4a84872f0076005c00d803f008201d4228892711661b9c8918f65065a095c8b8915b0bee0da42cc824b1206194496192311389114645c874b00e2043c01e806f006201cc158803f147d00f6037803100e60ac4a84803d0076292446c829704e3410c7b2817b21d50196138810f00ca1d2c33182ef0dee01cc03880752a121c2c2fe836908a201bc01882b1099a557c01d803f0daa18cc2e3912128d63d8c8ac82d32af51336038895c88a301c44ae850b0e9509c6039807100ea043ca84870b0bfa1bdc177874b00ca00f401f84cd08a20a5c3d588c111661b542e3837304e24f4416982d52061133637b80710e96263c491835504e1114617780710e960194018806f00e60ac422887ab24d62302228c07300e201d408795090e1617f43a5806508a2266448d837311d1114601f85c7286644841b981e511f90bbe08780710e96198c032803d007e0db417d830705de1bdc4ae955f11721b5431985c7052e51aa177c10f05de257a213c2d905ae3d9a038c071021d0b460868f2a80e301c445c874b00ca00f401d96cb03f2266c1298f771e560da447c81e505ae26647b6837307063e1200cc03f225a0da401d803f1eae00f48198019002e05d40b690b083f300ec01f875280e307e41688351021e5224b65807100e61144190842688a300f401f82d305aa40ca213c03d007e449c16c904a85a3043cb6588f883f307e40874271856a4f6a0fcc451117201c401e803f008201d4a8481f929121d1476b912d20ae463c368827103ca242c1d584cf1206465492f852c84e3246c52689e505ae0b4437b84cf099a4f320fcc74b0cc622e411e84512a1201941b48427123626641b99331056a1f349ed87ad0dee1bf41388a4d03f2290a213c74b0cc622e411e845106d200ec01f80410c7e1a6c2eb859903ca27247ab8427226916663a5823d0cc623f42cc95aa8d3700c400d801711721d2c331823d08a219241b4824b0e5e00ec0209617120e18fc01d803f008207944e491231d6a102ca4a844c8baf1d2c11e8663120625a46fb859986e64a743d04451ad96043e4b180658062239c2eb84510062043c45c806511ca0d8434d864f0ee9019649d806508a2043c45c82970cae00fc02086dd0d4a193c2cc85bd24b91dd601888e70d4b019447c955512a91a6e01886a511da233448586df0d351a9601886dd1172239c34dc06516d221ec3d28657007e010411e829711f249746fb85bd0b322552228c69b0d4a24ec49a88b925ea21ec3d2810f11f2) (q (ReplayFast.packedGroup 6 0x1c0c2ed8bff07124882403d4890a7111ae3ff87b50dca043416e944d09a90ede1db846b2c1a13d23ddc9550b6223023d3c36924bd1e06aed95b48d4319a432486908d3f02ec0e146058e5e199c324862e8b17192434a4541a3d2535a242c0a30fe61e94242842c830713542b1818285c319143d287f30146480a12cc2972b1d057e20d83a480bb00ac089405b815602b4011938a807700cc01b8039006a40bc78b84452055000611d843104b20d4401d8367000228ec2a28a2a8003000432188b680030c8c4a688f70dbe000c000805b00ba00cc01b803525ee21e443e87b70f0e0b840c48187061e071c3df87810a8a057a01dc23b04b20d444b088b7007608fc4c0854512f500ee3218033006e00ea12cc351006600dc01a836d06d209642a086050b9a5b749798631105a162c11f825f0f461e9c3f087870fea061c0ae86a10d3e269a350c039122a4734518469f9242236a2c5c967130226342c589848c0b0d443a08033006e00e44f089a1119624244b992050c8a08fc3f0860523a6278c3d387f5124210b48ff89f108f2208c4de4541806e00e42a0896711f622fc37288dd2409150601b8039006a1a7c37282b511ba0b7c3dd880700ea1fc43c28033007200d40c486a111aa150446246a1806a00cc3c28189006e00e4902856313551a7e0198037007200d448088b1122a481411f880323a601d43d387870fea06242a0c5670859096612c890f12121a7c47d4259806600dc01a825909ae24944f888cb12e618e411f815d04be56fc0c344d7806600dc467897b13ba288c31c823f0dca097c46e87a284b3258c2bc892f04b225ec4ee86a113f20ad437286f511b212f4af0425984b215044ec4259806600dc01c8035097e1b9426b88dd10121e8c3de854305be0ad44b688bf04b220da4b1c98113c21a7c509492f8e0a24bc350c037007200d4467897b13ba0ad437282df0f721eec4718807239a01d43508a18925f00cc01a8925119625cc11f815d056a2f5a492c039006e00d425f86e509ae20243de82df056a24ba2c5c58b28a6248601980391241208e2f288228b4344f489b85a1223922ae36e88ab260a50c248cc08f02c9237601b803519e51a862808f028d3f00cc01a815d0d3e1a840c348db806600e44da8a2311af19149cc458b8c66162a2c6c6e1286910c611d84310b1a2582448c0e90561201697088050ae5223e07e95848b1b16344a24805892e03222c6c8050b1a224446b888f0bd6154449f45eb8dd2145c38287250e5217ac2f6831f11b64b844ef48db8a2e54ec9708064911f223c4ce89c319e226f2447c9c30c9e223c3748551137e145c38287290b2a15cc25380c891af273446b85171406154450c48d7943215cc24889b119e2278a448c58d1122155450c4891900a15644484893860e1caa448c8910aaa27e2448c8930aaa2242449c5170e0a4dbc37487290e4a17ac18f831d010600e42c38033006a15cc0758f2b1c7e03f496e48058b1a08ec525880513e6282c449843114b21b7446b880310f2289c2aa943113a2005c67a48d78dba22ac51348058aa2289a2c6c23b086216344b04757894a15ca2c6c03700724ca2218c033006e00e42c6843114961d5c4db853327ee497c492835106d223748e689930c7e20c411f93d88eaf16345138431149600cc01b896313e510c637696af258624944db89f30862289a2c6c037007200d42c68757100a233c50c920f2d5e0d441b4890f13ba48144bd86e50f6e59ca402c58d0eae1b9c2bc880511b65b2cb57892b11ae291c4f189850caa1dd246dc033006a2464484920f06a20da49ca815d11f5201621880330072232c4f1864506be483c9cc83690fde25cc40a84b5047e216a218c40f006600e437288ab100a1ffc3f98815086218c432291cf06d2573445f4757aa2a00dc01a89a71362483cb57835106d224044d08967056a236a2c6d5150b1a18f431f88c48b1b00cc01b89eb0b1a233c4b188ca8b1b27ac01b8a1f06a20db41b4875713ba00dc01c92050fc218142c6869f11f5287e4f59489006e287c4ee875724220d64487892b12f5287e019803700724e644b187f113e21f842c549ebaa2a269c46289eb291226d44d0858b0dc24ac445549eb806a0db41b489011372259a416c037006a22c446b88bf0dc60ad441686048b1700dc01c85bf0b1508ee11d8a1e9243120c21648db897e1b94af6959d05bd181601b80390dc6163211dcced14aa08ec3028c8b11b60d7c49589208c0b0d6446d423b806600d411d86050c0627ac645815d030e1e0c40a84b5242927ae11d88db19da295431f929f14811a863c284bf100657b211dcced14aa08ec4f586e11482193434f8c8b0dca4e04490469f8d421a7c019803502ba061c7298782847700cc01a823b030e1e1440189eb115712fcaf6423b82ae056c0ae88ab191633b452a8033006e00d41b4837b0692205c1a582b31242236c11d8d3d85be39fc12f4cf390061edcaf686ad05bd2e2e9338b8a99db287c4f58ced0dba12fcaf688032be933c636e84bf2bda20143f98033007219049cc4ced86ca236a01dc03b04bd005e00b8eca98e7005c81a4c71802e49a2601c017243125c600b8970974f005c6794b77802e5aa234cc0170d31295e00b96c894a3005c9b84a4d802e5a62524c0172c1d16ce00b85b287ab005c1ea41eb802e) (ReplayFast.packedGroup 6 0xcc65b3854516c9096e4b1833104b625cc3fa948906a25b2c32485430c1e2c8459e810d0cba234c33084b51ce20f1458d8915250d198641387b511060b742de88928cbb57543ff89748c1f08fc2e6860f1036302cae68c0e8c1f1e94330893b18725ae471845438662150c12d89730fea52241a896cb1672301c2e6c2b527764cc42de87cd0f961cac47187b7060e1d8a198c82d04b65b2c2de88090fea1b8c4b985cd0c1e0cc432e46618aee198232ed6cb0a86301a198c23f0a0252241a88331187224ec206cd230f9a5912198c40d0662312c441945306150cc6206863f047e15dc32e95df2bb2472c3e6881b104e1fbc41a8331110621543568c432d1e47fc28b8c5a8c1f20b42de86492d96096c2a186e30aee25cc5928b270c7a2ca44418947104e199458945cd9222229c3e688e3105a16f412d87f512e64eec2e686e30a8652241a886490c1e25ec441855d16dd25ee2ae8b609223229c3e688090fea25cc12d85430dc620b42de93bb1672238c31e888316de2c645c0840d0482577a453c82d0b7a096c3fa897327761734a4483511ce20f12307d3bb250e0df423c8a630c1e299a1e2c3c5267e2c6c1be8a6a9043087475e45cd905a1c642f7880929121924b6585cd0fea096c2a188210dc61b9c1c982a9055e229cabf96311d8e27ea453c5432912202432496cb0b9a1fd412d882107260abc41685f10dc6229c3ba47738ee615342a5854915a1229e45388ea905b150c416825b0b065b2c15681f72912565c1c287f52c1a4ed44bd9132905b2024a4486492d9617343fa825b0a86208491087050dc61a5c2b58b9c9043160cb0693b50e16000433a831d27c60e0c1c481f70d661a5c9a295430ad6244406680e7104220b44bdc98112f644242c290fe9303418c2c2905892f725ec2c2817b1ef125ee0bd8f82905b011c89890d52052447c8978fc907de088c09e826b25a91b8e2e6882d0ad6258a307c6e3056a18f444183ab104e515425a860f0661258e2a185370b9920b6b6586492912150c334964d276a1fd434a87d1870a494a2a1c25b0b0655c42a1402d805600b41644543ad961fd44b9825b2a2a150c2de87d1105a2e4c2a58b72905b15142aa8b748fa34eec60785452c591dd66ce8ee90a8a153456941c5838a180ea6394c902d9031e0de9687018d150ea8a948906d2150c30192210e0a294a301c31d063e0e0c1c48697094612a404194c9298e05b40e288a68a871b9ca8a948914221c14910831d07121a5c254894b0e4a0c7c202808285c315546a2425b8fa225cc3fa96cb291217343ba85e512c620b43e7881d06a24b141d3807103c21f3417087a502ba08fc2a195f9097e14c4301825b052a5b9ca6a843b0cd2324a2a1c7d112e61fd4b6594890eea17944b1882d06a24b141d3807103c21f341708c952a2a4a2465c85431949258e03881e129120d4460782b526621f2c3db88f3196d1f465a089730fa209043ba85e529120d44b6588090dce2c845a38551056a15e437e8b3f0a8a25b439e8b7e8fa31dd432485e50d662c523bac8090fea25cc5a287752d9637343e88c488c2308fc32286108eeb25cc5a2823f0fea52241a896cb10121b9c3ba89631bf22024b65948906a21fd44b98b45047e1b9c3ba89630fa231724b1c5451c0e319c2bc86fd056a25b23bac23f25861dd46fc95dd1af11dd62bc86fd0cb6258c62e87751869258e11f82b52662258c4b687cd2d2635943d296b892c708fc15a933112da1f346b295a91b3d25869618c1b1962308a440c8831102209a4abcc230aa230824aac5551839244634b86930cd25b02410d11921ba45348a490391f9a087c2c283ef027a010c41048b99a32151468d4285850a3cd4317482f969e30749c28d108feb0dc4404897306e60dd43fa8bbb127a258455047f592e60dd41b9837129120d44b658649101225ec4ab8963105e1fd445c8baf117b04344dc48b98bde19ac1549287265612a402588b8905f17bc1ba837112ce22f44aa8a5e8feb16f43fa8911180d1fd62de8883105e1fd41d580a3242210b4b308bae92af17bc2f28aa91786255c4aac66b055225524bdd48906a25b2c32488090d662c545e28baf047e15e437e82b512da2efa4b9d48906d219244b985cd190a25ec29b88410aaa31fa4bdd48906d254549448c870a8631fa4b9d48906d23204b658c05166e1794644921118fa32142aa957118fd25b60ae8bb92d59259e1b98b1492c720244a58bbf154a2586335968b055217bc4aac243117303241c94471839e0afc1b5950e882322e42388410929b41cc9da91c0925f2fac82649258e0a248628b88050e51245625684ab01921cac3478392866b09041b983348dd71bac0e7807d0462531417f490f8b7e4e12484c1f106265aea480c17d1e9d23ee1b485372cb523de1638161069123761bd967e8e2b1b5c38a48dba03205fc7904749a3b61d2435c93a290b308f442c48d980fe4d0246ac23304720c02240c15d0901233e32d865718010ee6201839f0771232e17e82c1040d13ee0e584fb023923161a6941d0d960b1c5284481847e12043e683348f3b15ec37486ce80271b9c8fb400f844653d2006c21500261dac058800d001e1e72460c197024102de22e80b6917f1c0c2ec86e90e4d22c61fc84652a4920b60ae91e490135224324880890470da41b68c289013)))) (q (q (ReplayFast.packedGroup 6 0x57722a9c57710590a9e20782330dce483c6128c27183e12fc37083ab12c20c2c08787f10a0256f2127c2330dce4a5c603872f0dce096c90791cf0c2a08cc12785cd057a0a9c009803d252e154c59c45cdabd2279c08c87032dd1154e1af83331aae0434826900b02ba056c5378d0286670d7c0f29663215e05bc86942bd83ee514418e872a854f093c0098233007a1b9c8e7861b241e4a5c6188d6516ca173467f8d53283a219cb38424f802608cc3739297049e30c46a993b5021a0a9c82b424f84661b9c94b824f057a145c9da833302ba154467e43338dce08cc8e7861b241e4a5c1a5941d06f607d4199815b15862b2c8f18a62866730bc2a98a86857b08cc01e86e7252e0af2198c10d120d093e119803d0dce4a5c12782bd86621514619424f84661b9c94b85170a42046415e855116c635441af810d2015004e11986e7241e4a5c0ab956d0cc21404b0694cb00260ccc28b824f18620af62a88c2e849f093c5968c5d188a0ae61d580a3057a3dc2127ce3303ae154462b41d78dc247bcad140138dce476c94b853712de004c37391cf0c26476c33094cb241e4a5cb06956d02ae08cc01e86310c3215ac28b824f0f520ae40eb95a3021a095c5ee41d78aaa15446d781d71b090ae65a2835f01463c7c08685511b65093e15c824f16890ae61af80a31a1a0ae24b7c0130dce473c30991db0cc2532c94b956d007a186490783310ad6145c4b78d531aca478c5b2496f8f5215542ab85511a8e2b140ebc1b908e5004e119920f12de08cc90781f5004a00a40eb801292e7075c0fa4963856a321246dc55f066519de9f786cf262a05b215ccc451b72578c6a9424f965a2d945be824f07560ae2330c6770dce473c33088db100a0cca4a3c0e5072124be0dc839091cb127424b808291b71864309804b00a211da453cc550a8a1524629482f901220bcb1d8af6905f155c99a424f854e2df41d5824e8cc31b9c94b956d241e08cc33b831d03ee48a401e825b0f520e1c4178169288e19846078b41114e35942e68cfe914f0d7caab80a303ca3d745fa82971bf519862aa8c09114e2d145b08b4f16de19841aa95d4914f32b40f285cd2aae33ea417c37b105e155c2aa8ac115ae2a24af18a64905f20bc2ae886395c25b14547482f9a92367c61d95e316e51ea63d48f4321ea060480c47a9925e05f446d45cd86a6173233bc6e723b61cac33b8407252e15cc29b467784b6483c39586e70e521c0c90483948bef0e343528d8f0ab62b4a1c6c5510aae15545684013802605b2194c5551a2108ce18b86e7239e1854907825b0e5e0b6c1c682ff06524d8c3958a37046617dc01494d8871b1b041608a3724410ca616d940b0052242216dc31728820bec2fe9354807b1b9c8e786150e5e0e3401e831728820bec2fe8728854f2d941af8c3084af0eac40d88190fe6200c9cc818112e9093e0868986807b0dc43739297007a093c7bb966f20ae05ec87e424f86e20ccc37388a7071a4a5c01e91cf0c36483c12d82a7049e0ca44b1886705b6145c12b8b8d0aa22e6216dc3330dce4a5c90791cf0c360dc412d803d071a229c153824f0652258c1a386c123ba0acc3948725060e16f433b8b8305b60eac5b546779336313461b8cb118c10ca65a2835f18dd093e373825b239e4a5c90788a706660dc4153838d007a186c1278b4511ca219c12bc2571e9e0c9e0be8f2a84af095c193424f8dce096c8e79297241e229c1998371054e0e3401e8329049e4ed428b838f29ce16167ca907502f6445a127c3710dce4a5c01e838d0666096c8e7920f114e0a9c19486310c3618643098585049e1ca418f86772bee28fc2b94677a4564822127c2950d821c14381871b068e4824645840707fa19544a3846d0cfe21443f0924d105e093c23e8cfc8b0b44f47ca872504ae1b043819117068e25cc64543298dce0dc48e7861b241e4a5c2de83290e4a043c3608346865358349da82db0b0a265a193d0d702f640ca16dcf8b02fe4432153c2952d2e25ec15385bd06b22ce432b867716790a9e4bd857706520c9c14a83710c62218c1ac87a905460a9c475872b060e0b6c59c865724962d024bdc359168925ce5a28b5b0b7e05fc8cc496396b630a4af18d04928f3e3c89c919322fa095c1698b22922b2144337491180f6020415848a786e20e42449d0b5218e19ec86643338dce4a5c199486386b2259a128c2511f8e094c7854835863e0c740e280c8871b0dc4907883503ee0c741c6483586e220c618b838e905b195c308c3590c210b6e65d8b3d05b6302a404c54d0a92151457647ef8e0a1fba3fac5650ac646ea3f7d6250e491f262b2909e8f53186c309947c8ec72ebc1bb8a828e9f00e401b80331ea51b8e64383731781197632e8c9a8d5b08fc1a981e510c64e144cc84b510620cdc3d4817504bd183e29b92f2866714dc8ed4331866222143e4860f26620ad43568351066605745b246ad8f924cc415a8355267e5a9c5318b1706fa462a2a1c7030dce19342ec874e878b075c2ce43318a860cc412d860f056a0d4c99884b50cba35cc31c83c524f235c21e2c2cb0dce1c0c33692d9078a35ba332c63f25b10f1638183c48c1f183c32ec5451931183e19882cb1a020da49078d6f03ca358c2ab8ac900260dec16281f506be44a22a1c5431a9615546b145438a96324a1e2c5d92d99) (ReplayFast.packedGroup 6 0x183c6e1402d805a022c32e802d0116003c38286e70a2e1ca46a989a5100a0b82045c00f2a2a022c65b85450aae2b8a045c08b001e32dc95d837d2a2a1064a3b80c10ce24a04b5886f1091e0144382825b019248844ea8a3f26550cce0ee824b0467008c164408b84b6003c04586e70e0a004c1a88cb702ba08cc59e829d856a08fc19b84b50cca32ea119d51502ba5a945dd9515066a1f343d2883d046615145bf42338c720a5c26c81e10e264952045c00f00260da4a8a88b8805b003c009836d1815003e009836d001e0a74603829d00260db412d8c1704b6004c1b68233001e00b414e87050dce022c8ee833306960eac3708483014610b43f887e12bca16342de938918290d2e1d5855f095e22342af84af0756161c3978823187e028c11f847b0c123e1c463865301561d04a514333853a004c1b68c1283ef004c1b681f728a20c74910429d805a157c007870500260db4373872f021a14dc3a186152bd241ca0f1cf2b2a8641ba045c02d0abe003c307402d801e004c1b68369011600b4612860f0c0100b600782330e0a004c1b6836906a2096c373872f0e7a145c2de872907060e240f18c2311fe30a460d840f014625a4613864d0b2a150c016879d0192322c98e85792c0e167449881d317620a2405e895483c7145c00981e30e8215ba0f1c7050466003c37385170e52004c1c1810d06d20d4412d81e30d5631f46428933191a484420780a3272a3224498815702b616545da8a9b019202e40e041e38e0a08cc00786e70e7a16f428b8729060e004c1b4835104b6246c48587b90fe6078c67f8d311a5e498c2f58d0e83c7004c1a887050dce145c39483070466003c39e85bd12360434a1c83690aaa15ccaa18f2b0146340c2f58cfa8117003c119870500260da41a886e701161cf428b87290706078c2b98407056a0c1c11f82dd0f6a12d419b8157053a0c3e0e080e710690a7611f82b509ca093c55241e380260db41a8825b03c6062460b41e3920a30c42aa880518590626607811d814618e411f840f2b9a057440d881f0fe61e94950842f2b5619e4ad7408b846608fc007801306da022c08e8c330a6e316c97995cd18ce10ac40d411d801e08cc382801306a21b9c29b92f3049e59046b1408b8e0a004c1b6835104b61b9c634824f1be5003e00983692a2a003c643800f2a2a3344a8a800f00260db437383510e0a093c6084075809e08b4041400f801e004c1b68545181d003e373801306da1c1400793b528721ca202fd39111e5003e2a2825b19ae04342a2833304661c143738639001e1c9439490710b7a0c1c16e90230f72159c4a0400f80260d44119810d0a8a0ccc1b4825b09ae0db428d805f07060e249f1894912964194821902320ea03241b9829d0392003c837854b092a32a202fc50100260d44119810d0ca2151419986570c7239a415a823f04860da4373825b09ae109438284db0e16488482585bd069613042618075104a12d441f83370116152c20b87670f8a1f543bc811d200e13b483683cb07864b2402f830e80eb04344cc86570c721e0c3da87ff109a23cc03a867f2d4607840f18253074e0fac14e81890b3a286c435434b8cae0ad4372846b0fda1d3494e433380260da46424243838e0564a5284e483770a2443a81ba84671c1400983510dce08cc121824f1681090e121801306d22d5c153c54516a9090e1218b4504661c1400983690dce4b0c39e85170b7a1ca41838b3705ba1ee447188831671090e0098369166e1b9c382872f0466090c2ec930b26261c94273879c849f0ad425f815d1ca611aa121c2b50dca1c145a08b47097e15e423586fd0fd900b60169579076a0f12119c01306da2c82087c4af097250343388242807b050c47640138696043c153824f002608cc01e86e7239e186c30a920f0e5e120438295e9066636e41af962089031b9c1a5810f054e093c0098233007a473c30d920f252e096c2408ddf1b7237ec1af80a3097a1b9408685cd1a5e0ad499887cb096a56ec23587031bf11736942886717ea0a5cae044818dce0d2c08782a7049e004c119803d239e186c90783338032484468c941d10ce07d4199434b821e2d02194c4bd2bc23652087c0130dce473c30d810f06960d341bd86c10d9a0b1c19485450aae154453689c714d10ca6087832900261b9c8e7861b069a1b04119920f283a07d415386150e5e57a41994329821e004c37391cf0c360d3416386cd0d820d2c1bd920f0aae154419489c715e10ca62a28b02821f173412782a7002608cc12d84810652043c9088d1c8653173424086e7241e26242a28d37065215444928d24821f0d7c0f2920f021e4664a28912c821f1b9c8e78613241e16f408785bf276a322c1998703246a16d2240c03d054e4cc43e7881d06a6093c373920f252e096c00c95cd081e373c051815d0cae38b424045cd8b9a0a9c1278013241e1b9c94b8551168a2cf459f83ab0e0a0edc0ae83552175173637388c30a8a15542a88b57169e24945a942a784660a9c59682330b9a1c142a88b2a8b9b08cc45a86e70a8a15542a88b2f164e248459542a78466303c00982330dce473c30d82a706960d341bd86c10d9a0b1c2a285570aa22a444e38a8c8aa7155c54a42a7849e08cc01e825b054e3134614823f2d2e5772153c24f046600f490788db054e08fc2a98c4912f6)) (q (ReplayFast.packedGroup 6 0x25723b3c1b726a50ba60e782e90d9d1d368a1821522ad1d0e11296048e7b0874a7c4713826a3604a6d830c8e034d4401746f18ce618ba357ca9d06ee2eda356c0a314e5199631b817f10911986a4f837b2ac119760bb81791e2918de4f695868c1f41ec85381951f65182630481a70322068c7d146098342063c0c68fa8801b09ac00646018c0206a487646019f6206bc83b45f587ca116447345eb9fb6116c8b345d988ba11647f945cd843a08848914595824a05522c6c5f307fa48f4a4d454381d22fe2257c5170ae51206372939683b708fc0ed447b839e5922235c643194510be07c93aa885b012c639433387fe50320eac1d503dd0ca60a08145028e405216ec09501360a3a14ec43d2a85096e07583ff29c5093e1f587db0911071e07f956a831303cca5e413187562d1202fc07d2bad004e199862e801f096c007813100be0624257810d00260da41a8824f16aa33fc05181c70f0a1e8c3f8818723e6498c0ab8bd31a1e49842ad8ab6849f154409841c7895e04c425e805f0312043437282dd00260da4373880309aa1404394870319161204add400faa2a017c007801306d20be2098c05f00260da40078c8280bf1b9c0098351001e096c2578189053a4b0c02f81c719321b9c009835106da0b74257818900be093c194870304b6156c25e800f053a4b0c0e3823f056a1b94235842d2b560a545df8131154910b63d195bb19a90ca639493b5085d093e373801306a2003c12d84af03120a74961805f038e003c66141c7847e0ad4127811d0aa21bd43818d5d0af225b202fc6e7053a4b0c0c482b5095e1b94007801306a2017c5b18b89097e093cae681c70dea4bb202fc189056a12bc08686e505ba004c1a886e7097a1bfc2168b450c9a22fc2a88b970af21fb419487b500bd10b625781890dca043415a86ff085a1b9c14e92c3167110b62bb83ab06510a762a18549053a096c2a186390dfe12bc25e81890dca0b7400983510dce11ec38188bf085a4f3a23dc6e700260d4412d84af0312150c66f86ff097a0ad408686e50af211ec3f687b519ba23cc32681e10b3a0e9c194454383120ad425782dd001e004c1a88543117e163411f85951bce15e437e896d1bb91656007832e8b1b003c59f4543801e2cfc0c482b5095e043412d82dd001e004c1a88543133216f42df92210e0633222a1c00f198d123e14a839288f715dc15a87012b36243a216c2b50859062637385432586004c1b68c0700260db40078c0d00260da41b6848f00260db423d84af04b6004c1a8836d0311150e009836d001e229a297c9ff026111ae1b9895084b7096c00784d6885f043437282b5097a1bfc217846a89af332c261c55119ad0b7600782dd09832d042a88b3e88f7154459642dd88f608fc257801328720c1c007836d06a2130416e82b50f6a1ef425a833702ba0ad4661810d0dca12f437f8e690d5d13066068551181d10b62bb842c895f003c65a8551196d11ee009800f06d211ec68b85511a3111ee009800f06da0da423d8956891f1544611447b801e004c1b48c83002650e4183835108f612061b4855112c511ee37f84bd021a1b9448587b5085f39a43f6442d8fda4b62215d10720c205bc8604233804a08ca20bc967166d0f2e1d5960316890f1608d89cf031a06547da434b8f92422a187c15d15750b8604084b8853b15445c941f781822e720f1c6fd0dfe33220e3c15d2a9e5a3a0ddd56714ad06160728082821f408c80781711e55022e879917f0ace45f2016cb43003315145a0400f803200b4212800f0e0a004c1b6836906a2096c373872f01161cf428b85bd0e5215bc2b9831d07060e243a08407061e20d4266931b01ce4fbcb3c816d004a55e49218289197a2cf45dd8c0b254632ea045c10f005a1094007870500260db41a8825b0dce022ca1c860f03ee32e42128cbd090632ec59e8c0b01460a740f281e302de435a045c705244216f40878019005a003c009836d06a2096c045837106fa14bc0c296a52892213494e823f167906165bf8c471b8e2f9c15a895081171c1491085bd021e00b4212800f00260db43738185098a2dfc623808b056a1ab20c2c00f04b65a9438286e70e52147400992e9005a003c1a88483127a061459e88591775043e00c802d001e1c14009836906a2096c3738b511a3a25dc0e38d1b090621645e7837d021e4ba4394851d030b27fc1c9410f8032003c009836906a22d4412d8d1d005a071c68d848310b22f3c1be80a312ee109438286e70e5e0e240c285bd0e4a146c06480b9037627f4ab6930d021e3e3a0c2c1851a31071e0098369001e25dc38286e70a2e1ca468c88050aaa342a0c2c6370906215ca244019801e004c1b48c81001e2a840e3802d00320dd40c2401982b2071c01680a3084a003c009836d06ea479c950888b05c2311c00c8dc30a8649e46e242e185c200b4212870500260da4373872f0a2e1ca418f81691e6e429c74493a9025e3ecc0ca907a838f003c533855716f906160ac81c703090b8638286e700260e0c3948517001e0da41a582e11a36153455a434b96fe153453342e18e0a1b9c00983830e52145c007836d05c22a2c2a68c4685c31c140098383244216f41b8802d001e0d4412d93310f9a1f3c41e878705c251242fa8ae685c3004c016837100321c1437383830e52145c212800f0117) (q (ReplayFast.packedGroup 6 0x187c314847696df55344db45ed8dd217b43934b6b83720e4a5b3c6d316d1041e0839339248a2d8a4cfc12509da5b7c29645d7933e338a2a0cf9320e63fec2a090a0820f041ca658b63011e1c2c0c584db07260cfc0db837d02da21640149643041e460485085d722a915062a0883a820f041c2e7c1b70725041e0078b670e0a532c1c9833f2c3a023c4ce816d0e3a041c27f85cf1dfe4fba5b3c6750a3650245b1d4cb2c392d8607392ae969f2d3c397836d0ced2d4627781c2969f1cc49b94b298e620d0463886ce8007000c94549e38a9615145ef40d3a1d63f14069800c8c2f46b44f19162889756c4a02861708952c969f0961c905320a42c448db91b6433c10e90e2953b029c03c81f09107220c54e4b1b963615542a88d989637368c2ac8de29633481c0df4b178afe15f4312861d2dc92c4e5b2829717b52c26a5381bc960754d44a54af18c6618e45a24a13942642ac0d2908a958b039c9754ac3a22a3e4c0b890ca953b35fc6be4a91811e2a0e07c816c94df1024a4d85f2943328648d74a6d862e0e5223ec47d237921de204887694b3550c2b84a57833a06647d74a558dce473a2ecc5d91ae9284e0c98a1294a70dbc1ca41afa11606bc7e245bf8b7e2d12142c28510c1292e26990fc9417282c4c94a47821e393a520cf3102f6401a51dc21d042e4472518c00f06dd28ae0dc80ca906b1fc441a403f881e00fa193c17f064d289e007853c944704f409b9006943f0fbc1f491a4943704f40a1904a9433117c7fa4a13833241fa508c2350cb9282e4e1817b1371280e06880d71e2127e60bd8f64801b43ac7e2908b001a43824f9d535072527c602f8394931b263488149eda22227ae7c7817b20dd278e33d91a893c3076410349dd82de05f485f49d986764eb24cec539136d16664c988930b3205bc4ce47f181ba1fc2087c10f02de05ec79e49d1826e050c8494823a146424433d909e835b06b441149cfa2d645448be909f13123fda4e6d11d207a450c84782d70e252626069898881fb1c9c07e82e4938f1c8c4db49bfa22a465c0b990ca80e703a403941a3937e42ac84581a32215270e7b28f950cf63e3a4dfc9bf2186065c83f49bf83224bf24dec06d00d214aa4dcd04320ea19ec83749b7a37a45bc33d91c4934b3bf42fe46018c0226947db819520fd26d61f2891c93630cb48b849ab8cea15f42bd92e71b21269e007853e934b063c0c68fae9343039403948cd919a44524ced0430cf641d2466c8cd2195266e6c58e6292df4444837816f218d23464cb90ea878b25bc1e288d1139d19963329114933341cc88a816f21951666449899302de41ba285c5e30105120e2cc850b090645724cbd04302de42d24c9d22321d50b9e1739308931b3df40bd905c930f26344c38f1b02fe40fa4c6d0e51e7e0604809444b8896505c20c840112460e6c2364989827200324c3c17b02fa3d724b1d55111e510762258027083a4cda4b0c96112c63dcc0b890bc92c705cc4b14981930243a24b6c1690c6d25064b68940930b011484e403180623f5a49ec93d1f3926067b0817b208123ce30a862508911c06a4f88f70e010a4e3138292890709bc89f447d890623cc23e8ad4903b011440e42c185820c024bbc07b00ee14a24b7c3c520f91996769900d02e23c9a32ec153064118de33286370cba3ccc804496d9e523dd40bd905492cf39e47138e551c4605bc7124237846e06124b1c17f1e75258687c8f4b02f242a24abcf2f02f640122ccc5990a1525560a1923e92a34fbc19f9678929725444a5901e92a3414c0bf817d1e4d252ead38f4a928343ec81081811e99220e2e385c31af1216642c8882927b05ec7874933a9a2070a492c6330daa50dca3948b984661b3a23fc8430b8e170c23f8daa85b322e4808901505a6405a16ac2d505b2414416b912a92430534a6842d585b20b54169902c9237385c70d8e12921f1b7c5b442d9a24a411416c91729217012402380431f9d24169eb822f26121b3a476c035007200cc791486b90d623b240ec049103923fe110821b2049220e4418fff02724052479c483159121ae06e886a91db21ac07080d91e8d183e01a803700663c5a281c503161a170c58441a18c1e0682281c5c70a05231e0d190a491870114461484d808a231a304c45f22f506b606e884c834306843048fb1035a41da411c8231099239e06f80d11fbd216609e885891b7086c11090d09047038441148c78092011c84648c3808e010c7d248bf809e08a404148b9a10a0b5416b90d2916b26ec7f4910b032a426a453c3292a55223606d80df1e9d1eae3d580db1e9d210e4218ce2910704fc09e81352101061602581848c1f1824307819b032e3e8243ac875237e0fa48d8487587e60f948dc42fb845e08d417d486b90d6035c06f8f5e90d73cfc06d90e690cf27d49004835906a3ee40678f3e8907120c23f8ac08e8704fc3a14859828604dc80048578096038c041484da7864de47eb48438b86210a424c22f046a0c0241ac0d701a23c22416c6350da6496a412ceb10db64f220a0c13d0281208e0698fbe8b7f171c2df8baa903b010c7d547f181a603647824141828204d484347ed826e051480147db80923be23e4c0eb09711ef61fd84ed0f73053429547b58e5e14e23d4c5450a9632a23c2c373177d1e0e30a86250899022622d80890ee2) (ReplayFast.packedGroup 6 0x112a46fc41d001a075429c8eff08de112c27595350bfa266223ec91100be14b220ec00d070a1074acb847d11be4b0429f8ac291bf22e430bc15118f24f940df447d801a10741c281d50c2e14fc470847c8c2f00341c281c1083a565c29f8b62883b075430b841d080225449ee88de883b00340ea861712a249cc9ee853908392546006838512a254d4a6588b892a314e43f6c1bf18f2266230bc00d070a185c0e187748c2f1dd400683850c2e07023eccb811f751dc631a9517287d163e373852c83ab19d400684050b1e0e140ea87710fb2003c1b4852d00fa1fb40b448b98a7258723f6c0ed0386030415847d983aa14e4006953516c51dc6202814d171a00340ea8617aa6a14e4281cc792c3907560ea800d070a1dc20eacc79133219d400684050b1e0e14a068419123e10fc21d85390e5e1cfc007836d116614b403e805f029a098433881c1034218bc13b81d524ee167430b85028ee306fc50985bf954a1514553410783523ef2006c00d0fda19d43b88d91080a041c48f857b0afa1604007836d03ea3c049a185be8ee319d4083800d2aa21ad430a857d14ae29ba33dc7412cf116ae4f18be10aaa2fca25ccda504d209b47ea417587ca1dc2059d0651f0a05d4861400d89722edc0069339248900360838537097202cc5db954d02a60e4c99d8107176e02cc20494ad097219d4aa6807d0bf6054c1c995c50c9e0cfc383859f029a04cc26d818b037220d400485390e5e1cfc1b68951282a16a433685ab03de4b1c4e7800d0c1e176411382ef08c60f94a7d44b989722edc99c80ad0cea02cc08384b9176e571499c8445088e1fb439f836d014e0094ab946178be6193c53744b9816610245db94ad148d118e110874c850b05ec7b6422793f2410a044d10d0112443a087cf2b10763cc206cc9f52b9502ce5db8107044e1014a568675123e136c99c92c70a5a12e422a814d087e10ec142818b021e267c41a81c3067e036429c872f0e7e02cc27584632c21043e5db8227050a19d40c58107080a4ce425c843b0a5a05340a994ad123e136c5b5810e81b30364845410f821e03647964285820e089c33a8405176e4ce425c843b0a5a05340a992c7271252b448f82850c2e14e4962933b116a140a30bc675044e1014083891f176e52b499c92c70a5a053425c843b271214e49628a130a07140c2c24285880a12e4233843f0a721cbc1428392844f089c29b8106844f089c083861709de13a45db93390a720db41b4872f0e7e22e40534617844e31e4505422790461f6433d8bb713264ce40c58107008a136c09b8b83137200d441d877b0eee1e2c11380dd0c2e46fc2b281ca8fdb14e4083467b820e11142128bb709b6264c0cc89951326066409b80450aca50848b591bf235206b411183ef007219ec94691b10ef60fec41d94ad13711f664e187ed2996282a3b8c83b00221dea33dc0490ebe018c3ec87e90cf502ce4c187711eca459c8b180b31fb5260e7ca91b9235a02cc7fe477191da287c11182ef000e04f479590691f3e02ce4ae80870ee202ca003c0090a26001c3ae876b0fc602cc4ae8fee8fb73e2c0bd90688cf70e64a0183c685df41b40bd8f8c81b31a6c0228f4f2046445c875910d026a20ec11180d91305089e8b5917101be0fcc3ae82ef04320894891914122ae0bac1134617844619ec3ed928d23620fbc30b844529c92ede0838a57801e14e23f6c99302e2224a07ac0f50fd90c964fe846e80271b1c00941079dfa2edc1928107178a55340a98a56978b0c945db954d02a2266252bd33b072506be52b81ae976f26dc19284050a5a054c1c98151020e2eda5dcc0ff2755292688a8199214126769c385f3045a49da192ca49064a1c8c1c94325864a003c4ce4b93a0e620ec8504a499492003c192851d0e0a041c4ce871d1dfe5aac99d88cc94930e0c00783250a3a1c1408384db133a1c7488a8eff23022e4c8de916f0bfa5aac511822120e6428401a804510761dec3bb928d0f16121c0e5499599c6005457148a7827a229a412c63b10491cf609f873c918302740b640018e16000205bc0d5016d226609b88c084b318e412c47ed826e2262352c5550d490a4e30e82928c0b04f43f6441b8afa18121d9c41b0765177633485dc92b31afc4ca441f883e25622e5c3750b95132e3f084ca92f319544bc47218e0e2922192cefd0a36041c192804d0e42039c0648bb897833aa40c98e90938f44540c990ca8e430c9427689c7020e2dd43908bb998f22edc1c9418f9ff644540c790ca976f4cec4cc4325938e1c14192846509fe26543e4d4212c390c9608389c70e0a146c26d87c906492eae19f83928f930f140b4833f17550c9622a86751dfe42842fe90730a8220ec07589d30f92110c3bd91ab064a1f9c231895d236d2eae7dd819f033242625c0c199033a3eb24e3ceff0e0a17f433a851b28125872390c721138d2dbe0b88e3695932b1c2a28ac8938f14740974107820e271c176920729720e0c0df49c7820e054c5d58107138e012c28d80c9001e039c391899c938f2e04083815316de2e044e381069703041cb0e958317012ec60e1957f01fe00ba5c0c3830381041e083815117022eaeaa6852d080a26da5c0cb81020f041c4cc499f933e06f25c9c0dd01be45a25c6c00f0a592e0e0a8953697031c144d2ceff13492616024898496eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187430a8b710d21031607380c4854b0f941f591a2838b1024202869680eb192c03a4021801e00820d0c3810725008601085391df900860e280210a3a146c16b82a5070a27ec026804b1152268c0d042a585ae008428e851b05490b5e0e2800d19c10aae025805108dd0a961c2957f13f507160078539038a1cc438285fd054a0aac010851d0a360abc4fd82ad26ee268c33242ab801e003410682a58042071439887050bfa14e43e483850a720704a9a961c840305743c041c5801e0804010851d0a3607141c289fb05520134025854f116a22b444a846b112d0a0615282ab0105071610080210a3a146c1c282af13f60ab40e2425395760dcc53f420d8a9a0efa100c00d083907560e1833f037901d6229869480e30c640414021801e112c010836703aa14fc1d4807500e21a5c23c9543040235545bf8c471b6e217c0518b8a840315147c98d5301462df2038c0750752146c382844b0042075403883670a0216f43919451040235545bf8c471b8628f442f4201801e0d9c29f894d230244ec16b8545188901d61d481d50a361c14225802100e25834007853f06ce0a342fe83510a021b7403a869708f2550c100825310f621e43f98803041a2cbc633828118650836086906709aa0f2c25f8d6284034e0c4a68f9310fa1d640bd856880eb0ea40ea851b0e0a112c01080712c1a003c29f8367051a17f428e870b001a0d4428085f10bb61c8ca2893c10b7a25348b791812276088409f82d70e7a08043e18075041a1ec406689d68753075428d870508960084038960d001e14fc14685fd07521a5c2068dc11b9510361b3800f0bda003caa1836718ca043483383cb0a8a35b21d4c51b0e0a112c01081d500e2003c29f8367051a147438e872328a20ea46ad8b8718a2374c051847f03ca3d54575812f2ada50841e243a980421c1422581d506ce003c29f828d0bfa58a460c41d580420d9c225864b106e2ffc1d4840d03aa1acc2418b7f188e13146e28d8917ce36dc8eb823d2c45120e2a2854b1b0d103641b800f0a450ea6225864b17fe20dc01083670e0a0a342fe851d0a360d44280848703aa1a5c92c86b30952295c1d4840d063a0e0c0649345085a120c478440d8e4e1ae4374825310e620546ce837b20e60d3c0868157187a56d462d43a98a8a25342a5810d1875075624380210896147452b87230bca20dc3258367051a075434a9595077227641c941d589520752129d39b1d622d12100d18122de45542318311008e1f043e28795277207a412988251f260ea4a10937701d606b43b240218e0a112c14685fd001e146c010853f14620c5c038820119725834165870b09b615348b791ab20e64604110813f06221efc3f18777172613b439691b68403008428d8705089628c4038960d039e0c5c39385db0b7a003c29f828d0a3a00341a8840d0dba0804353868310421f1c318873710e6205464d8c9d2b9a37c2410cc9b0dba190464e8737168a369c703887b047e4412100c705039e0c5c39385bd059617f428e851b0e16136c9c1916f235641cc8c0887b044204fc18888390f7e1f0c3f187990f62208464585a704020a7c8aa80cd00e920863b0872d8a962572206c705039e0c5c39385bd001e14043968d77174634e4705823f12762084206472d8e0a073c18b87270bb616f400788210a8a1cb46b64821862e2592396cdff11023812353c5e50be216f44b88a33193a26ba341cd01193a34da2f6cd7718d62fb4705402188961474382851b0c962ffc0108a31039e0c5c39385f10bca17b43419287095210b44b88075051227bc94a89e88d0717b40108c81177611ac59e45ed8042003c66045239b96152c6c64021889620dc325851d0e0a146c51881cf062e1c9c2f88021250e12a4216897100ea0a241be85230c750086243844b0e0a28c40e783170e4e192c14685fd0a3a146c1a880210d2a194c2f6463b9956155466845ed8c962ffc9c18873238e259493c875119161a9c2d3929b162900862f8864b051a12a4341897126ee531c010824b0c5e10d4b0886648a4715342a5889c890f112c00788370e5901c614686e90c8e01c49e985ec88ff0dec1c9447d8c762d12225c00d19c210762a28cd687830ddc5ea43bf8a8a2bf2173c5451b410a061df83ab2a3e316a038c0710dd20f04173931e83ab16f42f289711396151450e89132bf6234a006c00d03aa19d41c4838526020a042bd857d0cea3a9cb3b8ef10aca210a140c6752602101435e86c90a5a053423e8e3505250756140841d03aa003414a8675001e0db41b4847d08964bcc4ce93891e8a338c00a88431b86346c623895b16fd112e39787410a6e10641308be2850b0a1482544398c6651aa140c41d001a0db49da844b0a6e107400788df001a1d04397867508fa0984a10828104fa1cfc1b693b50712075421c88ed0bae148cb3292c5248227b444684870aca408c87090f321ae445c023847f1041148e0068675081221dcaa485230e0e1674273890491bf107439f800d070a1dd40e181c116a213a45a7470d80962682225c44b2c3916d62da95108a0715944f5444baa6a266220ec00d070a0e240ea841d2b2e14fc225919d1f2614fc88a8f45033e2b245838ae315ee05c4386444b89b6062c88a9181237a46747a280df0286072c3c587771132140c850441d883a075446f85392842) (ReplayFast.packedGroup 6 0x52c39b8879100621ec41e87a508aa303c4a28949168255548f982970c72136412c8cd319321a0404f80a1043e1744248864f2c2a562c0858cb68d57154466c467b8da62da4416887b0b861e946b38b971cca2fda308c6d32861119e1b1836516550b468eb890f17310b3e0a5934d276e2cb2149cc4106be2de2085c3a70215052e1b283631659047643e86ab05760474968829316a633f416786490cd25934b4982951a2e126c051864502965b2c2b98bd118424ed4331823d021a0d7c69095ab1c42103ca2f42cf9a4e195c5a992d119fa028c007814b1a522f4414b8d17132a3484acf80ad081e349471d920f06a224c2149c87d0d560aec167814b8ce20304397837d24c259643b28293124203fc0a5856f0cf60e3a167c87d0d560aec08e92d1059e126c32486692d9615ccb2693b50c222254051855118460b4468c42cfa5a2003c4ca8933015a003c44a82cf06da18440518f4f10be3ddc23381731e790b3e44a861101461bfc71d8551184634646998bd323e612f428282cf0f4518462a88cfe8a63036cac5411d85761aac08e887c88c308fcad587a1102a12d442d4273881e18441ac8530823b09cc968811d0936192494396cb001e1e143d686f70c1615445958c2f08c22eca3d6c551171e2fbc2308d5e8f0b15446a88b7b17ca11861ac8645120904761398461023a1544665411d84e64b442a88b3f023a325a230c273197a195c968800f132a02b42a88d5116f6028c71d861084e709cc007899525a202b466b849b0c925a4cb6592870ae62efc9da83730fa2217a139ccc325a2003c65b846106da5abc4ca80ad0cea217c084846724c22c2405786570dfe1e144a887511112221c3d6880304e6417c14b8b9a88cf38749f2838f072a0df402f4461801e265496884610ade02b44b24461996e19d44ce92d1001e2654056872f24c2291c9da8c79022e04644f38b090ae600a4011805f08ce1194230824b072a364c9d3499d8dfe003c4ca92d10e5e055ca0a84cd133a0d443a0873f2af20cd44a880c10ce20df45d882932a5d25465fd8bdb12a22fd24ced3e927c2217a4cac97725c1260e2b78965ac3a044456146398c720a5c11e825c92b7344c2aa8d3092af08fc1208b1c924b171c492460d86aa0ad4372860c823b0d6408e49518a0a0ada4a6c6f71999244e37b860a920b0574207853124251a7648989048a631a74298493d84d258da49dd0fd1eee05c485f485fad0a217c5254071839e01c248dc91b1c291aae3558900808311bc02081bc8bc70d541ac8b3484071c0c2f1820329752406667855119b521fe36987108d570aec355887d10db126cb4d853d0bba55c47259467284221b2038c0710e511aae35584d6900b0dcc5e346ab85761aac641855119091aae43e863506ba0ce443f8551177e19c41be92612cb2201449086ab0e951dc623c8770912b15445aa487f8c6a0d7419c8455112a21cc40a84b5177a330c43f885b047e2cfa402c5510dfe0d745b4963510f60dc43c287a52cb24764aff80ff02da32645a08bf105b91aae31a857325c211e424b943f10f620f4b5185bd0e56201418f831d00ca012c30181bc8d531b743698d1e8d471bfc5fb84dd17f514c635486a30d56183429846fb856a1bea15dc2bb120124ce2a88d30922715642a88da0920b37842aa8d969203329c2aa8cc28df7043437d48f186de0e3a46fc5a504d2386219ac3730669234e3608728915b171c9c248a9a32a137c84b4897801e175a3b0c5c3105913763698b6910f621e441c882b0b861d8426e8710912b0d74a1f48938aa23342440c6d3290a4e721d4c3a90d2921f643e8cd083f707ec736487d8aa2331243bd5832c39217e0c0890090870dec40b48259daa3a8a410cea316de3a323face5d1d311f2682b90fd02de42fa3e0cef321d50cd6b1b91d506691e0e29f8b248d071a0c8cb47819126264c0b889c28ecb24cc0e046218c3218843484759869e0dba0d2d0a5034a420a39ec60502824072396c21704424502067ca03019e3f1238fd43f27062b9a284c587074e1e0a195c71f0a120caa38fcdb51bb51c6e110822322e91ba611881ee8bd301fc03b84b6884f3c7c2138f508a0f347c2838d168ac317a43fa85608bd31fd488945e78bd2179c04144938ac642aa13bc4930cd2534c50241d983b209dc125469f8e3e1c6c36745618ac244420d3d0ab1f8a069c88542f98a460be40078ce3002a1ba217cc2f9137e20bc1bd869f2d02387420a469f905e058c1bd8b9d1296029c03b94d10d3d0be629182f916b20d748cb46e99b6215446db435b86b60d8c1b28b2e8db71b6c1b2835d16ad1b6e5d183591a710d6e5d1835f18d50d5e1ad86db06c20d5a1adcc6b184a0d6c59746db97460d4c69c426d84da09a47e846b3a32e1a9e88a817f1f251a0e88a817d20e518c6b4b8b5b06be30a22f8c0eb27c117b636e86db0dbe3122170c8d92caa0b841904569848a0de495441dd8a1a092c0ee82fc88fb190c23e431b86ca2c8a038c31b00e1153e4b88724895312a425180828a4744542b191c0898b18643108694890f3824b3b4093a84202acaa1809308e5120e25480ee88ff255c844446b927a3f0a1e0cf5b207605ec86f425384a60dd41e044538cd2162a206c2230436085488d43cb9f3e09ac81e43a98cce0ea21dfc37b037d0ea60e28dee85af)) (q (ReplayFast.packedGroup 6 0xa9c2e88c04821702640db85df27d2003c0dc818b0bae20143d4810a897b454c26e89890979042e29b810a8f53177c41b800f0f52175a402d2452b064ce42b046778cee2164069827114823b4472889891d8509eea0a827a8fa313dc0aa857300a228ba2efc37b0bbe0c6c04c9535070a292c9f480988f5b145c6d447a1a82a083a3b8c0211b51042e235847f02160f044c4898081331dc4a108a4701321dc43d08b188f4705c496b47a1a842024c1c2837b0c6e12dc3588745063624ea3b8c099055a024c3b881bd0f0b013452685b28ee3070404c838506f61dc400785d70d561f241538b2106b230123b8c37b01320e1418d87c9240e06f2107c20f040d1cf630d88f48c7719a46a786948133024c04c8753001e592c35884b70cca50840de812508a60714296937d14b1114e2b7841b8a46175a04cc39501324ed43a98649001e1cfc20d92c304ba291a20dc3950ea61cfc0078099276a07141c9837b0126106c09384e92a8e1cf220dc099276a06f4063d421148d02661c9837d072a024c3a98649001e1cfc22992c32d2615cc12e84ad0132481c5234099837a13dc06394af0132106a229c75307260df40498771240e291ca54856108a618ea3b8c1bd09ee1dc44588451295e10d420dc09708351dc600787658ac2175a3a9c3930bbf0dec529420f8bbe083a39eca470e5e52a416b86cf04664ce40534721a19205c47c847098232045c03b94f28de31c1425b46bb8e621aec2dd424984921c822d7c2210b5d1bae7ac903702f6436a36fc70707b5181639896188277181409d46bfa40e18da355d20727d206f2001c0030395093e1cc824e8d471ac435b84f88d0313dc0288707283e28a21e9c0e7036a0f4a328c6512ad919ee1f883e52365196627589ac800701143c5878d0eee000c28946399432116422e8ff087a70f4c27b45e381ce0f4a0a0d3470cb904ee0a0873d02763ffa2f0c37b2842070a1d0c1c1024e55fc0ef8bb1142a0e94279957f0512077c5d88a3907aa0e8437845af842a3982194d0c502de41aa09fc8a7065204fa081cde50205119e4028c8c88630f340c2431b88ce10c418d44c3841e1c1c2d784c287a711941e945d186aa0d64b4845bb811e16da09fd0ef027e050c80e44dd9e1a13747e0421d843a087c7f0449d87e2122495a849c8b6f5054514812702d9144628e851b0105142e2f0850a89bb05ec7cd42d99c5e3a62169c2d902fa05fc78e82d31e2d1366035806906410a9e1af8355054d135e5e38cf7269a21cc25a96531919130e2be9610897b43bc823817b1ed112de08c8117276a048a24ec3f10a21123ea4f941487a70fe425b432f83ca18fc12f42bba4920c2a049c09305750c6e1ae831a81270f4c1978092822b55b408a899888cf10c42f18c2a88630d7c1aa836316bd0f4e2a48092874718cc414439f9bfa48446b5437fab2e291a168c36902390b3e09e81ca84bb02ac05695432b2e5934013802500f601e434b86672af217e208ac0ab022a02b20a5c07b014d042e82490f102f63daa049c11d10fa042c43e80a102960472020c0930cda010211dd3e91295080e332833f1db9052e1bd800f06d21e9cb409471132a217a020d4212a8655b40208572814321f408e82bb0142042e1bd957f06ce23dc9918249048e00bc418862d0c4e188c30d82bf10864d3c3988b0f02161c244a786eb073e0e8c48b846d26ce126c24b85fa821755fc1e985bb0b6e11dc23686bf017654b41d293f907160c548fa40db8cd2508472580928143240443e82bb10da135c43e82bb10da080c06d8c0d09b221f408e943110e6471c43d883d1072195c1bd83630142042c928825d052a1dc42b940a190fa04741bf8ccd01422ef206dc87d023a0aec43686570c6a080c11d837b0aa2052c06d8c6318be1b4c2e184dd06a2556206dc87d0cae154431a811d06c650bc43d883d059e15cc23c8681052a494406d42cf86c615441bd825d01b7036c351425da4c22484b2c420390fa0aec436825d1996097431a8203109e1d54233943e84bb21f415d886d098618d4101884f0eaa154416742038cae04741bd887d057655fc1018479093a125c34080c9091d080e43e811d0576080c385843106f655fc22a818b1d5a15cc2b887650a3e4ed405f80bb0a7a0324475842507260844114822f052a49c44f6866f148e22341f981b510b22734023958a82970aec08e837f029509662b5896484070dec10184912a8614f44c142038cda55fc75685730ae204643b2853d017e02eca1092bd11d6291c1e9820302c200ba11dc6ff1299042e46781e30ea22ef46658cc9199a18d446f40db919e1d4c1688879100621ec41e80db021608ec6f0859b1b7908ee2e184dd04b22e22085c2d110f620f43d28cf51bc62e6c31a823d052e55548f9825d0d0237f46b5809f08f2193cb0a8dbf074e12f498340db85a221e4401887b107a1e9422a823b1c02380c5108b970c6a08f414b955523e609749ab82590cf61a046fc809f01b6087c2e884910c9e5854ac5810b1b75136636986df18b1028632c863508ce1b4c39b8879100621ec41e87a508aa24fc4a18c0d167e55548f982970c72136412c8cc7192e1a0404f80a1043e1744248864f2c2a562c0858cb486ff0decabf8e8501820dfcafe820502c62ec41e98866829721f415d86ab0aa22efc32c86350da6) (ReplayFast.packedGroup 6 0x44548de867b12710f4e7078dc7173e31a49c9897c87a33c0c34b84c50c961a7c1dc8448878f0e2416b43bba4520b5a1cfd65501590b266318dbf073e2e6a140c66b05025042151c0e717f90a163ed910c84f3024c25b8a4684b3560c967956c846f1c1428b937e84671c143738a5500421ca210ed3e905ad083e10795752155083e0b9817f1e79082e87990b702e23db209fc6970d2a0ff433383da821f037ca80405780ae54d414290f280af3b948794041aa620b5a009c84b13be1caa003c0410026024c26d82590abe08cc397800f046e4fa419383852a6a0da4abf961d24a614cc39f8741282a1334aa595790c1e02c400385150a3215ac4ff9549082e015c093954709d226a202bc9ed0f56062c42c879703865b1c125827d030a115413c8211109a21d43ae958b0eee028c0874007802608cc007804104b208dc9f48093064e0da4a9a961d282a552c0588533099a1cfc3a0957907760e14929957f0e5e157c0c585730b2a0cd409381b502da0b240428057000d02c6b3b933318d9001e0048a3f027e183c26d800704c60a8c4ff860707c2082c1e88a0305de1f6c10783990f161e343f187690a260f1c058821d0b410f461e592d719e9001e076813f1392244415892d703ce084450182ef0fb611540034335899a55fc3cb81c309ee16dc23283f90dbd08de0498237148e26642999596849f27740bb90aa846f481c8f6810a846709642af80410026024c0c5823327d20c9c1c295352afe587419a85170a2a14642b5836f13fe27b41a0834302c2058c29e84250f5608dc0da954700aa13a459485d90de6160c1d983d127be0f4c177824f0fb50f4e887824f22190f4600487ab10ea161424487f70ffa1e4c10790f320461a6c3a142378f5655fc0c5885903865b1c13e8185046e1154108822f139a183c0ef80472b1600bc1e88874866b0e14abf93e90ae6165407683350e620d041a18c7102c2058c29e8491094210d421f829b117e27fc317822f03be19cc38383d50b710cd61c288f0864f54d416bc327149508ce02082d7070a2c6411942d784b2024c1c7837b06fa042c18d87c88217481c08c86ab276a12dca32810b09ed096602080130126096416b8335036e0e3c22580930082004c12c82d7066a06dc1c789f32c3a13f402681250a72003c2eb873f0ac228fc10092d70a6e445ca0a843b2bde552cb6d910d13ee435a100c56304010f2eb6d8d83222d0cd602080930026096419a832714960e140e1877105ae175c22583d30ac10c9e1938f4f0302408a19ac0930026010412c953505af291c4cc8a57284252a42eb846901390966903811927d247b402f4233948e525c0e042019f2205ec83841fb82e6403a0bacb9b052e2fea069c95b12ae335c6578201197902762b094a90a45010616b87530e5e0e4c1be837b072a024c26d818b0082291c138961d036e06e439f874110b20274069855f0a2a146412c853301de505426686032b6e0844476817509ce08ca0bac9ed00121fc40ba89b505dd034e04e8753072a0b5c020839303f6003c1a8837d06f6004c049800d01a508ce27584c30ced034e67a8ce1178e151437b83351a6102761c982d70082291c0dc8009036e21643a983952c3a1d0439f82710e5e0df41bd8093031613dc04e855f0a665054a7284c311da034c2318a410fb624741f684bc813b0e4c16b8041148e06dc04984f70ea60e54b0e87410e7e06e4007872f06fa0dec0c58233013a175a119d4150985027642c809d04e1010616b83950ea6003c1c9837b0026024c1e584b10082560c0f7d4a913310106a10872f0ae21cfc29980ad2ada02ac0208079037a0094011823309d20154aa381ef0d9e17649998c08896350840068ce1100a2664a54846989b6062c0de896f024e049402a85652c4e02221e5c3cb086315cca54856e8797003c1e595830ec90f2e007899929521d9216bc7530726003c1be93e9240e024c0de84b7276a1c1c27b94af054f15cc3b24175a222408c8878fc5211617640ba420f9436072a044d0ab01123f120aacfc50ede4382085c707295d02760698563097a290204cc4d7182d004e085809900260e3c04989f307260ab4026812513f6055415383690c92481c093816d013a225c10784a9089a10042b042a7a40e22e20aac2ad0f09004e1e582a9055a0a9c085809901260e3c0e1957f0f2e5b1c1b493e902aa004c218849b0b65004e334800f0c921cbc27584e707f6114423483d705ae1a8400985f90dda1b3a218c2a701260f2c08582a92d8e192469d85dd2559055627b815508610f3634b86930cd212c2153c10b0132024c15383cd00a213ac27383fb07960ab415482af13f61444672838f038619a4232846906de0b5c3028b290c8e1bca1e6c10b07960aa415783cd2c625a6c2ee853c879b0f2c04c82af05520a9c088810b2d8e17743c143cb82160e4a153c10b0132024c27b93e902aa01441c982a92d8e0f344fd420f8a6e5872003c3e3000d042e04c809306f606dc9f4810b041e0ab415787d10a2a1464301420f8bbe19241be809906f6505410785df0132042c13d956d036e4fa40dc818b0126136c33a855f106a216406982711482072c231878b0f1e1ddc3d8883b07960a7a13dc53326f9042e04c837b0bbe0df4085827b0c921e82085c09906f6177c9f4800f02160e14a9a85d71496))) (q (q (ReplayFast.packedGroup 6 0xfac212851f0a4200e471492270c020c7444e958b00e65274085809285e30b6430e85170ad62c5c30a853d2b2e0bc4a08807913561a7216cc56f05b254c42b942d98ae60b64075844105e214f21e6c61d0c2a1a541e5d31b014d05de3fa8e5d1d0205dc72b42f1aa2a02b216cc6bd0c3a15ec2be86b50e4a15d439484070472366c07592df2d7e0bc491b882482f338bc16c8e2702f23a021e3c6bd0d6a532c70e872887830d6423043bb81fe24621d0c01f00d2044a1cfcdc90a0d0d8e0a7831328c10d06a16934316890b0630e861505821a4a19ac06d00d62e42190cea71cd605bc0bd8e8f2a6a38f218ec31d1d2e04e4737431d826e050c73a42c1a5261a52103d3ed0582081a170d0c3221605c47c242cf8d0a197a166c2ad09510a869f682c125f10a7e254873c85371c84889424b8a1a0b041254293887614fa144c7c30f620a7a143c587074e55b4ac188f2834f1cb43a6419b86be2a620c8c1a7033606447db4285885e1a0a13cd007032a3e7a138d5352cce4912136c6f7155d09ae75c8e271d32060472b425192523a8a127c29306c60d94593415586c60d9452e41418282055446390828403057455e41fb8f92093c0fd902282ab065c0c89078828343d484a818d217104ee220890c824f1a5c33385f88217236c11088ff043605bc856409981322af2073cf95222e05c486640d3841e24ea066c6ad159902ee0b48a468133057457f40939cb23a540b78e82800f1c040b1802e8007024c00189650132024c00180070176508412c844a8127001c0018099001e2844066856b02a614cc073855f276a4f8c19086971416084411892552c1a024c1c1836910d609c492989ed050a335c1f5855509161fec3d9829f04c6119a049c099000e000c9f1800f02a60c84118925501262844066853301ce4ed42b58a0b0d2e33d428a965513ca0e444c38637288e25041b8837b125e50545e3863101a61bacb21826b04a22e92073c00f073d03360038003013202ee00781408133024c04c86f10006145c01086830132024c00185170a7102660018099019a259204cc0cd0006001c50880bb0ad602644f3855f02a6062c9f18321042208c429e842501ce06d4505886b04e216144f683f3091a1fec3d982a11f96288c36140e7800e279c52340cda842026600180cd12ca03341e88157000e000c0a98093064208c450880bb0a2a59544f293e309b2279c2b58697141609e41c881c316a227f4144835109d202640b1834316520d0429e86f303be0ecc5d840cd800e02ec06685712b06112a066c003000e02ec2b580cd2caa4912066c007000628444f381c127c60dec1c186970b3231ec3e440bb800605040034003800e024c05d85730ade000c18f800f063a03340268086819b13dc0288087853614f2001c007021648a406683c70216021c0dc81b5017615cc049892f00060da419a4003810e042c49780bb036a024c2b984f708ca0fe404a84510d46039c0dc856f08ae12cc21f833506861a042c680870126042c0da84f7017615cc04a84510ade039c23283f90372001c914892f08ae12cc21f8435243e0cd4302828706861a0421d86a30abe033426d818b23d6524409d8271050a10342c283ef024e000c1e5412799ea09c41f78ba51f96000e52080dd0005021e0038093010e0e1c11a82cd0385021e05d856f040214cc2b9810b012609b41c88369282a001c374873f2caa13640e18125114a1d042cb84cd140a0c84108812702da0214a0d828906a2157c91480cd060e062c004925304e212e404389c9082e2f0c36c8bae810f20d4138815507fa0514043426d800e042c91480cd04f10806003809309b202ec2b7857302160f4c09281b728360c8411a823107220804398816318e20d0c1a0826d0a7a10ec21f8435074109b605d856f08ae15ca043c4dd1efe09b4a5b829f010e1ecc7928f490f220b3a100c00707a6042c0db8093024a0c8411a836f072102ee003810b2452024c0668201009606d40dc86a309ee0b84382831f001e0c743f784f90e4a14e40418185098e3b7405d80b9130216b42d5826907810b86085800724520334b0e810b000e48a406682d709fa024c0858201036a06e42eb83350ac10806003810b24520334b0e82e109fa080451882e18216001c06683ba8403001c0859229019a587400380932caa042c91480cd07a604941908081047208d41ea820105c20f34324853a8403001c0668093021648a41e981b7024a0c8411a941b05120e44118843106d2175c92982011f96105a218c00701260f4c0928321047208c4066810b245206dc11a941b07aa10ec21f8435072213641b7873102c631c41a183410c0a0e84334828904e212e42d543d58ac2282c34b8ce087a7001c0859229019a070c13cc38305ad042e04980cd04f2291c9039687021509e6066809307a61c1413c43d3819a291c06683d10126001c90392dd029e06fc27b802306420e1c1be823908a21e0434b856119c10f4600381c1037a0e0c35f40cd886250840498007060e027423192452a6a55b4ac18067019a59543858705001e295c35d85bb06f631c42f0839127e20f441ea84f10d3e1e744db83d287ab024c00384db03164454b0f813d07a9118e003844b14ae02742eb444b83820e0c4df43fd8c1e20d413882850972103496a83ef07da470a1eacdf52382) (ReplayFast.packedGroup 6 0x8dc11940cf813e033a0e5c1090c6d05de01c93e6816b010c05a416b8a661eea0a7c731118902a60cb84fa812724240fa407b960626fa039c64303b5019623c834a80a318f412b404f9dfa01cc03d8065066a0144027804d0d7a1b242bd857d1a1226f46c98a0f1402281c50485c11d923a4a03dc06500e60cd4028804f009a1af4364857d1a1201ec2b58d931dcd01ce054861526f6024c03986bd096e042e001882e8163028c49340a980e614e2049c32100e6024ca548d348127187430a869500ca121c77885651d4d021e076840502d501ce03d86150d6a01cc8e780b10126366c2b580871fc615ac0328c790a7a487c2488b1a810f01ec30a86b500e6473c0588093029e08d40434073816201ec0498d9b0ad6157c981838901523f8c63c8d9b00ca161c01c857d1c52487c5e68ea500e6364c4648ded2c023afa058c09300f6366c085861d2916565c69a409380ca01ec30a861d0162024c34984ab172201f40bb96cb023105de03d80b101261874b5f853c812701942bd857d0be652a404981f30729024e032857d0af617cca54809305ee072a049c0650afa15ec2f98581012502c603d80650c3a1b2c30a810b09561a4cb5f82c1095a2e4446a80ad072a14f41b480b0821715ac16c40b1863a259a03dc0650b0e18742bd86150afa15cc03d8509016205dc9ba869102163c020bbc6b50a121874032857b0c2a15f4a0885f31b2233d40bb91cf1e022e941c8891b11fa190c1b8934b24f638420bbd3b506da14f2085cef11c7a23f421482f0816301ec69a409383ea072a03dc57300f6024ca6582ec812715cc30a807b0c3a0194365857b0b02024c9e3937506061a44058857300f6024c2bd8581278e1b2c18180651421024e03d85730c3a1854a08839500ca15f42bd85f31b221ad48e786270d9605dc1818ed918f609c41a6407b8ae6019435e86c90afa15fc049815118f25084a9b8e9d00f654444bb40938c4e1b2c04993032b2e54d41c28389060214cc3ac40938d9615ec2c082090726024c12c808f067e2a7413540938ae6187430a94110682364410494211d3a157c2c3857b021614cc0498d4c821750842c383a71d5615ec29e842504a648d47538e8b1c920944085425380ca1b2c18080b0841315cc1a08d910c3a1854a0886bd00ca1b24313857d0b0215fc1c194211d3a0a3c10482531016491403d85b512ed094e31386cb069e07041298e9b1cbe05bc74440939336117404942d980ca161c1d38a4f05b259da1a0c0650c3a15ec30a857d0d2a17ca16cc0650af615f46c182d8863b000c0b442f1910635ea176cea71db205cc74742d980ca15ec2be8dd4821701942be857b0c3a185434a85f31b22042c2c3803900c61ff42468ef0850f10142b5940c84d70c041b741f383e6072a010c5170041094609e81431cb5072e2c383a70af60d02039c073242e31da0bcc31706ad05de2c383a70c2a160411893668217339c74f80e11d2902a61438c751d4101ce02480431c990196054810b00ca05dc032810b00e602a4a5494cb05b104ae0ca81ca80cb042c054815100e6101403280210a49042e095810b04a104ae00780650a7101ce054812b02a201cc08c4177a99605e2095c12b000601ce03986bd0d6a4c62095c0a900ca1af4364857d0afe04ac010851b04d605dc40584ff07b6508474e412b81520194178407381520194391840900e6054429282ed015101ce05487230c3a1b2c2bd86150afa04ac054806500e609ac01082f080e702a420480650d7a1b2435a82f10042342428e817700e6023c1e642f1962e1dca176c0650c2a08cc01083c70a720b62095c00311aa0c0497393030d2902a69ad80a9063a04ac0bc80a900ca1af435a872905da000c378882e825702a409583a10ba504ae35e86b50e520bc40548065025614e218ec31724510bc6054943905b33b3c751412b8c2a1ad438482ed239d02a603285870d7a1b2409580a904a23bd440584f91cce3a8c73e84cf0ac6137c6d840a9801e15ec35e86b50e4a15f439482d90fba4b7c11c8d9b00ca14fc41b8ee301510b6616c80650b0e0e9c3128615089a269a16cc12b00ca1af436494a9101628d427c887c8257019452b882481273914723816f1c81019609580652996024c2c383a70c4a1854410856b089a289a032c57302561af42bd86150afa1ad439287290fba366c11c814f25be38c42568a2f2a2652640328d9313810a1e0a381451d2d04ae77e800f012604ac2b58587074e189430a844d0a7904ae2b986bd0af618542be86b50e4a1ca43ee8d9b04724b7c71884ad0153544ca4c80651b261ad435e8729019238ac4ed409382560b6429080930226008ca65857d0afe145cb7180a912c603aca9b40a998f2187431293a9015211dc0de860101d618e45068ad082571ad416c8093299631e428b855f0ad62c5c02d92c301424f7430086a515a2154456940938126042e143882481270b6428b851f0a42157c35e861d0c2a1ad42b58b170126042c96180a1134601cca08869d1b224c6c922410baada024e35e82d90c3a145c2b58b170c2a1ad40bb899b01261a4439383891e821a72049c2d90a2e1af430e86b50abe0bc496180a10a3e148430a8093009a04ac039802328220f2a049c2d90d6a0bc496187230a2e15f42bf96e30ad61af42af80a1162e4f7435285871336)) (q (ReplayFast.packedGroup 6 0xd4425681e706f612dc1b3833b08fa17b41e691d10e6e12ec1dc931110f620e4102807527ba18041c68118840b081412b820f159d081623e85ed0e6e21e4401887b11c61354268825704a608141d59385150d08160868a9283cf01c42b585170a3e14844fd86990e460e4c39981e72aee0a3c1c041e78e6614f208ccad315da215457d40d98992081406c40b1954a0ddc5df4093955e0dd464740718162000c03896cb0162097403885330abe047400185732a860db4049863718f206f41fb84f68127000cb57836d0abe04749bd8573282a024c08c837d288e094415181e718f20fe491c83028233046470e89f127c909760588071043b237400141878212291a08bc00f14e502c603880b1043a09c408b8533158e29ac32280a3156e08fc1ac8ae102d21924b65800f151e043437282b5242234f457c81e10dda582412e807f148d045e13885332d960d8c08b827506ea056422b810d06aa4cfc3e78787030e028c5a04117801e5b2c324853319fe2d5461180a3021a484469786ed04ba045a138c5330aae108cb65800f061e12fc24b815d2b9a206c40f87f30f120c841aa860d0dee09c2190c40f14ba028c190830b06d62a4a24bc5550ae6126c559421d80e2087405842758aba09d42b9421d8a6652341b487450d725b4c10e80d288af15742b9849b1875108e2aa857309362b021e5c645152629dc2bb830b0cc608f4423436b8c92483c376824706a2097479c84cf27290d8e2ae85730936361a187c5550ae6126c5674247a4da5574abc40e786d65584073420b8b8e25a208bc2470052557408b820a848f55ccabc807f24da082e78a81931e25039e90780e6823307ec32882d681cf24d49d240b180e214cc2b9836302d2003c05880e7159a155c6b540b182d204641058d3115fa36f41e5836d18c202c45cc420b801e33d437b820b06da554c123860b0aa5091e2ab8aba841705a41e541cb82b60c3a08cc169001e195c07381cb1a662bfc6df81590232082c1b68c63173602c608680b0841736fc90796131bfa0eac85d411986b22e6a073c00f07961d041b6873f2952291c14d82470232045c105802b00521c3cabc95c701cd0f2eaa180d28397003c100954303960d441b683cb2b46207c3c4855704e10f2e68f82731709072e907820102d2072c1e58cea8403056c10043cbab462064401897514590d8e2b9892b06c60da4020c04103f50d8e1b493e913ce046494289f08697056c0ae8ab482c349b4211407180e2058466d4341a5d606ba12cc39507260d441b893b0848f291ca1c80d2841f156456f40718ae6115c2b98161041e14f421a843f088201c4248843b048e335c001834104b22a921a0c34b0aba32a2123c4790e960d8c43d883d19b2335c31a96a30b7a171c9b48cd280e3129c250807100061bc42488a47048e05a2151c4f70546070a128c37d092e0f2cb2c81250a5d083e0b085730abe14f425384a10142110412880c90e5616f4107835715f9083e23c86350cae19f442787550e760d041b2820f14d605a4293934f158a06ba25cc38707120d1a25bcbab07290b3e1b3839082c315cc0b0853d09221554659404f809e0b3a259c04f0cb10ba602782e88963013cb2e40fd809e03f2256c04f284911ee027847a85b7013c16d44ab809e223a062c04f0189123e0278958891b013c4594487809e17f2234c04f2d6904be027812e88cf013cae44465809e2942231c04f25051186027952e889b013ca8d444b809e3b82218c04f2a451036027894e84c3013c1304407809e4fba172c04f05c90ff6027949487b7013ca1143d5809e48ca1e9c04f284d0f46027942a879b013c9d643b3809e2182135c04f0c5d092602786ce8467155c1d941618ae611e429e843b0922129c25084a5088205842af8233000602840e7936f0b9209242aa8cae849318d4135855510f620f4b5185bd0b8e57bc656423382d2291c11982490aae083c14d820b0e3e155443d8adb15b220f438786352d4509260b48a4718f21eb41c641618ae614f425284910abe092400180a126de0582124c4910aae0e9a038c70500e1091e027873101921c143958da910960f342d4850b0c5e048c122824704910f364ea8ec487970c4c18a88e4878f057455943b38aaa2b720bdc17b1ef50d2e552816180060dec42181cf06ce1bbc91d8161091e058c1a543a78aaa2a7a1b1d43126b90d2e0038a15126a186c1d9858d03d509461a5874b069e2bf457f8ae115da0944a18850510f2200c415897f0b362194a3983a7151e16f49b48af886af156c6f0434f8ab6330a1a5c5570aa22a8a1a0d431285e1b7462243358c36188c348427382ba09ca0cdcaa30aa22a920aac155033629d20aac00302a90c8605188d680ff045c08c802b00fe0ed218ec36712a50bc61b282f0800f527c00342f186ba2982176cd4306b22eb216cc37907210b065678ad714ca484454442ab86ca0d745ae428f8abe028213bc6552cf509aea1f826b286109c654b8ae9019a4e320d2c1a50326066483c426b86ba1aa202dc05b01a5096632b86d10c6a172c2ae8c7e84af15742ad8ca684a729a42ac8a6484a31bdc37f8af4820f06441288107214d09460c9819d1f6508de35c88d283c7078c3a8412b826e04aa119c36313cd06461b8819084131eb43b841f384ee1a5a06cc2ab01b102a609b80a883b7) (q (ReplayFast.packedGroup 6 0x1f48b595311eca05fc8ad82f7224617346eb93f51dee0f9c8b1952722cd01f609b818b0ace0fc443e84db024223bca504055807242d418390eb026e45bc0c59043044e00d46c095310ef645ac3b6807d00aa069a03ec04311d2043c4c7813b22cd015601c90b521d645bc113953122d6000c004818b040e098c05b4039815e055c0de8c7902ae2342008c1d329e1002600494630021002602a9043007245b400490b5001606dc0dc90eb212245bc7ed806f22d654c41134055801242d403e93e4807301f4040800b0a5a002485a80112996410c01c909101e608440c5870b02e100e600490b5007203fc02a4009801243aa0b8d09102725372004c17702e200240c4c44122dd00260c480090022050c0bb817102ae084403c800b22d64fec43e84db014e45bc4cb8023088a043ca05881122da4584a504189a84205da087c441088a45ac087916282ef055c3e0417182ae01e405687c0827753948b14039a1d604ec779803900f202b209dc13b0072459c03c93e121d63d9406b803321220044108818b09c605c40dc8fdb08be535c3b58779136606248b694cb208505c60089091027208448af88990efa000c3e294f68277004418385ce807345bc87580391eca01f40b890b527ca089a01cc42522ce0044220844522d6458c875814301be116402483eb007208443ae87e30fa601f4040800b2a06562c0bb8b94802301f403c808122ae279411882392282448c8b881cd21d6125c0f9801122d604ec8b3819d084a45bc222916313620e641d787df0fae1e7c3f181ff296a098c22a8ec10bd506768b5823903e608c48918079010201f44f29141042201e49f090b508d2037c01b80470eba1da473b819c8277125c03c80ad22ae08c411c849722de45c409d8445065904ee8ab8239092e07cc1189123006e01e4040807d13ca450402390eb002245ac06f821102761d7c3ca83a103d104ee09b8145027a42448b694cd2085004624b80810016004409d916e8023455c24b829d0102002c0c590eb0022247c8b7401188aa08c411c89b122c607cc891803700f2020403e89e52282011c8b88211001619d441b93e100224ea485a8fdb278a1dac3ea87e50a2652d42ea8137028a459c38590910f7a45b20f9d17100160fcc1f783e922d6458c8b3825b13a60e6c0f94497a2ae11c67b290eb044e1f040bf94b922b511a609b813d21220f5663c904287430b2c001436389de13a417243438ab6314a005c00b22dd004606b80d1033a3d92005c00b2122157c1a1916d0ad631e4875916b2086059406f813d074223441ea8fdb06c613b48b383e50022203a1eac1b5089d0e8626d834322da002c8488c7920860d8e875800b212205340b794d121690d0e0059091009a1404038400b8abe046c875916f02ca002c8b5856b22da137c038804b003a0d8c76f88a31eca04740bf81d522b5002e005834322de0e84038400b87aa3f6c1a190eb1d9a532c0a890b508ba3acc26d84e322ce502c24383fb001600aca5f43d5a8420f52231cba722cd0f56025834322de0f543e04447a99642d21ead4cb00e10d0e8758227208643aca2c916d02de508485a916f08c6138c8b383fb09b643ac08d855f1d9a05f48ad846903aa0d0cab6844724da0f52234c11d02d1118e87580df026e05942af94ed1075116e2fa94c31fb610949d44457880e573a0ced3a91fb505960b28199212105960c5819d03263f6c85a80ff25c6025425b8164889f4d4c225d421044d108e2118fdd08b23f7a211c45d0c11086610b82192305100e7a785631f210fde336927704d649944f043db8d1e15d21dcc00f04a214f4a9c4251894a12bc1289515051d0ec6325866908d220da128c2510ead0c660268600854b23ac2b940e189d2139c26384c90d8a146c382851d0e1a008428b84db08aa11b430c862d0832473c4918535237a45bc8db91ab2142261415280e112ba00e43f483b10422018c09a813920e6460418c95848763147428d885712d63e4a081c10329410e361ed8eae87034d4c30042a380e215ba114c22905450dae382844b1b510d8e0268efa86af0da4b2d4355876224d4238434fa41e2d121a0c6550ec10cee2b492871e6a118a190c0710ad90c3e15a823f09c90bb62e386f72cfe0afc1b8893707590bae9618533094a5afc376844f2b2a1a5c33394eb0806009c2fc8079014d0aae15582ec85474fb446541a9839e1c1418b93550e4e14744b840d581aa3e640d4900881ab06740c98f968023035422d801084db145428c89fa84b301c42b5820f0a3214544fd869904a60a8c136856b0e7a1ccc29e9577106e5afc329866705d6096417ace4315fd09662de85010da621fc12c85ff28de4f8a175c16907020e4c1c8943927c60bd41758a47039e1114af842a380e215ac10785190a2a1a642de89fb0a02094c399853d106e0a8c36986f70e2221a43aa873906a20e441b885fe8547155c2ae8da2851710243108d2a845708ac1454275871e3bac1ca42718682284a12ec6d30b7a521a12bc5511519094e39980710a2e0a3c03882518a2e083e0cd8557069d046603885170e660a3c08c4205841e0814579420f8ab6154457e42058aae0d5a0f3d10b0332426a08ccaad0232176c038856b0a3e148434c411980e2148428f85170ad6140414689fb0d321314b7385bd0e3a1c8c38c8393072a) (ReplayFast.packedGroup 6 0x126c420879b055a113469685f8840b0d7cb318f1f014635942ab8aca82b74a7c1b487450d620edc324800306765a74102815b18b908160ad82b91861056e0018557150e103c1e5414f8006053c1028c61186e2ccc54a8c6f097e103c0ad82bb2b4108161028b0b0aae37ea102c10d2cc62e642ab8a70829f000caa9413386d224ac3a493e92ada252a085c3690cc214dc1aa800311f6081a046c92b06d21984007872f253e042c0fa855f000636bc35285f7040a5a4c334849b01b60d5c324874506760abc156844d0d22513c11286b908e611bc9e0862d00da277c179814f097203fc09988c3044e0b4c08682d50dd6109c87b902704260fac0464227844e0d0c54742278aae095a112d3b500e108366748ce283fb02c40fe420783fe08346f941ff8a8a493a0fec3ad1112238ca19829903fa372465b41fd86d2497c65b95d1162506ce0d9846a83e7146428a8081106e2cc4040969280b30f5c02c40d585822b0200ec01d01a907ae00e82a480fb007403e41e9803a0c820edc01d0545075600e8258835300740d441d3803a0a020e8c01d04d9046600e811880e3007403841cd803a094a003c01d000d021e00e8086838f007414f41bb803a0b320d3c01d0a21067600e85e6831300742a74177803a12a20b8c01d11c9053e00e814e802f007400b4165803a27120a5c01d180504ee00e8970825f00743774121803a2dda08dc01d0d31043e00e81ea81eb007451740eb803a290a070c01d147d032600e8a24817b00744ff4083803a23aa040c01d13f501b600e89f480d7007491b402f803a00ba034c01d0105019e00e80c8809b11840b3404b8da618d439a8879105621ec41e88390af219542e1895f1ad21be470c95eb0096020433e814708165514422879904ca07440fe404b8caa170c13b94810cf901060208682803f0dec0b6401d8096007400f8167009601a4033806b00da55fc1bd86028097012c05e889a8097012c02681bc817b012c18c40b7a216064c86140598e0e19b493b93892bee08b420480590a3202f447280831ce611b407284c480b30384b46814d27125534383866d2bee4e242049277045a0384b46814d0106176c38e80b701d6125421691dd28522dd420f842107a60f3406a802f058a0162075c46d2ace18a409740e1a712102493b822d0e0e19b4afb80f52a9a020c05b8723004213a436686c50d6e115426d80e1092a10b4075899103b648d429a81af05fa12ac2a040f589d21adc9c484090cda136c2cf815101ea11b49b5839d0c32043a07aca450d6e4e242cf80f5264a58f434483bd09b6043e956853520e646ac8db8a4921420f8c1cc8e1e81eb1b1435b938924ee19b4ae388d90832193c23b826b05060fda070c6b701c211ba05ed389081249dc11687070cda57dc28b92bd0a324e1c47281bb010611b4237839d0c3202f43cd93ed0d6e167206ac1cf1486092205bc3d7262502bea3a93888153318c001926e811b10a429840818442089433f407d8e5e1924232406f8c024d4c06a4043871a13bc6a0403f8c8200fa01cc0f706c604b2005d42101a500268758043216a00e48b6800902ca002c8b794cb2086089c0be95312842456c8b58fdb08ba159456a863b160a00344174043807245b40058ecd02ae1f044cb940b0046052c2464039801200e426d84df212255944688227038e12dc1dd4039801605942b1800915de140476680392122010c1b585d6808745bc005904311a2089ca1095311fb601bc8b54039a2de0024005844f26a63f6c82188d1044e05f407f95311232456c8b5833f015e457a004c00b1d9a43ac01c8fdb008642440228137001245b40408f650066035c03e916b011a42d404a916f0ac6137c05488b10bc6114421f8435087619ac8b1826b07da0a0ca5084711022069c94640a9801245b402190eb0ac6002c27b887c811b43ac0408eec80fb00248b690eb00864244005807c810300248b690eb010245ac2b3808c810300e47ed8081001245b4021909109c2459c0058189116102360058893010300e47ed93a901021dfc409877b001245b48758043212204dc022800b22de043c2b180612941020601c8fdb01c6010c84890eb01ea491485a4009a1d602049fd90eb00723f6c004842d02a2112a040c0391fb60024046916b085a05440a9904322ae00e47ed90eb0152035c04040a98086424407980391fb643ac054816f22be06e485a408da1d6010c84880391fb600240c580df011a410c07980b70372457c054915702a6046c41d877b0ff2089c071845b08c5046e0058892816f2344046c44702a243ac7768043212200e47ed90eb0012038c42b8ba70802459c8b184e3299e11d407a404380860f52040cf65011a3b7c8b7404380723f6c0da90b502de43aa01cc039216a43ac005916f008642440db915f010245b42b1887d09b602bc8b5953118f2089a057c563028a0fc4a508de50521020601c90b5008642440db90eb22de02bc0058c79044e54c48b5856508ba21f41928caa8087000c0e790eb22de00e485a80d1015e002c766811b0086455c238808f2a6245ac040916d2996410c0be915b03aa17d42b2846722ce13ac43e4081807242d4875916f0086455c238953122d604dc068818b0016159c02ac3f110fa136c0814043a1d604dc00182cb22de00e485a80d10086002c02a94cb22da))))) (q (q (q (ReplayFast.packedGroup 6 0x81443e84db29dd034687e801502de415a062d0fd000a066484b40638082005687e8edb002a157c2b2856323264654202848c802b018c01c8edb19720054671887d0e0a121a031c03902a2001484b90fd03323b6c03184db0226532c243802b01e213ac94591910ef6465c06987e70ad653048c9918f08b2540a031c03902a2001484b90fd03323b6c08994cb090e00ac01180f100c6464427180d32516465c76f877b2982464c3f394cf231d018e1fd81632dc500e60ed80051152465484b90fd033204dc43e84f7232e00e48c995272952463c7bb83ed01ae040a01cc005212e06648ca88a9026e037c1f88102800b0014031803903b621f2031d0fd0ac646542b29193080a00142af822c8093037c068919280730014490821c800b43f476d80e9007246542b18005232213cc278804900c6005450b920719c603dc0e782e50e51018e87e8039232a158c0748cb8809343f401c91950ac603a426d80c500c6109406e8049232503760a280df0a1e005424e4063800a53948c84005a1fa00e48ca81450ac603a426d80c507ce528440687e312ba0f0c8c78397000a464c1ff83b5009310f421d86b2800b136c0628039232a0f9c87e814501d2158ca50880d0fc60f241e1839712ba463c40887f901be001424584890b8a1094ad99198807313b48c884e909de053407490fd027a037403185652326465c202852d0286064c01c83e30426463a01cc70b0092053487e803923321c8c0709177001208841d089548073053476d820722ee00e402042078b7a0c1c39381cf0005064e06b82071eed050e074814d21fa03740318565232610148cb8edb0086163c29c4063843a018c8c990fd232e532ca9884d280c703a465c801519c6146c27784e9027a13b48c8814d09b6031487e8edb01be018c1088143154e58ac0cf8193030a462c85f800907a20f7438d414381d232e400a8ce3018a136c276919109de13a409e90fd01be018c10881a708f2559c655413d9db600d401b9057225a0ba4903406387ca012403140e989b6031487e855f0492464c2b980df09da464402483e50286415c01a813d01d2018eac58063084a1fa411340e9849215cc28a814d042201a407482490ae64ffc10e40e98286087416b81b701d20e42113d50329c2463c1cb95b6828709242b984ef1db6121a06ec14d21fa3b6c0a1813d22ee00e482b40d181ae034406e8f7728da3f92062c0c5044e09261059196844f031422a91930ae6116411340c5818a21f406290fd0aca158c8c99195080a08b60a68524818b43f411680c5232a158c553962b033e064c8c590bf07ba09d2062c22d08aa3b6c276919108b2117c8c98fe5080a0312116c45521fa049412485650ac6464c8cb9195080a08b42968fe5100e2d82124cc79197200546718249045a3f940da81fa84931c1422a8a17232e09242d8923d23924c82124d19109ea11642638eef2325037676d80dd01ae03448ad8f771fca4ea476084370886098211ed317079108b622a845f044f0f648c8421d98f207ea109c43b2c1a483c29f420b8ad601c2103c0df01a2465c8c994ab1fc908162b291972a62464a0fec2c305f907d6001896c82cf0c4cb5d82fc80ff01c421d82932c2601fc17b925482c71c0c383852882b7145c0ed400581be116400241579e623c440ca8f4e800f23dc0034127894a094409396be829f14cc8654147902a12d4ae98800826712fc24040d5ad1e4a9c21940b180b251e2046c00f06d202340588cb701aa04cc2af925f043a24ac64a8c4f19d6195c37b85c70aa2155c5458a671142227c0f28903074624940a3830905c504ce0588cb7001e15142eb40d5816232dc94f821d0aae2b92058c00f043a4a7c06a892b016228b46fe40b181aa0da400780b11ede497c046821d02664a7c1644133a53e2bc432b81330aae0da40078a73029e08f4540934f250a02a40ab945a829f103c2bb924b107e055c41393a52a1602a2099c00f06d2497c085c55715990356046800f01623dbc94f836924be2bc410e86570266042c06a94332b3e0acc96d86ae82170da4046800f01623dbc94f925f15e204cc17685770216087432b8295029e155c0ad8a5b14ee29ec456840f04160934413415b8aee195c14b8a63115e103cae882670fd5053e1b482d88267042c94f821d0aae2aa2085c08d253e087408581fd19a5042e046800f01623dbc94f836924be2bc410e8379048a4d3c96d92850e8e47ec15982c712e60894ab6861302ce0b7414a8c0f01aa0d3c086820481ab1bdc2e384cb122902c610e808d01624a7c06a810b181e157c6e486f7082624940f2854d14d5042e2af81fe81ab08740078ce8816308740078ce9253e4d3c046821d0162221c37b854b01a902c637b92570a8a02c206ac55f1b921b5c401882b28e63adc38a953d0b7a0c1c18e810909aa417c25f8ddf1b3e4e246fc408d801e02343d385d7011a1e9c1b48661001e03540858d15040e0dec47b80030266210c0b1810f126904ce1bd88f7000e000c47c93eb083d042e2a582e681ab1e9c39796cb000610443ba408d821604cc4958225253e0da433081f5011a000c0a786490e8a0cec35b86b92da6084c0ad8cb70aae155406a415b86d21924001833b0e8a4a7c35b821302b6043410282270aae15745b9422794ca155453542138c92003c39796930cd2) (ReplayFast.packedGroup 6 0x174068804f054d038680281951f39034601181c5009e0afc02e873d069a48ec34b84c5291a073c39894cb05fe054ca73954d096615c498888d507ba4d3c1bd8a2b03aa14f409381af01f903262b081af154d021e18a831300d10176a46804f00ba076c29c841a80bb0afc02e91df057e017417f8153060608c40a5405d80ba10140a8808700d203d424f8774810f0afc0b3405d86f6001c043815100b9021e1bd923b0c46527c20282bf039e0bfc1818153010e08c407a842d03e253542958b51019103360ed856110f902ee2e384388017002c30040b59e8a15c455340838006023408a800302d215541e3814e80ff000c54a860b157501f60018aae80f7000c55c8a93161a244c572406b8006091a030c0790455013613c95a4808f48a496e80fb069100de0e08107154d008e0238023055200dca998034806f01840238037055a0abc0268151174e05942378774809b0134011961c80c3013401b8023055a0abc2b894ff2c39011e02680232c3a00dca658047070a008c3f6404d808e0e14a9a94210382565c01180db26fa1dd2023c03700460ab403d81510102059420084090c42011c0689596808f00dc011807b2996258201bc03708a6008e01180470abe14e2023c0370bae008c03881d10142083a011d6cb0006018402396cb000601341b480230175018602696cb0006008c13d80e106fd0136b658023009a023492f959703e9013601183272d96000c0118637008f036c3ba40238046013400193b500e22a9c2b08023009a000c9da8071154e011c15494a92a5a0184944877480c3008c01b84030536034c066849307121e8a026d6cb009a04f429c404d808e210c026855f00e2074408e4047a99601c43da94cb00e20aa4023953300060136b658538808f532c03880370bae532c03882ad055e1584023922900d65b2c251853a808f00dca6585610d1a1a1c23082a92a5a03e4a9a807d071e01fc02680030386105417b8149026e07643a7808103760f841fc80610806033c023808325ae158c0e48ff9236a21bc8a9845f04de02d2041c037027501f62b0868d0d0e118403882a9070a020c1fe8137086a19841bd816100fa14ea041c34503ba000c041402385520abc0c5802326a609c204bd53311c1008e011818b055254d4a9988e1070a0b5a011c18b004618049a98023020e0e140fd40238286062c15482af018621c40128023012e01f429c4143831604f603881d1041d01860308f8502772d2c0518ca0826f158446083fc826b00dc1c9412b8772157c14782d12911048e00782510a79047e0388403154d045629992f302d503f63238e310b0608cc07e410395ba5b2c0468acf1512182c55940fd96022be4b658649011a003ca3392f3241e32dc5479287156e2bfc57d853306a229f412083730af2196c5638a6b1ce21bec3e68aed2b52005c56940f7a896000c0468cb702d20d2c86540f3884a512c08a8ac328961094078800301c103c6a2580f104762582078d56d137d03a6a2593b50ae9019e11f80670eb60cba070c36902d101261b7804881bf0c5c01b8395062e003c13183670022038414780370022037ca6a86691739037e01b831707260dc406f81cf002221f439386f506a2003c074854519b503a623e96330e75038601b81a081bf098c2ed80e10cc6004418b803701be4934443839306e2078a070c01106ce0c5c01b800f0142068206fc5db0bca16f41b38351006e037c2a2800f19b5037e23e800906721cec64588730dfa214c8e3893c809f00dc1b38a6c808f28ec10c9142806f00dc15782ad008e013c52b40dd82ba051a06bc2031295020e12a84b080db000c0aa406786a60c3a009c1a7002500de01b80672c3900de15782ad008e013c01b828d264e565c2188b9c80cf019c15781512a6e532c5614067808e1cac3478df5055e0ab4027803710f9013e041807107b61caa023c2ad055e011c0f582af00ce17bc0238335070e0e24146800f009e0d1c35c86c10d9a03f429c807a809f0c5c1c480d6808f0c7c1c48037055a003c07a816502ee14fc17c4037855a0abc38281a7009e019c2f79507006e0fe427a40378e0a0abc15681a7009e0c7c0c486b90552019c1e7921b0bde0e1c1c48f0303520af41dc84db001e0cd41a38037063642ca01bc70b0dc605e48c290f5230e44a48a29189028a037c01b821f008e0fd2027c2af055a069c395813b2a1a0aa4b3e85ef0d161a3c34282370e0a3c0c0d482bd07720a346d4884b024604941d9804f0c5a11cc3ba404f809e077c0368f8081af003c02440d18c961122062c2f11561026604c835d1741026659b83651921018e55e800f157d01868bc919b0e1e467a024c31b0009010604c820102b234ca01cc36d0e1100d6a108ac2802b072cb4f8d30802300849af4005800a4654008856321f9004601c8005800a00448c8400580c600540209193149600d403080c521fa01242af8005212e415c079813508b2138c2fa811f1fca1dec9d487f929f9004600a81fb149654d401a8009042a088c10d914723320044896403580c643f4024855f000a425c00a9057026a00d402280d11fca01048c980d70a261e3409540d787ca0fac8c8918f0736005452594c10d05034600a94211495018e002909700c6066487e406381a242fc031919321fa037c0029097002a415c07981351496)) (q (ReplayFast.packedGroup 6 0x1fcc2128067021629aa08bc08d158e07549be410b88f2126c8fe8a9e8207042c0f340e9812a49fa05fc33f0009018e01181e900be2444294800300c60c9405f81852842185c4248a47020a05b2031c003070a018c16b82fb112102a601182b080ff0a5403f867501522c7c31a810300fa03a4001837b059d03a6074833916b9040e2ab8174808b085c022407f8cea045c03e8bc9052e01fc0814117822e0a5c5e44117822e04640018367139219d4004805f071204c4ad682e0826327cc9f2925282330e140044117800a01fe1b2807e820700140048385012e01e2079c1cf008501f603e8cf481e302f41c94069a5ca5b6497140498812054c034400f801e0122036c00f00d902660078098818b003c06240e9801e0aaa073c00f196503760078cf681b3003c66d40a1801e028205dc00f049d02de007832a8167003c49640b1801e1b6a056c00f06b502ae0078b068153003c5d6409f801e2c42046c00f1601020e0078bca80ff003c67c407b801e14ea03cc0b7033e06ac855406b801e14f2033c00f292501660078ab0805b0d9c027401986a20a1435340178982003c00c8b43005a019c59d8491167211e400b8b49169a056c5a58979168e01640ed402d898200b4442875500f500b603580191686005c5a08555167601745a386fd162a4db4b1b8a5f005a105a035c00f169a005c5a48019168622dc45d806b167e2d042aa8b3b0ce201e45a3804b095e2d2a03dc00f169a005c5a494310dba2cf203cc0b124ee0f5c06c406b8aa22d0200bc00f168200645a18675169a019c59d849b28ba5a6c280811916961bdc2a88b3f002e048423e825c80cf15545a0402d805a016e1b38002805b00b4007855f00060afcac68b410142155459d837b0722059c0ed891100be06140b88324808b011409c94b0801f003c033404185120c4201cc14d09590056a088070801f01ac00a8039001e010404686f70006016c03c855700f62a84001807f0106182c54d408380062a1c5d48a8480f300e40018041002a1ccc32480231c621bdc2aa85570205016e00a808d0072000c0b485331066020a01cd44b00e25adc1b6803900b607ea01cd56d00710146177910e8073532c16b4015801e010405d80ab00d602340b486f7002a2adc6978b55007207a46988501015224940738191052a07840cf94211f9500e60468b552d96008c1758cb71846484467f4015808202ac0358015168a2be48f383752542222c1d6855d1bf6367c32480231c610056055801506ea2a9200ac041017602ac03580e700720054074809f044a0d64b658b98802b02340b48665016618dc2998741070a0db44318cb70aba00547188c3b00a22dca01cc0bb001e010407380ab011a05a407883510072037403c805101e610ac5b280ad173103c692f807901e1039ea2b829881bb02ac0468169001e02ec04f8079289626fc079842b18c230c4056c38505d501e600780bb00d614cc03880ad2b2e01e466b86490751027e046816926a603a411296cb06da069457e40518c7e0d6411f86d503ca0ad499887cd0f961e943db825f05be027c0c340159bf634c400a80508177082c055808d02d2512c06e89988157000ca258cb704165adc03580412d9607a437b850119a6335c15b8c9880d7483c1b692f3044a14cc376864d00d65b5c0558a468153023400480a91a5e193497986ed2d5e0894299806b06fd02a632b80410dee023431985c70daa50cc05d866f06e20c1c428838f0fc20db42c48c2303ca2d52018c5eb0061024e3388a7880fb083403e80a90126195c0738b1106ce00141b28a728127195c03e80a901ce2c4455e8a73012601ca073d6b714e62b340738aff04e62af203ec2cb00f90456880817b20b5044e38b8736821706c40cf908a81fb4ffc0ed40f7881248aa06ed3b5044a15ba06ac31700064b92051c0670a71027604e8a4680cf217400185bf0a9a07fc6684063a996044c63c82c3037a059c0c2405198c20cc45cc4041801e0144a22804124be028c671404186a20144046800f288a02a43998003008203542998ce300ce018c15a823f01ba32dc57f810d048503761a880a9056a0cdc3e787870f96200c0018e0d0dca043425f818280cf003c02880d50a66338ca22800300cd0356028808d288a000c0b4800f008202a497980f7021a403401a9207078a045c55e89071619028e0018ce880c734cc2a3806280cf2e6c2a3811680a302340338051001e347c68380f31a6612fc20780a300065abc0388b5d1a7e140437083ab25fe0c2a051c00f1a661ccc2ab806280cf0144007808d0a6e03cc683405180a2019c0078b9a80cf019c028800f01460354b578cb70152000c1ac823f064601045ec40d580a2003c164835901f9019e028800f1ad5014600780512d5e019c06a80030215035600796af0152483c1a8823f0dda1934007843304e60f043e68653052a121423c86790b1633d2033c0512d5e000c2ab811680a3003c03380d502ba01441b6944b10ba0d3c5b681d70a0201c2028c06700a2035400780a9056a03743ff813302622db206ac23f00ce12fc0078115015222f406a8d7c822b014407e406780a2003c6e88d59170a019c07ec36d0009019e00180a900ce2ba2028c00f12f601441ac8b8480a30d640078b6d00a2573207dc0030022175a068c61f0c55017602c81e8809f) (q (ReplayFast.packedGroup 6 0xdc4057894717d100de1b883670006012c02188e1009600dc0814069809601ac04d40618096025c1c9405f80be0e2a023c10706e2051c030934f06e2004c072928506e254d402382d680c3041c030804b048a0dc4072806902050186055810706e2010c06681cd00c10336083804306e2033401b810881ef06c423f40cd820e010c066804b06e203dc9a9809a815702ac0838371028f051c0214061820e4d3c12281db096e018432e41478096051607e81028213041c081804a815702ac083d34f000503de9a780031376012a066d34f0006012c1b89421177222d2063d2e50205031642488d50161020e07b80cc80fb0ddc041406f82d2010a020c221008101960c5804380962f040a281db009601f40c7804b00fa1804079800f00d6012c03e810700de04243008145008601940798d61018e0d341c180c4818f0cf40fd407d818e4d4c03e40438d72010a0a2c04b0146271a00fc0e5003e12da086d229096d03ae0c5876281c3068c0df804a818b003c025801f018a12dc03785571876043465b40c58aba012a05dc55d0175030e0118390816b05f407040af91c2012a04dc1b31db9024e04a80cb01d6030a03eca130095019e0418297002d0176025805986f60df400f83710012195c00b8297176a01cc041404b8b7e019c5528aa10b7e031403e80590aa222ac30883a710f620f402e86f700b2184443991c724ae21ec41e88390c6a168c2d28e19009609a4049405d8cae016431a85bf15462aac057805c80cf019c2df83a7013616fc03580b4818b16fc0ad819a8137008c062811a807f026c01f408f8cea023a05ac0b5007d02a6054803e80cf019c01f402d805a00fa00ac015007d04ae095803e826b04d401f404f809e00fa091c123007d037e06f803e828707cc01f409f813e00fa093c127007d04fe0e9803e8047008c01f413d838e00fa09dc13f007d036e06d803e8273067401f4137890600fa099c4c5007d01d603a803e826319d42a1405f8cea017a092d6e7007d04869be803e823f048401f411bad7e00fa08bc11b007d0406b26803e81eb03d401f40fb886200fa056c0ad007d03b633a940081d71f1c01f40e99c9600fa06ec837007d033e146803e819b19d42fd40c98bb600fa062c669007d02de325803e81631a5c01f409b805a000a047d47100d655f44a594cb2d11022e40b932301360d9c167808b24e21acc03d80a319dd018611a8060811b0044047408b86ce022a03ec08d00f902b60118392813f008ca34404984720122037c18b00dd00fe65e8cd70a8a00fa047c0b7003e29b2040c081072900fe5568ce1000600fc1b380eb01b900fe06e8cd70aaa32bc646835d0b4e05745e3803f2bfe327a045c023003e55a415f808a811b023404f4081803e0e3a02bc51700e101560c5827080670264002401f870a007c0fd80d3006601543844033870a007c0698033022e07ec011800501f64a141c080c480ab0e141c382fd0d8e0b6c0564033870a007c0fd800300460e1c069837d01f6510417e86c70066028c4df4033890e076a00fc01f03b6532c1c28326803f03a47758385003e00cc002801926a606bca6580c92a62047c182817f2116137c5514033803e3bac02a8385000a0e1c1be800310fa06dc11480330d660116ac18f448067000c165887d0046532c066953101020c14201803302fe033c845910d21c20fb4022401f9dd6008c1c294cb00ae03b400f816906fa000c0db93bd0117059c158401f870e0e14775801f00ae001435394cb00460dec3b381af1b5213dc08f807d0b2605fc96b4057a996015c1bd87670191015ea6580050ac202c200fc0f9011e007c2174055870a00141c390f300ae46040b9817f216e3db477587672a62532c4e88101011645f40f488e700aa45fa08bc27f1d0d040684990f31f4e063477590b681f708bc44840e980260b5ca9a81fa815b03a407d80a301d203ac07d80ad00e204040fc95cf03f5040663c94cb2816284c0fe8059070e06fa07dc6830d662a444df40eb800a0d9400b40ad85ae034c0028c791c3a532c18282fd00e24ef405685d706ba0e7c2a48d2881d323e448b81fd070e205a072c38f0183004c1c940b7802220c2054c49b07624ea431d408188760cca03cd533072101962768d40806f06d40744013806e01e40098808806f008c040803700f20e241c281c304fa06fca9a80e50f2e062c00182cb06ce2a0c02b80b7045e02a40608b6113da140c032902321c2085c38940b7ac3a015c42c82cb060228ec36680eb061a1efc3bb80b7050e178c21d815e816f27b428180651b02408a040c10b00f100de0098079006e24840854037802601e41c281c1010205342b08037173a01e42b0868f0a464a2403d4037806e17a2040c3850382004c040812d294e040405b81851092000a05bc013070a07040fb89108103039403c801305520204b61866909320a2c2b04079802621f201bc0c100bd004e1c280fb016e004c03c8125037d004e08b80fb070a02dc01b80e50712004c2eb407980f22a9a009d4070025045e07d80210bad042e051852281f7028c291800d0046107205bc38501f602dc55380e911c103ee1c482090bad02de07d887c815b02dc2eb406d80da153405640b580ce155405a849b153d02360468ccd0aa2019a046c1d507725a6c17a4067996e023408b92f510f6) (ReplayFast.packedGroup 5 0x340028043000e31e40a1934901a500360518009801231e401a400980964d4c46640078abe0282002c0050abe004c05080090026001400694650316001c9f2805d01c1004e00480070096010c936955d01f200bc04a81ae801331e4003c005000e01bc006855f023a519400c807100ae140428a801300720024022805113e60192028c005000e01bc2af811d001a519400c80710a2a015c280801300720024022808106a2018cb638053052a01ac21284db13da494c028888d139202cca6183e508b20d0411e4045871204c416b4009872200241c9835100fe019c1838b670da61bdca3f4039801e073c05e80f1010e02e44c581c116a2034422b4013800e0164037400780320014038855f000e004c00180a100b610541bd82bf02ce0c5428a83912766494a009c0050096010c009803701fa0cfc0d7805501c60b5a00cc00d0ae20012006c00503b60034002820b00de010c07e80390032044201cc04b007203dc06b4039809650843ec4019801a001403787310086082c0308019017d0036002855f014200140ed820b001a002c4d28998801b00140ed820b09de003401ac0350379003600281db0416002ea658876800b028c00285d7001a0114005400d800a175c29180050d66003443e961d29660122005c039001501960c58068800b019400280a3007300d40c5803880d3508401cc05d0381008636086c7004200e2032c0050085002e4e3804a800b0014005805d03164cea005c00b00060c5c06080048017012c009800f000a004441740058102001418b8003240e48a40054005800a000c18b8080800b012c00280430146252c5dc9421016a4452030c04b03b603cc081405f89ee123c27f404981463d12020c479004606b440e80a7010a04642d780410f5e4b541f28fdc808f004c025403786f2004a005c00b0095009e74380cb01ae037403d4013804e01940c580370026031c1c7403780ca12dc0c580c700c9009e0c5814500c9001e01b837101860dc40238007102e0d2416380270006012a013c371031601f400b80eb06c2050409492e300bd001e1b88047004e001c03c4027804e012c003c003000e0dc40454027800e0dc40c589bb25ca0392003c1db06e2001c0218027012e011c02480ed00c10126025837111c2012c56293ff2a66264c0cb8822804f001c04b804706e2008c02180c306ce04341c981db004e02c404f9583158a01a2013c1530086012c11c8049282603d404988b5177203ba003c37100b6030c04b855f06e2527c00388f7004e000c05081cf102e4c8c418861b126a245c04781ed0106043a04bc55f06e200dc04b8003025e028204bc037008e)))) (q (q (ReplayFast.packedGroup 4 0x14540dc800d02da04140628857030a02c405b8015099a506432980dd131a045422c8016801b0014016400980120004a6581da801300040028571024217c4b0e40018012291c021800100122662000c005003604ac03d800d0036001401194a9016203240008003062e002409a837d05420234067813301be073c165818b28421c2c009844501f60f7c01286c10d9a08dc01083a5003a2164052804112dd0096002801b0006023401194a90162049418b800928420c0451b80250052029c03b812d0379006e01780350ae200bc01a800503d2008c058855f0056508400680090086036c0de81c10316000c02d800709de0f641b8837d070613a403582a1088a046c485861f0ca611ec01d801725f6108c00d8031007a0fac1f18328806b00bc0159421000a008c004804301b606f40c585d7016202744b7856508121ee40a683d92c4e136c044402f805600240f7402b8012291a009c0050046188c30d80090086000c00983150626291c09e81008027010c0018009148e010c4219421012207041be824a801b07ec004c009001a01c40218c79077e00340048043000e31e40df8371000a01ac05b940b00561404105812b0046047c0a180150b7a04ec329805f0dea004c1a88017003300642aa80d88033220465f401781ce005c0398c7e8027) (ReplayFast.packedGroup 3 0x134b0d818102ae008c05480ba8007000400280030026001c19f804e800f000400983710012001c0358005001a03a405b820b28ca01c428a8003039e140409184cd0046045c00a85bd0c3e194c00d84570dea005c04c8018803704dc03a81392b25004e004800700d6001400680710a2a000c0008b51038603fc274840d2b9e008c0568137010d00360048005000e01ac05b820b28ca01c428a813f0006073c00094cb0a02048c04a800d02da04140628857030a0054058812700ea187c2de8591080e07e418086f506a20c1c0098417139202cc36986430225004e000800900e2532c04a80050416000c003946500d6)) (q (ReplayFast.packedGroup 2 0x595497292eb0011001e00380050002011c19f804f0096000c00f80d50013000c036961a800f00140008047067e013c1b8804b00063bac0868037004d000e0008003009603f40818009000601bc00080710416001499d804f000e3bac05893e30101001e004800300de0014027800101fa095402580712996) (q (ReplayFast.packedGroup 1 0x400480030091000600180a3001a002c000400d8012000c0854009800600cc00785d7002221f2003c0050002011c19f804f0096000c003801f006e) (ReplayFast.packedGroup 0 0x2001401f80068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31134 : (runProg 6 (evenMask 217) (s31134,get4 s31134 0) p31134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h27 h46 h47 h63 h64 h78 h80 h86 h91 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7042,(R u1 Z4 1)⟩,⟨(R Z942 u27 27),Z4596,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1859 68),Z5303,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z5828 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3880,(R Z7191 u80 80),(R u68 Z173 68)⟩,⟨Z1165,Z4934,Z1165,Z1165⟩,⟨Z2042,(R (R (R Z5421 u27 27) u91 91) u106 106),Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z6234 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4265,(R Z7454 u80 80),(R u65 Z427 65)⟩,⟨Z1338,(R Z5034 u109 109),Z1338,Z1338⟩,⟨Z2242,Z5525,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4393,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u14 Z669 14)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5152 u86 86) u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5699,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z6852 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7080 u80 80),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4631 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z5331,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z5957,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4083 u106 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u14 Z242 14)⟩,⟨(R Z1208 u32 32),(R (R (R Z4956 u27 27) u91 91) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,(R (R Z5451 u27 27) u91 91),Z2067,Z2067⟩,⟨(R u57 Z2918 57),(R Z6330 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4293,Z7510,(R Z518 u27 27)⟩,⟨(R Z1444 u91 91),(R (R (R Z5073 u27 27) u86 86) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R Z5551 u109 109),Z2287,Z2287⟩,⟨Z3094,Z6739,Z3094,Z3094⟩⟩,⟨⟨Z716,(R Z4473 u106 106),Z7797,Z716⟩,⟨(R u65 Z1698 65),(R Z5175 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5728 u109 109),Z2623,Z2623⟩,⟨Z3527,Z6901,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R Z7114 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4673,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z5371,Z1965,Z1965⟩,⟨(R u53 Z2761 53),Z6030,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z327,(R Z4134 u86 86),(R Z7366 u46 46),Z327⟩,⟨(R u121 Z1270 121),Z4991,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),Z6442,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4334 u27 27) u91 91),(R (R Z7577 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1479,(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),Z1479,Z1479⟩,⟨(R u47 Z2402 47),Z5582,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3204,(R Z6783 u80 80),Z3204,Z3204⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4520,(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z755 u80 80) u111 111)⟩,⟨Z1782,(R (R Z5215 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2668,(R (R Z5766 u106 106) u109 109),Z2668,Z2668⟩,⟨Z3582,(R Z6941 u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3840,(R Z7141 u46 46),(R u4 Z157 4)⟩,⟨Z1102,(R Z4907 u86 86),Z1102,Z1102⟩,⟨Z2007,(R Z5393 u109 109),Z2007,Z2007⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6140,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4182 u86 86),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z353 4)⟩,⟨Z1314,(R (R Z5013 u106 106) u109 109),Z1314,Z1314⟩,⟨Z2198,(R (R Z5490 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6622,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z637,(R (R Z4361 u27 27) u91 91),Z7662,Z637⟩,⟨Z1518,(R Z5127 u86 86),Z1518,Z1518⟩,⟨(R u47 Z2459 47),Z5678,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3353,(R Z6825 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z864,(R Z4561 u106 106),Z864,Z864⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨Z2700,(R Z5792 u109 109),Z2700,Z2700⟩,⟨Z3641,Z6990,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R Z7053 u80 80),(R u1 Z9 1)⟩,⟨Z966,Z4604,Z966,Z966⟩,⟨(R u68 Z1864 68),(R (R Z5316 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z5839,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R (R Z7198 u46 46) u80 80),(R u1 Z186 1)⟩,⟨Z1176,Z4941,Z1176,Z1176⟩,⟨Z2052,(R (R Z5425 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2897,Z6258,Z2897,Z2897⟩⟩,⟨⟨Z440,(R Z4273 u106 106),(R Z7459 u80 80),Z440⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨Z2254,Z5530,Z2254,Z2254⟩,⟨(R (R Z3050 u91 91) u127 127),Z6719,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4400,Z7739,(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 Z1643 96),(R (R Z5157 u86 86) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2582,(R Z5710 u106 106),Z2582,Z2582⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7086,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4638 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z5336,Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z5974,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4096,(R (R Z7303 u46 46) u80 80),(R Z277 u86 86)⟩,⟨(R u96 Z1217 96),(R (R Z4960 u27 27) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,(R (R (R Z5456 u27 27) u91 91) u109 109),Z2072,Z2072⟩,⟨(R u57 Z2926 57),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4303,Z7522,(R Z540 u91 91)⟩,⟨Z1450,(R (R Z5078 u86 86) u106 106),Z1450,Z1450⟩,⟨(R Z2292 u106 106),Z5556,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3101 u128 128),Z6746,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4482 u109 109),(R (R Z7807 u64 64) u128 128),(R u47 Z720 47)⟩,⟨Z1726,(R Z5183 u86 86),Z1726,Z1726⟩,⟨Z2645,Z5736,Z2645,Z2645⟩,⟨Z3534,Z6908,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R Z7124 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z4678,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z5376 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2781 117),Z6050,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z332,(R Z4146 u86 86),(R (R Z7391 u64 64) u128 128),Z332⟩,⟨(R Z1282 u91 91),Z4995,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),(R (R Z5476 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4339 u27 27) u91 91) u109 109),Z7597,(R u68 Z574 68)⟩,⟨Z1496,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1496,Z1496⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5655 u109 109),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨(R Z3208 u128 128),(R Z6788 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u14 Z771 14),Z4526,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1790,(R (R Z5219 u27 27) u91 91),Z1790,Z1790⟩,⟨Z2678,(R Z5771 u106 106),Z2678,Z2678⟩,⟨Z3591,Z6950,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,(R (R Z7151 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1134,(R Z4912 u86 86),Z1134,Z1134⟩,⟨Z2016,Z5399,Z2016,Z2016⟩,⟨(R u117 Z2835 117),(R (R Z6165 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4196 u27 27) u91 91),(R (R Z7430 u46 46) u80 80),(R u68 Z372 68)⟩,⟨Z1322,(R Z5018 u106 106),Z1322,Z1322⟩,⟨Z2219,(R (R Z5495 u27 27) u91 91),Z2219,Z2219⟩,⟨(R u121 Z2974 121),(R Z6638 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4374,(R Z7674 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1530 96),(R Z5132 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5683 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩,⟨⟨Z888,(R Z4568 u106 106),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z5273 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2705,Z5798,Z2705,Z2705⟩,⟨Z3651,(R (R Z7008 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7068 u80 80),(R u1 Z14 1)⟩,⟨Z970,Z4616,Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z5320 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5853,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3942 u109 109),(R (R Z7237 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1180,Z4945,Z1180,Z1180⟩,⟨Z2058,(R (R Z5429 u27 27) u91 91),Z2058,Z2058⟩,⟨(R Z2906 u128 128),(R (R Z6292 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4282 u109 109),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),Z5054,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2267,Z5536,Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z708,Z4408,(R (R Z7753 u64 64) u128 128),Z708⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5163 u86 86),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2602,Z5718,Z2602,Z2602⟩,⟨Z3473,(R (R Z6877 u64 64) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7093,Z35⟩,⟨(R u68 Z1010 68),Z4649,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z5355 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2753,Z6000,Z2753,Z2753⟩⟩,⟨⟨Z302,(R Z4125 u86 86),(R (R Z7319 u64 64) u128 128),Z302⟩,⟨(R Z1231 u86 86),(R (R Z4964 u27 27) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2078,(R (R Z5461 u27 27) u91 91),Z2078,Z2078⟩,⟨(R u121 Z2930 121),Z6372,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4314 u27 27) u91 91),Z7537,(R Z545 u91 91)⟩,⟨(R Z1469 u61 61),(R Z5082 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5562 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 Z724 47),Z4489,(R (R Z7822 u64 64) u128 128),(R u47 Z724 47)⟩,⟨Z1736,Z5194,Z1736,Z1736⟩,⟨Z2659,(R Z5754 u106 106),Z2659,Z2659⟩,⟨Z3548,(R Z6917 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,Z7131,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4686,Z1087,Z1087⟩,⟨Z1975,(R Z5380 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2787 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4158 u86 86) u109 109),(R Z7400 u80 80),(R u4 Z339 4)⟩,⟨Z1296,Z5003,Z1296,Z1296⟩,⟨(R Z2157 u46 46),(R (R (R Z5481 u27 27) u91 91) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,(R (R Z6530 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4343 u27 27) u91 91),(R (R Z7622 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1500,(R (R Z5105 u86 86) u106 106),Z1500,Z1500⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z5663 u106 106),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6796,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4541,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z5226,Z1802,Z1802⟩,⟨Z2683,(R Z5776 u106 106),Z2683,Z2683⟩,⟨Z3596,Z6966,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R (R Z7166 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1151,(R Z4917 u86 86),Z1151,Z1151⟩,⟨Z2026,Z5405,Z2026,Z2026⟩,⟨(R u117 Z2848 117),Z6184,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z387,Z4228,(R (R Z7440 u46 46) u80 80),Z387⟩,⟨Z1328,Z5023,Z1328,Z1328⟩,⟨Z2230,(R (R Z5500 u27 27) u91 91),Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4380,(R (R Z7687 u64 64) u128 128),(R u14 Z654 14)⟩,⟨Z1553,(R Z5139 u86 86),Z1553,Z1553⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z5688,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3390,Z6840,Z3390,Z3390⟩⟩,⟨⟨(R Z913 u86 86),(R Z4573 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),Z5283,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2710,(R Z5817 u109 109),Z2710,Z2710⟩,⟨Z3674,(R Z7018 u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7073 u80 80),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4625 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),(R (R Z5325 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z5864,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4062 u27 27) u91 91),(R Z7261 u46 46),(R u65 Z214 65)⟩,⟨Z1189,Z4950,Z1189,Z1189⟩,⟨Z2062,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2062,Z2062⟩,⟨(R Z2911 u128 128),(R Z6310 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4289,Z7492,(R (R Z492 u78 78) u106 106)⟩,⟨Z1435,(R (R Z5063 u86 86) u106 106),Z1435,Z1435⟩,⟨Z2275,(R (R Z5543 u106 106) u109 109),Z2275,Z2275⟩,⟨Z3086,Z6735,Z3086,Z3086⟩⟩,⟨⟨(R u47 Z712 47),Z4414,(R (R Z7768 u64 64) u128 128),(R u47 Z712 47)⟩,⟨(R u1 Z1663 1),(R (R Z5168 u86 86) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z5722,Z2609,Z2609⟩,⟨Z3498,(R Z6886 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,Z7098,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4663,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,(R Z5363 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2757 53),Z6022,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z315,(R (R (R Z4130 u27 27) u86 86) u91 91),Z7353,Z315⟩,⟨(R u57 Z1245 57),Z4973,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2082,(R (R (R Z5466 u27 27) u91 91) u106 106),Z2082,Z2082⟩,⟨(R u121 Z2934 121),Z6402,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4328 u27 27) u91 91),(R (R Z7556 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),(R (R (R Z5090 u27 27) u86 86) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5570,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6774,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z745,Z4502,(R (R Z7832 u64 64) u128 128),Z745⟩,⟨(R Z1762 u106 106),(R (R Z5211 u27 27) u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R (R Z5762 u106 106) u109 109),Z2663,Z2663⟩,⟨Z3568,(R Z6934 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3832,Z7137,(R u4 Z147 4)⟩,⟨Z1097,Z4721,Z1097,Z1097⟩,⟨(R u47 Z1982 47),Z5387,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2810 53),Z6122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4166 u86 86),(R Z7412 u80 80),(R u4 Z346 4)⟩,⟨Z1305,Z5008,Z1305,Z1305⟩,⟨(R Z2162 u46 46),(R (R (R Z5485 u27 27) u91 91) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2950 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4350 u27 27) u91 91),Z7650,(R u14 Z602 14)⟩,⟨(R u14 Z1508 14),(R Z5109 u86 86),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5669 u106 106),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3337,Z6808,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4553 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5249,Z1813,Z1813⟩,⟨Z2694,(R Z5783 u106 106),Z2694,Z2694⟩,⟨Z3633,(R Z6978 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,Z7178,(R u68 Z169 68)⟩,⟨Z1158,(R (R Z4922 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2030,Z5412,Z2030,Z2030⟩,⟨Z2869,Z6208,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4254 u27 27) u91 91),(R (R Z7449 u46 46) u80 80),(R u65 Z418 65)⟩,⟨Z1334,(R Z5030 u109 109),Z1334,Z1334⟩,⟨(R Z2238 u111 111),(R (R Z5506 u27 27) u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),(R (R Z6686 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4388,(R (R Z7704 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R u96 Z1581 96),(R Z5146 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5693,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨Z917,(R Z4589 u109 109),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5288 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,(R Z5823 u109 109),Z2716,Z2716⟩,⟨Z3692,(R (R Z7030 u64 64) u128 128),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7048,(R u1 Z5 1)⟩,⟨Z947,Z4597,Z947,Z947⟩,⟨(R u68 Z1860 68),Z5305,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z5829 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R Z7192 u80 80),(R u68 Z174 68)⟩,⟨Z1167,(R (R Z4937 u27 27) u91 91),Z1167,Z1167⟩,⟨Z2044,(R (R Z5422 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2891,Z6246,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z428 65),Z4266,(R Z7455 u80 80),(R u65 Z428 65)⟩,⟨Z1339,Z5036,Z1339,Z1339⟩,⟨Z2243,Z5526,Z2243,Z2243⟩,⟨(R u121 Z3027 121),(R (R Z6712 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4396,(R (R Z7732 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1633 96),(R (R Z5153 u86 86) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2560,Z5702,Z2560,Z2560⟩,⟨Z3451,Z6854,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4633 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1919 u109 109),(R Z5332 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),Z5958,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4088,(R (R Z7292 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R u96 Z1213 96),(R (R Z4957 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2068,(R (R Z5452 u27 27) u91 91),Z2068,Z2068⟩,⟨(R u57 Z2920 57),(R (R Z6334 u46 46) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z523,Z4298,(R (R Z7511 u64 64) u128 128),Z523⟩,⟨Z1447,(R Z5074 u86 86),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z5552,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3098,Z6740,Z3098,Z3098⟩⟩,⟨⟨Z717,(R Z4474 u106 106),(R Z7799 u46 46),Z717⟩,⟨(R u65 Z1700 65),(R Z5176 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z5729 u109 109),Z2634,Z2634⟩,⟨Z3530,(R Z6902 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z5373 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z6036,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z328,(R Z4136 u86 86),(R (R Z7369 u64 64) u128 128),Z328⟩,⟨(R u121 Z1271 121),(R Z4992 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2093 57),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4335 u27 27) u91 91),(R (R Z7587 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1481,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1481,Z1481⟩,⟨(R u47 Z2403 47),Z5584,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3205 u128 128),(R Z6784 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4521 u109 109),(R (R Z7848 u64 64) u128 128),(R (R Z756 u80 80) u111 111)⟩,⟨Z1787,(R (R Z5216 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2671,(R Z5768 u106 106),Z2671,Z2671⟩,⟨Z3585,(R (R Z6942 u46 46) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3841,Z7143,(R u4 Z158 4)⟩,⟨Z1129,(R Z4909 u86 86),Z1129,Z1129⟩,⟨Z2009,(R Z5394 u109 109),Z2009,Z2009⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6146,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4184 u86 86),(R Z7423 u80 80),(R u68 Z361 68)⟩,⟨Z1315,(R Z5014 u106 106),Z1315,Z1315⟩,⟨(R u47 Z2207 47),(R (R Z5491 u27 27) u91 91),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2955 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z639,(R (R Z4362 u27 27) u91 91),(R (R Z7666 u64 64) u128 128),Z639⟩,⟨(R u14 Z1519 14),(R Z5129 u86 86),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u47 Z2461 47),(R Z5680 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3355,Z6827,Z3355,Z3355⟩⟩,⟨⟨Z875,(R Z4565 u106 106),Z875,Z875⟩,⟨(R u4 Z1822 4),Z5266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,(R Z5793 u109 109),Z2701,Z2701⟩,⟨Z3642,(R (R Z6991 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7058,(R u1 Z11 1)⟩,⟨(R Z967 u91 91),Z4609,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z5841,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3886,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u1 Z193 1)⟩,⟨Z1177,(R Z4942 u106 106),Z1177,Z1177⟩,⟨Z2055,(R (R Z5426 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2898,Z6270,Z2898,Z2898⟩⟩,⟨⟨(R u14 Z453 14),(R Z4274 u106 106),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u14 Z453 14)⟩,⟨Z1410,Z5043,Z1410,Z1410⟩,⟨Z2256,(R Z5532 u106 106),Z2256,Z2256⟩,⟨Z3052,Z6721,Z3052,Z3052⟩⟩,⟨⟨Z705,Z4402,(R (R Z7740 u64 64) u128 128),Z705⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5159 u86 86),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2583,(R Z5713 u106 106),Z2583,Z2583⟩,⟨Z3469,(R (R Z6862 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7087,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4641 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z5338,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),Z5978,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4101,(R (R (R Z7306 u64 64) u80 80) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1218,(R (R Z4961 u27 27) u91 91),Z1218,Z1218⟩,⟨Z2073,(R (R Z5457 u27 27) u91 91),Z2073,Z2073⟩,⟨(R u57 Z2927 57),Z6350,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,Z4306,Z7525,Z541⟩,⟨Z1453,(R Z5079 u86 86),Z1453,Z1453⟩,⟨Z2293,Z5557,Z2293,Z2293⟩,⟨(R Z3103 u128 128),(R (R Z6747 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u47 Z721 47),Z4485,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u47 Z721 47)⟩,⟨Z1729,(R Z5184 u86 86),Z1729,Z1729⟩,⟨Z2646,Z5738,Z2646,Z2646⟩,⟨Z3538,Z6910,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),Z4681,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1972,(R Z5377 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z6052,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z333,(R (R Z4149 u86 86) u106 106),(R (R (R Z7394 u46 46) u64 64) u128 128),Z333⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨Z2138,(R (R Z5477 u27 27) u91 91),Z2138,Z2138⟩,⟨(R u121 Z2943 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4340 u27 27) u91 91) u109 109),(R Z7601 u46 46),(R u68 Z580 68)⟩,⟨Z1497,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1497,Z1497⟩,⟨(R u63 (R u47 Z2409 47) 63),Z5656,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3209,(R (R Z6789 u46 46) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z783 u32 32),Z4528,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1791,(R (R Z5220 u27 27) u91 91),Z1791,Z1791⟩,⟨Z2679,(R Z5772 u106 106),Z2679,Z2679⟩,⟨Z3593,(R (R Z6958 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,Z7152,(R u68 Z162 68)⟩,⟨Z1135,(R (R Z4913 u86 86) u109 109),Z1135,Z1135⟩,⟨Z2022,Z5401,Z2022,Z2022⟩,⟨(R u117 Z2836 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4212,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u68 Z373 68)⟩,⟨Z1325,(R Z5019 u106 106),Z1325,Z1325⟩,⟨Z2223,(R (R Z5496 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u121 Z2976 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4376,(R (R Z7677 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨Z1533,(R Z5134 u86 86),Z1533,Z1533⟩,⟨Z2491,(R Z5684 u109 109),Z2491,Z2491⟩,⟨Z3385,(R Z6835 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z899,(R Z4569 u106 106),Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z5277 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z5800,Z2706,Z2706⟩,⟨Z3665,Z7009,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R Z7070 u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4621 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R (R Z5321 u27 27) u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),Z5855,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3962,(R (R Z7247 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1181,Z4946,Z1181,Z1181⟩,⟨Z2059,(R (R Z5443 u27 27) u91 91),Z2059,Z2059⟩,⟨(R Z2907 u128 128),(R Z6298 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4284 u109 109),(R (R (R Z7482 u64 64) u80 80) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5057 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2268,Z5538,Z2268,Z2268⟩,⟨(R Z3074 u64 64),Z6732,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),Z4409,(R (R Z7758 u64 64) u128 128),(R u47 Z709 47)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5165 u86 86) u109 109),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2606,Z5719,Z2606,Z2606⟩,⟨Z3475,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4650,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1950 u46 46),Z5356,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2754 53),Z6002,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z303,(R Z4126 u86 86),Z7321,Z303⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨Z2079,(R (R Z5462 u27 27) u91 91),Z2079,Z2079⟩,⟨(R u121 Z2931 121),Z6394,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R (R Z4316 u27 27) u91 91),(R (R Z7538 u64 64) u128 128),Z546⟩,⟨(R Z1470 u61 61),(R Z5084 u86 86),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2388,(R Z5563 u109 109),Z2388,Z2388⟩,⟨Z3158,(R Z6764 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u47 Z725 47),Z4490,(R Z7823 u46 46),(R u47 Z725 47)⟩,⟨Z1744,Z5199,Z1744,Z1744⟩,⟨Z2660,(R Z5755 u106 106),Z2660,Z2660⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3829,(R Z7133 u46 46),(R u4 Z144 4)⟩,⟨Z1088,Z4688,Z1088,Z1088⟩,⟨Z1976,(R Z5382 u109 109),Z1976,Z1976⟩,⟨Z2806,(R (R Z6100 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4160 u86 86) u109 109),(R Z7401 u80 80),(R u4 Z340 4)⟩,⟨Z1299,(R Z5004 u109 109),Z1299,Z1299⟩,⟨(R Z2158 u46 46),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2947 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4344 u27 27) u91 91),(R (R Z7626 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1505,(R Z5106 u86 86),Z1505,Z1505⟩,⟨(R u47 Z2414 47),(R (R Z5664 u106 106) u109 109),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4543,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5227 u109 109),Z1803,Z1803⟩,⟨Z2690,(R Z5777 u106 106),Z2690,Z2690⟩,⟨Z3613,(R Z6967 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1153,(R Z4918 u86 86),Z1153,Z1153⟩,⟨(R Z2027 u111 111),Z5406,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2857 u127 127),Z6188,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u1 Z389 1)⟩,⟨Z1329,Z5025,Z1329,Z1329⟩,⟨Z2235,(R (R Z5501 u27 27) u91 91),Z2235,Z2235⟩,⟨(R Z2998 u106 106),(R (R Z6672 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4381 u106 106),Z7691,(R u14 Z655 14)⟩,⟨(R u63 Z1568 63),(R (R Z5140 u86 86) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z5689,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3417,(R Z6844 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z914,(R Z4577 u106 106),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z5285 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2713,(R Z5819 u109 109),Z2713,Z2713⟩,⟨Z3675,(R (R Z7021 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4627 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5328,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z5866,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4064 u27 27) u91 91),(R (R Z7264 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1192,(R (R Z4952 u27 27) u91 91),Z1192,Z1192⟩,⟨Z2064,(R (R Z5447 u27 27) u91 91),Z2064,Z2064⟩,⟨(R u57 Z2914 57),(R Z6314 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,Z4290,Z7499,Z493⟩,⟨Z1436,(R (R Z5065 u86 86) u109 109),Z1436,Z1436⟩,⟨Z2276,(R Z5544 u106 106),Z2276,Z2276⟩,⟨Z3087,Z6736,Z3087,Z3087⟩⟩,⟨⟨Z713,Z4416,(R (R Z7790 u64 64) u128 128),Z713⟩,⟨(R u65 Z1689 65),(R (R Z5169 u86 86) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z5723,Z2610,Z2610⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R Z7103 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4665,Z1023,Z1023⟩,⟨Z1961,(R Z5365 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R (R Z6025 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z316,(R (R (R Z4131 u27 27) u86 86) u91 91),Z7354,Z316⟩,⟨(R u57 Z1253 57),Z4975,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z6422,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1474,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1474,Z1474⟩,⟨(R (R Z2398 u78 78) u109 109),Z5572,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6775 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z752 u80 80),Z4506,(R (R Z7836 u64 64) u128 128),(R Z752 u80 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R (R Z5763 u106 106) u109 109),Z2665,Z2665⟩,⟨Z3569,(R Z6935 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3833,Z7138,(R u4 Z149 4)⟩,⟨Z1098,(R Z4904 u86 86),Z1098,Z1098⟩,⟨Z1984,(R Z5390 u109 109),Z1984,Z1984⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6126,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4169 u86 86),(R Z7413 u80 80),(R u4 Z347 4)⟩,⟨Z1310,Z5009,Z1310,Z1310⟩,⟨Z2189,(R (R (R Z5486 u27 27) u91 91) u109 109),Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4352 u27 27) u91 91),(R (R Z7651 u64 64) u128 128),(R u14 Z603 14)⟩,⟨Z1509,(R Z5111 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z5670 u106 106),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3341,(R Z6814 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z4556 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5250 u109 109),Z1814,Z1814⟩,⟨Z2697,(R Z5786 u106 106),Z2697,Z2697⟩,⟨Z3635,(R (R Z6981 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,Z7179,(R u68 Z170 68)⟩,⟨Z1160,Z4925,Z1160,Z1160⟩,⟨Z2032,Z5413,Z2032,Z2032⟩,⟨Z2878,Z6214,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4257,(R Z7451 u80 80),(R u65 Z421 65)⟩,⟨Z1335,(R Z5031 u109 109),Z1335,Z1335⟩,⟨Z2239,Z5521,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z6688 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4389 u109 109),Z7712,(R u14 Z663 14)⟩,⟨(R u96 Z1582 96),(R (R Z5148 u86 86) u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5694,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,Z6849,Z3427,Z3427⟩⟩,⟨⟨Z924,(R Z4590 u109 109),Z924,Z924⟩,⟨(R u68 Z1853 68),(R Z5289 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2717,(R Z5824 u109 109),Z2717,Z2717⟩,⟨Z3694,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z7049 u46 46),(R u1 Z7 1)⟩,⟨Z956,Z4599,Z956,Z956⟩,⟨(R u68 Z1862 68),(R (R Z5313 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R Z5830 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z175,Z3882,(R Z7193 u80 80),Z175⟩,⟨Z1169,Z4938,Z1169,Z1169⟩,⟨Z2046,(R (R (R Z5423 u27 27) u91 91) u109 109),Z2046,Z2046⟩,⟨Z2892,Z6253,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),Z4268,(R Z7456 u80 80),(R u65 Z430 65)⟩,⟨Z1340,Z5038,Z1340,Z1340⟩,⟨Z2245,Z5528,Z2245,Z2245⟩,⟨(R u121 Z3028 121),(R Z6716 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4397,Z7735,(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1634 96),(R (R Z5154 u86 86) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2576,(R Z5708 u106 106),Z2576,Z2576⟩,⟨Z3454,(R (R Z6855 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7084,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4634 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z5966,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z258,(R Z4090 u109 109),(R Z7297 u80 80),Z258⟩,⟨Z1215,(R (R (R Z4958 u27 27) u91 91) u109 109),Z1215,Z1215⟩,⟨Z2070,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2070,Z2070⟩,⟨(R u57 Z2921 57),(R Z6342 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z526,Z4301,Z7516,Z526⟩,⟨Z1448,(R Z5076 u86 86),Z1448,Z1448⟩,⟨(R Z2290 u106 106),Z5553,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3099 u128 128),Z6743,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4476 u106 106),(R (R Z7802 u64 64) u128 128),(R u47 Z718 47)⟩,⟨Z1706,(R Z5179 u86 86),Z1706,Z1706⟩,⟨Z2635,(R Z5730 u109 109),Z2635,Z2635⟩,⟨Z3531,Z6904,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,Z7122,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4676,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,(R (R Z5374 u106 106) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6038,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z329,(R Z4141 u86 86),Z7377,Z329⟩,⟨(R u121 Z1279 121),Z4993,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R (R Z5474 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4337 u27 27) u91 91) u109 109),Z7588,(R u4 Z564 4)⟩,⟨Z1487,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1487,Z1487⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5653 u106 106),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨(R Z3206 u128 128),(R Z6785 u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4522 u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z757 u111 111)⟩,⟨Z1788,(R (R Z5217 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2673,(R Z5769 u106 106),Z2673,Z2673⟩,⟨Z3586,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3854,(R (R Z7144 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1130,(R Z4910 u86 86),Z1130,Z1130⟩,⟨Z2010,(R Z5395 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R Z6153 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4190,(R Z7424 u80 80),(R u68 Z366 68)⟩,⟨Z1317,(R Z5015 u106 106),Z1317,Z1317⟩,⟨Z2213,(R (R Z5492 u27 27) u91 91),Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4364 u27 27) u91 91),Z7667,(R Z646 u78 78)⟩,⟨(R u14 Z1520 14),(R (R Z5130 u86 86) u109 109),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u47 Z2463 47),(R Z5681 u109 109),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3357,(R (R Z6828 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z4566 u106 106),Z882,Z882⟩,⟨(R u4 Z1825 4),(R Z5268 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,(R Z5794 u109 109),Z2703,Z2703⟩,⟨Z3645,(R (R Z7000 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R Z7064 u46 46),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),Z4611,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5318 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z5843,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3915 u27 27) u91 91),Z7220,(R u65 Z202 65)⟩,⟨Z1178,Z4943,Z1178,Z1178⟩,⟨Z2056,(R (R Z5427 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2901,(R Z6278 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z459 14),(R Z4275 u106 106),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u14 Z459 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5044,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2258,Z5533,Z2258,Z2258⟩,⟨Z3062,Z6726,Z3062,Z3062⟩⟩,⟨⟨Z706,Z4405,Z7746,Z706⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5161 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2585,(R Z5715 u106 106),Z2585,Z2585⟩,⟨Z3471,(R (R Z6868 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7089,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4642 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1946 u46 46),Z5352,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2751 117),Z5989,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4116,Z7309,(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R (R Z4962 u27 27) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2076,(R (R Z5458 u27 27) u91 91),Z2076,Z2076⟩,⟨(R u57 Z2928 57),Z6364,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4308,(R (R Z7530 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1458,(R (R Z5080 u86 86) u109 109),Z1458,Z1458⟩,⟨(R Z2294 u106 106),(R Z5559 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3104 u128 128),(R Z6749 u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z722,Z4486,(R (R Z7817 u64 64) u128 128),Z722⟩,⟨Z1734,(R Z5190 u86 86),Z1734,Z1734⟩,⟨Z2649,Z5739,Z2649,Z2649⟩,⟨Z3540,(R Z6913 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,Z7128,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z4682,Z1079,Z1079⟩,⟨Z1973,(R Z5378 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6074,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,(R (R Z4150 u86 86) u106 106),(R (R Z7397 u64 64) u128 128),Z334⟩,⟨Z1290,Z4999,Z1290,Z1290⟩,⟨Z2145,(R (R Z5478 u27 27) u91 91),Z2145,Z2145⟩,⟨(R u121 Z2944 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4341 u27 27) u91 91),Z7603,(R u68 Z581 68)⟩,⟨Z1498,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1498,Z1498⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5659,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z6791 u80 80),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u1 Z814 1),Z4529,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z5224,Z1796,Z1796⟩,⟨Z2680,(R Z5774 u106 106),Z2680,Z2680⟩,⟨Z3594,Z6962,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R (R Z7157 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1137,(R Z4914 u86 86),Z1137,Z1137⟩,⟨(R Z2024 u111 111),Z5403,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2844 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4214 u106 106),(R Z7434 u80 80),(R u68 Z379 68)⟩,⟨Z1326,(R Z5021 u109 109),Z1326,Z1326⟩,⟨Z2224,(R (R Z5497 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4377,(R (R Z7681 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1539 96),(R Z5135 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z5685 u109 109),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3386,(R (R Z6838 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z905,(R Z4570 u106 106),Z905,Z905⟩,⟨(R u4 Z1833 4),Z5281,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z5808,Z2707,Z2707⟩,⟨Z3668,Z7010,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7071 u80 80),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4622 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),(R (R Z5322 u27 27) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z5858,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4052 u86 86),Z7248,(R u65 Z212 65)⟩,⟨Z1182,Z4948,Z1182,Z1182⟩,⟨Z2060,(R (R (R Z5444 u27 27) u91 91) u106 106),Z2060,Z2060⟩,⟨(R Z2909 u128 128),(R Z6302 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4285,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R Z490 u106 106)⟩,⟨(R u96 Z1432 96),(R (R (R Z5058 u27 27) u86 86) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2273,Z5540,Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R Z6733 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z710,Z4410,(R (R Z7762 u64 64) u128 128),Z710⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z5166 u86 86) u109 109),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2607,Z5720,Z2607,Z2607⟩,⟨Z3489,(R (R Z6883 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,Z7096,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4651,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,Z5357,Z1952,Z1952⟩,⟨(R u53 Z2755 53),Z6006,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,(R Z4128 u86 86),(R (R Z7342 u64 64) u128 128),Z304⟩,⟨(R u57 Z1242 57),(R Z4969 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2080,Z2080⟩,⟨(R u121 Z2932 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4322 u27 27) u91 91),(R (R Z7545 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),(R Z5086 u86 86),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5564 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6769,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z742,Z4497,(R (R Z7826 u64 64) u128 128),Z742⟩,⟨(R Z1760 u106 106),(R (R Z5208 u27 27) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R Z5759 u106 106),Z2661,Z2661⟩,⟨Z3563,(R Z6928 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,Z7135,(R u4 Z145 4)⟩,⟨Z1090,Z4701,Z1090,Z1090⟩,⟨Z1977,Z5383,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6106,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4161 u86 86),(R Z7402 u80 80),(R u4 Z341 4)⟩,⟨Z1300,Z5005,Z1300,Z1300⟩,⟨(R Z2159 u46 46),(R (R (R Z5483 u27 27) u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),(R Z6554 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4346 u27 27) u91 91),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z595 u80 80)⟩,⟨(R u14 Z1506 14),(R (R Z5107 u86 86) u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z5665 u106 106),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3331,(R Z6802 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5231,Z1805,Z1805⟩,⟨Z2692,(R Z5779 u106 106),Z2692,Z2692⟩,⟨Z3620,(R (R Z6970 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R (R Z7172 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1155,(R Z4919 u86 86),Z1155,Z1155⟩,⟨(R Z2028 u111 111),Z5408,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2859,Z6190,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R Z7444 u80 80),(R u1 Z398 1)⟩,⟨Z1330,Z5026,Z1330,Z1330⟩,⟨(R Z2236 u111 111),(R (R Z5503 u27 27) u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2999,(R Z6674 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z657 14),(R Z4382 u106 106),Z7695,(R u14 Z657 14)⟩,⟨(R u63 Z1569 63),(R Z5141 u86 86),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5690,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3420,Z6846,Z3420,Z3420⟩⟩,⟨⟨(R Z915 u86 86),(R Z4578 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5286 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2714,(R Z5820 u109 109),Z2714,Z2714⟩,⟨Z3677,(R Z7023 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7077 u80 80),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4628 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5329,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z5869,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4080,(R Z7274 u46 46),(R u65 Z219 65)⟩,⟨Z1198,(R (R Z4954 u27 27) u91 91),Z1198,Z1198⟩,⟨Z2065,(R (R Z5448 u27 27) u91 91),Z2065,Z2065⟩,⟨(R u57 Z2916 57),(R Z6322 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4291,(R (R Z7500 u64 64) u128 128),(R Z514 u27 27)⟩,⟨(R u96 Z1438 96),(R Z5069 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,(R Z5547 u106 106),Z2278,Z2278⟩,⟨Z3092,Z6737,Z3092,Z3092⟩⟩,⟨⟨(R u47 Z714 47),Z4469,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u47 Z714 47)⟩,⟨(R u65 Z1692 65),(R (R Z5170 u86 86) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z5725 u109 109),Z2611,Z2611⟩,⟨Z3503,(R Z6897 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4666,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z5366,Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,(R (R (R Z4132 u27 27) u86 86) u91 91),(R Z7358 u46 46),Z317⟩,⟨(R u57 Z1254 57),Z4976,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2086 57),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z6424,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4332 u27 27) u91 91) u106 106),(R (R Z7566 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1475,(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),Z1475,Z1475⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5573,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6778 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4513 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1764 u106 106),(R (R Z5213 u27 27) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R (R Z5764 u106 106) u109 109),Z2666,Z2666⟩,⟨Z3570,(R Z6937 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3835,Z7139,(R u4 Z150 4)⟩,⟨Z1100,(R Z4905 u86 86),Z1100,Z1100⟩,⟨(R u47 Z1986 47),(R Z5391 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2818 53),Z6130,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4177 u86 86),(R Z7414 u80 80),(R u4 Z351 4)⟩,⟨Z1311,Z5010,Z1311,Z1311⟩,⟨(R u47 Z2194 47),(R (R Z5488 u27 27) u91 91),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2952 57),(R (R Z6600 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4354 u27 27) u91 91),(R Z7656 u46 46),(R u14 Z609 14)⟩,⟨(R u14 Z1510 14),(R Z5112 u86 86),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u63 (R u47 Z2421 47) 63),Z5675,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4557 u106 106) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5256,Z1815,Z1815⟩,⟨Z2698,(R Z5789 u109 109),Z2698,Z2698⟩,⟨Z3637,Z6985,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R Z7184 u46 46),(R u68 Z171 68)⟩,⟨Z1161,(R Z4929 u109 109),Z1161,Z1161⟩,⟨Z2033,(R (R Z5419 u27 27) u91 91),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R Z6218 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4258,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u65 Z422 65)⟩,⟨Z1336,(R Z5032 u109 109),Z1336,Z1336⟩,⟨(R Z2240 u111 111),Z5523,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4390 u109 109),(R (R Z7722 u64 64) u128 128),(R u14 Z664 14)⟩,⟨(R u96 Z1587 96),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5695,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,Z6850,Z3428,Z3428⟩⟩,⟨⟨(R Z938 u27 27),(R Z4592 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R Z5290 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2718,(R Z5825 u109 109),Z2718,Z2718⟩,⟨Z3696,(R (R Z7036 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R (R Z7052 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z964 u91 91),Z4600,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5315 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),Z5838,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3883,(R Z7197 u80 80),(R u1 Z176 1)⟩,⟨Z1174,Z4940,Z1174,Z1174⟩,⟨Z2047,(R (R Z5424 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2895,Z6254,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),Z4270,(R (R Z7457 u46 46) u80 80),(R u65 Z431 65)⟩,⟨Z1394,Z5040,Z1394,Z1394⟩,⟨Z2248,Z5529,Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z6717,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4398,Z7736,(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 Z1637 96),(R (R Z5155 u86 86) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2581,(R (R Z5709 u106 106) u109 109),Z2581,Z2581⟩,⟨Z3456,Z6857,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7085,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4637 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,Z5334,Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z5970 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4092 u109 109),(R Z7298 u80 80),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R (R Z4959 u27 27) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2071,(R (R Z5455 u27 27) u91 91),Z2071,Z2071⟩,⟨(R u57 Z2922 57),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,Z4302,(R (R Z7521 u64 64) u128 128),Z532⟩,⟨Z1449,(R Z5077 u86 86),Z1449,Z1449⟩,⟨(R Z2291 u106 106),Z5555,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3100 u128 128),(R Z6744 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z719,(R Z4481 u109 109),(R Z7804 u46 46),Z719⟩,⟨Z1712,(R Z5181 u86 86),Z1712,Z1712⟩,⟨Z2639,Z5732,Z2639,Z2639⟩,⟨Z3533,Z6906,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,Z7123,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4677,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R Z5375 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2780 117),(R Z6042 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z330,(R Z4142 u86 86),(R (R Z7387 u64 64) u128 128),Z330⟩,⟨(R u121 Z1280 121),(R Z4994 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R Z5475 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6468,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R Z7596 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1495,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1495,Z1495⟩,⟨(R u47 Z2405 47),Z5654,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3207 u128 128),(R Z6787 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4524 u109 109),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1789,(R (R Z5218 u27 27) u91 91),Z1789,Z1789⟩,⟨Z2677,(R Z5770 u106 106),Z2677,Z2677⟩,⟨Z3589,Z6949,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,(R Z7148 u46 46),(R u68 Z160 68)⟩,⟨Z1131,(R (R Z4911 u86 86) u106 106),Z1131,Z1131⟩,⟨Z2013,Z5397,Z2013,Z2013⟩,⟨(R u117 Z2833 117),(R Z6154 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4194 u27 27) u91 91),(R Z7428 u80 80),(R u68 Z367 68)⟩,⟨Z1319,(R Z5017 u106 106),Z1319,Z1319⟩,⟨Z2217,(R (R Z5494 u27 27) u91 91),Z2217,Z2217⟩,⟨(R u121 Z2973 121),Z6634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4373,(R (R Z7672 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1527 96),(R Z5131 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,(R Z5682 u109 109),Z2472,Z2472⟩,⟨Z3359,Z6829,Z3359,Z3359⟩⟩,⟨⟨Z885,(R Z4567 u106 106),Z885,Z885⟩,⟨(R u4 Z1827 4),(R Z5270 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z5797,Z2704,Z2704⟩,⟨Z3647,(R Z7005 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R (R Z7067 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z4612,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z5848,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3930,(R (R Z7226 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1179,(R Z4944 u109 109),Z1179,Z1179⟩,⟨Z2057,(R (R Z5428 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2904,(R (R Z6290 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z464,(R Z4281 u109 109),(R (R (R Z7473 u64 64) u80 80) u128 128),Z464⟩,⟨(R (R Z1419 u27 27) u32 32),Z5048,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2264,(R Z5534 u109 109),Z2264,Z2264⟩,⟨Z3072,(R Z6727 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z707,Z4406,(R (R Z7747 u64 64) u128 128),Z707⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5162 u86 86),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2600,(R Z5717 u109 109),Z2600,Z2600⟩,⟨Z3472,(R (R Z6873 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R Z7091 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4644 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5354,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2752 117),Z5990,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,(R Z4122 u86 86),Z7310,Z281⟩,⟨(R u96 Z1228 96),(R (R Z4963 u27 27) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2077,(R (R Z5460 u27 27) u91 91),Z2077,Z2077⟩,⟨(R (R u57 Z2929 57) u61 61),Z6368,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4313 u27 27) u91 91),Z7531,(R Z544 u91 91)⟩,⟨Z1459,(R Z5081 u86 86),Z1459,Z1459⟩,⟨(R u47 Z2310 47),(R Z5560 u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 Z723 47),Z4488,(R Z7819 u46 46),(R u47 Z723 47)⟩,⟨Z1735,(R (R Z5193 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2658,(R (R Z5753 u106 106) u109 109),Z2658,Z2658⟩,⟨Z3545,(R (R Z6916 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,Z7129,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4683,Z1082,Z1082⟩,⟨Z1974,(R Z5379 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6076,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4157 u86 86) u109 109),(R Z7399 u80 80),(R u4 Z335 4)⟩,⟨Z1291,(R Z5002 u106 106),Z1291,Z1291⟩,⟨Z2151,(R (R Z5479 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z6514,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4342 u27 27) u91 91),(R (R Z7604 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1499,(R Z5104 u86 86),Z1499,Z1499⟩,⟨(R u47 Z2412 47),Z5660,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u1 Z817 1),Z4532,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,(R Z5225 u106 106),Z1799,Z1799⟩,⟨Z2681,(R Z5775 u106 106),Z2681,Z2681⟩,⟨Z3595,Z6964,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R (R Z7162 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1146,(R Z4915 u86 86),Z1146,Z1146⟩,⟨(R Z2025 u111 111),Z5404,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2845 117),(R Z6174 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4220,(R Z7439 u80 80),(R Z384 u80 80)⟩,⟨Z1327,Z5022,Z1327,Z1327⟩,⟨Z2225,(R (R Z5499 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6666,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4378,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u14 Z653 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5138 u86 86) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5687,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3388,Z6839,Z3388,Z3388⟩⟩,⟨⟨(R Z911 u86 86),(R Z4572 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z5282,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2709,Z5814,Z2709,Z2709⟩,⟨Z3671,(R (R Z7015 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7072 u80 80),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4624 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1893,(R (R Z5323 u27 27) u91 91),Z1893,Z1893⟩,⟨(R u117 Z2739 117),Z5860,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4056,(R (R Z7256 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1186,Z4949,Z1186,Z1186⟩,⟨Z2061,(R (R Z5445 u27 27) u91 91),Z2061,Z2061⟩,⟨(R Z2910 u128 128),(R Z6306 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4286,(R (R (R Z7488 u64 64) u80 80) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R Z5061 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2274,(R Z5542 u106 106),Z2274,Z2274⟩,⟨Z3076,Z6734,Z3076,Z3076⟩⟩,⟨⟨Z711,Z4412,(R (R (R Z7765 u46 46) u64 64) u128 128),Z711⟩,⟨Z1659,(R (R Z5167 u86 86) u109 109),Z1659,Z1659⟩,⟨Z2608,Z5721,Z2608,Z2608⟩,⟨Z3496,Z6885,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,Z7097,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4652,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z5359,Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z6014 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z306,(R (R (R Z4129 u27 27) u86 86) u91 91),(R (R Z7352 u64 64) u128 128),Z306⟩,⟨(R u57 Z1244 57),(R Z4971 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),Z2081,Z2081⟩,⟨(R u121 Z2933 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4326 u27 27) u91 91),(R (R Z7551 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),(R (R (R Z5088 u27 27) u86 86) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5566,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6770,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z743,Z4501,(R (R (R Z7829 u46 46) u64 64) u128 128),Z743⟩,⟨Z1761,(R (R Z5210 u27 27) u91 91),Z1761,Z1761⟩,⟨Z2662,(R (R Z5761 u106 106) u109 109),Z2662,Z2662⟩,⟨Z3566,(R (R Z6931 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3831,(R (R Z7136 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨(R u47 Z1979 47),Z5384,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6110 u80 80),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4165 u86 86),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u4 Z345 4)⟩,⟨Z1302,Z5006,Z1302,Z1302⟩,⟨(R Z2161 u46 46),(R (R (R Z5484 u27 27) u91 91) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),(R (R Z6565 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,(R (R Z4348 u27 27) u91 91),(R (R Z7642 u64 64) u128 128),Z599⟩,⟨Z1507,(R Z5108 u86 86),Z1507,Z1507⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z5666 u106 106),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3333,(R (R Z6805 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),Z4548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5233,Z1808,Z1808⟩,⟨Z2693,(R Z5780 u106 106),Z2693,Z2693⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R Z7173 u80 80),(R u68 Z168 68)⟩,⟨Z1156,Z4921,Z1156,Z1156⟩,⟨(R Z2029 u111 111),Z5409,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2865,Z6206,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4253 u27 27) u91 91),(R Z7445 u80 80),(R u65 Z415 65)⟩,⟨Z1331,(R Z5029 u109 109),Z1331,Z1331⟩,⟨(R Z2237 u111 111),(R (R Z5504 u27 27) u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6682,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4384 u106 106),(R (R Z7696 u64 64) u128 128),(R u14 Z658 14)⟩,⟨(R u63 Z1573 63),(R Z5142 u86 86),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5691,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R (R Z6847 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z916 u86 86),(R Z4579 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),(R Z5287 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,(R Z5821 u109 109),Z2715,Z2715⟩,⟨Z3691,(R (R Z7026 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R (R Z7078 u46 46) u80 80),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4629 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z5330 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z5954,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z228,(R Z4081 u106 106),(R (R Z7282 u64 64) u128 128),Z228⟩,⟨(R Z1207 u32 32),(R (R Z4955 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2066,(R (R Z5450 u27 27) u91 91),Z2066,Z2066⟩,⟨(R u57 Z2917 57),(R Z6326 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z515,Z4292,Z7503,Z515⟩,⟨(R u96 Z1439 96),(R Z5070 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,(R Z5548 u106 106),Z2285,Z2285⟩,⟨Z3093,Z6738,Z3093,Z3093⟩⟩,⟨⟨(R u47 Z715 47),Z4470,(R (R Z7796 u64 64) u128 128),(R u47 Z715 47)⟩,⟨(R u65 Z1694 65),(R Z5174 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z5726 u109 109),Z2613,Z2613⟩,⟨Z3505,(R (R Z6900 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,Z7108,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4668,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1964,Z5369,Z1964,Z1964⟩,⟨(R u53 Z2760 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z322,(R Z4133 u86 86),(R (R Z7361 u64 64) u128 128),Z322⟩,⟨(R u121 Z1268 121),Z4977,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4333 u27 27) u91 91),(R Z7574 u46 46),(R u4 Z560 4)⟩,⟨Z1476,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),Z5574,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3203,(R Z6781 u80 80),Z3203,Z3203⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4517,(R (R Z7842 u64 64) u128 128),(R (R Z754 u80 80) u111 111)⟩,⟨Z1765,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1765,Z1765⟩,⟨Z2667,(R (R Z5765 u106 106) u109 109),Z2667,Z2667⟩,⟨Z3581,(R Z6940 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3837,Z7140,(R u4 Z156 4)⟩,⟨Z1101,(R (R (R Z4906 u27 27) u86 86) u91 91),Z1101,Z1101⟩,⟨(R u47 Z1995 47),(R Z5392 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2819 53),Z6134,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4178 u86 86),(R (R Z7419 u46 46) u80 80),(R u4 Z352 4)⟩,⟨Z1313,(R Z5012 u106 106),Z1313,Z1313⟩,⟨(R u47 Z2196 47),(R (R Z5489 u27 27) u91 91),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2953 57),Z6606,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z625,(R (R Z4358 u27 27) u91 91),(R (R Z7659 u64 64) u128 128),Z625⟩,⟨(R u14 Z1517 14),(R Z5113 u86 86),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2454,Z5677,Z2454,Z2454⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨Z859,(R (R Z4558 u106 106) u109 109),Z859,Z859⟩,⟨Z1816,(R Z5260 u109 109),Z1816,Z1816⟩,⟨Z2699,(R Z5790 u109 109),Z2699,Z2699⟩,⟨Z3639,Z6986,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R (R Z7187 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1163,Z4933,Z1163,Z1163⟩,⟨Z2038,(R (R Z5420 u27 27) u91 91),Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R (R Z6232 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4260,(R Z7453 u80 80),(R u65 Z424 65)⟩,⟨Z1337,(R Z5033 u109 109),Z1337,Z1337⟩,⟨(R Z2241 u111 111),(R Z5524 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4392 u109 109),(R (R Z7726 u64 64) u128 128),(R u14 Z666 14)⟩,⟨Z1593,(R (R Z5150 u86 86) u106 106),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5698,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,Z6851,Z3430,Z3430⟩⟩,⟨⟨Z940,Z4594,Z940,Z940⟩,⟨(R u68 Z1857 68),Z5296,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z5826 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3707,(R Z7038 u80 80),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31134 ok31134)
