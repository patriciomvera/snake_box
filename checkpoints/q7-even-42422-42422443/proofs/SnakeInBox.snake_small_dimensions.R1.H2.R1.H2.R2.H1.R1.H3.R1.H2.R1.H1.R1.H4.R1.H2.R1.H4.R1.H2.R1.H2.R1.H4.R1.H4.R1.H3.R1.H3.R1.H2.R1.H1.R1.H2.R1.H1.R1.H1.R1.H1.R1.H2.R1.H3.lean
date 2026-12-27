import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33892 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 9298077847537477845046) (lf 127005338427555) (lf 127005338427555)) (node (lf 1459208065542299714) (lf 7231844335302459260950) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2056363) (lf 140750105591868) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 100063611633671) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 15436021862) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 8560081968405024210970) (lf 13624729743) (lf 13624729743)) (lf 16980549813)) (node (node (lf 1237015) (lf 12215107638) (lf 1237015) (lf 1237015)) (node (lf 33538930286643) (lf 140749837197368) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 882793494069411872) (lf 66526963769431) (lf 66526963769431)) (lf 17249059068)) (node (node (lf 103364831690892) (lf 8264979110216524578862) (lf 103364831690892) (lf 103364831690892)) (node (lf 1531963) (lf 140746884366348) (lf 1531963) (lf 1531963)) (node (lf 140752589553824) (lf 140748629196838) (lf 140752589553824) (lf 140752589553824)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 138550948364346) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 8560036930209727168534) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 1153035866970128452) (lf 1957999) (lf 1957999))) (node (node (lf 1215997189164187654) (lf 15033171975) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 91277957943850287122169870) (lf 1135019264605880396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 6936714450018637217824) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 1253401) (lf 1008918477321011276) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925860) (lf 6493929530858903093260) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52233044189211) (lf 1153040262600785952) (lf 52233044189211) (lf 52233044189211)) (lf 3326217)) (node (node (lf 855771900802187406) (lf 9371909855430677545006) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224227823600260169882) (lf 7674566188674247294990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134156257886372) (lf 855780692398161968) (lf 134156257886372) (lf 134156257886372)) (lf 3277117))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 126457528238156) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 7674701301061115166742) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 114355518275664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 981896877879017548) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1008926170815397978) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 8560036935707285307424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089211)) (node (node (lf 14564139161) (lf 1144040759793533030) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 7010555458514021908492) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605901) (lf 8560145024297365651492) (lf 68725718605901) (lf 68725718605901)) (lf 3326229)) (node (node (lf 1335331) (lf 12080513076) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 8560117990604973473806) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1108013067185733798) (lf 96763332231216) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211601))) (node (node (node (lf 1384593) (lf 11677319175) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 14362214486) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1153049058022850582) (lf 114912724082829) (lf 114912724082829)) (lf 2023669)) (node (node (lf 7674638256168252850316) (lf 1035947770123173978) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 828750299010629664) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 7674674284960909033504) (lf 52232641372183) (lf 52232641372183)) (lf 2089087)) (node (node (lf 12550627467) (lf 119858310889516) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 1153025967607234572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 8560118003799113007142) (lf 53332690018337) (lf 53332690018337)) (lf 3195173)) (node (node (lf 11342749859) (lf 1144013269855240244) (lf 11342749859) (lf 11342749859)) (node (lf 860289795624386718) (lf 140747018567694) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 892971) (lf 1153040264211398712) (lf 892971) (lf 892971)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 8486511180285328752694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931139) (lf 720658409925640214) (lf 13758931139) (lf 13758931139)) (node (lf 8389533805) (lf 936853182406590526) (lf 8389533805) (lf 8389533805))) (node (node (lf 1207006484530069517) (lf 12483354682) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8707709976289488486564) (lf 16912449648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 1153024869035114522) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2023543)) (node (node (lf 100615985504407) (lf 13691502668) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074917) (lf 140754334384208) (lf 4094074917) (lf 4094074917)) (node (lf 12691900407449987383320) (lf 7674737335355692335136) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17249042656)) (node (node (lf 88521357615247) (lf 119858445107246) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 6493929531958414721038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811075) (lf 7305739412282139934768) (lf 811075) (lf 811075)) (lf 3408183))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 116560715776058) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 7969786155846221561878) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 936857580318883910) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671497359) (lf 1089648) (lf 10671497359) (lf 10671497359)) (node (lf 105015240155303) (lf 119860995424346) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 7674584212968361459744) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 5972893719) (lf 14228373616) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 6493947545257412608012) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357961290) (lf 1044923081460269088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260685)) (node (node (lf 158331889188880) (lf 1008901981559586862) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570860077) (lf 8560027918612425900046) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798886) (lf 882802290162434096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 139651667968076) (lf 11611234467) (lf 11611234467)) (node (lf 1794251) (lf 8560181045397803286550) (lf 1794251) (lf 1794251)) (node (lf 13577312605488242360368) (lf 140751447769168) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 14228168816) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688721) (lf 9298194964217533874272) (lf 62125695688721) (lf 62125695688721)) (node (lf 118761551708356) (lf 7010555469509138186272) (lf 118761551708356) (lf 118761551708356)) (lf 68727329366109)) (node (node (lf 50031738707979) (lf 98967589650476) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802102669463) (lf 7969786150348663422988) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 936838888621211684) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 12013838499) (lf 8043699249423435006004) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 8560145012202737745934) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 846777891189915704) (lf 62129454243881) (lf 62129454243881)) (lf 3178841))) (node (node (node (lf 1006739467) (lf 12080685108) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 123159932829786) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 7305631313796454940698) (lf 130306155323533) (lf 130306155323533)) (lf 2023635)) (node (node (lf 1812127763) (lf 119855828107354) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 1130531060557086752) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 8560118000500578123808) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544365527102)) (node (node (lf 120407194820755) (lf 11543707692) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119897) (lf 1153030365653811212) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555735073) (lf 7674701309857208188966) (lf 53332555735073) (lf 53332555735073)) (lf 3162407)) (node (node (lf 12148088997) (lf 837769594302578742) (lf 12148088997) (lf 12148088997)) (node (lf 1144019320927797406) (lf 6051225692985136201750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 811083) (lf 1044936275599802424) (lf 811083) (lf 811083)) (lf 3342687)))) (node (node (node (node (lf 9518817198302440800262) (lf 3482023) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1384489) (lf 112162668904506) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 6789140491931134230550) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 104459913625662) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611021453) (lf 1736839) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 8560226083593100328986) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 118208171532435) (lf 15033679968) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995749) (lf 17181925470) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622493337) (lf 7969930276531855818784) (lf 123709622493337) (lf 123709622493337)) (lf 3514795)) (node (node (lf 105014166282383) (lf 11677925422) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 1153003977508569102) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443580613) (lf 828759094768107568) (lf 16443580613) (lf 16443580613)) (lf 3309881))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 8265123232001670463546) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 6936804516513626652694) (lf 5973286981) (lf 5973286981)) (node (lf 1958119) (lf 8560262136579375169606) (lf 1958119) (lf 1958119))) (node (node (lf 11745222795) (lf 1106040) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 1135033564162654310) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698586323) (lf 8560027928508030550048) (lf 14698586323) (lf 14698586323)) (lf 13872496543863466033208)) (node (node (lf 3825475609) (lf 1144031963700510806) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 7969714092754625363980) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 1153012775078117412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 1297089471455625232) (lf 8486322028001467220020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423205656064114732) (lf 1153012773601722382) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 135805324288199) (lf 7969930285327948841008) (lf 135805324288199) (lf 135805324288199)) (lf 3162439))) (node (node (node (lf 9740205152083657228294) (lf 1294343) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 12550791339) (lf 15436775526) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 1153035863883120662) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 140751984623704) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 138552693284988) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526761) (lf 792710508485935116) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154915848388) (lf 7969786161343779700768) (lf 134154915848388) (lf 134154915848388)) (lf 14020088513050138345532)) (node (node (lf 1270064576834265098) (lf 7896026213243641315372) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015642742935) (lf 1153018271025725452) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576312652513886294) (lf 140748494962724) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3195163)) (node (node (lf 801734203301724323) (lf 9298077846437966217268) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 140200551866551) (lf 7969930266636251168782) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282160193960348811304) (lf 8560145035292481929272) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3293529))) (node (node (node (lf 10403029131) (lf 116560313245748) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 138553095848026) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 6493992588950267789338) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1728691)) (node (node (lf 14161207443) (lf 1144040758250029158) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 140754334040102) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 8560136014899087638560) (lf 135804116066455) (lf 135804116066455)) (lf 141304358887615)) (node (node (lf 8043618172539877081226) (lf 8265060173910305767468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107974313) (lf 1153035863212032012) (lf 101717107974313) (lf 101717107974313)) (node (lf 12986944728738600517664) (lf 1153030367398641702) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375405)) (node (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 8559982887014198624278) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 1153029269363392572) (lf 1958125) (lf 1958125)) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 123157785346106) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8560027923010472411158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 1153049060707205182) (lf 1941677) (lf 1941677))) (node (node (lf 1171471) (lf 14630821978) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 8265123241897275113548) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1153049058291286042) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 16912728188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 6493893502061884063756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687640) (lf 1153035864554209312) (lf 123159866687640) (lf 123159866687640)) (lf 3211529)) (node (node (lf 105014031999119) (lf 116559910404142) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 6051252710184853962766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134156258181316) (lf 7674692308155511570480) (lf 134156258181316) (lf 134156258181316)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 14228750412) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1153022669743390742) (lf 7047159881) (lf 7047159881)) (node (lf 1958063) (lf 972891874896052304) (lf 1958063) (lf 1958063))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 1008923971792142422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 7231871362397781671968) (lf 14430134467) (lf 14430134467)) (lf 1040507)) (node (node (lf 12416393367) (lf 1144034162723766362) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 8560027917512914272268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020317460381850) (lf 1153018272636338212) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195157)) (node (node (lf 123705863954577) (lf 117659824472116) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980091067) (lf 7969786151448175050766) (lf 16980091067) (lf 16980091067)) (node (lf 135805189808295) (lf 1153035865627951152) (lf 135805189808295) (lf 135805189808295)) (lf 3342663))) (node (node (node (lf 1187973) (lf 11543814188) (lf 1187973) (lf 1187973)) (node (lf 6862972516324592599178) (lf 17047388286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 1044917583902113814) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 140753058463836) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 117656670634070) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 140747555495958) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 1153018272367902752) (lf 52232775721031) (lf 52232775721031)) (lf 1153060609606975724)) (node (node (lf 12550660251) (lf 102266124582956) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925158) (lf 7674692288364302270476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051161) (lf 7674638259462424887334) (lf 53332690051161) (lf 53332690051161)) (lf 3211553)) (node (node (lf 1315079681179164706) (lf 8265123228703135580212) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 105015642808479) (lf 1153035863346249742) (lf 105015642808479) (lf 105015642808479)) (node (lf 909421) (lf 936849883737489464) (lf 909421) (lf 909421)) (lf 3440987))) (node (node (node (lf 11476787339) (lf 12214902838) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 15033368672) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415751) (lf 6789194537325686030362) (lf 14027415751) (lf 14027415751)) (lf 8121131061)) (node (node (lf 18522243090) (lf 11544018988) (lf 18522243090) (lf 18522243090)) (node (lf 12550824099) (lf 101161714286648) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 8560145022098342395936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153061709118554302)) (node (node (lf 12684894349) (lf 100067235512366) (lf 12684894349) (lf 12684894349)) (node (lf 101717040857240) (lf 76972122931212) (lf 101717040857240) (lf 101717040857240)) (node (lf 141302345375905) (lf 1153040263003439142) (lf 141302345375905) (lf 141302345375905)) (lf 3440943)) (node (node (lf 100616656707747) (lf 12214796342) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161633475) (lf 6493974572352735019030) (lf 14161633475) (lf 14161633475)) (node (lf 2056431) (lf 1153035866433257532) (lf 2056431) (lf 2056431)) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 981901279213862966) (lf 127005875298467) (lf 127005875298467)) (node (lf 178125716103234) (lf 7305631311597431685142) (lf 178125716103234) (lf 178125716103234)) (node (lf 1663147) (lf 1153049060572987452) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 1135007170716205110) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 138553901154406) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 1153018271965249562) (lf 16040648847) (lf 16040648847)) (lf 2007253)) (node (node (lf 10256632912558071889926) (lf 1008906382693105718) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 140754334187576) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769417) (lf 882793494203629600) (lf 66526963769417) (lf 66526963769417)) (lf 141304291885280)) (node (node (lf 12617728140) (lf 112161863598126) (lf 12617728140) (lf 12617728140)) (node (lf 34638710399003) (lf 1153049057351761932) (lf 34638710399003) (lf 34638710399003)) (node (lf 1153045214162190496) (lf 1153049059096592422) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3260721))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 139650460008506) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 6789194535126662774806) (lf 15503909063) (lf 15503909063)) (node (lf 7584211047) (lf 107758448508996) (lf 7584211047) (lf 7584211047))) (node (node (lf 96216999387275) (lf 15033491552) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 117661972168790) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206673) (lf 7010501426313609642016) (lf 15101206673) (lf 15101206673)) (lf 17114783927)) (node (node (lf 204823) (lf 1135019266887614540) (lf 204823) (lf 204823)) (node (lf 1499191) (lf 7674521151578461880332) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 87967239208992) (lf 51133398212635) (lf 51133398212635)) (lf 3178765)) (node (node (lf 855771900802154638) (lf 8265123225404600696878) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1548349) (lf 7969714093854136991758) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 855780692532379696) (lf 1892455) (lf 1892455)) (lf 3309885))) (node (node (node (lf 335879) (lf 3441023) (lf 335879) (lf 335879)) (node (lf 3020251147) (lf 13691125836) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 855766398747000854) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1044949469739319376) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 112159112429644) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9371954915616207143002) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1153012774809681952) (lf 119311307530437) (lf 119311307530437)) (lf 2056411)) (node (node (lf 972878685320454294) (lf 95669054717996) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 135802505339063) (lf 7231916387398939181068) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057741) (lf 7305793448880598712356) (lf 68725987057741) (lf 68725987057741)) (lf 3162391)) (node (node (lf 2617548835) (lf 12080578612) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1153022669206519822) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 140749300269104) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244369))) (node (node (node (lf 1384601) (lf 11678048302) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 14362280022) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 6493974574551758274586) (lf 112713566560397) (lf 112713566560397)) (lf 2007251)) (node (node (lf 1204243) (lf 119855693824090) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1130517866417356832) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 7969822190140798730272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544902529118)) (node (node (lf 14698111115) (lf 123156845821996) (lf 14698111115) (lf 14698111115)) (node (lf 1515577) (lf 882782499087351820) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 1153022670817132582) (lf 53332689952801) (lf 53332689952801)) (lf 3227941)) (node (node (lf 11611185315) (lf 102266795671606) (lf 11611185315) (lf 11611185315)) (node (lf 1144019321196298414) (lf 140747018584078) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909411) (lf 101161378742328) (lf 909411) (lf 909411)) (lf 3244383)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 1008906379606097974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295802051) (lf 8560009908611962896406) (lf 14295802051) (lf 14295802051)) (node (lf 7584194637) (lf 8560226103384309628990) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 102262634921991) (lf 9731940491) (lf 9731940491)) (node (lf 8707655931444491223180) (lf 17046683760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855844003982) (lf 8560145018799807512602) (lf 130855844003982) (lf 130855844003982)) (lf 8523817079)) (node (node (lf 118208171548823) (lf 1736862) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593337380) (lf 140754334449752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509781) (lf 891800693324169248) (lf 123709622509781) (lf 123709622509781)) (lf 3162371)) (node (node (lf 105014166282395) (lf 123156980039726) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178115550791936065562) (lf 7674521152677973508110) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811043) (lf 7674674293757002055728) (lf 811043) (lf 811043)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 1135023666813173818) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 792716003963699222) (lf 5973286983) (lf 5973286983)) (node (lf 7449927727) (lf 936857580453101638) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 1106032) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 1135026967092887642) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151171) (lf 7969732118148251156512) (lf 5839151171) (lf 5839151171)) (lf 66527500640313)) (node (node (lf 270361) (lf 138552693473404) (lf 270361) (lf 270361)) (node (lf 34638441930775) (lf 6493974566855176880140) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357961242) (lf 140748226543648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293453)) (node (node (lf 1297089471455625232) (lf 9371954891426951331886) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 1153011674090078222) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563297027211302) (lf 1153029268558086192) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227973))) (node (node (node (lf 598033) (lf 14228168711) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 14363033686) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 7969930271034297679894) (lf 1663115) (lf 1663115)) (node (lf 13577312604388730732592) (lf 1153049061915164752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 14228185200) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 1144037459111051360) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154915848402) (lf 7231916398394055458848) (lf 134154915848402) (lf 134154915848402)) (lf 14020088513050675347548)) (node (node (lf 1270046982567772170) (lf 6863008545114027376684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015642841255) (lf 792710506405560332) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 936838888755429412) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 11476983971) (lf 8265060178308352278580) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 1153025967741452302) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500754985) (lf 8560136028093227171896) (lf 66527500754985) (lf 66527500754985)) (lf 3211609))) (node (node (node (lf 1812045835) (lf 12080701492) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 126458467762266) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 7674566195271317061658) (lf 130305886822541) (lf 130305886822541)) (lf 2023603)) (node (node (lf 3422773267) (lf 1035951068658057312) (lf 3422773267) (lf 3422773267)) (node (lf 12282405043) (lf 140748226584608) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1153022670414479392) (lf 119311441649815) (lf 119311441649815)) (lf 115457101795695841518534718)) (node (node (lf 102815008776331) (lf 138550008840236) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511025036863824265240) (lf 7969930265536739541004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 7969849215037097885734) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 12148121765) (lf 112162400469046) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 6493947550754970746902) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 140749837156408) (lf 811051) (lf 811051)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 14228602938) (lf 2751782949) (lf 2751782949)) (node (lf 56630687883331) (lf 6936714444521079078934) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 1044939574134669374) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758505101) (lf 14362386518) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 981901280690257996) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1153035864151556122) (lf 62127843418185) (lf 62127843418185)) (lf 8523800679)) (node (node (lf 118209782145171) (lf 15436333158) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 140754334580840) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687700) (lf 936836689597956128) (lf 123159866687700) (lf 123159866687700)) (lf 3547567)) (node (node (lf 87421577519247) (lf 138550143057966) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399648923) (lf 6493947546356924235790) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580581) (lf 8560118009296671146032) (lf 16443580581) (lf 16443580581)) (lf 3326265))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 1008908578629353530) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 7674674279463350894614) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 140750776664134) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 16912523388) (lf 11745353871) (lf 11745353871)) (node (lf 105015105904783) (lf 138552693194872) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916739) (lf 1153011675298037792) (lf 14295916739) (lf 14295916739)) (lf 113643491687329514818043960)) (node (node (lf 5972959257) (lf 1008926173902405722) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 8560009903114404757516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453652033738) (lf 7231916400593078714404) (lf 137453652033738) (lf 137453652033738)) (lf 3260687)) (node (node (lf 10805829785) (lf 102266661453876) (lf 10805829785) (lf 10805829785)) (node (lf 1423205656064065580) (lf 6789194530728616263694) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 135805324288167) (lf 936845485690978352) (lf 135805324288167) (lf 135805324288167)) (lf 3211591))) (node (node (node (lf 1187975) (lf 1294471) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 1736816) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 8560262110191096102934) (lf 51132727140421) (lf 51132727140421)) (node (lf 958515) (lf 140751984640088) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 981902375571374166) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526737) (lf 1044912086344032268) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761367) (lf 792721501521838112) (lf 1761367) (lf 1761367)) (lf 114852565098911132447113276)) (node (node (lf 10404369013426299748362) (lf 8043600165833586163756) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 135802505322647) (lf 7969822179145682452492) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576329145255452762) (lf 1153049058962374692) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3244315)) (node (node (lf 1351717) (lf 116560313057332) (lf 1351717) (lf 1351717)) (node (lf 105015911243935) (lf 936826793993306126) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282196222757367775272) (lf 1153025970560024632) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342681))) (node (node (node (lf 11476770955) (lf 981883683873701940) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 139652607492186) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027697804) (lf 8560027925209495666714) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1126035163149123762)) (node (node (lf 12013756563) (lf 138547391594616) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 96763667775536) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 1153024869437767712) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153061709118619886)) (node (node (lf 10805797005) (lf 918828889500385324) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974297) (lf 972854491500707852) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345441489) (lf 8560226090190170095654) (lf 141302345441489) (lf 141302345441489)) (lf 3457325)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 1153006177068728342) (lf 14161584323) (lf 14161584323)) (node (lf 2056429) (lf 1153030368875036732) (lf 2056429) (lf 2056429)) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858438) (lf 6494001593950499291158) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16980484301) (lf 7674737355146901635140) (lf 16980484301) (lf 16980484301))) (node (node (lf 1215980696489771014) (lf 14630469639) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34637904994319) (lf 8486511192379956658252) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 6125057710773940551712) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798647)) (node (node (lf 7896026202252887867526) (lf 17046945918) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675520925874) (lf 7674485122781442850828) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123159866671256) (lf 972865486616985632) (lf 123159866671256) (lf 123159866671256)) (lf 3227913)) (node (node (lf 7010483411371519295630) (lf 116559910469678) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150620029082) (lf 6493974567954688507918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134156258181284) (lf 1153024870511509552) (lf 134156258181284) (lf 134156258181284)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 117661435084876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 7674692293861860409366) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 972891875030270032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 9371981935014948159574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 7305658338692754096160) (lf 14430134419) (lf 14430134419)) (lf 1007707)) (node (node (lf 14563877015) (lf 1035951070201561184) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091763) (lf 1153011673955860492) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 7231952429390097743908) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227925)) (node (node (lf 15100813465) (lf 119858847760436) (lf 15100813465) (lf 15100813465)) (node (lf 12685058221) (lf 792711605917188110) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365787996358) (lf 972874282710007856) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391821))) (node (node (node (lf 1253509) (lf 11543830572) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 140747555438614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 140753058463838) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 117656804851798) (lf 11879587985) (lf 11879587985)) (node (lf 97318457376912) (lf 140754333909014) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 6936804522011184791584) (lf 52232775720983) (lf 52232775720983)) (lf 1153060609606975676)) (node (node (lf 14698143899) (lf 112161729380396) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925142) (lf 1153024868095590412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051153) (lf 8560081975002093977638) (lf 53332690051153) (lf 53332690051153)) (lf 3244321)) (node (node (lf 1315079681447600162) (lf 981883682330198068) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 140200551833775) (lf 972855591012335630) (lf 140200551833775) (lf 140200551833775)) (node (lf 893027) (lf 936849883871707192) (lf 893027) (lf 893027)) (lf 3473755))) (node (node (node (lf 13624270987) (lf 12214919222) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 138553498501216) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415695) (lf 7674638252865355120666) (lf 14027415695) (lf 14027415695)) (lf 8389566517)) (node (node (lf 151736094490642) (lf 11678236718) (lf 151736094490642) (lf 151736094490642)) (node (lf 12550824083) (lf 101163324899384) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 1153025968949411872) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1148555360443678910)) (node (node (lf 103364831690892) (lf 8264961095818015064110) (lf 103364831690892) (lf 103364831690892)) (node (lf 833265998702641304) (lf 1044912086343974924) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140752589619408) (lf 91265774092326) (lf 140752589619408) (lf 140752589619408)) (lf 3457327)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (node (lf 945866985711370435) (lf 6789122477532624715798) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1958091) (lf 8560262131081817030716) (lf 1958091) (lf 1958091)) (lf 3260777))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 963870383869182006) (lf 127005875364007) (lf 127005875364007)) (node (lf 178125984563269) (lf 7674566193072293806102) (lf 178125984563269) (lf 178125984563269)) (node (lf 1126030764565676202) (lf 891817185998585918) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1206988890464952330) (lf 12483338298) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 130304812884109) (lf 139653412798566) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855844004038) (lf 8560117997202043240474) (lf 130855844004038) (lf 130855844004038)) (lf 2007221)) (node (node (lf 10256777027746147745798) (lf 12483543098) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094107701) (lf 140754334220348) (lf 4094107701) (lf 4094107701)) (node (lf 12691792317210438467608) (lf 8560172043696106668064) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304291885280)) (node (node (lf 12617777292) (lf 14228504622) (lf 12617777292) (lf 12617777292)) (node (lf 94905178124558541550665770) (lf 5903633721598635327502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214162190496) (lf 7010591507102250238000) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 954875283671449658) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575395639430) (lf 7010555464011580047382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523751535) (lf 140750642446404) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956875) (lf 15436128358) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155307) (lf 1135024768069632086) (lf 105015240155307) (lf 105015240155307)) (node (lf 123159329734800) (lf 7231862355198526914592) (lf 123159329734800) (lf 123159329734800)) (lf 16577781975)) (node (node (lf 2214797335) (lf 119860995801178) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796967) (lf 8559964867118130970636) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232909905947) (lf 1044923081460252704) (lf 52232909905947) (lf 52232909905947)) (lf 3195149)) (node (node (lf 855771350710796430) (lf 981880383795314734) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504365) (lf 8560009904213916385294) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731273252903) (lf 1153025970023153712) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 598023) (lf 3473791) (lf 598023) (lf 598023)) (node (lf 3959808043) (lf 13691191372) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 8560145016600784257046) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 140751447752784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 112159112495180) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 1144034160576168026) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 6789194540624220913696) (lf 134704738771141) (lf 134704738771141)) (lf 2056379)) (node (node (lf 1269787) (lf 783720900679024684) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 7305703363693911605260) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567305453124927564) (lf 1153030367264423972) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3211543)) (node (node (lf 11208532131) (lf 138550545711156) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 1153024868229808142) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 140749300285488) (lf 1908841) (lf 1908841)) (lf 3260753))) (node (node (node (lf 756688309946728580) (lf 963865986829303854) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90673421238059478307651620) (lf 138552827412566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 6789122479731647971354) (lf 130306155323589) (lf 130306155323589)) (lf 2007219)) (node (node (lf 188435) (lf 119855828041818) (lf 188435) (lf 188435)) (node (lf 3557187619) (lf 87967574753312) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 828750298540867616) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902529086)) (node (node (lf 14698373275) (lf 126455380754476) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 1153029266142167052) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555800657) (lf 8560136018197622521894) (lf 53332555800657) (lf 53332555800657)) (lf 3260709)) (node (node (lf 12148056227) (lf 8043618185729653817398) (lf 12148056227) (lf 12148056227)) (node (lf 1144019321196298398) (lf 1153049057485979662) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 909387) (lf 1044936275599786040) (lf 909387) (lf 909387)) (lf 3277151)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 8486322024707362447494) (lf 9371954895824997842998) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14295867589) (lf 1153009475603660822) (lf 14295867589) (lf 14295867589)) (node (lf 7584194605) (lf 1153035866567475262) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 13691314252) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486540) (lf 16912449656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855843971214) (lf 7674737332057157451802) (lf 130855843971214) (lf 130855843971214)) (lf 8121147495)) (node (node (lf 118209782161559) (lf 14362591318) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447603) (lf 17180680284) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441764505) (lf 8560181050895361425440) (lf 119311441764505) (lf 119311441764505)) (lf 3260675)) (node (node (lf 88521357582479) (lf 126455514972206) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 675618015605342222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709701) (lf 7969822198936891752496) (lf 15906709701) (lf 15906709701)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 1144030866067931194) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 8560081966206000955414) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 8560226107782356140102) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938911371) (lf 1089656) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 1135030265627770976) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151123) (lf 738678305993293856) (lf 5839151123) (lf 5839151123)) (lf 13872496543863466164312)) (node (node (lf 466969) (lf 981902377114878038) (lf 466969) (lf 466969)) (node (lf 31339772698647) (lf 6789122472035066576908) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 1153049058693939232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383)) (node (node (lf 158336117121048) (lf 9371981913024715604014) (lf 158336117121048) (lf 158336117121048)) (node (lf 1423171021246464044) (lf 6936723447322287325198) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 131407277777095) (lf 7674737344151785357360) (lf 131407277777095) (lf 131407277777095)) (lf 3260741))) (node (node (node (lf 598041) (lf 95668115922990) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 14631469146) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 936831192039817238) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 118753564786776) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 14228062215) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672337) (lf 1144052852273938552) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070630109380) (lf 7305703374689027883040) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14020088513050675347516)) (node (node (lf 1270064574753816586) (lf 100067101294636) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015642841239) (lf 792710506539778060) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 8560226089090658467876) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 12013854883) (lf 8486421107193269551156) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309487) (lf 1153029266276384782) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642313) (lf 1153024871048380472) (lf 66528037642313) (lf 66528037642313)) (lf 3227993))) (node (node (node (lf 1812062219) (lf 918833289090400308) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 14630649946) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 8560009910810986151962) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056403)) (node (node (lf 10403111059) (lf 1135030260460388448) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 140754333990944) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7231970441589584003104) (lf 135804250415255) (lf 135804250415255)) (lf 141304358953199)) (node (node (lf 120407194820747) (lf 139649520484396) (lf 120407194820747) (lf 120407194820747)) (node (lf 11511308765289750265880) (lf 936825694615896076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738600517712) (lf 8560145025396877279270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 6641602578041397330052) (lf 14228570166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 6789095455934860443670) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 1153049060304551992) (lf 614443) (lf 614443)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 117660227125306) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 7305649325995941199894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2072813) (lf 140750239793214) (lf 2072813) (lf 2072813))) (node (node (lf 13758734477) (lf 14362001415) (lf 13758734477) (lf 13758734477)) (node (lf 26941189349391) (lf 1008922878454530124) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192781) (lf 8560262112390119358490) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663)) (node (node (lf 118209782210711) (lf 1294448) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 5534662810227242549260) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638552) (lf 936836689732173856) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3383707)) (node (node (lf 105014032031895) (lf 139649654702126) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399583387) (lf 7674539167076483022862) (lf 103916399583387) (lf 103916399583387)) (node (lf 15637979301) (lf 1153022671488221232) (lf 15637979301) (lf 15637979301)) (lf 3359035))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 9371954898024021098554) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 828744800982728726) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 140750776680518) (lf 2089199) (lf 2089199))) (node (node (lf 6420178585566483398790) (lf 16912449543) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 981902374027870294) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 6494001599448057430048) (lf 14295916691) (lf 14295916691)) (lf 13872496543862660726840)) (node (node (lf 5973155865) (lf 119857371545690) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 1153009474932572172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 137453652033690) (lf 7674638258362913259556) (lf 137453652033690) (lf 137453652033690)) (lf 3326223)) (node (node (lf 10805829777) (lf 112162266251316) (lf 10805829777) (lf 10805829777)) (node (lf 12685107381) (lf 6936768483318561112078) (lf 12685107381) (lf 12685107381)) (node (lf 128108608413863) (lf 936845485825196080) (lf 128108608413863) (lf 128108608413863)) (lf 3227975))) (node (node (node (lf 1253511) (lf 117658348478550) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 1736824) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1153040261929697302) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1153049062452035672) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 140754333827084) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587207) (lf 792721501656055840) (lf 48934106587207) (lf 48934106587207)) (lf 141304224719037)) (node (node (lf 10671579283) (lf 8264961094718503436332) (lf 10671579283) (lf 10671579283)) (node (lf 135801968320663) (lf 8560117989505461846028) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576329145255452758) (lf 6789194543922755797030) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3277083)) (node (node (lf 10773132750418941878306) (lf 116560313122868) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 140200551866543) (lf 936826794127523854) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257833) (lf 1153030368606601272) (lf 15638257833) (lf 15638257833)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 98964099989511) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 126458870415456) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062962225558880396) (lf 1153011674895384602) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007157)) (node (node (lf 14161240211) (lf 138547525812344) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 140754334122032) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 7674701306558673305632) (lf 972895731106496662) (lf 972895731106496662)) (lf 9445881521099734106302)) (node (node (lf 12684894363) (lf 1008900882047959084) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 8560262104693537964044) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622460577) (lf 1153035864956862502) (lf 123709622460577) (lf 123709622460577)) (lf 3359023)) (node (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 6051252714582900473878) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 7969930291925018607676) (lf 1941707) (lf 1941707)) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 12483166266) (lf 3825541157) (lf 3825541157)) (node (lf 14430036163) (lf 7305658333195195957270) (lf 14430036163) (lf 14430036163)) (node (lf 16980484269) (lf 8560181070686570725444) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961448974183116652550) (lf 14630838362) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1008918474234003532) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078722576) (lf 6493992592248802672672) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 7986667575)) (node (node (lf 7896026205551489900678) (lf 116561924046924) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1098979476296319140) (lf 1152999579327774732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 972865486751203360) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 720663361889681550) (lf 8265105211006091182126) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150619963546) (lf 6789122473134578204686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 129757942939812) (lf 7674701315354766327856) (lf 129757942939812) (lf 129757942939812)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 8560136009401529499670) (lf 6107537483) (lf 6107537483)) (node (lf 62129722695729) (lf 8560262142076933308496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 1144031961552912470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 7674593220167616217120) (lf 14698569923) (lf 14698569923)) (lf 1007675)) (node (node (lf 12416458905) (lf 1135030262003892320) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 8560036924712169029644) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 8560118002699601379364) (lf 53332555817037) (lf 53332555817037)) (lf 3277077)) (node (node (lf 15100813457) (lf 123157382692916) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 8560081961807954444302) (lf 16980091061) (lf 16980091061)) (node (lf 1108016365787996326) (lf 972874282844225584) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457357))) (node (node (node (lf 1384581) (lf 819750798753185838) (lf 1384581) (lf 1384581)) (node (lf 33538393350181) (lf 123159664394326) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 1044917583902130198) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 679987)) (node (node (lf 14027071633) (lf 1135024762902249558) (lf 14027071633) (lf 14027071633)) (node (lf 97318323159184) (lf 84669039869978) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 7010591498306157215776) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606910140)) (node (node (lf 12550627475) (lf 14228488236) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 855760901188861964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690051105) (lf 1153018272770555942) (lf 53332690051105) (lf 53332690051105)) (lf 3277089)) (node (node (lf 1315079681447624741) (lf 1008905280094470196) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 140200551833759) (lf 1153040261392826382) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007725) (lf 8560226100085774745656) (lf 1007725) (lf 1007725)) (lf 3490139))) (node (node (node (lf 11476885643) (lf 963870384875814966) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 139653010145376) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027382927) (lf 7969786158045244817434) (lf 14027382927) (lf 14027382927)) (lf 2072821)) (node (node (lf 18522472466) (lf 1144009973467955246) (lf 18522472466) (lf 18522472466)) (node (lf 6863008549520194945170) (lf 101161714303032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108003719927611542) (lf 7305793446681575456800) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304359002337)) (node (node (lf 10738679948) (lf 102266258800686) (lf 10738679948) (lf 10738679948)) (node (lf 101717040758936) (lf 140746884349964) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709555343520) (lf 1044926379995136038) (lf 123709555343520) (lf 123709555343520)) (lf 3522863)) (node (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 6936696430122569564182) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 1153040264479834172) (lf 1958059) (lf 1958059)) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 8265123229802647207990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289283) (lf 7969714098252183502870) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941613) (lf 936853182272372798) (lf 1941613) (lf 1941613))) (node (node (lf 1207006482650996746) (lf 12482723847) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 6936768500368374268044) (lf 983152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362766901390) (lf 1153022670011826202) (lf 114362766901390) (lf 114362766901390)) (lf 16443416757)) (node (node (lf 10256777044238889312262) (lf 1008908581716361274) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825639461) (lf 1130531063778312272) (lf 3825639461) (lf 3825639461)) (node (lf 12691900403601495359512) (lf 1153029267484344352) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17249059040)) (node (node (lf 88521357615255) (lf 117659421818926) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 6124994650483552600078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 7231952435987167510576) (lf 843875) (lf 843875)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 981901279482298426) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 7674638250666331865110) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 7969930297422576746566) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 15436144742) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 1008926177526284378) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 7305649331493499338784) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 3825410071) (lf 123159530684512) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796951) (lf 1153003977374351372) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232909840411) (lf 140748226527264) (lf 52232909840411) (lf 52232909840411)) (lf 3244301)) (node (node (lf 1318945) (lf 981880384332185646) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 1153009475066789902) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798918) (lf 7674728336952530599984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 7674737329858134196246) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510795824) (lf 1044949469739335760) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 1135019265209892940) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 1135026961187274842) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070630109380) (lf 6936768493214165762080) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2072701)) (node (node (lf 50031738707987) (lf 6715425585324827770924) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802102669479) (lf 7674638245168773726220) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067596) (lf 7969930278730879074340) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3227927)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 855762000700489742) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642343) (lf 1153049059767681072) (lf 66528037642343) (lf 66528037642343)) (lf 3424599))) (node (node (node (lf 1138699) (lf 1135002772669693998) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 139652339056726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 7231844337501482516506) (lf 114912724033677) (lf 114912724033677)) (lf 2056439)) (node (node (lf 221203) (lf 119855693889626) (lf 221203) (lf 221203)) (node (lf 3959873587) (lf 87967574769696) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 828750298675085344) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902398014)) (node (node (lf 102815008776339) (lf 11543642156) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136281) (lf 8560181039900245147660) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555800609) (lf 1153024869840420902) (lf 53332555800609) (lf 53332555800609)) (lf 3309861)) (node (node (lf 11611218085) (lf 8264979114614571089974) (lf 11611218085) (lf 11611218085)) (node (lf 1144019321196232862) (lf 5903651740395191353366) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909355) (lf 140749837140024) (lf 909355) (lf 909355)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 1135007169977974838) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 6493992586751244533782) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389501005) (lf 1153040264614051902) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 1736837) (lf 13758472331) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 17046683768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 1153030366593335322) (lf 130855441318030) (lf 130855441318030)) (lf 8121147479)) (node (node (lf 100615985488019) (lf 14631026778) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740197) (lf 17181925468) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 1153030366995988512) (lf 123709622509721) (lf 123709622509721)) (lf 3416479)) (node (node (lf 105014166282391) (lf 11677859886) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559987) (lf 8559964868217642598414) (lf 105016045559987) (lf 105016045559987)) (node (lf 15906709669) (lf 828759094633889840) (lf 15906709669) (lf 15906709669)) (lf 3227961))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 8265105217603160948794) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1153018271696814102) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 1153035867104346182) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 983047) (lf 10671480971) (lf 10671480971)) (node (lf 131404458762415) (lf 126458065191014) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 738678306127511584) (lf 14430150867) (lf 14430150867)) (lf 13872496543863466164280)) (node (node (lf 729113) (lf 1008923974879150166) (lf 729113) (lf 729113)) (node (lf 65424767508503) (lf 7674566187574735667212) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584816600607743361050) (lf 8560036937906308562980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 158336117121040) (lf 100067638165556) (lf 158336117121040) (lf 158336117121040)) (node (lf 1423205656064114740) (lf 8560036925811680657422) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 131407277777063) (lf 1153030368069730352) (lf 131407277777063) (lf 131407277777063)) (lf 3342661))) (node (node (node (lf 598057) (lf 1294469) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 15034122336) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 8560226081394077073430) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 1044953867785830488) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 138552693194759) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 792710506875322380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154714497220) (lf 7674638256163890004000) (lf 134154714497220) (lf 134154714497220)) (lf 14020088513050675216444)) (node (node (lf 1270064576834265106) (lf 7527091331768779194412) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 100617327796375) (lf 8560081960708442816524) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 1153035864822644772) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 12013887651) (lf 918833287546896436) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309471) (lf 1153030365788028942) (lf 105015911309471) (lf 105015911309471)) (node (lf 66528037642281) (lf 7674701319752812838968) (lf 66528037642281) (lf 66528037642281)) (lf 3277145))) (node (node (node (lf 9597722763) (lf 116560312565767) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 14630715482) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 1153009475872096282) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056371)) (node (node (lf 12013723795) (lf 126451891093511) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 140754334023716) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 7674692299359418548256) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953151)) (node (node (lf 120409073901723) (lf 8043699245025388494892) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 8560226075896518934540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 106389051217826615441096736) (lf 8560181054193896308774) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3326247)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 7674539171474529533974) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 1153025970828460092) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 119859250413626) (lf 3825541159) (lf 3825541159)) (node (lf 12027736542807803314182) (lf 7674584207470803320854) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941709) (lf 1044939574134685758) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 14362402902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1135023668021133388) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 140747823874074) (lf 62127843418129) (lf 62127843418129)) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 1294456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846777897163571364) (lf 5903597691702104670220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311374647448) (lf 8560226086891635212320) (lf 119311374647448) (lf 119311374647448)) (lf 3178761)) (node (node (lf 105014032031887) (lf 963886880167477294) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276699) (lf 1153006176531857422) (lf 105015911276699) (lf 105015911276699)) (node (lf 15906414757) (lf 7010609521500759752752) (lf 15906414757) (lf 15906414757)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1144016568390189114) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 8560117995003019984918) (lf 7047094345) (lf 7047094345)) (node (lf 17114718383) (lf 1153049061244076102) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 16912539772) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 8486511197877514797142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 6789149504627947126816) (lf 14698602707) (lf 14698602707)) (lf 1024123)) (node (node (lf 10805780631) (lf 1135026963469008986) (lf 10805780631) (lf 10805780631)) (node (lf 93696104703966975552176150) (lf 7674584201973245181964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 137453651968154) (lf 792723700545093668) (lf 137453651968154) (lf 137453651968154)) (lf 3178773)) (node (node (lf 15100813471) (lf 14228553780) (lf 15100813471) (lf 15100813471)) (node (lf 12685107373) (lf 7674638246268285353998) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 8560226095687728234544) (lf 131407143297191) (lf 131407143297191)) (lf 3260743))) (node (node (node (lf 1384583) (lf 119857371365383) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 16913170556) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 82469681070102) (lf 51132727140365) (lf 51132727140365)) (node (lf 974931) (lf 17180639324) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 117656804786262) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409704) (lf 140754333843470) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106587159) (lf 8560081971703559094304) (lf 48934106587159) (lf 48934106587159)) (lf 141304224653501)) (node (node (lf 10671579275) (lf 8486322023603420708908) (lf 10671579275) (lf 10671579275)) (node (lf 7010591510958326464662) (lf 1153022669072302092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 6936768496512700645414) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 1315075283132653602) (lf 963869283820683316) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 140200551866527) (lf 8560226076996030562318) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638249640) (lf 7969930289725995352120) (lf 15638249640) (lf 15638249640)) (lf 3391835))) (node (node (node (lf 10403045515) (lf 1135006071204577332) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 15033303136) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 8560036932408750424090) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8389599349)) (node (node (lf 945853788618670227) (lf 139646433427463) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12282388627) (lf 1130517868027969592) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 855771896305139744) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153061709118619838)) (node (node (lf 12684845197) (lf 98967723868206) (lf 12684845197) (lf 12684845197)) (node (lf 101717040857256) (lf 1153040261258608652) (lf 101717040857256) (lf 101717040857256)) (node (lf 141302345441441) (lf 8560262118987189125158) (lf 141302345441441) (lf 141302345441441)) (lf 3408175)) (node (node (lf 88859811084653856798556166) (lf 12214730806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 6125039690877872898070) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 8560226102284798001212) (lf 1941675) (lf 1941675)) (lf 3457383)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 12483231802) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 7674593214670058078230) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 936856480941473860) (lf 15906480301) (lf 15906480301))) (node (node (lf 1215997189231337478) (lf 15033475168) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 91277957943850287122169894) (lf 9298194953222417596492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 6789140497428692369440) (lf 15101206733) (lf 15101206733)) (lf 17114783975)) (node (node (lf 7896026205551422750854) (lf 981896879556739148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675319574692) (lf 5903633720499123699724) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52233044189259) (lf 8560262115688654241824) (lf 52233044189259) (lf 52233044189259)) (lf 3293449)) (node (node (lf 855771900802187414) (lf 963865985822670894) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224218816401005428890) (lf 7231844330904412749838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134155989450916) (lf 7969849220534656024624) (lf 134155989450916) (lf 134155989450916)) (lf 3522875))) (node (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 123158993305676) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1153024868766679062) (lf 1679563) (lf 1679563)) (node (lf 62129722499121) (lf 1153040265822011472) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435957263) (lf 963882479369502796) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 8486511200076538052698) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 747685505248051232) (lf 14698569875) (lf 14698569875)) (lf 2072827)) (node (node (lf 14563942553) (lf 1144037461258649696) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 6789194529629104635916) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057755) (lf 1153024869706203172) (lf 68725987057755) (lf 68725987057755)) (lf 3293461)) (node (node (lf 1008894837821472912) (lf 126455917625396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16980091053) (lf 1153018271159943182) (lf 16980091053) (lf 16980091053)) (node (lf 1071984270166769830) (lf 1153040263674527792) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3490125))) (node (node (node (lf 1253521) (lf 11678031918) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 126458199326806) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 140747555454998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 111830139851395718072385586)) (node (node (lf 14027202705) (lf 1008926172358901850) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 140747823931418) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7305739403486046912544) (lf 52232641470535) (lf 52232641470535)) (lf 1139548161054703804)) (node (node (lf 14698111123) (lf 117659287601196) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 8560145011103226118156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 7674674288259443916838) (lf 53332690018385) (lf 53332690018385)) (lf 3178789)) (node (node (lf 99517145063587) (lf 1035926877858742324) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551768223) (lf 78071634558990) (lf 140200551768223) (lf 140200551768223)) (node (lf 893003) (lf 1153035866164822072) (lf 893003) (lf 893003)) (lf 3342685))) (node (node (node (lf 13624369291) (lf 100064618741814) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 15435956326) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 792718202986954778) (lf 16040730767) (lf 16040730767)) (lf 16980549845)) (node (node (lf 18522472472) (lf 12080889908) (lf 18522472472) (lf 18522472472)) (node (lf 1482805) (lf 1130531062167699512) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7674728328156437577760) (lf 1777753) (lf 1777753)) (lf 141304291885280)) (node (node (lf 12617777306) (lf 954865387261345838) (lf 12617777306) (lf 12617777306)) (node (lf 101716906541208) (lf 1044912086343991308) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752589619360) (lf 1044926379995152422) (lf 140752589619360) (lf 140752589619360)) (lf 3178801)) (node (node (lf 100617059360931) (lf 8486421108292781178934) (lf 100617059360931) (lf 100617059360931)) (node (lf 1459208065542299714) (lf 7010483406417541988374) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 2056395) (lf 140750105575484) (lf 2056395) (lf 2056395)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p33892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68a7dac7c90e8720ac3a14f97827a3e5a40bc833102e197a7d9cfb312b20e9c4a44fb387520eac4d9471d8e3a01427d8c1ab1f3f3e7c3a34faf8f961ce641687389f5b3e6c38c4aad8eb606c254ac53f0a822a52555c0e502092a5e5558aad0a7a2a5a392c13b022d05460a887249f5710942474fa990861e2e413878a9f4f209c40cc8190cbd1f3640f87cc9f4b1d5c7d1c82b0e593e863e68f9f903e1d6a7cec7f70f353e6e41687249f3304fc7cbc0db00c93e5606e80649f271d8438c471d8e3a03e4403873c9dbf014476f87ce9f231f3440f87c28ec7207c3b14f8f81a60192733c6bf1ccd3e361b0835901da04e408c44d184360752264c4c90cc613427b7c6c30a6e14d42fd8f6e9f170fdc1f784c69f130564739c3b71ce53e1e17d82f908813c7636086371e393e16360869f0c5e1bd27c1c6bd078e3ce2775c6c31dd53e0635f8eea9eff036c0df47c7904e1f1a7bec4b10a653dee312854f0d2a1ffa7bcc0df00c93dde3d3879e8fef20443fb4ef18d7a0f1c7784f758bea17c4242857309e920f641e87950dcb1ae4372865907093dce74d882e9ee3191416182b89edf19a437d4f6d8be617c41ee8e5e9ed712a42a485289ed3037c2524f678d2618a43714f65880e009a7b1c43f08d93d8622184b10a7139963628f5b073e399417c82fb1e313a4636286db0dba1994748474f90561d3a7afc75d1ebb3b7c0284f5b8d8a180c12a82571cc51e3e40f878e9eb308cc2eb47918fce1e427a3c50b1e8d3d5e36283d50df11c5638a87709eab18943714805900a17ba7a9c6a10de520c636285350ce20e82387c70f10613d461798efe9e131aec21e860f1e113d3e12886049e9b1b1412883d50c6e1bec33583a09e9702cc2454f49881a11b2799c1591e653d1e25784f69e8b1b1412883d50c6e0e6433586fa9e7f187c79f4f4389fe132a7a0c24b076e3cfe04a828c8fab20fc3ea46e98d721ba279ec4231cc13cee33f86da9d1b1b147464f398d2e1b9a3ebc6b7107a210438a870f105e1f5c296852b0bbe19443654f3781da047a79ac67f09953bd636282f31de93cce36282f3079e0e6a798c7031cad3cbe25984b5004d3cb636283d70df53cae362816f1cc50b66772877485af0b6403082d689f71aa408a836089eb13ec33484f49e5318b435c869707961b92793c44b088e009a792c6b90d963bf47904f2388461a942e1848f090a0ad406980b49e431ae434986290dc916ae2c385aa9e3f18c421186a50b853b2621f8ec89e3b0f5437a4e6f87b61bd2400c22d044e166a3ffce6f0dc51f7638a87ff0bdd1dde2f7829f100220cc3bb47118e221f7278dc8330fad3c66227844d004d11062228441004d3a5e74b87d69e2f01fc1fc80f5004d3c563fa88429e2720dc3dec8110f793c463228f0f906220cc4054f0d9cd22022764c61f1d913c2e21e86b91e13210438787d7107a1c5441785410d9619442944f078c4a3c1635c86e49e0719f430a859a9e0302cc12883d305793bfe354811506b53bf6772883c8efb19c427e47138e261df23fac8270fe93bee122829e9df308fc162829e86f30de42f74ef781ae0b6a77ac3cf07313bce04a828e9de30b9c1c24eef848a0b9c1c646e38d721b8a776c4910c853bae33f86d89dd305041bf4ee78faa3b9641f882e8ef720443bd4ee3840e18cc1054ee18076081c3198ea29dbf201c38e4edd85ee19cc078835a864300b403a8463012d0c5e18b866506413b6e39c8151905a1d620a7c151000e053a76cc0c103513b5e17683989dab045c35481189cc31a9c7304ed38cd619c42794ed19da233141128cd69da308841118ce89d9f3b3c68f84371a213b3e21c84351a2d3b362da8eb09a0b3b2c682842f1a2d33f667e8429084e33fa67ecd09085e33f2765c437086633fa764c6c504961812763c6311d8b10fc3024ec380160ffa64dc2150436326a760cec11982084c6584ec18432087c64d4ebf842a088c6604ebd80520a0c23480969d6300ec7584ebb8446087c64e4eb9807608ac0324eb787c218dc1f24eb584420daa3c0c21b001209740ea8781059d3ace03080531d63082c01284249d5f00f40324ead9a5a3aae3208d189d531b0434f86729d4f05e418f47818f021d8641687609d47089c7514ea5827a06fa751c03b038a082a69ec227045a34f23d8c82b0f613a860db857e9d3f176c2f0865f070a206441387989d3b12c4741c6c31d05145602f851482db18e4247416982d205b40134e9b907e1e5274cc6b905ce1a5c1c68e7f0dc93a1e743856c9d2f1c3c4204e95822a0692749c41d004d3a462fb83989d1f045427b4e8d87360e7433285f70dbd3a2e3a3881f0e613a2635486729d0f39a43f54e858d8612dc741c4490a6514ee361853a9d0310342d04e7b8cf618441d586cc9cef1ae474047978d7239ec38a882f1cee1e5c38788411d031b9c374864d0bb21b3273bc3870ca639da73fc8411cfb20cc3cb4e7b8d721e5441e83870cb21b9a73cc2e3070939de1c485e10d9939d635c87d50fae1c54387882f10821b2c2ec86e29ce7092c1ce4e7185e60fa229dc449096e14ea737c5ef10820de6419880086ef0de403183769cdb19dc30786cc9cd70b9c1c54e69907e20f2733c67f0dbd399629c8671073d398e29c84bd097e009a730c633040a170a72fc6a30df5397602f806305b9) (ReplayFast.packedGroup 6 0x422e33d86112115424e3078a9ca12307ac18b508f83d6166a846c61112e5422e1d586d2a113161c34d8fa6a10f0bb41cd50858b8a16f2841c71f105d3d7e7af81a8a103018c28d507f8cee3ffa83ec603051941ee09d811ca0f308ac10650778b8a166a83ac13f0a3541ce34384caa0e31a0c265506f895e132a836c687063541ae09e837ca0d3017c252506785da0c6a80ec3b7203941961408604a0c704dc08b50618e721c5a82fc1eb20bb18642d0505b80be146a82cc1651cc9415e30e83bf0dbd415631c8604a0a704fc28c50518e22211c373504f8d1619dc73a504d90821c3c3654e8d87723a32825c25504ae3cba824c4430a65411e21184849dd73df42fa8eea87e70fcc20750458d3e18bc37950438c3e02542394e759cea14a42ef85e50d963bf437147ed8fda1fac3878e690d96176437150418e2214aa81fc5c5207b13fc356503b9dfa1b3281cc1c903d93d961778f65099d0e1e3668f73070d40de25784c68f671ecc3d48400a06b08b4103503381da3b52818cf1b0a5140be30a867d0db140b63f78820a057205c420502984a20b02806c6152019409e03b80b4a04b1c3c41150238272045a810c1410a31407e0a0851aa03b092c1cf501b876a0e7a80cc2bd057e093c105501784a20e6280ac49f0b01404e0f58318a0230ee41f0500f8d061662806c67d0b31402e24f9009887e401e30b8f48a00b127c21f8484902314f421e8810a00718dc7a94f238a7a3c8a800c2e307193ffe2a18ff98c1e1b2a7f2c6170d0610342cc4fc98c2a3e027d5c6771f2f183c2a08f391dce1b2a7c6c6351ea53dee2808e529ed7186c36c4f3989521504791c43d0a513c2e07681169df312dc2994ef38a021ab2777c24507193b9611b85d69d3f18d437944878bf6121a74cc3ef08493a3e3188f229cf31ae47bd4e6f806e3fe2735c0171f55398e7ed8f8c95571b0c73145dd8bba3a7a41fc6091e1520ce1e38e98905b161c7f2482b8d523a3a413c6c11cdd20963628fc8903f1af473c481d80622aaa40dc2351f2d205635c8ee490231aec7b5480f8c4e3be2403c61f1de520161e28eee8ff71ae479c43898d7a0e222d3c5870b4d04160188104820f00c408341038062040a04ec02f0139026e017809a814300bc050409f805e027a0fbc03303ed07d601981f48fe31af47354417806a105a20cc0350831105601a8414883700d420d46e78d721b9a2d4c5870b511eee41987ba8e3f20fc38f47ef907e1fc2008c80700211eb640387ac8ecb201c3b24729900e1ca23e2c8070ff51e0e40387828e67201c39947b7900e1f123dac8070f6d1eae40f87aa8ed7207c3b54747903e1d1a39dc81f0e751e9e40f87b48f1b1e9c3c647878f4e1e1a3dfc7ef0f7d200e40888048ffb204440747e9904e20923c2c8270f091e963d287e88fbf1e943ef47af8f4a1eba3f3c7a50ff91f4e3d287d28f731e943dc47a38fce1e8a3b6c7e70ed91d9e3f387668f5320b43d44751905a1d42385c82b0e151f8641587e08ed320ac3b4465f903a197a390c81b0cbd1c7e40a865e8bdf200c2f740518e42014238cc71f00a11c5e38c80508e1b1c5c02840118e1a00423cfc79f0f4e212437543858d7a0e121c6c6bd07190e1e35e838687171af41c546cb8d6e1b2a369c6b70da51b4635b86d09cdb1adc73646eb8d721baa296c6bb0a5914c635d85308a531aec294452b8d7614aa297c6bb0a5d1c9601c87249e83187c7a04e738d8a39ca7c4c6c51f113d5e31b8f569ea71b047a94ed580723b52770c2271dc13b8e01d8ee29e771afc79d4f018c723c0279bc0391e6d3b5e3628ed69d9b08b47664ebd81b23af269ec22b1a793ff611c85d6840f00ec103420980760822105c03b0415083e01d820e884b00f421246f78d821bda37ac6c10de91be636086f88de71b0437946fb8d821bea72fc6c11cbd083601d820c8a6f1b0c29b45358d8614d21d0c6c5074114ce36185328a731b0c29c4f7d8d863df236dc6bf0db5046601c8118823700e408d411f8072047a08ec039023902d601b80b4812f00a404b41178072045a0f6c02b03d9103e016840e87331b141cc439b8d8a0e6a1cec6c507390e7e362839e9cf71adc73d46df8d7e1b7a36ec6bf0db91b6635f86d89ec31b0c7b04b3b84c2097459d470b8e1600427fdc0c7019633827fcc0b500f23fde03d86049feb1aac71f4ff39b0619046ba4ff19b8e36fc3558d949fdf2a244c982c512d53fb621283f70ce53fae12b82550ce63fa625c84bb004d3f9e0c2817f00e2025a7f2c6290b513f8e01b803b05753f8617983cf09f53f7e01e84f49f57007c2258faa9fbb05041ba4ce7887e122a657ccaf060e339a7edc03900760d8241ec5870c561a6c0f985a88f2b1adc41e47158e2a1e52366c6b70d993f66125828a8ee720443b94fd79a7e0c1c6e646cf8d6e1b3a73cc2451cf13f561c8817c9fa709ac3024ee58952153c295483d8d9a3b9441e4fd18a9e1b8a7e7c4e50ce53f3635e8245078a0e127e5c02b05da0ed418f4819904e129c40c4fad886a3eb23bac83f0ee93eb67d680509f930a9c15683a09f8f01447d680889f8b00b42674fc38962133a7e0caf515de097c56a472d805e20ac396809a9f7f04ec1ae4fbd8d821b1415683e68e37207c38d80509f7723ec1e489049f2701447c981d49f7304e40324fb789d6)) (q (ReplayFast.packedGroup 6 0xd4408e811701de13ba0dcc3630f1e2e9c09b8bdd00662ec401a8bcf15ae44b406e8bd907ee3acc278918717c6045c2af81b911413ace08d8eb30b72461a1fbc03906aa0d3c76e84ef0ce63fb41fb84c10b6e4806224848aa25b1e3c5d381370072212c0324aada25a2f92277c4ef09e219ca3c7cbdd00662ec401a8bcf15ae1e3c27784f10ce60d3c0e68aad041608b41158be5178644b635588ae955b00d42118bce8f1f2f748ff8033176200d45e7803f0082010c89685b50b722f949008323068a2f0c355836d0f1e2ab2900cad700662ec490092039786233635588cca40304e48b7811b05e203c4339512d80662ec401a8bcf15ae3a648968ea31d9a167a896c03906aa0d3c7f64eb180c6109475883f706aa44b28ffc56117c53b5676a912d022d47f60e281eca3f719fc7b54d57853a355a8fcc229046e1702271c4a909c547de17c8255073147d62e190350b7547ce2d082330b3147c630b84090b4111c606b80df08e147be0679026a3db00e401b81a4a3d7110c29b51e987a2397a8f3c6971e09479635290aea3c71ccc3aa50af895e42ba73ac695095239d28f0d03b0dc539d629f8e74a3bf04dc08c4ee79dce14ba8eec6351e59409636590250d59476e2d386ad082213fc27951d9884642b48e984fd0b861c941168021040d475e3f7882ea3ab20dc3fe8642a3a7108c35284f29fa31a547e851d18e362ab2146c619051942c636290b0a39f210c3f486aca22309241269110a39b3ddc4248f049d031a0c74051cb85e20c7a8e4cf050bce0e128e3c6af0fd220328e2c2f307311c864018720a387436c78251c187e6103c1f784f2a37f0b8438f51bd8d821a8c8ddc2eb0ce546e6312860b092a190a8dbc241070946d62e28fe49cf310f473c4f818dfa3e028d9c1c5040d46c624f8f62a35f19ac18c50efa1de210a8d6c40d099246ae26791a9895e14628d3c13f234b03740df51a39cd23c1241fc6250a9620fc37151a185e20c6a8cfc4b120e5467633d83a70d99466e0b28f60a3331034267508f8c32423a8cbc83d03e61e363fc878d0671465608c83dd0235464e0c7834d0e49464625280d3091d463e14e81f4a31b0c1c0ea518b9d8e10928c4c11b230f03c40778672a29710fc31c914a8e6b10543dc8734a30b04ec275811888ef039407d446f88ee17d4237518381f646061b5917f8f221cfa8bec42707da03e43d783fea2f716940fb5179803a025c341917783c645d630c859aa2e703243e1849aa2e3030409580ff0e7a1ca47ae8001010d45be09c822b068a0dea3b7c5a503ee106c3dc876e9d8b103c30b8ec4a2db1d0c08145b18b6213a4212516b818200c48b4c0e50e39459e2fb860308e5459609e80cf21f1123634285a0890f121c24651398c5e1bea3afd1390ebd458e2eb916180c614628afc05f0a31431603190c4a2bb040c00681f4a2b71ebc07c51598962455e0ad8534a2ab157c2ad8e50a2a7110c7be4ce78c6a339a8a8c6610cd2132a8a7c63707be1be28a6c5f10bf611ca8a5c61f2145441629091048f5f1ebc3a051498c82396a8a3c06d0e5943fe30490fe8efb1aa408a877d09f545163538633040a16f28a1c5f50c060a22234c6810dbd0d7e23084690c090d5e1af866b06ad450626184c50ce544fe09180e501f244dc04d513d887e11ca89dc7f70e4144e63b481f6a1eb033487a51378e761cc289ac0f30ce544ce07280f8a2630e8c0c0472b809a012c02781d50ece1cfc395912f81f6001c042512b809a012c004800d22550cf61a4833d0ce544b61a78672a2570214894d0c701f1449e07380f8a24b1ccc3f251238946175487c5121903a447e3a2873901f144760038086a237013402781d901fe44663b3873ea20f01a488351179f361cba88ac6190c0a09c42cd511394fa29242a18a90a19f03ec8678104a2230bc4013510f8846175a886c0690139442e025804f04c20b3a883c09b220e1cba884c0e9029a04143a38752a20f3e6c043510580d60214391c14d0e9e1c8a372c6bd0caa200c3cd88450dc9195632a865b22073c14880ce7f07093a4e7f490dd09e6044474950ff9e221b2a866cf27219943f63988747020943ee0e181d8a1f300b403250f79f6627144b583a5144143d60378096a1e702a405583e6a1e310fc82150ef8fd21aba827c54f209d138e34785010a92138a876c5d91e0943ae2a48dbc8cb319641c250e9817a02ec66750e780da026a872c0c9017e2e6a7dec0d1055a3ef473750e386820472870c34102720df286fc7a50e9943767f484f6a1b71fa442150d98386075286bce990b314156362825120a93a2636282f31d11430e17990c2a1ab04dc08e50d38c62080c2e150d181f6433e39c8744a19b18c430250cb8c5a1baa864c5f7073d427e128909e843f087c7ae4f1d87aa094478e866b0741431e394873ca18b017c16d50c3879a430612883a0a17f1a2c3734feb9fd60e6285ec20506c142ee0768118a173195c2f28528a16f092c1db8398a16b1a8c1e886f4a16717f41d050b185e619ca857c6870ce542b631886a5084616ea855c5ed071942a61d3881e904f1a8c31b8826a14f1a347d350a5848e0af2851c2470c094236307908ca14307ac18f509f876a3b5a843c3b5210d427674b852ca0271a14809509b8d963bf437350998d4a19ca84bc49f212b10fc823c631208d) (q (ReplayFast.packedGroup 6 0x4b0e17782f11e4d4b067878646857f3e8c3a1809b000e040a15bc2bf0bfa0ada95fc3cf210d4af62c386230fb90fde30a83f6a577078c0e852b98c2e11ca80bc2f3202d4ade304919ca56b19dc8f04833848a20ca959c5f10df54ac60a6874f0e6d44be072912ea55f062c29b5133824644ca922d24522fd4ab609c8341022d4aae2438e99250210fc318848aa553103c94083f109094a9e2338096a54b48d4212513581ea44d2951c457254301a49504e818c2e3a02950c0b9010d4a7e30b859aa53b09c4302527587da49d294dc55b0a42154294cc42f1eb9451e0d591470ead222e4458086a20f115c88352978eba06aa94ac069227d0a463c8836e850f0a1c2fb8290a52704fc91045af8b5e175a948c14106f94a3e0a09248a51b0fb420a528b89b61412944c87503d94a1e17f80faa50b050428b4881910206a2941d25f01f50fae01183eb0232134c20a528187de103a892c0bf0ab6148404d91250aa549fe22b8086a4fb031422b927b80d6021a93cc12b24b949de3508fb4a48b1f0c3e087a71f36491493ac42908293ec60928fb1020949ce11c8064a4e312c429c526f827e033c0df526d8f221d2a897c123223f447c897526b8172441a934c22b06e9499e2fa848ea4cb061c85d526380d202e404d526180d202e489f525f8e721d640d4525d81ca481a92dc45307fd3bd61258ef4a4b3064c912434386860cec339525784663aba92ac72d0ead494e25180e0a4a31a8c37b524f896214d2926c6350df1492e2709120a49308e41bf52478aea1462922c00b010d490e0e482fc8027004c00b8064862b0c541878672a2ff10a424d4eb5825a0c1475a917f01fd490622c8086a47f017c28c84af0a3548f640b87f30b5548ee3e187c10e763e6c88e80faa473013c12f912b03ae1d8c3b287270e7a021400380f8a46f3a6491ac6310b7948ce095912680eb01cc03a8604800706c43ac875b0e721c6c00180f8a4630a7404e51fd844e47f2917c061012e007c207522d825e10d438e522b87da169420b5229832e409a913c27b05ad489609d90baa44712bc27e522180520354032521f88f611fc302521d8ae612927dac6350df52a9e243843f090a453454bc6391f692a561ee83df040d2a4e54a8a97154e150c5494a95952a2a5a2c8c6350b221be2241c4810906181290dc0e722f9486626e8104a42f039c18380faa42b009420f8208a25b085c8964fa183563e8428247198e321e441b55213825200c421c821ea423039c907c12f01f23ebc282520d81da1c9287dc21321f5482e11c82310b35448609180e52241482606391d0a40f06ac76d80f8a40b01b404e5203923624141e38900a3ff28641e389f2a2df0c1409680faa2db048c897c0e5020544b6194836a83ab00340ea508f86124362801c0cd1f6b01bc05a4fa980d602127c9c31f06ed3b7e0e18f929d671c6c38b87270e7244ba758c0d117bb0ab416d4aad8e92041247bc06100be0dfa477c12909b6233e0828fb50a09233605c8f5c915f3e8c04e488b82a206aa440d16d0ead21be09281048fcf08cc14547939f3602122e9c0d908ce12922dcc14100ca08d4118828a8b6f08241ae4591832e123a283c3bf07ef19f436f436d82c6057c01343558c6a397a1a7c6250d163c120fec685211d06e603f80f302e1010601880411721011676f850480832b5c0198bb1006a2f3c1aa85b910de461c2da83f7037201045ee884b069e07f48a085990b3e18648fe404187ee00cc5d8916f17862b5c01a8bcf06aa16e443791870b6a2f942d18041008a010c35585d30fce1f143c987cf0a0e164408d832306d913be0e682fc86ab06e40198bb1006a2f3c01c8ad70b6e0d541a788810d0613ba440c683006a2f3c56b8fec90eb18642cc45b780662ec401a8bcf15ae16dc1058021039a21bc2778eb1023521be34181b8909704ec275811a8b6f00cc5d88ea3175600d45e780630b6e2f7427584250046046a2dbc033176208ac5e1822d17ca0fdc355830710e90fde0dc8033176200d45e7810115ae1a1c1fb84eb09de2f7416f834f039a0bb42db820b041e08b4115900317ca2f0c3558881111623dc4778697078e0ce47d48f208b6f00d45e7842307ef06e43438033176200d45e78ad7115e0fdc09c813b1d622f0c5ee85b50d562f921fbc8af03721a1c0198bb1006a2f3c01c8ad707ee0d441aa834f068a3b747f68bc30b6a16dc0fe820317ca1aac5ee8519063a00ac0328f270946122a2c8c041008a04dc09d8ba717ba47fc2844507806a2f3c020804509a613ac2838bdc837306e43428035179e16443c78bdc8b2300cc5d88591068a2f0c0dc886f060e2eac2c988cd17c916460dc8035179e2ab42758bdd10962f3434285911d662f92425c035179e2ab42758bdd17c6134c0dc80331762212c467886f225a00e42b0855f174e2f6409b80dd00ca3ae41138bc3060e2eaa467c4d3000a000c020804505fe1a0407d88cf0e7a1d043d687d307fe14142a18be0a25b001402080450a0a100c3d687ce955b2ab45ee8035179e00cc5d88ecd17ca06e43428eb380662ec48b79202955b04ec28b41b9806a2f3c0dc878f827613ac28b43f78236008c8c385b9084906e60198bb1037208ac1168bc3155a2f720dccad7006a2f3c0198bb10f1e2e9c1fb81b9178600cc5d88345026e0df21fbc137031e) (ReplayFast.packedGroup 6 0x4f2e9e58816a7f31a8479653f787ba397a9d7c1d30cfa41da5edc0e502464eba5b9cb7324d62f6a9fac3b907994fce09f81bea37f1a448df53f18c5e16ea851c61d21454fbe2488486a7db1a849f053eb8cfa18542d053e98c4e191a9f3c02d005616829f2c6a109e54f8e1eb8f88a7c318dc1ef86faa7bf0f7408a81a2a7bb1ef422d53db822612ec07b50a78b0e429a9ecc73b0f850fa60ac83e8a7af056484353d5893e15f29e9c3d91ee13c661778f18a7a3056c9d453cf8c6216ea9e6d2cb0ce54f2e2f5865b07094f26248857ca0370bb480d53c7886e1c6a9e2c63909154db624f936c873b0f4c1ce53c387a64cea9e0c03b007a170a9dfc60305154dde3119376a77b1d440a553bb887a117a9dcc3b720b14ede31185c70d1a16a29dac6190b394ece7d281aa911701ac060888aa763185c2cc53afa1a2040a9d6c0e701f54eae76d81aa88031f0c3d58400a38b171c34686aea1670bcc1e890b323d1149e1e891c48a47148c29346998b0e1a62994c2f526514ea62248536a74f4af440450bd87b242f29d2c4b70ce54e8e012840926714e8617b8026a73f47f435392370b814e7631c8449097e093c302539b8d4e17029ccc639089218129cbc61b08d14e5631c8484a6b7035c9ad539387b24cea9c8c15b23d5421687a817c8bd317a47d346998d323e9a3bdc79b053f1dec3fe829f0c8a07bc842538f8f1e121a7b7c15b1edd4e36317869f0b794e2e0468180a6e710fc9b9536b8c32417c9b59382a713093c10081d0a70f18dc1ed8e5ea70b07bc2de5383881e417a9c0c49f22794dfe0118170a6fb44d40b850a18d0a428284fc3d3213d4dee06b8096a55b03b4956502d83e640b29bcc06100be0df29bbc5c70c894dd663c8d910a42363a9b9c49f091511ae128839c873f14d429b86710c060e7a231c46308d618129b8c3d521814bb62c3869b03e64bb29b7c7fd0c8d4db621f8f4aa6d70fc430245278a4e37029b4c5f10bf611b280bc6270c890f361e69016a6cf0fc42074ed787a63b5a9b2c59b0b3e0fbc30b840ea6c717140e9859aa6c300f421080269dff0bcc77f8fe1045608229afc7ef10114d7609d8118a6b708dc16e50bd8d4e42f257dcafb15f21c7a9acc039006e068a9abd281269d130606f82dc87f30fe426048319062180c29b53559002082a9a9ced30e4a13f29a8c40f269f47cc2eb8598a69b2004104534b82b20e729a4c159073547168e285fd1cbd40b634686230b8e16a481686aea48b115c922534790024d162eb859aa687186413a93419dca166a99fc0d105b94cf60ac9334a67702cc0d053398b4247cc0f6533782b2430a99ac2f3079e0e827a5c6391e954cce12883d3074140c67e884a90a9e40c442051af8cc246ba998c13902314cbe10286a7228a0d642e283630d5d4cb62e286449daf094476b532b8152121a994c24f03fe0742993c5e71e093c6633882f11e3214e225fc4bd06da14d429b84bf089e009a992c20303a112f625e9323889a14ca990c61f08e93e4e7c98318a60f009c01e9306a3cf0bb480e50efa1de0d3a85ad0b50bfa479a7b8c633228a08142e28f70a5f320bc2f392f8a1e3127c878531f896e41228e3d1c70c8940ee81d8f04a15346747b990a8a36f0b8c1d291b6a63b0d9434886aea47b161c91e40038256000a7f5c6c51fd54c162ff9304a09b182482653018c124c02922c0c524894c6e01a8f5ca40f04ac9035183825a460a3b7c42d0edd46b634191ac9fdb00f47f651cd8d2e47328f8c3bb23e13ec60748fb0a24b01b489252b58d164ad2883c0bf220d4c662ae9278a62f04940d5516b824a45aa98ac6852331465e34d9196a1af185c86b46558bc61952984c2e726114c1e3179306a5d704ec97543ff88720ffa96ec12d25b93e5601c8f94a42f04b490b5313817e439a988c0bf013548ae219922a8b5f08b42d7521982524862847c213211d4c3e09580f8a2cb08e48b2517b843245ea8c6c21d23194bce06b92f2a5df04ec9774469877a11a2923c13f248d436610990d88a0f1854283519381de464a869c6a721a543a605c910ca1cb02fc87450e381964392846c13921c522be304908c905b1a4c416481d82462072402c6bd10091dfe457877e952f033454b51b3844e46ca020c02f00810d561ee8354a2731a7c89c505f8d0a417a986c61b1ccd3b860e28ee0a61718e405982c0a39b0f1c8e68ef0a61309041e38384a60f1a7c8fa5305a26a01fc0b851e787a24712826d04d23cd4b2e17892caa60711047c3815d073d4c0681d91e6a5ff0efc36e52fd9eee20ec36752fb836a06cc03252f99d360e128f8c68503d6201c8f8824d0492472c01352f78bb2178488152f58d4e170a979c22f04ee0b72978c22f03d94bbe276811aa5db205c3c48332a5d70d14273811aa53f4a7c20752e9886a032c38652e78d06167a972c61b0dbd4b8e2fa848aa5c3039c09780f887ff04d43558508800b1eac38d800507fd4b7e0689026a25717f4301848e82a3054476c472ba2561caa96ec30701fd1cb60d592070eae001c39652db8566181296cc5f10bfa0a2291cc04d009648e296bc7830eb94b560e78258a54f036495352d3846e3de2968c07f00fa1812967c0dd09494b3614c9204a5970bbc01352c984be1caa92ad25503554b1e307843d0a82116a7cac1371f294b1631b83df0de9)))) (q (q (ReplayFast.packedGroup 6 0x3f944da860f0a4a26ec98ec4b109951ad635a8a56a15706dc0bf46b58d6a51bc42084b7078e0b9c53284a90a9e4c7453d90ab028a05fc0db8918a15739f478d90aaa63b51bc35a8a65263a210478d84b70aae2044a338a46a8e31a0c43a531d86460ddc35a946f10861a4417386bd14ca2714254854f06ca19e457e8fa695d71c2c3ab81ad0e022baa35aca5709a61ad498e8a7b13b6271298ec8430fd21e2c1e3869105ce0d9433c931d066a1ac421c81291e8714143e58f238e7244ca35ad471108239f425b83c705ce22dc35a8363062e07a40f5896b04820e340a28687095e132c0bf81830a1a488235ad46f28e21a1c2a584af0d223d0c4208f1b10861fa435886b50ca217147918fe5148d51c637085570e0651bc2a5832306ee27141b28deaa8df29c474e8a56a8db12543058646a8d7189432154698a7e150c4b754678d0a10348d684cf09920504338831aa1db208c410870f1cd243b2a32d2d7035140f63418fe5081a171481e84c6a137152c29f909a919f04a446750aba15614c2993d13505f9468e30785258a82426c7fc91a30a4a20bc7348e9b264d51861d486748d031a0436d545f8cf24c72a21c6bd0482183440150a38d7e428a984d0f526f6112c24546558a1615ea2f5c247051112de1d184b70cea17ac32a8935926a27124efd15f064117ae1d185eb0cea155c25b8241261247347bb862910923e0c2a6854b13be29c232ac3a3078e0b9c34886550fd21e2c3c283650cf24c74185833506660864558873f22652ac60e19468954b14042b649df88923df45588aa51256108ca2145eb874617ac25b867514f5227e21c871a8bd717ac4ef889f1d3a0e8c33a84b70702096c98483c11eee21247c189db14e2153c53249df874619d425b89348bd70e8c33a85eb096e27124edc4af0a1641ca4d2cf7710921e7438884a90a9e1bac2f28530926b0eec4b548e38a1615fa44fc4b70746295c33ac6910ce91d7e83080fa8ceb19dc77845eb8cf2518225bc4b70bd619e4a3244b78bd619e433a83a30d220b9c88186bf04824c248e68f770c4a18a44248f830ebe155c53f854d0a9612dc74e89db156a269447288e328ce24d225bc9d31192232c5518929096e2aa23afc3a326123ddc4248f830482473431486250bd619e41de889e83b3070c3af81d893af29fc53b8a6d0a9e1d2c530489f93a6277c4ee8e9d13b6153c4eb874b895e51aa2f5c3a3078e0b9c34886550fd217ac253874b0cfe227c1b29462913f51943a583a30d220f1c17385eb0482227c8e686250c52517c2538a7f14da12a4530946b8a16474aa32c3bd077e252244fc3a304824c248e68f770c5221247c19465113e26f42a589ba913f3e0c3a583a305ce1a4488186bf113e15342a5898914d6243c44e889928ce296a44fc74b07461a441e382e70bd6440c35f8a69113e262c53a88a3095229744889467a3ca108c05992c302d951961d1945f8d220f1c173945f0bd51d2e1d183c705ce1a4432a87e90f161e14a328365263a0c2ca3086b1066a0ccc10c81c30a02519c40e874b28d31d9c0eb5467874609048e6862514a551961de89b6a8c73d0c358546187461a441e382e70bd619543f4878b06ca4c74358833501ca10e426b920ea8bf129c741545d8e8621baa2dc42309f9516606587169de30b9c1e392f70d9a3bc478c4715848e0aea1bdc06100be0dea133c71504cd4c9e993838ca277161c89d883c906707942cd471f8c5a20ca174c58b05d21c7a9e4c6ad0c8613fc9e454578c2e1104a2b8026851b092c1465457881211b216ac24b05a9515633486f2a7331b0c9cc4f19a5ee40ea778c82f0bce3a6c77844b78d863c6425b5453848a513a851c639214524ee2e3893aa8a31d5c0d6544f870a3dcc369543580222baa8d1d4350bb6178c8d186caa603189498053858c5e1a7c9c2544d8c121b2a1fdc41d07f5509e1e594048023051c0a48010a133509c1a74f19a8860bbc78c842102d112de25b9098a89709048e6544983e61e643c58332a88f210c37541af845a0ada053c061014e4062008c0110eba06b60d68047035d51168c3811ea8871a9425b84fd09e65106085851aa5d31c2c974543f8b8e50f64028f9d107950ee09c811aa09b1894826543987720e7a9a5c25107724d2a106c22d041950de0f993b6a86b1adc40b8fa7108220d487654338b8e169aa18c68b1ea93a5e74b8fd0a85f18947e8542d9cfe0d3a9e7c6a7279d440e1e4862d048a440aa15c0b30c7250a67a586030579509e4208e7d236d509605981a2a8473e7c08354218c5a4ad2876d0ed0d95507e31485aa925f153c49752fd874e4bf2a0ec7091f19420e17190832339506e3848f84a83305fc0c2807102e1505e05e92cca7430bd49d0541582b614ea86fd0df0aa1504e3508672a8234fec75b8f52873f05941cf47719cd21dc28fac4230d4a18c48fa540f874219ac37d483990723fe23bbc5870c5607cc3bb540d8e0e1b6aa05c17503453a561ec8e94a81302cc15b45eb8d7217aaa03c3b91e654f2e35e8e7d279520562a79051102950163168f04a80739a41a7540182ca47aa8e4c6250c1240ea8d1d1a3105d19563cc86548bd717ac32f8fa71eee195642191c88bd717ac32a42a381320a8a9ffc0ad01014ff61da83cca5fb4bf440f52bf82b24afa7a7c6c10c6e3d3a9fdc6a10ded) (ReplayFast.packedGroup 6 0x3d262a78f969b2f1a0c2cd44fb849e4e621adc1150d5218e405983d91d2a068c6cb84fb03fe07ec76f90dd09ee01f433882bd10360d6a76fc13f00c913ee1ec877d09f64c2c20e82532741365e059863901ba036ca144d858a1612bc4154b018dfa3daa57dc44708492b8686d8fd095b3084c76f4ab18e8e1dac8ae439d876e0e723afc12f01ce1d7a557c0d705b92a8e12893fe907b0564999480384520b0232fc65f15220ba451187f187720fda3c3d08503410e7612881590739197e32f82e914461e1c53985411492185c32f82e914461fc43c38a7314b21504524849f087e3d223f8c6c714fa444c29f8a73233629623c3c16527510fa685b83e92039197e33b82e914461a443c38a491ff220d441787e915161fc432f83630d0e296232fc6c70e022a2c33b86af238a171454290ad14ce197c48d47f18cee1a441918377284e271c35791c505c2171454288030fe120e6062922c9007296474e8a7309522bea3f8d0ad14cd1a1e1da868720cd1e1e33b87f10f0e46d452c47f18d96182454547878cee1a4441b88350fee1fa435684ff0c2e0ba4511843f20aa517c4e382e914461b1445e88b9132a20f45428ec714b2412c83945e38e2220e22eec40d0991135e76d80fe895b0ef479d42e9896e0ba42568677132a177426b896d0c220ea47e686cc8bbb0f1425b8a590cee0b9c3489481138e2aa485487990bba183c3f484a7207a292226bc4b714b222e445e828f8776417c14790a108164442256c4b714b22a44a3b896d05d226541e2832307020f8c54582d7058a12b46cb83bd06ee509c6c244ad896e2a441d183f6866f10f440142e9896e0b9c35e83810d220c8ca3385e30d8e19dc38082e906ee509ca408b011b9a0f0412d89c714ce2a2c95b88350f0a1e2c3f48fa70616517c35884ad09ae04bc07c85cf066e2ac439f42e98bc61b1c380867728ce12dc173869114ce2a2c304947f12da09041d486cd123620d441787e91d360e143f8865f0656051425b8a6714b21b1c380867705ce1af434883230f0e129c25884b51f4e0ba45398ad9161a14fc0a38149023604dc55747878fd219dc81e8a49154612a43c34aa39f4e2c342a087878a6a29ca32fc6770d6213fc2808ea114f9178ea3384b705ce1af43488323290a0ddca13947528e625b44e38a9115160e94120860d0cf219fc30a902f0e0e155c55184a70cd2197c2c385e3150a18cc3c385c50d5e471c41182cd1cfa1fc448d80e7240e06dc57047879e0647f42de465f8cf2197c40b878710464d8a551c6150d7e12dc45e88b914ce2a8c254939d14e52a8e2ab867904820e9425b88bb05ce1af434894631046208473e881715f61fc448d81b722ae2a8c53954638cfe19e43489462a90b12dc5489483877a0fdaa39d475096e51dc5485467896e0e0419194730d8e1c04a3a946706ee509ca408dcd078212dca4094270cee0b9c34889c715164adc3418619106a1e143f4936386164d8c3575481874e271aa33d47328ea1a1c4ed947f28ce0e8c2578677096e133c1fe896d14fa2a2c308840d0d9a29247428837092a29cc3de92c6a8cf276c363870128ce114436384b712da444c1d48dfea8cf12dca338a48a8ff51d425b8247117222f414741d9842607629d1c617274539d62a58e74a83f1a4ca0f532585ea4c92975c0f125d5459601b9164a8fb3abc0328037090d3d963328f64a8f706dc471547980c21292a39c4b728e62a42147c6190776417c0f5828f2142102c04692caa8e751cc817445f887a14f422f5477877e187630e8e66a8eb12dc52c54738e0e12dc52c93af8cfe12bc28584ca8d671e143f4830b275e1aca7cecaa91f3a50daa24c2e728922aa2a30c5f11ea5516e1e288faa84f0d944e352ff8c3a4bfa9f8c69f27e1176e2ed919ca7071bf448c53658de63adc37b5323a3664d928f8c1cb041d468e37e8a88a19f18bc34f91b30b791a061de8680a12318549f3503f816605b27e6cf7315513e0e31186429d270ff42e2900c95d7260c162895a95cf0d944bb4aaf8b1222ec5754aa985ce3f32551c58b0b1205240a385210e171c2ca288ae693af1c1c8174999871624a60a2933a9197056c0ce48c981ca433a310c24507091496352945a896f275c1e38691096e3c1431094271e423e0c1a7903f0a4a2aa4557892911962664464854f01662a8c3528423215a170c243848f045a0804251844b00ca143c74945258a4a40fe4eb83c7096e3e0c1a7901394ee152c5364fff949e152c52649d7896e0f1c1a786b59d3a294a33ac3e5057114962ab83c7096e3c847c1834f1d3a275a25bc525096e0fda292c4b7078e1a4417383810d6a19d4a3085251f66257433b88430fd23ffc4b091a312b610347f2903f09913ffe343885910b619dc420870f10861fa4258919f207a133c27f895b08161ac47ff836312c60c5c28881e903ca01941b681bd02fd149629286b5212219dc42187e9078e1a4417386850c3207f49f385c50d5e0d8c8098a4d234622448f88a38a02712dc8098671264641249c150918a4a1ad433a83a7136d149635a8675074e19dc42187e9096e0f1c34882e70d0618649f3852506c642444359473234626d4740840d012a40f40f18475088a3cbaa39c4b705ce1a441e38675074e14941b1909128df3a744dd45258d0619dc42187e90d621abc27f85c503fa)) (q (ReplayFast.packedGroup 6 0xac7ec4fcba12222ca7e1cd9b16a2098c69c4efd8be21bca3bdc6270ef5016684880589b4f1ff4015802d27ce167c303932c918b115c6d348bf85c6440a02cc0591165016e1d3889280b3016c02c489387923bf2266c543092a391202dc05b005200b492a802d099a1a0c45486250056231433b88bf0b8a4b9a266c683115218942668fc31125226634a854d23c1224e44988c311313bf612293f08f2b0ea43ca4ae19182217a479c6851f95239e7aa8efd28991916312864491b300c48b448c78c4a18248f048c180b2016ca8c88d92122548c46388c11126153c7d588b2899b00b4257850b0999236674e8898918f230402d9523005a546446c90910d0623cc2678a870962189447388c3887a150481848c180b600a401688c124aa2312460c05b2a4600ac016951b21224b9c34188c70b8a230c33b8625117f1a2c01684c92a32133c27f88bf09621ab457088c086170d94170830aaa4f195c7aa405b8d06016a7e2c54b2861016e02d802d2a4e3f12a95c43f08e9548e02c88b9109e548c9f05527895e549aa94c5010d1e1ac2a93c51909913f0e0168fc299b718243684c9f993e0c2466d55258ce2133aa91c02d2a43198433484cea89f02cc895930a911f1b1c384405980b6017402c888ea22f1844a27510d80d202e488b910caa3f02cc31c83d9057a0adc30182051dfd5476354868505d61e7aa8dc029005a4952a8cc02d0a161322792c6091e49424633e9090aa2f00ec01c86710cd20d82a8ac03b006e180c2fd82c0aa27059c17d933285570aac16d48cd805e233288cd18d2232485aa88c17d02fe0a1404b4881824a2202a87c6a31d3d54368568a1aa2771a6c89d550b89a6448286fc55d0a42138486f8104a2e310b48b8550989fa1462a83c0c703615416863927aaa07039c903550188523d72a7fc42d1eb94eae9d580fea9fb3a2c8b654d381a2534aa7dc0e70e3953e611c90f8a9ef137428254f588a245ca7c8c43509363e4428252d783624b5c16754f389ba0112a78c06f00ee060a11dc20f047553be195912e919f03a446754ed865a44ba464c123119153ae3948084a2d3048c8b451098a42138488454a9826e52a2a74c7472431499609b9264a22f445c04254e7a3c60532a28c74328a153961c183ae923b24744958541124913e601c803d09f152ee3a194baa9c7169450d54e18aba4c5aa6fc0bd05364812a6ec0c70351536e03580c30109536615d83e0a9af208c35654d58eb21ce496e54d3855a48a2a68c7392465533e22b8088a98f039ca634419a2f616940078418a99b06340df54cb819206aaa2cc43528b1532600480849563027c5588730a98f04ac07d5465818e519416754c5806e00ec16054c38c8a3c3c83b54c181fe00d42169060a89f0904a2754bf813a52f67d194bb8eae06a2a5cd4a715153ebe7d78508a96f08d426054b58cbe2a3aa59c1911d4952c60c784f6a95f018403181bea95b036ca5454ab860e460aa54c18f037d529e4ca82c512d94c3e003930ea94b18c421192f49ea304ac0d44ab99ea22ae2744c4af0d063a22a51ccb3166a097c66c54a193120b144b0549f9a4e39142b18e56a93b36e46a7825f16e14afe2f892e29fc3159c71f4f5180b63f841e78f5104564afc1bf51d5895e3cd255cc3cf0d520bcc7ed815926662ae2827c4a9209d3fe630786770b8e47547fc549b8cc2198ca4b52678be2499a812c6772049526631a843f091d495e317869f27813bfe212903e958300ac92b4ab9822a0f3c99a825504ae3bfc7f48524956b2ad42a6854f15812ad655c854b1569525e01c803d09f94d4e3359352a4ab127c237488f911e2244032478d80d249521fdc43f080e0fea2d5c78d0b5551261d4824107924fc63168794934b1a544d2534b87a64d2a9e6c5411ff14f161ac819506b93e5e33d8f969e2b10fc9e2482d9e423c5441653bb85c619eca2746538ca61b329d2c6850d86113c9e646eb8d261baa4efc9df02f94be610192f4a5ef1a6ca2444ef8d4a108c31885250ce6170c08a918709dd4abe22580af091d4406307854127751e563ca92af0ca64402957cf050c9a1e5283bc6090d99179630a870884ab0be412a83a08a5b102c267452b8a5a14ac2f286570dd5414636b90770c893bbe828852c8f3f1b0c9d2465d8cba195c1e4879f1ddd3c6697b8f1925f21b32221c443255d197e32f89fc9d1f10fc74753238d3e18bc9f893230b7918867b9862095b300cc56c5495943609144c65493a7c2242a779c68f1de552460e38258a3b71a348ed4eed9dda3d2aa47c3c90796278aa46d36d130909a613480c304c9522e9b68988a91352242b985751a55522672485771a29521e20e8484a90b13fc2488584a8ff3a0c51e54759dfa1ba232cc5250846411c86981131e4d179e37486e70bce1962a39c60309020b02a33c2c30579518e34b86ea8ecf1d9c87d54298cc6198427e50d181ca048c86854278c4a1ba2a0fc0e727ff04ac9414ef18d2e3bc29f7d1d3288214928ecc63123b1409634686090b8e40928ebc609276e475c365539983de507a743d431092a3a1a9bec63509094d8e2128484a56f19fc267519ba5a24df28aec0db05b9455e8639132a22703b4888c07702e143763129030a1b7112481f50b78ada10449f750858a923932833c54d20ab1a547aa4f6182b63d827e6c3dd24a1) (q (ReplayFast.packedGroup 6 0xb642a590408dd3152c16c86e70dd21c4485c4ab1842a2ac2478c32b020d211e31892f5083e02cc1ec82c104a6093c9d08027021e42f23fdc3c921950b662a58847217e0b6454086e90c5a1b9c34a87fb132227e479e8a62901f0ef44e046eb938646dc4b442d98c521baa14fc35511e2244c9c386a3064618bc89c93f723d20f0c74586c71c52244442888fb120a091448b89150cee1a3c30490a905b20a7c83b93cd29f643c4484429f8c4e20dc41a87fd053e1fa432182c705921abc35684350e3304d438c42d9920a182485488ff0cee17142de81ef03fa23e4998880f05b241da397d3bd0e5d38a689c90450c5e4fdc92b8e291fce2432773c43d279a15047734fe7a94a108c08984bb04060d4427a8f270ae6411a714d3871c513a2e31793f71b4e4112714c65914b9369e9c1891091e323c46d3862f27ee4e1c2a485570cb224326d3c8f106aa244a478c54b11e22a1247ed34d06ad23c6478854b0a9223f255dc107135b3a2c93149a180ea025a47ec5570526299c32cc6a70c624f04a528423040623f4089866d1fce112c823848f01a639bc30b84a4822742b4a52822d0406108c3538631278219642798525022604ec7938015091d23f608a8aba91e3152c2a488f10d4e18c49e089ad134223f4a528423022a080c55dd2af1fce13f24d6c6a70c624f048a28e61040a3cf420f893107b2547c059930b28e6122c1238da691e326b455d88f106b625022d9c5b31d4535161629016866f1aec19b4d0b9a8a342c2b28d089a8b159c2b58e289a63354c6a285a51a6154fe5938b7709ba2da2a9ec23106e94e9625e93a4aa7702745e7553994220e9c4da54f3865a2f6aa3ec23121c13e3e84783090eca1cf423b4015802a3e3a9d2c01527494bee00a92fa8cb3005432c435b802a0d6a76fc0151dbd0a3e00a828ea8af0054a3e53b9802a515a9d0c015274105a600a8168a73b00549dc5361802a4d82983c01527394c0e00a9306897f005425f4f95802a3e52969c01526054b0e00a92c2a59700549655059802a41621b6c01506d9433600a92d28b7300542dc504b802a412a7f5c01521993fa600a8fea9fcf00547f44f65802a3d927ccc0151fcd3c5e00a8f169f0f00547cc481b802a206a7adc0151f0d3cbe00a8f5a9ccb00547324f27802a3c9a220c01508813cae00a8f2e955700545554eb9802a3caa757c0151d7136a600a8eae804f00540134065802a01925a1c12929e523165a188c51b6611546d448c588b223125a1cb4b168e114c5a15537842a08846af553596b6097c69f5533a8be46fe8df8820a8271b04a095531a2be4872a22c6690cda198ca225475a8ea41daa97c6370c5e08227bcc0151ef154b60938102a45f119c0f3922eaa0300d4a805519886a5462939c13d24e52206074888080b30b8c02c54e1818253829ddc3a727754d4e3389352a39700d48e548c18a7a2302a59c0cf29651976316865c954705ac55154738c7251ca8ebc67723ad4bde1e292f688ef048c23b528d81ce45ba41dc427251912e6225883a87f712e41fd53db85ee4f6a8d0c685234146f634291bc86331a1418c431f8d0a0c7a18dc685063547be0c491eea3b31a948ec4ea78d0a3a9a97ec67b25f946fe33c91bea1df1a2c877476f84321dbaa91c015046e3e629d9d3110ac64eca904c2212411546e1a29022aa030324a804aad824603942709091155954662af885ea9f72464998c905075223e22f0c70f1cfa0b8c8ce85e1070942961ed863721490d861b0835901e24cc2a29c677150d12262f885f5091145f6072812322f94fc62b28d14a7cf127c8028487152e45329c2c2e9122d4cb61a68672a55b070c88c4869802a00f47938868863b1a1418e527391ee06fa92dc1330ace06aa8f0c2eb23c100162188004a4ab0984a6d51e5802a49ca8f0c6a9215d472e216821ea2d302eca8150918e661ed404d800b082940a6072921888070fb421384029f970fb492d470d81721c327dcc0c101922dc27a1c6c505da479270ec0610bad369e00a8e5d25a52b86059863907a640a2100c0150c721a9421185c3207e4abc1008f271fd2044427e4aa5837605f24eac6770cf62752483c0c124f5240e21784371c3923ce09d84e70a310cce3f4878b0d220d94a2f83330b8a4e12460c495102215243ea87eb154922e6306823f058a0992459c12d29f522b649f8903078e241a454c1952559221634291ca879b05d409b80ed030e045c93291ef00ee0f34742817090f304a4082483b84a602c4040452f8f3a3ddc388883b0a5e177c3684869a54a10942d6848a90bf04bc26d8f4290b3005401c8fb8909f13ac42580230849099e195916c805b09041338aa880570054342831b234219c47b24015909e221400a802d20be00ac42c4607955212367b98e6c805700ac7e583a915c23f2c00a8685115a19dc45486cd0c4e0b146d3883680570054015802d0c0e1232427c8f30029016633d83a728a500a633d944c802b016445c88c110be22a4427801505860b1442c86190051213e42788a910d20d5484888c11166217c4428879114b182402ec3c5215100564548fcb22d221a446088ad10be18241e1867b1182005402e8627215222141e8820710f20d94348902d238e22942e2938ca2d300ac016805d1f6a198434f85d70b3d40c61838c9c9fb312a429740298052) (ReplayFast.packedGroup 6 0x2bfc70c956d18c11e0e09682ff01fe1cf43c18221007641b418b83530ce2089c8d98c3d05260ad45c7802f017a3d748858b25175f4a4c83943af84420b3c09682ff01fe1cfc3d187910e7a1ca439b874f23020dbc1d783bd02f205d44478aff1f0a3a8c18e866b05de1bd431b820e95ff1c244ed81b7037615e408e8c4f164a2fc493e8c58911f0ba43808b83193201ac073814a875f0bfc836831706a619c47518c3d075e3e14a2c8bc8875f0ba41d786c70e0231821a9c1370076468418b8117044e06d403242cf86a60b3c17f832317b50b3e1a9888f1ac244cc39b8fa305fe0b0c6aa8aff1ba22ebc6f6868707c20a4c899873d0f0637a41678175190a37945e0d24f1ac90b3e8368dcb0ce2516416781bf027e41ca167c0b701aa0b3c1308b54975f062c0c88c85282e2f02447c35322661cfc3c880e5024e0b0c6aa868705fe460c1b7832306560cb46b68baf1b0631dc61043b3911e0eca63bcd7f077a05d43848c77249e35f4a2dc1b71acb14844874c218de20d4c899873f0f461a1c16182ff20da35943388c2107c2516438486c7272e51dc73383b30bee098415d90f5167951662bb9072984306dc5e4c3f70e112ebe19183e505d2197c0db8a19119215346bf4aff86622f6a1a9d56906461a1c16182ff15fe30dc6b08353052e0f0c5d78bc1056e02f44be945b030e32140739205226e03f25d7c137019e06340df89db02392bfeab483230586355434382ff025a03fc39b873f0e723e8c3d18aff175e2f246108c4529be0f846308c2100660b0c17f86f128b21c24363939728ee0ef47338c3d0bee0ecc15d826121ea2c92a2cc5770af2314ca2c8c4ea9bf062c0c88bf1282e2e3a5e4d56f026e1b046b694df031a061c5e4941719152ebe36083230652308409b8baf29bf047408b86a105e242ba5d7c18d030e2ebca6f8c7695ff0c8c343956706522bfc70cce1907c9559e6c19567184155a61618d550d0e0bfcab4918106a555be0c781372ada045c1de91a0aadb04dc0c7811d13b6507270cc1b7031e1c1c6304aff988a559c70c43538d0a2bfc6e88c37026e063c1a983e5023a045c350918686a7063c34291e106a65512ab4c2c31aaa0bfc1e19181186e358414b95692ada0d6635182eb06b155b609b8979056e0634ab28decaad71c9c39d80fcaad337b4ab3c7010e0e0ef44ed81b72342477a8c0c12d230203faab2c685022e047417884b513b6504c383556391b2302aa85d50b0a315586275955f82761462aaec6c10d7e1c0aaadc06d029945567d192629b27455472985651cad356e13b937a997700d40198cba9a6f08741108d369aab356c6aa8223042a35826aacd5b1aaa08646c94d5b842e08941108d5aaab3358c10a8d94aaaf08641128cb6aaab330410b8ce8a8770d04a1d5553831e477a65fccbf042e33929e3c35f012d1ebe3d78402a6a704ec6d4526d844a4f1a1b5d3ad07061cfc3d183ac84cf048c195826724da0daa84ec615269d376e6c88ddb0c8237a21b3c2fb26a50cd62a5909d0dc504a61b3833502521ac2aa8c5870b8e54caa9ac40b004d2ac614c8ab0a65b139c99647c388561f0a556c4291559455e24a895a9c4b455c0424e21825a1c725b2ce211c4a2df42298b649c4b115422b8e249c4338845b884591c893f0e10e82211a712cee7e18b3b2a69521e31a94868fbb09143ee51db880e009a329c1f323ad167e205859e891b12341c5438587520904308865307093a4e2e391da88b7182c3fe87bd08b63a4c321554f944220144fd554d8d0a1a9c8dd554b8afe15ecaa4c13d01ba4792a64c6190c091e561208794a39b18948e654498c2251228e6c24107524732761c03700291f0e05c8aac8f8308bc13a82dc83b711dc39e87290eca07740ed804929911eae229842f018a126c3e187c10f563e6c761924084e309c4a70c1c703d9233e21a88cea5df243448d854f121d447600d810f01690af603b807d05793b8e09d822b068a36a41058ee325de16ea20cc7690f6210627d0c1331f4110062178401093521be064845729c21d5c3ac87431f364474437554781ca21baaa2d18723bd420e35b9082aa8719ccaa0ccdd0c0953ee0e6820aa98b2e8465e8299199d515e62e832b1bd1029e05384a4927f4caca2b4509886a1422497c0d100c924b6496892f127d482601c803b06ad33760e7825900360bf2651c03b045a019251ac131241128362518064927317d42f88037007a123a497c92f126524c66418c930c823262496c92d12721524498492d8a9a152c49649ab97b243a45b849818bee17c4a62497b92f628d450683c5135525ee4bd89810796279a4bdc3c9078e25ea364ccdd060e328a328c2b308f618122efc5df0ca21b2429450d5836e15f2778c67b074e3bc2227c44d089e009a853cc5121aa34621c4c24507920e2226ac68f0fea1fa485385a709aa1ab2a55c3650d221ac23eec6270fb95296119823906393e0e30584951f0551ce0d081a50366046a9deceff07b2180c79381ff2615211e1028846a70729342a08a38a69b0c4c0f652bb84924aea3c0c6a90d4e3a623bfc0bd04360a6c16787810efd4cc607394aaa3d303948b750cb81863d7285cc129085653da820c0c524f51b8e345854b0dc517861d385e0a02f523c4bc83c712f93f9e074814c9d17290c16289829c5300ec0e284be85b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1d043e9873d0e52197c16786410586155c4ed81b7037606f41ff8b0b16ee2f047228b711c7e030ca44829102ea24c49278fa90a42527444e81e900c90a4609682230c820bfc83682eb0522429a5e0c12d05fe03fc3a087d30aae0ffc0db89db0446190434294590aee19b43348b6b2a8a030c1488c4a96ef0b3c3558b0b036e1904161817902e641b433894591c8a24c45e08e48961704b417f80ff0e821f4c2ab83ff036e276c34282230af215d4585915120e655143388c5520da05e45bb80c305211aae32f82cf1a821aac6f44ded98ee06126f4ceab16bf31dc5e448cda0e619c438483bd20d91aae6a0865f059e2d7c1de8dd102fa1aac061870916691aae17f812d01fe1cfc3c886ab05fe088c3848b35025a03fc39f87910e7a46041b782910646173460688cd01da1c940c98ba69bcb034c25246ab84461c2469086ab06dd374606c8dcb9fca12926a0c12d05fe03fc3a087df0fa61cf439487370e9e197c16782230c82155c4ed83ff1a8234447558d130a2252246e883bd1bba1c040be8b2f0186372c2618ecb19fe432c00092409b97030c09682ff044619048de8d831b953746320906d234205fc6778dd105d6046c75a80b7017a3014195832d174233d465e82b5245137761dd817718d6039c290854508a243d4aad8ba09ba304b4111864105fe41b48d082eb0236372e1488c049a8304b417f80ff0e821f4c167855707fe276c32f82230c8235040be8dcb20e62cc4061812d01fe1cfc3c8873d23020dbc14883230b9a301ca2288cd03262e8a6e5c2230a2215cc59a80c3025a46041488323181a360e076811a9a83155c17f80ff0e821f7c39b874f044634f41de83bb02ee35043368671063a35b46938d2118de130c07394891a0e1484219854508a243d40208ba7017a1c726b6c0d90ae6132423385970e02358631a89a09a831a1483984cf0ae64a9c6958d2718de019c29080e7029934f6342906d02fe19c403884cf19d307f4953402ba0da19c4839813f0d0a133c33580dd0ba606fc252818302ae00aca4b851899172d7c63bc3bd0e1130de1788685099e11949688f6496bf41b4338832695ff0cbc6844783856a46ca32fc2ff018e04c43c1429181fe236439f85cd05210ebe7fa836e864f1a140c285d3099d0b3e16783af064e33a4063812b05fe03fc39c87590362155c1de87091bd90c9e32f83af077a0b3c17f832715fe1c246964aff818e049c0729282864f197c093810104420ebc1dd83bd059e1a1c34282ff0aae2bfc69e918122660c8c19583270e6e1cfc67c8fa30f220dbc5af8c6d02fa322c14982b5186d2d7e19183a3028a05dc5998b5f23663fbc63b8cb096bf33e414982b516bd34f617f865f0aae049c26bc4d72a0d322e8d983e307c20c7433882f105de0674267820f00de43d4203930298ef182433b825f070e256232fc3af077a0b3c17f865f025a03fc39c87590e1253746964c2181b2129232fc55713b6197c33882f1062241cc1758511025a046c6058c1929aa541a32fc65f18420c7232fc9db0aae088417f812d230203fc19187370e723e8c3ac9507181633041948cf918ee31b464281990cbe322a642c9db1909322e0cc92cd17493216a22907b20e531de0ca8f369843276c2ab822107760bfc7f2812d230203fc19187370e7246cc7d187590526541c6058c2118da05f487a8c37974a02f49024c2182ee2ccc79b819316bf43a45d243af859e0bfc1d78ce916ab031c41fc12b0f07497c07f43afa0da0b3c17f8783075e2bfc2ab883e9103031c4404aff824e08848c09133065a1ce466087592a0d20fe09382210ce21a1417f8185099e0cbc2e9918122660cb439e8cc11ade54046b943af859e0ebc0bf46f7865246021d7c2cf030a0bfc11082cf025a03fc39f879106de1ce43ac873d230241b417586710cd64684343868500e241cc267832f107e00e4906813b005606540ad811b13b62b4c25686f7075d2b4e38487072566399a41fcc0b1892031ca8081b1189e155c2e9432f807a0cba40cc72520e51e0e167906d05d619ac18b803b1dc23a8c19785ba8cbf02f45d2432f830a0cbc0bf43af8d220ba432f8a21142e286441f8a10865f19c43428071099e0fbc96542cf85fe0b3c01d832f075e05e40ba8b55190a379406180e701fa1cf43948fa924f6097c22884571a7a377406e8065037612921d7c03b20da0c5c6e5866b0ce20bac77082271d460d4c5d785bb186e2d5413080c31c4a019c20f92ca865f0bfc197832304424602197c3af0d0e0b3c61083bd02f205d417f878322661cfc3c8873d0e520f0c1dd83a3024e08848c0836f065e0c9c5af8959126a1af43048677070e1b34a6d883515a6206457f4b5f85fe0ebc34382cf18420ef40bc81750f0600ec3428b5f111e2bfc12f8d53044e3a8c18892fb1d520f925afc03b0ce20c740e291b309723caa57fc179077a2e0c447d4590e111e0e899873f0f221cf439487370e9e049c110918106de0cac4478c8b16be1e0c70980c304be49ec6a084571d46382c57f85791f093086167906d062e00ec3388227175e3b843358ea30b76060c338866f00761a1426783ef2596165c9684affa3020dbca0d888e875f088417f83af064646023c1cb5f29b6322a1d7c2cf0d0e0ebc57f8782971f2c94a6d8bf095ff05d40bc83bd025a0bfc07f873d0e52) (ReplayFast.packedGroup 6 0x5e406e8291027a0c4c1dd83bd05fe41cc8a884c9096a12bc6838eaf246e0a64252845103aa2cf43828b430e7a1ca45aa822316661d8c93d8c74967b3ed4a59949883ab037409e8eaf05fe206439b874303aa52cc7da870517450a66193803f20e612bc8a884c901ba0a4409e8eaf246e12d4683817502f20c3418983b507760bfc0db857905322d0c39e8729167a2d5606182cd2a7e257a59ec2231d5e12bc91b85c1096a341c161868516662cf401b806506e24d941f2847f0b3617dc0e882b91e56019c04282c504be34c44c64b4381fe11dc0978c54967b499c2cd4b33964e35b45b442999d5e12d42578d0705fe206439e87650532030c1668b3921b22cf214cc2ff096a12bc68388190e7a1ca434285571d5e48dc0ea803700ca084414c859b0bee07447958067010a097c6a94299964a2dd45b382991685075640c873d0eca1cdc7d181d50436077487d825f1679206607f8477025e314a3b1c25f01110a665ba842b16cd07565d48c73282e34ba01fc291064e0c4c1de82c305fe00fc3848b55166607546068cb3166a528c0ed41d596660a4401f8327077a0a643848b5506260b0c17f88191a5a088c5d38cb3166a528c05e8069010a1c9c39d876303aa03f2599c291007e0a640a088f38d0a174c8d5481982823b0c1b888f302fa064c076881896631a142e988f3099d0a6601f8291064e0c4c17f85bf166602dc14c8b9916610a665cc8b3301a6017c0308327007e16fc1488313077a0bfc8399151099205f425788a906fa3ed41a28705198648dc6598ba71a1e34b42d2829903b12e6659980b705fe20fa599c291007e0c9c2df8b9906260ef417f870916aa301c07f873d166634846068cb3166a030c9094b339666030c3954b5585fe2d525d1cc61103a395426e8e36973304e4342885909960dc40be84af1b0516fe2e984c8807f0a44193831307760bfc4ed84a3093e00fc2b981411d5e2e646558d411d822e8c23e847f198216fc06182cd12ca25a42e38b3297472e8c6f4c0bd01862c5a5d1cba3001230346598b35259223626a0c55709ad32ae2518573093e155c1dd82ff02ee025c87a8067033a135c5d182cd11f12e8e606913f174d2e666a08d0702fa006c04b403f9d3a128c4ed855705220c9c1868313076a1a1417f915120e612d42cd85f10bea17dc6ed8b9902fa2e8c26b8b31009200fa598cc0701fe1cf43b2872b044637a446c8439166248e46554de9963e2fd412f81dc974712d4259803700ee11f40b88f2b0b763bfc0e8907906e63aba5ccc29113b6128c83984b51bb60c9c189849f0aae0eec17f8177012e43d403384d7180e03fc39b873d1f461d946f48223174602f416681dd17312e8e04d8ba3170a484c5cc4de998da2e9405e90e69bb704e4683472b9962302c599821b04be1cac46c4dcb85364432660cec11982343c6068d6d885a2362660cec12ac632c45998cc103864b225a1c0311685350609c86aa9a0f21641b8811a807f012c01f8d069a7b01a47124d1fa596009c0e2831e9a0f301c07f873d1eba432c05e8b16980f04bc0918c068f8752f404d465f9d7e347c686842b2ac50c9e19387c30cbd33a6a858c608f870a441938bc103062cb406e813d13b615d4932915120e61324338831f1d5e08c491b80650b8200dc3e18ce3914e171c45847c39c6e396c6308e5517061f0c5f24bc181ba04f45e08c8b8aea372a5e0d073099219c418f823103fa2dde00992a6965b03742bc8b2d09490c9e0c280d91b960a44193836f0282061406c817f00e2155c4ed86ab16ee088c0a080d91d5e0bfc26b8cf319863034899873d0eca2f0446c80bd059a2e9c8478ec3046232ca5e0c43319d2341a5bbc2ff09ae34b2355c85906e2360a193c36f028215cc8d4832686df06140bf807120e6132433890a1254d0b3e0ca872485230a44167864106de1aac6ef8c770d560a44167864106de2f246ef4b53806a53fa355c36f05220bfc35580dd16a600ac0bc817516ae321c06180e700d603f439e8729010e11442524b538d5603741b788cd243a2cb69cb8708961701b489f4b0392c60b144c546ab85221aac17f8ceb1bce135c2ae8dea95ef159c26b46ab86de322a26bc12b09ad0dbe3428291059e190416189db06de377c57b86ab036e51642bb86691bae376caa28c3310bf136c89046ab859e1904148855705fe33847fd879086df276c2ab868505220b3c1b781b70af215d458191511bc237acaa2843910be30e21b7c55705220bfc3558b0b06de33ac3c8c12b27550dbe14882cf0d562c2c1b783bd0aae0bfc2b9919f0f210006097843901fe3acc39e800129d52c2e06380c316591e461118791161604ac0978ce2961703fc39e87390e521d640d88ce319ca10e47ae8001116a226c2a080868f232cb45a9843900051aae1b783bb0aae05dc1d78ceb190e45a45e1849f21e90ebe1dd83bd0ae641cc33686711ada0c721b7cd3d03090d4e32082c316e237e492a893085230ebc58582910d5604b417f80ff0e7e1e4439e8729059e088c320918106de0c8c2e6835329061c247228b710186432c00088a1116a150c0434353827e04b417f80ff0e7e1e440bc906d2a160fdc3848c5106a6464c6ba912d1c190ebe5858291025a0bfc07f873f0f220b3c1118641119a0eba585c2910d56197e06e8dca85231aac09682ff01fe)) (q (ReplayFast.packedGroup 6 0x2c4c7138b53017a16ec5e84b13a2661d043e9812308721c242ab850509ba136c715481985220a6409e80d502f241cc338831f046236a4111864104c200fc5f78c4b188e04bc21c92e1006a1ce438b80bd171616ee01b922086d716ec1b582990522098417f8183077a0c4c44788ef10322c1e2bb87089033032c40c873d0e522c1c58988d904360b2c63994db16712c4e21a849316ea410464a4b07971e2c9412f8c1891df12d425791df0cbf06dc38445bb853205e42688291053209841b5832701aa05e4065813d05fe41cc8a888190ce21cdc18f8743046236a432f88ef042a16ec7578d768b7745b481483231ade3b842dd8ea291df039401888d9245a10a4718465f9b522fc462c8c5301ce10d42b2920f1892136462e43b381d223ba193c32701aa05e409e85770e0e1c2475294a9272e51dc7338ad3012e3db4276801b02350dae130803f05220bfc64880e701fa1cf4394836b16de030c92a8fa91bee097c1898d4c86d70bfc01f82611922039c07e87410fa60a6414881791bee197c62781230766012c05e82cd06d62f5c70594b30aae15dc71e928b1c8d0ece01f829105320984648865f189e05e46fb80d505fe039c07e873f0f461cdc7d1813d160e0ecc8399151099238f42578b1311b208547578d72962710ac75792371c592c1e06a813d04ba35341188eaf244235cc01b941717ad197e0bc8df701aa0bfc07380fd0e7e1e8c19385770e1252a436394e51c150c9e0bc813d20e6454425a84af2aa604640db8ad284c30a4414c813d007e05d40b98327160e19041118b71161237e4061826115c6314446c8e25085a01a4717923917b200f432f8d4e95c749940c380ed15c52c1e17f8b830186392c72c8e031626115c13080890e4e1cec23b80fd18c2038c932818715c7478408b4327853205d419384d18aee2f22193c3270c820a64148813d062a05cc0ba803f05fe467c8399151099212cc25a84af09a2011c05e80c3059a03fc58d8b590e7e53c40c487a302e20e041d644d184460bfc26880012266236439e8439085a1ca45b58e27010a00f491b80671a3d000662580011645134611184d111b210e46fa826116d51346591826118750c9e14c8291027a0c540b98175007e134419385770e124e5ca3b8ae301962bdc46c82cb22ae258a57bc493093228fa571cc3d18b22c9422b826112b50c9e148803f0532134409e831502e605d417f9073103212cc25a873d0e522b8c01880e515ee0c9c5bd8b750aca2c1a193c0cb1c4a0224033845709260c9c46c82151af92c1e0728b75086a483c26d8b7e95ef032c165922d16ea09846fd4ae3819630f4592826116a90c569328315095e1afc44744d182e605d409e82ff160e2dbc6fb83150186098462791331c4a1cf400480690eca13445eb8d4d006e197e067823100c90ece2bb83b2862b49940c391e12ac90a6601f82991d5a0bfc18a865f0c8239143b1c55d1c91197e72585691cb10c5626b8eac85330c540be83150cbe00fc14c8ae315ee190460291330e6e1d043a787df0ec6155c0bf94891bba344a57bcae305320c54605876322661cdc3f08c6d0aae05fc6928d29077a148438086e10aa52b8e063831505fe05fc1de8af70e110a6618a865f0522050401f868505fe05fc1de83bb076a0c4c18687090e02155c4ed86c1067a1cac89c81a1019a01bc87a88591d5e376c22883710042038c25a9187109e133c376846304b20a4c57182990c8232a465e8d0901fa070c39b876922f50a6614c8d171a1a03f49ec917e95c70bfc26b472b8d8246543779186867b276c3428c85211a0d141a4836106790c5632f803f05220b0c18a8ae316d20bfc0c283130e5619041118b2f180a32a4061923911b12b8e0c283bd0e12276c5714b69862a0bfc0c283bd1a821c225aacb25299e316257fce431c8e4c646274ae3828203b492c80e11a0d0c560bb8bc9052200fc32f8b55062a1904038817713b652245718c0505fe23245ed84e106462bfc574c77f25212b8e01f864115c60a4432f81410d0a00e46c182eb067a0c7c197c1e51e550c560bb8315181605dc69482ff11922f6c27083231a1a4a44197877f84620c7a18acae919e2050417f88a919f22e645b484af09da478418a920d1962064c12e877f17492da60768d8306922da25ccc0ed15d2050434289db1b0649640ea8349067a12cc5b3d2a5090d149e34281770dde44d418a84b10a4e0f74a0c4b5580e2197c14882ff1a821c24aae939728ee025c8af91e126f12bde2ab87908e570a64395465f807e0bfc32f8ead15ee2e6232fc65f030a0ef45b387088cbf00fc16182ff0cbe2d544988ead018e507a57bc6411c7e2bdc7224b558cbe2d9c3b1cc7702fd197e01f82ff02ee01c48399151099212cc25a84af064e48dc32f86410ec63ab45d48e2e8ec7197c3209073095e454426492370b8212d45b3803f05220bfc5b4876317462ea46028cbd16aa34425d4c223018e04aca604ba39a16389a32fc03f05fe197c5cc8eac8cbf00fc14c9073095e45442649237096a2d9c14882ff16d2197c5ccc4d7173215a42b58e4e9733390c2b38e3c96d350ec5694b67807e15f20eac13903a91d8e26b876296ab13742d28a5e8ec730146848ecf1a22039426e920e864f00ec68f4299818e032c68b41d5868a046a01fc03f01ba322c193803f02ea) (q (ReplayFast.packedGroup 6 0x165418e82eb17a22ebc8298f8d1fde1824a5c8b8f0c4a19dc345901720752ebe12e8261095a0eec5e88fef0d0a00fc26780010b2a0c74175866b02ea0e8c34389db036e493c9b294b90c4a2ebc5c74bd18d0a097401f84cf000205d40bc84b9064d2ebe30492ef25692e6634294a51d52175a01fc25d04c212b41dd803f07460004343868505fe133c2ca831d05d62e640d74ba9962613345d1ce8b28d12e6633582611d3d2a96745895a857b0b144c841af9fde52e41f19017171e374c33b82212602460201fcaa500020984161803f05d619ac3438685099e0c9c0d783e51d6e1bca0d7c685099e163415e817d16ea01bc0d742bd80ee0af42d782b6807f0004342803f06392e3ea5a8a8d12d2287c8e689f8954b000434284cf154a05f40ab83278b2a0c9c18e4b7f934201d45bdc05325952a9634284cf04ba0eec0008595063a19bc19393150116163431c89a0864f2a9419385d6954b18cc5524b758cd619bc2eb840b0c662cdc03a92ca96df135c87a4b6990c60b1442d4b3998722d5c69e8bc2966f18cc9e0425d8002097418b432780ae0c9a552c66b27820c9e20592ca84c300041618685064e098411c8b39077a0ed41868c770e022a947fe8141252215dc2b98ea90c5e134472f83dd02fa038425a84b122212a96342800104c22ce463b83bd0e020c3418983b507760e8c11c8327233e41cc26491510bae18bc740858d16d23fbc2468aa502fa06f4268448d8d8205148cd93f7166e12344ac82e712992dae33b8ee6966f0b1459b897905ce25f25b4c62f24ae1a1436093e12712466c7958aa502fa2d660de801296730c9c59c85bb00012d56360862f25a24c0a59ccbc9164b15dc0c24261864e000413083bd06d61c2438085770d8205f45928671063a52942eb858f03ca495c31792d11e552c9613083bb077a0b0c000836b0e120c9c2bb817d164a3fbc0a283a30d0e097418e82df262a2cdc246c95912b6250c4b4824509192cde1628e8b12fa2644120848c964b1a141de87010d821a1c31b8b250ce219a4258831d27c2163c8cd4b25877a1c0431b86850d821a1c12e84cf063a19ac17793e10b1a466c25f8f7d0c063f8a03cc03700f2071c7954b238ce241ca589cb031fde182436888370f7a2c8c4ad8b1312c12c8e1628e8b13122c4e24a92c691df094c7fb82ba864f00043428327047223bc1de8313061a31dc38086c1160e3ff40a0929124ae1a7c3178ea909a2397c8a0808b067e168479585f703a12c1e3608179077608e426485d70c5e17742c689a101b215f2477c001064e0b0c2e0488580a6022c1974819817a2e823afc08b259517062dd8ffd0282170412e81eb03ca19a425785190ae615dc0bf80711e56014c9e08f990bf6401a2e0d4830d0a0c7c4428e810cd619c417784cf111e102c0bf8071004e014c9e092d91f3116ee83984c90ce2165418f432780020c9c12f83bd07760dac63b870113b614442dd823304ba175c26884b3096a079492b808b004d16ee342831d0ce20bc417784cf0b76014c04595348b770bc4177866b0922000465184d100ae135c87a8097003e21a424344d785e219c40478f6489a3175c92b806486d7000483984c90ce20daa193c00104c20ef4193831d294a097433687010bae18bc0f2858f24ae01d4795436b8b2a0c72193c00104c20c9c0bc8177077a0bfc335867105e20bac177907318ee1c042ab89db0a22493c08d84d706a631ac68a8d13045a081c29093e1121d0d4ea9b84d719c2301465e832d23010c9e1488671063a165426482998ae631da148c68520e6133c2b985d284c3000412fd06d062e19c412ec685007f1654267400185860bfc148803f04c20004498825d04be19045b880e7018603f439e872906a63ea4189949c84bf0bfc5c180c301ce03f439e87291f52495412f8d530626380a12ec03f04c20b0c000893105220a6409e82ff02f2035419386410446039c07e873d0eca0dac628812309a209741188da91c5e2d4c05e8bd9006e4a4a12ecdf904ba353a268c3270c82000401f836b18a200c414c8179044609841618931052204f417f90731c7e19c421c875f063e02f411885bb17b10dae17f83270c82000401f8261058624c407380fd0e7a1d9414c81791bf20354148803909a20dac118947d26a62ebc8438e0d1c5e19a497583831fe61704a71436b9bf20c7c442836b1a9d13468399151099212d425791df03aa063491b8486864f0a6406a8179007e0984161800112620a4409e82ff01ce03f439e8765064e392c0658c61103208c46d48e370852236410a84d09033380c6a9825d84ba423c268ceaf1fe50c9e19382ff007e000413082c31262039c07e873d0eca0a6406a8179052200e4268823125251346701831f110a354c1b5c2ef04ba423c7718ff2864f0bfc01f800104c20b0c49880e701fa1d043e9829901aa05e4148813d20e619c418f82311b520c9c7258e591caa38dc6308565025e10d4a7b432785220a640bc90730ce20c7c11880d510b10006193836b05320a44130803f05fe060c1de8313111e23bc58382230c820004268843916d648e46a344d1a2661cf43b281230062236486582cd03ba2cda000c2231646305c061825f00010c9e14c817909a20a64148832701aa05e41b582230c8204f401f90730ce20c7c1188da910320fdc09191330e7a) (ReplayFast.packedGroup 6 0x43ec6ae40a5837606f403240a381460eec2dd825f028208e460590a08147000417f80a303b20b5c13384af014a04f412e833f1b86146426485bb1b7e16548b28179025e34e45df8b5101fe1cf439f87290ece4a8c6ae8db901ba3aba19fc1d9014a08e4835813d04ce12bc334866d01460b5c0db81bd067e0ed41f184c929f213441f39516867f0764052823904ce19b4257866901460b5c1f185ba84bb08e409e8b5f037a15dc2dd83bd09a21c02052c267095e12d405182d703b2000417f83db0626029412e90211ffa33646e18d391b7e04ac07f85670e7a1d043b287d321f635742da81d51b5e42e4617425d814a07641ed83131ffa099c05182d700020bfc2bf84c319b234e409580ff0e7a1d943d68dab21f6100c6ae85b51b5d02961ed81d91ffa31dc1ed83bd0e0207641898267095e12d4259866904721a1492b862f04ba050426192910ae601942d08e5f0bee0cfc99292f5004e0294434425d87b60ef4380862f076a099c25886690cda129c0ec80a30b8a1a1400082ff09922c1c0be81450bba16348cd857d22724fdc24883c304b916b632585d90c9109761d1852f04ba24d44c9954f0c1a08fc3bd425d8c1219dc12e864a8a5f27e45468a45143e29bc4c888050a8214ba1edc267095e19c405182d703b208e400082ff0b760c7c0c281410b82221428c80650aae0f6a133c0a305ae076411c800120e63ff40a0948306fa46f4aa6870115e90766051800105fe097c1de82d703b219b43388669096612d425794a5063a165426485d70b1e0794133905307c71a140008511036e06f42bb95450b5d099e1f187011b2a36ac09680ff0e7a1eb42018daf007a16b413343e3a4ae18bc133cb8f004d076605182d703b2099c031868520e6146412f83bd0e12133c2ca831d05d61a1c0008f8d07c52d6666c8dc3064e2d562b48db887c71c241f18da515e3405ca5a426795e21a142678595063a0bac17881d900c6276c08d82110cd6028c16b868700020bfc74f83e31b2a30bc1338da495e31a142678595063a076402b866f04be0ef4380888f0b1a102c20692cb15e205f431a92d096832d046d18cc9184a3674062931895e30ef4380866f0c6a2dfa577c6090cee530a12ecf0f0d99076634284cf0b2a0c7417782eb0146097c1de86870002175c10381d90e120c7417582d705fe41141f18d951aba36947e186f683b31a14267840d081616342eb8595063a0bbc17582f120e6028c12f82d70002276c288811b03b209740de85af9b521d7a12ec55705ae000417f825d02fa0f6c9658077064d0f6e01b8327977e336405d879084bb19bc3188b7e83b31a14267840b0b1a175c1de8701111e13449818b55011605f2051c6850b5e07643388669095e130ca5285d7290618cc59b825d0b420c749c48e810bee0504795837d0a32019404580a3040a0b04506884707b61c045b2890884bb19a459b8671294a12bc2c781e5175e3cac09f8b5920a507662d782930d0a0bfc267859504ba08e47fe81412906168c1be91bd2a9a08143808af103b22bba12ec685099e165418b832704ba05e40ba84b88ebf36bc617924b1b89097634284cf0b2a0c74193825d045a08dc31c875e96ef33646e18db90ad22c4a5bac55716272efc66c916919051d7e3378685099e1634477425d8b2a0c7433783270bae16343198b7504b916be83984c90cda19c42ca94a50bae0c745eb858d271218cc79584cd80ea4b4425c44ad84c2133429f8a3c84c328fc2a08a68807f03645bb4001800200fc11c875f0cd212bc1308ffd02821464261905f17a21d7c13084c3000200fc82f8141095e14647fe866904720b0c34284ad06260df42d785a100ca17dc9928f2b011605f403b9252895b1d7c13084c3007e417c0a084af0a3219c418f8185110a402c7cc42618ebe12c425784b5096619a43388001007e08e413084ad099216ec1fe85950bae0e8c1dd85dd162604f48b2906b0b5e43e40de80dd17463fbc5d48b0297474e24730820510d12c4e2648001007e16342dd85dd07760e8c11c85d70b2a0ff43af84b104c212b42bf8bf11fde2c0c589854317452fc63389389175d1d7e000803f04721d7c09e8c0b007e1d7c09e80010472098425682c30d0a41cc2678ffd0b2a10345f8831f1d4e0eec8358fef16d25534a7c86c31f822c3c0de946916051d7e000803f04720b0c8398ffd0282301c186830f1d021a14267818508161d7a603c00120e600fc0a08ffd180e08e413084ad0d0a0bfc2678595081a0c7c1dd837d1fde55343618aed15de2c3c095821b01fe1cf43b281dd058a3a2c2a089888ebf19ac60c80530ebd306687c801327824b6404b4c0b85d60df2603c001007e08e48398685099e16345f8830d16ea06125f8c001007e16547fe8633028208e4161831f17320ed45eb837d29f255341028601057643cc15c4bd7807a0154730837c86d714fc72b41afaa56129201fc03f0ce241b41dd8001294a12bc334836b0bae06bc09f905317a306f403285af966e2da20d7c03f0ce20c7400094a506d607942c785d720da0eec1d184af0cd219b43438261095a0bfc5d78b691e562f440be8075011616bc31780651f7e06ba5e8c157244a4b442d7862f06ba06ba5d7c6690cda18cc59b8f2b171f01d412ed2d102f900fe342825d007e133c1b583bb074600043438261095a)))) (q (q (ReplayFast.packedGroup 6 0x4c4c68c43e5833a1bcc1f24291814609740ff8671052208bc342805709ae166c2f89308867f018402b81d509ae3e6212ec1430146000412e818502fa0cfc4428ded09821dec99f821f85fe36e466c8c2f0192087c23b477b80ee00dc1da80ed24b2064c276877a898300dc00a84c1027633646e18b51185e37140609318962736dc5a98dac910b0cfc12e8143000222145898b1f05fe2d6416e80b713562d0e68c8b35181a349c5d38477218e4a8a4d5c2d70526397417f812b01fe1cdc7d187912a1626ac2b48c5a963f2c4c19f8143162b55842434b13910a097426082ff00022c1e66c8dc31b8a157418f4885867e09746f64869999e335c5fc8833886e23622c2c76702561e4407f87371f4602742c285630ad22f7a19fc25d030a0ef40be8143014600044ed8833067d0c4e17f812b01fe087e39e812b1b72371c5a88c2f086e00c48b5821f044a34e41898d949067144401b806501a202dc76189db02fa49642ab82ff1066334c5958ccf19ae2fe422b8437024648ec24d483385fe1e423bdc17107c712c49d28532867f0cfc3bd855707c62e6c6698b2b220e333a1f1c2ff07c51dee28882ff05ae0b7405b877b0b011dfe2ab80410f2230346968d1919d6048c0728225086e1c723bdc2930aae1c049c392911b061e443b3c767173a2e845c28ba5025a00c423b8225086e41823b3c6870dea11dc39b8fa3013d1bd658f910718111a1e5978c0521d244dc23b458597162f4c98c8bd48a4f0f7c0d1433f8aae0bfc2b984c1063f0f8c66c425d814609747f290f484bb00040518143063e0cfc55782ff0a4e050412e817706262ddc06c8da919b2371c5df8d391b5e04ac05d826684bb050c29381410002028c18f833f155e0bfc5ac80d904ba0192293c0010146050c18f833f155e16140bb8b770146374219fcc77067d0df61be8dc10ac636ca1bec5690aba36d219fc58525221c24aae939723c2457c7cc431f955e050c00085570a22192c343831f067e05dc589433f8002028c0a18687063e144412e8065067b03642c0431f8a220df417583230c96276c2ab8aaf0d0a15cc18f83bd02ee1c04360825f067a0cbc897833e863f14441be82eb0c9605fc18f86f50e021b0435185271f691bd62b992bf1ccd1a1e0a185110c96276c2ab8aaf01461a1400082ff0b0a0ef40bb8b130c9315cc32487008c9700dc06680648c931b842ab825f0b76170419787911736334c66785d9a24a33522e0c6c1023a046439586a31db916160bf80710b0916fe05d8bd88b7743948718bb68b5f00dc5b745858d0a41b433884cf1fca102c5bd8f98875f24141e3891a86df2c545c5927f1719050e83986710146000417f814303aa0ef40ff836f0e1233646df8dc30256159c07f8a790e7a3fc43b28313045607660ec8d3886df15fc8398671028607541da83bd096a45448cf870106de05f41d7807702e2065c7da43af8146050c839867103aa0ef4380836f02fa07fc1da84b5233e0ebc0b8807d091208ac1b885850de253622c2d0730ce2050c0ea83bd0e0245447da448983d20c721d7c17d20e619c402b84af22a213240ab8f2b03be0c741159237225607421b7c4c906de01bc953857c86df41cc33881d502ee07fc1da8063095e4544264868504be15f495383af00e608ac1b88fb50c6a536212fc19d0e5606820ffc22f046a0c720eac77f20d9050e83984af096a028c00082ff02860dbc2c2825f03fe33646df8dc30256159c07f8a790e7a3fc43b2831306fa34e419190fb1aba07545ed8c2e83ff16140a180a306de097c1da9073095e19b48a884c9233e1a1416b84c105ba034402980d702fa12240ff8d93293e3f8468c44898c6e4b1437a919b055248dc24441ff94f212bc8cf85af03fe24b472d8c5f170234ac2e785cd22d507fe33881571e56093c0ff81e503a107fe0e281ff06fa0c722d7c4af096a12cc08d8119228a4ef22c2c1430afd0dbe0a1800105fe0dbc72e8cd91b7e370c5a8856706e703043c8436f8992028c00082ff06de05dc72e83730b7e320c66c8dbf1b8e36e45bb94c7087215ac87a873b29e90dce2ab8585254e01bc589436f80be41cc33880a300020bfc1b7906d063e3e6409c92f308a233646df8dc71b7210e42b58b430e7645ca0a1c0a304be31dc0a18373006e00542be43738002028c2649073096a097c63b83bd0e02050c1b985af02fa0ed48cf85bb02e215f400b8a0c8b7705f42ab907305fe055c2dd83e317362cac9308bf887c704ac07f8edb07c516ee25784b50d0a00e408d8f2b1eda20ca2d7c03f0af90dce260857c84cf03fc8e5873c8287028c12f8c770aae0ef438083b520e612d48a8919f00021a1417f805f02423974133817d02860c4c1b9859b0be216bc0b8806700ee1bec1f080ff05261cdc39c8fa30eb202841f18b9a8b5f155c9f086fb245203fc39b87391f461d641f18b9b24c62caa1f1c1ab07b7030405d8b188287028c12f826702fa01541de870120e612bc25a84b30ce219b48a884c9063a050c2cb81e5004e4b440ab952f0de2398c08f426798ee155c1de8701074613241fe919f02ee099c09c83db21ea15f40ce84911b4e242448b890f1cda3c4c96343db8992119c2be433f97f245a45c4432f98c631ec5f590e324f1099e1d7857c84bf41cc338818502fe0c7c038832f04bb014c7f28f9883b3) (ReplayFast.packedGroup 6 0x439c63f426782ea0ef400082270146000417f8c7706e1089e3848b5083d3077c033805700c2018c0f482270306075433882f120e615d40df84a502ae3d92113c06703be07a40ff80a30d0a000413389db036e15e42ba907322a219b433884b32a8a151418e82270971151611584b9a54a1d7a20ccb29169e2d245a68b2108720eca133c06703be07a40ff8061000212942288c7706b107fe030805705ae07fc18b867105e205d48398575094a12e47b241e98422018c0ef806701461a1400081e903060754337867115c641cc2678267164a0c5c18f8db9177e0dce8838dc2862f08bc11a831684cf19c4335818300c6018402b81bf02ae4b2c1f7950884bb455439b41e98422077c03380a30d0a000417f83bd076a05d412e907322a219b433884af03fe099c0db9545063e07a41b8c93101ce03f439e872907c507a60ff86850e0207a42cd831d0be217dc115837129b21bea133d0730ce207fc10880a3000231dc4988b51008236fc6dc80e710710976033817503be028c00082ff04ce276c0db857704ba0dca1f1cbbf1b720f6e9518dc284bb084434282ff05ae08bc11a822903fe0a4c337866b0ce25514267923707b6097407380fd0e6e3e8c8748b91179e492c5f143db96e22c745c180bf1665099e033817503be028c00082ff18ee099c1b9c9311b722efc5a88dc301ce55ac951426783be028c11a81ff05e20bac1b9884b090d097663a8c87191e326412e826686e7018c0208ce90422018ca858c51164e30e45f980c5086e22ca19fd2a120822eda18fcb19169e2d1c59080bf1065099e096826684bb02e40628b9483bf019c0bc80a303be00ae5e0802b20da15d459141df80ce05e41fb814300ce035405181df0376076210fc5771b52019401c875e83bf019c0a1915d02e6028c00082ff0e1224c407380fd0e6e3e8c6dc9313177d07660098fe5012d050e033817302f2028c00082ff03aa19c41fb81e9062e08ac11a888f1262039c07e873d0eca0762033c0a300020bfc0a1825d03be06140be806700ee1dec14c821f063e155c2b9833f08fa04ac07f87370e860dcc5908b4d168a1384aa3433f8002336218fc18504220184051800105fe1294228847d18ee36bc5a88cd922e2371a10fc0a304ba077c033817d00ee0a640a182110002087c1898557030a05f43bd82ff08310c4e18980c101922d1a189cb2b018a333a10fc0a304ba077c0c2806702fa01dc14c81430ef6000463b821e8533015c342822f03fe167c965406783be05f412e814300020bfc033829906260cfc2ab8573063d0cfe12e81df02fa06140338299067e0c4e076806305ae07fc175831313b6046a14cc1df02fa050c0338185077a0974031806105320f6c4ed85811b064894355870105d61a8c44293c487b7061419fc00105fe31dc583429983be05f403380ed04ba018c0a181ff05d6046c4ed8b1480cf077c12e814300020bfc0338299067e0f6c2ab831e87b70184252845106b32efc9358b50867f09740ef806702fa015c051868505ae08a40ff866b0ce20bc417784cf0626276c91b8f2702d90c4e337806100ae129431c831285330a640c2432787b62e6c05c8b2a862719c461b406783be061412e81430146000403383590522084417f8327062621a2193c291046a1dfa148c291067e0c9a1acc2ff16b20bfc5a18fb91355019e12e82110146000417f85450aae019c11a85bb0831019e12e82110146000417f80670b7620fc434406783be06141de8701076a05f412e805701460bfc16b81ff0526149c33582f107c605c4033858505220d622a2c1df1bd90d663b3833f0d0e2e8219fc0c5017e2c5a193cb2f01722e82148c0c1019202ec58d41df84ba018c03080570d0a0a4403785af064e0cfc95384cf096a12bc7958d0703be0c7219fc32704ba0a442d781ff21ea114419f81770286028c00082ff06b224c407380fd0e7633646e18dc71b7215a421b917286b30cfc0bb8451077a018c030868518ee155c4ed87010d821cac89c835906e2376c42784b5230e133c376832109090d6634280630e5607fc17f831d044e0d6408d80e301fa1d0439c87df0eb206b426bccd318c633541f2c5210a890c9e12e82910b5e07fc87a806f067e05dc1de806100ae050c3428001064e077c18e822b03a217dc30085fd0c06093c73783e508fa13043af43e583fe0ef4000846d22820f942c080632a1630ba1f2c7010dde067a193cf2b099e03dc8ed429184ba0cfc0bb83bd02860004148832707ca13045ba814304ba0cfc0bb8291064e2cc41f2c00116ee0ef4031868505fe31dc4ed86490e020dc412f8c84864f0a4400082ff07ca135c2ab8326910b089c18e44d78002097414883e509ae018c479814289af0bfc5ac43e584ba0cfc1de814307ca13062b9870887cb0a4412e82110146000417f85bb07ca155c20cc79110d10f9612e8c77067d0a4612e833f02ee0844031806100ae050c051868505fe0b5c1178235045207fc149867105e20bac26b84cf012e0c84033859b0be20a441f2811b1096134c4ed9191098204ac07f87370e7a3e8c4428e2f1c9635d42168418910b0324a80953a898301042608ba71a5a34646758731017e04b493643e584ba1a14030805703fe19ac148822909ae025c03982d7014608bc2cd85f105820cfc0bb82eb076a0f92260cc6f174e)) (q (ReplayFast.packedGroup 6 0x12fca62884c883309fc142859a81171bf416186c1000243d41f1875f0c9216542c6876700a6022c70e869f0c5e3aa489c840b0e1a4e840bf8397226a0bf40e081cd039e326c15d8fef1f662ff465088d90832446a3b3c6c11ac11d7e1bb88f70d4642c41e08f988c9343d41f182c31da21924030875f22723a642df475f8d82000437886ef0ce640e4971859a8e1b1bf430083c08c931bf400080971f3201cc03883c10c0218d4a0746018d821bbc1c786728b7f135c6848c051ada345a27ec32b26610c86190870928ee130c2df915f1c3a1a8478f85b509f916fe36080971f321b5c31a807486431c24a3b84c5098600042df947722f23e6419086d71e06482c9a645bf80c2457c2a3d41320723c0a26bc6410c010c8636080971f320c8400d807307721b5c781860523fa1bb43788357248619ca1f1c0cb1031012600083e30422135c288857306fe028c04880d7009233142ca821d1939028e10884d10145135e26284c30ba6084436087090b7e51dc02485950bae3274205858d24ae18bc754821d00ea26849d0837b198901260248cd703be47f475d43e3898a000426b85470a1614442b986fd07c62fe46678869226623642ca92490e7a10a464e8cc50eca33341838e990b6a43ec65a43e381ae4bcc1f186490d5708dc268464981ae1aaa2a3c4d70ba61c2436385bf19a62fe4667913311b2126424987410fbe151a2dfc70928ee4d6c32444d7800202dc02384d70b7e14442688ca3249208dc65a8cc517f20cb4072911e8b7f02dc90e870928ee43d49ad85ba89af02dc90e84c5000216fc2ab86fd0e1a334c5fc85bb199e44cc87a84970e821f7c26b854702ee331ca9c93e31e8a400a386c0b700024bcc1f186ab9f3209f42cd4687980a33bc6548f8f197916fe05b921d0e121924a3b85be8c931c249798f028a8b01a476c94bf0eb20b143c9408580d21c6c2a28727058a0212130c26114f51806ab184291a1916fe87a85ba8b5f1244ab1864110d10cfe9798185067e05f22c2c161004d0f8e1f182988a8b1c347d190e88a13341446c8c04897316944d84489806a00cc60e402f806600bc5c341ff806207fa232c03b0452019218fc31f18220c246184419993e0c141838ca087c71b040bb827905ae43d41e08637054e4dc42319524867f08bc13a81ed05ae0f048fe824f0c6e0e44160431f860a0c1c609430397ea2fec1818bfc8147084401580a2853309e416b8aaf078218dc114825107aa0b02133c0cf026e5332113d26321ce2ca210fc04906e20c7a0ffc02f1709077e65a8cd7043221a20ecc077032e05c20eac29d2219050e06485be81fb04b4095812317f5028eaab955480cf00dc49740138026025a015c03b00c9000605181fd0001005601b817f0e0212fc37d81972831000607e806703be00dc0518685000200ac00a907322a219b4257847d165a050c0db80a52a8a07fc3af4143802a019c0ef80cf01fa2cb483984af099211f425a86710cda00042528465243e01e418e94b71bb61d7a00ac0fd00ce077c06780370146000409f8575002a06fc252818d272e11f405782990e121d7a015c179005503f603381df0146000417f821f01fa050c2bd80cf1b72370c6e38dbf0aca10dc0978a7901fe3fc43a08ea50fa6063428281bb9b8a136c617414381fa087c03381df019e00dc11381bb0286019434290730cda454425781b72a8a19c426480a300020bfc10881d502ea106425c873d0e5212241158231246e099c19f927b07c60764613433f98e232045f5921318f907661f184571855050e03381df019e028c0a181d8844f03f48a8806703be2334a59822684cf031419f8c7a81fb019c0ef80cf006e04fc07e8064844f31dc56940fd843e077c01b80670002050c11381b70aee2d4407e94f10306075496582f105da12f40b840fd8002028c10f806705fe05d449880e701fa1cf4394826687c7048c46c849316250cfe0358047018a36cc6138dad221236d218aceb725b60f82133cdb924fa370a113c1430422019c09f821f03be033c0518001037e06240c6818318ee2d446dc8dc7185e0314419421f80ce077c06780a305ae0b74058829883d307a4725842d1c5d07a621b84291c6d077e0ef806703d2457410f8f9501ba0004113831504ce06ec2bc8da900021d7a133c0dd00020bfc252845104ce2efc95090c709710c5600083150af22d4218ac0dd000212945a88267a72e45444668705027a36a459e422781ba15d42528451272e089c9358709177d087e03381e922ba077c051800105fe087c0c1826720e612bc932831500020dc483984af24ca028c17f84b90e6e1d047d187d324c62ee45db8bbd17762e2421a812f0aca23642e78508862b2d3c5a58b4716920c7c25c84370aca04bc2e78fae84cf077c10f818300ce07a48ae800104ce276c5929265067e2d42133c067027e077c10f818303d245740008267062a2bd45714371817203145db42678002019c0ef81e922ba087c1338b5f067f0f8c393873b226630ba133cbc916a1087e03381e922ba077c051868500020bfc0ba826713b606ec0db81bd043e41cc8a8866d1b52551425c873d0e5210641b88b93176e2eec22b833e86e31cdc3a180b906e2309c6d890291b5910662ab841884cf019c0ef81e922ba099a25cd13301fe04bc61443718e7a1ca439b8fa32546) (q (ReplayFast.packedGroup 6 0x4c34805870880f3022c00a8001012601e437e863502fe02541e095211e9a3cb480140798126022c00a86c10e1219fc30d84cf0c6a10fc30280791d01024e0459153033a024c05185570ae61bf40ff817f00020a64095832103561d6439c923322662fba0ffd4891a26359463540a3833a022c00a87090cfe4b9430d83b9099e12bc3389521011e1b0428c80551e563d8c31a8fb506be093c0e5835d07c1024e0ce808b012a005427f80930146142c37e81ff06050e5e0648031024a4a6494b4303800205fc1d183c11e9a1244324863f0c82245c7f786770d9a20d43f4879283ff124404a8f1505ad028e24887090c363d8a049c491033a022c04980150dc200040ff83e3085e0c0c28886fd01460e5c0ef80fd0b5d0e5e14c817e860712441f1842f03fe0254384867f099e03f4257830303be17642d782cb11f10c0e72e851881170054000808b00de033487a921d04b651dc38485570a22192c1088303072e05dc09595211d3a3ed4a69819724520a4c7a2817101c60d4c3af890511fe24641d38d9886a70324903431f8aa6155429084e119190c0e04590f528ee1c24288864b0422155c12d80cd243a0054000831f072e05dc1a98509194608cc343830311b210bc6768ca51f1e32e21a9c4d1199e30146708cef05920c1475a897706a60cac15a8cf489a3032c24b8cc7198a0c144da4397811643d4a3b8709002a0e5a181cc0118120c0c22989b4872f144432580cd00de544434191f2863f022c87a94770e12144432580cd002a0b4418f9229065f54847da431f811643d413c817e8123340c6808c670a42154a045c015072e134428585110ae6022c197812b064205dc37e8557000206ac3ac87391d3a18d42458487088e1c342fa86030d3e0c7c2da82bb012204ac0d587590e721d5c7d185b1a40e44cc003809b17110c7e0958b67063e51c48fe431fa2660c7a197c015072e13442b9808b03be14240bb86fd0a22142c74e86350916121c223870d0bea180c2da85b105761d9c048c32f01222b048a1432f828a000434184cf094e3fbca50881902b20cba40cc90916d6245a3b3ccc517f253b465a408b811605fa017c031005d022e2688573072e022c0468091033a1444285801504fe09cc1db86350916121c223870d007a1a7c89c92e719460aec1f093a106b91c7665e8ce118d64ab4654408b833a134437e85730a160e5c00a84ff0e3a1c340bf832100020e8c1e0808b1e9a245c7f786770c121b3441a87e90ece17143c9c6ad0d1e24323b3d38d23fa4b9a38ec4d10ae6142c38e91390e191c760bf86e1002a13442b983e3072e077c0ff819d0dfa142c00083c107a214242438ecd12121c746028ba1161631aa38ec0fd085e114c65f85ae8bb3318c5cd85d919a516be38e88d901ce2f9a284cd051da216bc28444d1802a1c2433f947709a205dc267923f1f311346384867f1842005426891390d82133c3388669095e3fb424344d18e12005436086f128ee19fc26784af22be268436b817e872f035c90e839722721344a3b87090a161c3631a848b0b7f2bec24344d1955e0b5c9bd82290c6e01cc160439781ae487437886ef072e51dc384850b0a22119435584d1091516ee064843723a1135e06481ab0eb61d7438d950112051226018848889a3111c5b343e39a062e7c6808cff224a319a1cbc6f101ae48749844321818e16ea00ac40d00290a2689c8637270e40620efc3e30b7501262df81de802b0a24190850b002a44e474c84c3098a01242b984d70a220e5c31a8485090e450c0f3864a872f44e4979827d26810a2619080152272130c26280490a1615cc26b80910a22155c000817704fe09e474c825b0832328c947870c802b130c26280490642142c2b984d7011a024437e85110aae1b0400086f10dde19cc268817f226a0e5c3b38289002a1dec3bfc03d090d0a260e49179039e1634144477b872e12fc17e83dd02e10cee19d83768ecf4bcc13e86ab0b351346048825b04f205dc13f84191946134494785d51d321c323afc0c725ad1c36095870d0ebe031c0d587590e7248cc3c88bed060e2fa23afcbeb1846303c9568c1a8e1b1c34063925c8e1b44cc0728737240e1d0c064881d1b5a13846da44d7a1ea135c89c8e99090d19262dd808a89af000437e875f0256155c36086ef0e1a19cc7cc8061016e40e40d587590e720c7c2ab812b1f3202dc92e448d9e461d62197cfb309190c7e18f80fe83bb0494a1181a881170df4a81832e80931314261800100920c8428585110ae6022c12d809109ae165494784d11946028c3b391391d321dec32480cb03b91dee5fd8bff17ea2fdc194830723011d9e04885111946023428582c3098a130c36086f10dde19cc3b3817f22860e5c89a8f7d02e20f7417e81cf29911d9e12d85730d820a1413986050baa2bec32480cb03ba2fec5fa8c0317ee04b4183842915b1077646c913308521cf466f8ca70eca0c1c0ee4649980a52249258d0889af130c26280490642142c288857301160b0c360800109ae0ddc1bf83431cbe08c420c92d889af130c26280490642142c28885730116024405184d722723a6420c85bf01963fec6028cf519de0cac75a44d78986131402483210a1615cc045809122f21bf416186c100021bc43778673083205fc1cb9135002a0bf41f190a506964fdc91b941909ae) (ReplayFast.packedGroup 6 0x97e89c825f05721c2433f909c8573005409d84c5057249dc2e042b982360054206840b057205f40bf839503410ae626284c3007203b40ab82b9004e0724a09432f822a146212fc32f0a16046c00a813b098a1704206840b057205f40bf825f072b09fc87a42b9827600e43608d8302ae1a8c9d0914082370ae408d8015072a0ae400a813b0a161a0c3954395827613f42578395099d13f639583958cfe1c221becf5106df3b6c9194303860e376215cc32f0237005409d80f302361bf411dd2770a31046e00a80f322720df411d8e1d1dca3a0408d82b9059f4f8c0ac8786823704ec0bf8f990e1203b496c850b1cbe046a15cc30300020054079913904763874740921d0bae08b41088ee506fa04ec36091631d32155c7b783c104b60e548a086ed0d46360c08d817d01c609cc16782b906dd0b3e38e84fd1b3a362c6ac82cf0ded13f6063920686df00041d1836f093326cc4d789c5138625dc30389b486df0d4c65d86c9195e101c065863f06de124c7108c6519ca32dc29082971311101e8188cc4872b03bc1aa811a84770df400a80f3227204ec1ca93e302b205f40d090b304aa3d3416b823b0c950e561818001002a03cc26284c3027614642b9839500721b042038499011e02541e0817f1b061a8c9d08672893345340be8e5f1b050e5600a813b0a3215cc00080f322720df4262839502fe064c3864395a2723a641ca83551b0610640be439587824cac7cc437d802a131409d85c10607142c38442cf9b160c1c69a40f3898a04ec36086ef0e56461c996850b09d61c94167819902fa174c24340a3948e125453d40498cf641da00ac00101e600540a0823106fd007600e80a2802b012400a832e85fb09d416b41ff8d821bbc33981c90c020f041378281269e495c7f541cf8dde1b0433981c90e1251dc30a9338802b1bc402480f3002a1b0400081cf0dfa2c940be839107820a049688683269e078c26792571e55073e0798049039e1bbc37880150d8200040c2817d07221c2433f94770dae133c89a91fd09324b4425784b102e211bc0ec83df0b5e16d41be41cf845e13f4384923f256d01262f2913924ee3a6400080f3002a06142d8817d0b2a1b04370840d0816165c17e86ed0d464b447518d550912192402483950aae1bf424380370b76073c0ff8900839f0c4c09581b10eae1f8418181ce8b7705640aa83c103c6009a181c9191202244c47f89170d6e16ec1814395802a03cc2ca8001030a16c42f2913924ee3a640be82fd0d463a8c20686ed072a1a1a181d4570aaa0c0c2a943958a32018c8af8d550c9201240be80010e1251dc0f681c70572409c0ad839503fe27cc4f789f113f223044f5439586260e5457b80028d0f179493b91391d32103424386498ae654c2024c31300910bf62cb9139098a1b0437d9141226a18dc0e4839311fa0bf22f2c0f3000200540c2817d098a1b043779135098618048a0924307ba1bc42cb8e83233516c636087c104ea08bc06891fd03da0b5c81c824f0c6e450437782c086270c4c2d844fd8e1251dc16e4343844213f2079c00101e64a3c00a92e702821b0426184c5030a0ddc47b837f0d460d0c02b86fb216249dc2f885fd0a3216e437e83c080f7034403382d1016a007c03d842526f9176679384848627031c18945b18626032c0618b2e8a5f534c3864499899e48fc0d743e3803e4dfa1cac5630ad2126446c8c56870f14f4552437d88de23141be8a3e86df260c52389eb142201744da40f381e61a0c1b785a12a424aca1b7c015070e05f459285730a1603cc89c86830d82130c74c83e302ba0e541c986730dda0dbc2c685d7268e181402b81d11e4d0dbe2b986830b3617d424241cf86de073a1f1c6fd22721a0c00083c10c324d0c14585fd0c0612121c3c0f3227249dc38491631e050dbe1b780c7070e19047048e07263231021c3ce171c264c64622436f99f2190467a41cf96823682079c1cf01e50d2e4c18a4713d6284445289b4839f1bf4288850b0dde1bc41e18683002a1b040008b2502fa05141c891350782417430c840b2282166c96881cf2742015c92b85d6839f1a0c00083c10c32166c2e282df04b60e8c74082fd04920a2c16193430d560b4c74e81cf0c4e0a4457789fb126a0f8caa7429194c629bc254852e839f264c4c8897d0c1219dc1c340f38dde1a0c00a86c1000203cc38487f10c2a16848a0817d0696073499340f38d0603cc2f285a081e71bbc3788e81002a1b04205914102fa03cc38494771e061854968836f00c60154090850d1cba41a42eb80270b86073c74e848305220aec2d781a90eae1d647d187390b6216d658184d1a9421344162895b12d223044af45b185220df42d845af8ece2c0ca5084d1058a455ca6244d1930e260c460899086df1bc400a817d0d821c2430a92d10dde4504079840b09861464a4b9223004e073c1b743e386661e621b7c6c10c0a11e4241829107c604ac0d487590e723e6ca8580f9000e1f0c1b743e3aa16301437a8b8486bb10a44814303895255420ffc1ff1b9e31041968d6883ff07fc6198329183d07fe19583311abd024e49080931265028e01081708127150449e408b8a7a150c49b407980da1f0a00ac015000201e40a088f71d5e0ddc947938d01161c2428585730e1a4e1c1aa90028117050433f86fd235501e6045807902ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d402191390df61c243c9805f0cc20c7404090d720090c7600a8635063e1c242b9827106aa0bc437b81a3016644e40ad8159028a1b0427f818505020e8c0ff42f1802a0bc42b9851285e3010c39580150c6a0f7487a843f090a1e3c021872b002a09c40bf863507ba43d421f8485016602bc01b831f06aa067c37783d707821a1494282f106ba0c742c7859508d90bc617782f127710fc65818fef0a7e52821eec271271e06721aec6c1063a433c7f6431f8dfa144a140c46f22ce10fc76283ef090909ee0ce80af0ce64b5430242718aee144a135c6170b364ec4138846283ff0a445288a57270640920e0c19524490206038809680ff1114040404380fe02540214091a5960c6a021c0150a2615dc32487670122017c03f80430c6a07043c9869f227218640bf81ff04d62f742f5922884d718d4245914329263bda0e0c635002a19243b3807f0c320704135938d255216740f18a95121509ae00a85130aee010c03f863502fe0704324870d032e242a0ffc0710d82164c14181e303d644d478b877b0ce5075e9b394c883831b0437d8661038221d208dc11b147107069b391148237293c2a18a5680ff010c59286f4809f0aa416d4043808605dc37a804f0c3e4e02027c015009e1e4c34f807f29261c7203fc6f500860054027879322721d9c1c8805f0c3218bc34f80910ae61b0403f83e302360ae414582471cde122a08dc59307ba078c1b6930480ff1bf489c839100fe18bc0aa815b032e046c15c848a8237417c360859307ba0fe40ff407fa27218bc34f9281081e170c0128a9507c5013e00a804f04ea1c7413d86c104d618dc30293672769013e03f804f0d8218d41ee93b480ff0054048805f0bea180c2dc8043002a1bd41dd85770ae60c4c02782b90236489404886c10a1201fc9c6828101c6155c903407f8dea15cc2bb8313009e010c00a83bb076e0ae408d92250ece096c22483130a1203f403f86030bea155c36081710372008494486611f6a070475183e11aaa0a4c11d8483091206ac26b875d0ebe2c4a0e0d3870b6d046e2fd80910aee15cc9fb86f7250a046c34f938d27c246ca08dc0fd0a1217ec9fb8ea30aae06ac3ad807f0dfa16ec1fa87c106ba046c57f409180aa145a027c6f50ae600541f840438e56025437a8819002a145c3c991390e5609cc36082850c5e181409d812124ae168c942827f04f215dc2b98557076e4d9c82e86630cca03dc048804308023faa021c25b0dc206742408f2703820c7c0d581d70eae010c02787b1080e105c1f6863d043608746c3463d9a6628d469d4407880e086c10e8d88880f49e460a431f8192031c37641d783561d5c3ac875d0fc21d840eb831f2a02101c0188c14863f352c60b831f1a91101ea8092991a85024600a851702761b043c9862f0c0a4d9c82e86630cca03dc9b581212272495c94285770ae602447938401a71218f2048d2570aae096c370819d09023c9c0e087170f5220cc203809110720fb420084531a6e339241ccccb04363292419cc6b195244646704407892e032c20389b48f5331a466f9119194d1c5e01a80311805024667e8f5d0e2e1f943b087a90122075c6568ca91f96329a40cc72b012a1cac142827f0dea00542b9859d07e34a0420783f126f9017e02f85168f833554244871a8f27175c3b3c0630a2d1cae37a857702f91c76862851687c712f41f146f78276360a37ac0150a251bb66c58d35223231ea375c1af08dd1b2613d8fd28b8304ec2e046ab8c324d3a343ce992a4118fe11b80668c7b4c941f04281850209bc0e28fea8c7710fc99045e5845253ea2e0c6c1023241ec35191868b6b17d483e45479e56151a2d8c679102e535a2d7c3d703450f761379064857b25a44a682e912b1087e15e8968802b000400a8577043e0ddc939905307ba49da296c6830a59151e341852d004d0cbe341917485770eac4ad423b8c6e0aea10fc21f047600542bb813f000206fc030832f095e14943848e1d0cfe51dc2a344fd8a7a29c2261c9d1139214fc4e5439593d612544f94341935e0eac4a6428385064a7215cc5f5277d0976444887b116e21ac02e8862843f00542bb870907ee00540da823b065e1a84911813f043e328c2e285770e1251dc9f69415095e19fc3608001074605e40ba86d7077218d49fb86fb282633740c886051e3e10ec16b86e108f2339c12e83411606528435d82b912fa260c4a1898d0c163e0c12093a685730ae4162896884bb0b5c1ca81cf2a1604b45908b8917d60974893421f802a15dc38483f7065e12bc3509497002a4bec2bb870928ee4fb4a0a823b2446134c33f813f0d8200041d1817902ea1b5c1dc941324ee0f0c378819107ba337430290ad04220b5c370847919ce3c0c0f09355248600bc071821f068252842619121189d130e31d863d0986171c15c898c8987287c54086eb148a26441228587066e1e6a1a0d50b184d087e16b821f06820e56581849515490d068908c2c843f190421b821f1c42073a197c0150aee414a11dc015027e15dc11d9561037e03740678486847700542bb813f031e08ea15cc2c5129a25947ce895884bf287c54089f913220f148cb41cf9b2231e45d991251b1d03ce09d832f06ed005600080f3002a0ddc35183411f69046e219842d1c3503ce08d80150002097c079813b0d061cac257850b039d) (ReplayFast.packedGroup 6 0x19843518635249a4114360848f2256450c7ac8ea304760f840ae81d710a6082a07bc0430c6a493400e81d9067e07a436080f700de544410440f780863a7c335866901ee07640bf86610c6a007419f90451cd6025ca88827304fe18f42cd42b580863a7c3348e83208a1604386916321ea0e1c97f808a83b307640f4801d01aa4fcc09f8043208a3a7c15993e683b307a400e80d527e615d402181d900f7411403d924c83b304fc02190451d3e0764159ce992a42145a0ecc1e9003a010c74f866b0cd203540b980f727e615d4822870d21ea49340ec82b5056618d47f1848525763c9a0f4c04303d241141b882fd1d3e493431a843f032e4dcc2c883918d0e144a17ec2fd02fd0dc600e817705fa07a4021801d0d82067c1eb8e9f0c6a10fc33085c31ed60f0400090150a250cf62c083f1293e2c0a17ec2fd02e6007218ac0bf01962efa17ec043062a411439581a483d30bf40f48043003a1b0419e837100de43d492686350a26065c2c0951102fe11ec2dc4371808600740f482fd067a41140ce80811d3e1bdc33086aa867b0cf428a42fd83d20bf212ec0c706f907a60f48043003a4114926825d00de43d40cb8e9f02fe1984335866904e603dc31e841884bb010c00e81e9067e49341eb8fcd229e41140ce807102ee020430e800102aa3a7c33595211d3244ac31e820b0696182c12e433f867a457a0f4c04303d20c560c8924c83d3010c82292470e19076e0608086803b07a4021801d202a07a40ed8043003a1b04289915f23f618d437c831502fa061400090270722452c1e0431580864114289801d0c6a1bcca9081ff9d3252620f4c043208a007492390530e2e11bc74c900483c305641e0815502ae07820edc59d0086007480a81da83c316ec190802683b700742ce817d02b2061402190450a26457c8fd80010782187c3758e992932065c92641d98c6a491c38680cf016a007c2259362803b00740ec81ff0086411474f924d0c6a198433586a31dca076c0c2817d07220f8c212848f0bea1b649a8866100020cfc2cd41dba9a60ab47de83e1244e432203dc70d055a0b5c862807a83af075c43a401d83b207fc0f081db080207640ff8043003a242c360924d0c6a3a7c25182092a4216340f442098ca239ba0f4ce9f2a4211ec351924d0d8200040c2817d072240bc18a83c10b2e0cba00ec0431d3e19a474186a3249a07640ff904503d21d9c0c2817d07220f8c00e83e1084a0824895823a83d318d402190451cd63a7c35186690cd649340ec81ff2a423a6489581e90bae08b431e823b01ee05741f041e98c6a123c2fa912b1d3e1a8c330924d208a166c751823b07c23f540c241db86e207640ff80430b02457c0ed907b26ba209c88e41db80860764822858122c6144c8b0915f06e207fc0be902700ee3a7c9268e9d1eae209c15a81db2a424a446aa8e99091207a21b8c043208a1c320f0d22502f9076609f81d90a2d076e07180e501ce05c45f941d9a48e010c82281e103060764297924c83b307fc0f090530306489400080431e76491c8228e9f249a18d474e870d2a1e548401b91ef056a0ddc74c80a51eae121410881d90b6a038c24481e91eb22cec37a8c3f16b63f5c0ed8d3e83d3105c0f4837107bb030c0628db886e323647108c3883c3010c817813f03c207fc0219045000205d4923844500f61c320f0c175248e07fc02190450d8207842eb8e1d045a1a0c2e08e9f0c6a1c3433586692a4203dc74c858d090a39bc47786030c7907860ba924703fe010c8228e9f0c6a1c34330866b0cd2548401b926f0b8203dc74c80a5090a17d479381e10b350a46061837083ff0f740c28043205e010c1489045229e0f740be8fcd02b605640a283a309fe07fa37bd367250216421eec29105fb06dc2894291852216740c24291808649341eb8e9f0cd219ac33090452a423a643af85910bea1b641488ee51eb22e641ee429180863a7c33090452a423a643af85910bea1b64223924d032e3f3437b81450c6a4abc74e872b07ae0e8c8a7859b05fa00042dd83c104b60ddc1938b39052221ac1b2887a8ebf010c822924d02fa1cae923871d83221c322cec1b720a50c9e2ce83268e2f15d48a643f987f2316a37dc7e700c91bd67d9896a8ddb5384302458f83be0bc493c858e8c931a0c89a820b865e078c2a342098416209c104463d8bae1e4c7ac8057045a07442a344ad862212b4a4e896a8c5f02ec0608b1c89fb13f4523416b82d60be401345eb94ae081e29f8a4c8397072c10345c38c3e16e613986048b6f048c0968c388a1314246e3459d818e37a22c7cc610a8b30bc3208c508a1335742d28dae8643187c124828a83bf0c840ef44d7817a2ac2260c93b14f111b64b183ab1379118e9358b7c888b0b5c78e83c0882f2d445c1864116e1101e2b491d0880341a428c43f9824a2df42a28be087eb4e0c52b43dd85720f021c3ce451b86190472c435da4d62efa08dc11b1c890c0e1818d48812701a43e1408b8126022c491853f123d0c7e581838729410c76484849512210c4625680a285e33ab466c4271862240e2021c0150086242a02fcb3f24d62eca021c01500be0bc431a8043063a09c40cb808126e6144a138c043063a0bc40cb815b02b2055400a831f04e206141e084c10d0a18d4243848b0e1a00f41fc92c31d510c761788015063e)) (q (ReplayFast.packedGroup 6 0xddc354922284bb12bc138870728260c3419d927683bb010c0a080fd03ba05e4137817500025054079924906ee09744988387082e039ca85829107c63f3474a910504b61674617425d83ba03f41c892ce83bb03f4257804303ba0974000814101e6492417883872a16163c2b48c5084f7232456d425d81fa010c000825d02ee03cc0ce425d81fa000402184af03ba40bc0be815902ae055447b8ee907821294118861f0c760a2c19084c5067e44aa0eec2710e0e4f7ca09830d06ed03f680f804381fa05e412e81dd008609ec693834306f909ee02181dd04ba09ec25780fd0a760cf4181844508320bf41884303a3f60c0a19ec043064e097607e817903ba010c19e8dc3192e0974693433d81fa09ec610809503ba47ec02184510ba614ec19e847d01660dc219ec0fd04f6308404a81dd23f6010c2e9845108c214ec0ce84eb207e0dc213dc0fd02f20fc40ee804309a609ec6938c97068604ac073851b035204ec3ab945d18b509ee0ee827b00860fc41ac80fd0a761154059833d08890fc61ac81dd04f603f4021853b0ba6308423e851b1f1a02cc09f8451012a0dc472b859d1b850dc61f88cd90256118a13dd02f03bb1c2413781dd0daa1b5c35f80fd02f2010c38386a127c20d64181843f26fa477431a85c309d6139413d4359808603f40bc944103390d0e06380c91b650c0e1df90f483bb03f40bc85d303ba12bc95b41dda88203f4021819d016601bc23f8c2108c2174c36a86d70d7e170c90f83b904b2071c2d041af8bf217fc24740fd81fa0d640d7850d008614ec22792cf036a128c0ee803703220634032837109121904674823306220d0a0eec04301fa113c0da92cf03ba52a418141dd808606bc286835901fa113c0da84a3259e12bc29d84d30d06133c243808907f22b042c681dd09590fe61fc950b18a1128e1ac902e889f06bc1c8c4af05f90d6613781ae864f121c275819c86271a847da819924450c0e24384eb034902a618180a883bb0a2c15c85fd091506be83a80fd808605f2054c8c91899010e0bb815b03ba010c0c9818901fa06bc0cb84a30912031c0d487590e7214bc28684af006e02a4032821105fa12941b8856315ee078645091d083bb06bc8178043015206240d781970326134c0f08a93094a349c6f38c5b1c2a0c4c0ee41e189a606bc0218193032e4fec0598159064e0eec01b863b08120782193c3c105fe17041f8859d1cad010e0bb81af205e05d402181af1f1a0c9c1ac8195022a0f8400081590782096c1c843e18a26370a1c8c591025606a4a5a861d0eae523c7d18b6124c62f2a1acc32709a60e8c0d180fd011214541e181a90eae1d643f087390a5e157453c8555069e21043878a7b0cee41da049ca930111010e0ad8177035e40bc0ba81af008502265be8be10c7a316a021c3270086065427580891526349c5f08b7d0256024a044c32708a210fc2278359072205b409583f104b60222021c32707c21144549804287c3113c1c883e10aba293a31ec9ad103902260d4861d0eb23e6c0448b1d05362d8230ec1a928ca1d5c1108fa316ae43a45e145f39b4a30bc1958d948b83232461741af835e065c2ddd2770e0d077619581dc8b733f3c24341af84de09c40d78487083a108c0bb8281081e427438445b79f6e121a138c6d50e1106be0d7826f802a1c1a0d7c51b20b61c1c384806320d21b5436b9499083a1394887826f02ee06ba137c6350d823b1494f941304de09c22cecb032972152ca50459b8e861d5c7a8459780da3f9a140d13d229a17cc1404591974e2cd46e58cfa8a27365466c81310a2514be8998c5e8a2b2e9c59a92951819144e1938b51177e371466c855d0f19128e6758c0d29de33ea244cd951b4a11bea778c2e88c7320c6d7845da43636aa22ad2ff012a2a4a227cba724d62cd2222cdb9190633645aa80e706a5106668c825d192510062b494ca86fb349c1be8c968687379c6e18c5b1c2a325c1a18d5087f324c420b85b7224e115c062950487c739248a48dc487c32f8c9358b808723118c5f043719c1a377ca778c50867f00f40138f2b07de133a17ec68323310ad615a8e4116f2115471142d39e0e3c3432242d18baa3a6215ac2b516c6114c5b642b588ae116470f42b39a5233543208d14841f079c19740e181c21bea104c2d305a201920f4d1b3041e0bbc18c41d9889e49c20ebd0b120964cd20e0c27321e90216216808481af074c45c409781a6409a040c6db0dba198477e407b864e010e6e183f91a4d0076021807b0276411400e8e9f0c6a0acc8028518803b01ec09d801d0106010c82280970922491c06c85171d3e493431a950f0cc20acca9081c1010241ec1fe93e325fe453c0cc817f0002123c20c843b0b8a035a07bc9890a82264a06bc34b0c1611743df88130c86188c313898c812f01ec09d8043012e160428c409780f6010c04b950f20f5025e0db955e810343d4735809680f700740eb80d703b207a402190451d3e08240218e9f0cc200740eb80d7208a3b9403d80710102356c8ba407b83ae010c0ec81e900f603dc2c0407b880201ea0ebc1d903d200740219045067e3a7c0eb82098412119c24f95210a2508262c08391154d075e00e81e903b20ad40218e9f0c6a493419f90450d8203dc038817701020bf474c81d70c32082217ec6610086411435541d79d3e) (q (ReplayFast.packedGroup 6 0x5be0b78e648573292c2808a54854f25741d48a1285030a0415342ad9cfa1c3c1c242ab85560ab42b085631c710aae68d8d230abe344a154c2ab05510ad61248026855b39042b58e4c85530aa49f88d1c855715642ae855b1a210aa62b385691c750a9e6938e510ac2395a03cc0bb00f10a66074872e85030a0414c42a593760eac4b042999a56159c72942818ab21574690427194f628641d389bc81e71a84342863501e509be54389f706ca2702135c901270a2412105d4b5142e27c425b8a6e84132b2c51984b71415080e1ec835683cf03649e341d19c6a396c2d28d80837313f429f85431479034650e82e913ed02c601b877e8153080c013409387a60b5a044c54b1cad021636885df0d9d01ee35c869320563d9a033ce7f0ff5013ea3086d8808747fc53e402f808600bc1df82d700f602cc155806704de013c105891080f700bc033826f0cfe1b642fa85f1009e122a033c02f00860efc135402f80f649dc3828043005e0aac02780890a1a0004049803701a2019c232822f015201dc96f82a704120f040ae839303a206e404240a98086143415592770e0a024c033822f0c7e00dc00080a9016208241e0882504aa0d9c17d81b9883a009a054c32f05ad024e2868043090e13ac2118ee519d2082c260408980f649dc3828043005e0aac027808880f7010c017804f00f6143400087091f1a0ae431c82ad0552121c2458f1f007a13a42fa85ff1dca079c1c79141201d01ee017804f0086024c38286f100f63ef4156922680f7013c01780930e0a1a8436086f104e2010c155807b2402122c2dc8299071e06e40be409380860aac044c20b124d01ee34287050de21b04079402f808600bc05980d105b60b5c11b820f008600bc05982a4805f013c24384eb005e16dc0ba81a4805f013c243842309d213ac01e804309a600bc0bb817502ae056c044800104de3b94178807b0c910226027848709d6134c1408709012500be0278487007a010c19380db02f23b7ca91802f0002083c178402f8086013c19380db090e00f476f822f09d604fc232802f0422206c29d84e909ca134c1409281152602a404482710e0a1bc430086e10d824fb41aa80f3069612542498497063a155415a431d8fc61d1c38d881d025a30d2178c2d707a60f0215cc2d7076e0f9a155c13f1efd0a96862851a84d7397428d420ba93e082c3b18d188417156c2b48d2a81fb18247888cda809f010c7b4843f009e03f430d820b24ee088c3838f6a84171afc13581c1854a0abc30240fd9cba428c862404f80863da4742820b009e49dc06f8491038211f41558ee51fca0e8c07e42ab8d4a3c7c8fc82aa83833a1493b843f00860e8c18e82b901fb070416180fd05e2246218ec4230c62123a105c043009e082c7b4843f067e11f423f80b3218a0b5c18e851a867f502c0d2431da446199c364404f80863da42288709009e018c72e90c51d6209e48a58ad524d62b5a178c6092582336a027c04301be013c78f8f690a360ae67728fe484d70efc16b42238cfe146a105c0431ed204ec01c8f79045e3a0428d41e7878208241f341c18c4a188c4a0411b9f3e551a070c56303550216793939480fb19bcaa0407b96222c3c56a8aed15b621bc5844043808601ec01c813b2ac2021428d831d00fa038408b8487200601bc87a81c10c960cfc0f381fb0a8e4e840e840e1823601ec09d8085008609acab0831d00fa05dc9ed8f8d090e400c06690f503822a5c65183b70ce901f603d813b010a146cab084e7007209ac021811b0002082c0ba80ed1e1640bc03e81650a6612fc1e085fb05724be47ac407d8a36010c3418e89099e44440b883c10b1a01f4070420b80f60214ab08043044605f208dc31d00f604ec042851b007209ac0218387023603b422a80011dd605940b1820b0781046e135808500f60f8c1c3956109ce010c29a811b044749bc243411b92621484178855d1265021603d9561027613b427380430a360c7425280d3035e021470e8683089e3c7a042c07b2ac20c7425280d3016e09ac610813b0a36046c7428043234e000447b804101160f846938b7d1cb22f84719812b0446021218ec07b027646b428d411ba3f619fc23184a480f70e441358043091201ec286811b2a16316a08dce85011501ee244839100f609ac021831d02350e461c89075027e46b203dc26b0086469c1c88c21094a034c03d8e8508ab40bc045439187221224135804309a63a1407e8d271b861154063859a891309ac81744638db2034c9334455903a316a135ce8504de41d42dd826f0e0e31dc37882710e121b5c02186c1077e416c35083b9233605f44d0807504d6146c03180551d1e175a135c3bf20b6010c1dc919b02fa2684840826a889f461c76a4445817606aa20cc67721fd105e06493b287f31894a3a43618ce20d82148c12b05210fc608991d883d30314a67416ba0f207a20b3c16702d5013e114804e86cf0bcc1b3437d824a23c21b8c60d1a890d660c991128687048c083433f896614b219ec447290d0cee341859e864308c49a64311826e52b2186c6150d650c0e33e9050852303043c6428b8c463fe212ec6c3260d077630192d281fb03f449341d583aa369207ec9250a7e24aa079c4870b72122c01e92c28087010c07e825d03ba0504145800101e64924a85854519d10a2e23e800101e6) (ReplayFast.packedGroup 6 0x284433c82e300ce24244c182e90ad22902174c07b094e12a4a3f426985c209a4a03890884d328e45218001136a0b84522947712b6223435f8a1121320f0c1e48983121218540db933b04d218e496881552652151a170c9eb0dc2291417487f1142102a69e7803d015109a61c291fd045e5022132c6770d1647220e9c68d0a71000e2858fc90ae61bf42cc8003150e1a2c1fb87f10746203c50e80d1117e263c27289148007166431280011f921bf42bb867f20ae144428584ff07ee1fc41d180030dd60af40e9826504d10ace74e89f084d3189400089b3142a278c36a867905c20c343588843285e3a742a2426585d226bc84c83c315e209ac059859e83a7287ca2589f880070fdc1d187f1000216647e485730a16000c4e18a63143e0b8c34a91031322139448b40038a163f242b983f720120e8c3f880010b3215dc33f90570aae0dc42e285cd0b9e171c78181d323fa3a74217896514d6297c50d942f0a9e1dc4306824104ca09a4161800305650dc62cc868b00023f2437e85730cfe415c28584ff0c9e26cc4ac86790d5a20a441087fd1cd20dc42dd94308c9f16643458625000219fc82b84ff0d4e211442187e90d5a193c33c89b51292184c120833728dd1a9e2cc868b1f921bf42b9850b1e0e50c41e485bb9d3a4bbc27285bb131116667e486fd0ae619fc82b850b15162a3ca5a80010b321fc480486a7144516662cc8a8a8d4f3f2437e8a8b0002271c54786790a16299c34784ff0d5a1a9c48d45998c2a17142e38f030b324e7c54246a78cfe3f2437e8a8b0002271c171905712da0e941208577104639f48db838b078605143c3442f8d4e48d215ac435085210bc6df8daf1b561e048a0424d849a0ad205fc0bf212113962b480b309c91f0e8db8a228f830e9c4dd47bf8d0a3e4a3d4c159278515162a28a168f2b0f244c4479391862852226c44d14951e3e318904723a6108c97c84bb1e4d1e362e285c72a19145622385148c27182c30989668f13244c48081f311f51dfea0188088ef707cc6b5444d94aa27b41928a5081fb189407e42a1858a0a82012c989079627c200fc01f004a11345554767a04a13643b144978cee513441a87e9106e1ff4304902523ae0a2c9bb91c50066085424b8766864b19dca2688350fd21adc31185c7064a475a3b1c68d0ec51d9e09a80448ec7188ca1945398b0e171c29c45b78b6e257a155c54f0555195e2a68f7a8b6318b42d8435789fe0d5a251c4a3250112b604184ac86c319a41b0464d8aea469a2f1c5411e123d54326843d0cae178c294430d8cf20c32094c69102511846308879484c30ea488b41b9837209823b0cb6911551d7e444886b074e22da190c27f06410bc602984a485070a0c178472fa0a64c72395cf2b099512ce25995588d6723fc48b836512010a1614286b28d631a2c8e186b08e2f08645a946eb8dd652d237dc6d113691bce54689c506ca27ea343c5550d0e1f92364c6f30d9250a237cd16708e63d6c1d046db94f21b6c4de46eb8d161a5c4fc4285852e1baa0b3c1671fd109ce13982850c091bde10f8a868deb10d41d946f38cc2198c27b46f192f22b9c4c844e989d23f3a376c67b20991bae14d8bac8dcb15ac46746db86ca27ca36aca1f06ca278a368ca4506ca27aa022c43500891b268408da88d67355c5da46ab8466185c376469d8e124932343c73324c519d602b805506fe4822337c1d31b2d199e0a2843b24e1194653f81f3131d192e2a485d88c9319e4a5546458d7218b411f87fe8c831a2c33b88e68c7f5284536463d881a3a0413f863a855712a4155461d936e29541b289ec8bf317e44c14601a86229bca17943114c517fe0e78d8a8bfb3a2c4b945f994920f2c4f545338b8e14ca2efca65234627144fd8a7115062a3425485c70d76161ca9945bba85e261a19cc1f3079618a42c382e10d2a16ec40b923d0f12138419c45d9937627c41b28a6e8b371a542cd45c1941a1762054c6a7279e48d420f80a88b7f19dca2645bb8c5a0f2c1709089288d166e34b859a8b7326542b489fc8b6f0b144c345b5848209144a2407b8b0e01ea2d8c24507921b922d3d0c52199167e0d18d83034105a60b48aaa8b3b0d2c8c4459b8d1628122c8c677145115a635385688b1f1a340f7c6230b8e4edc2d381ef0822513a2b4cb37108d15161e389f08a730b8c2d8433385c20cca299d43726be0dc2192d1c5064a1352297c6170a5d12ae2c484ab1f4d14c69af86428a5f103434193388a5b37f461f84db1c01145642393bc8a27171c5774389879250b41c4450d8cf6420a16ac25105a913f634e82e71f4d139e5818a7680cf0f24033881e89cb16fc7a544c1943229f41e4898a870f25ec6f7435786ae15641c344b3842e08846ae44ad8c5e02e45d344a3841e36a2249c23103d9122648c890d121e24247cb88fe88c728942a18a2a88ab23e448c83ab11fd113e75792a480ff094c03f4387870e370220ec2eb06350f8e304909287c3039c95893ac872702e42cb91e321cd0cae195952c872323fc48c83a712090e3e7288c5b09ba38ca1c3cdbd0ace33521c2d1fd29c24c2a1abcdc11b761584669434b8cd2131a19fc61f0b6a3cfc23a824d0492476a197c68523750c9e05d87c2863b266c280899686330c648d78671274a14e2178c60500ea5242155c6251d2e14c2154c2a90555)))) (q (q (ReplayFast.packedGroup 6 0x6546d2802119b205640068dbf1b8a155c6e1858100ee2efc22287570fc23e8c05d84d3022a027ca478554812f021c617800d1b7e046c6418dc5004233642ab8dc30b0201dc5df84450eae1f847d187b10eba02ec076813b21764614269850b1b5e4244931883b0aa210b45a88dab0a3a371c0bb8467123a163436e407781da064c23d809700ee49649068ef902e2127c28593f51239046e0108cd9010e30bc6e18557028a046c6e2852102722efc0d881991b4a4ea405981f503561d5c3a787e1029e1e542a941f599b203045a88087185e06646d2814515ea4ea424f847b08fe0f747c482731b360e0c50b41b1801a36fc0438c2f0276046c2ab802119b2371409c8bbf1d8608446e18521028a2bd423d93a9093e11f423f8857123e36bc0d88dc7085a474406083dd16a209cc0bf41398176451a08dc581004306dc0068dbf0aea021c617802109d6046c641811d879a121a08dc00d1b7e15d46dc8dc5010e30bc01084eb1b5e10a428584d30276370c94d80ff8fc64f9c3d39275023500860068dbf1b8a15d46dc8087185e370c01c92651906148407380ff23be008425f890e81ff06345df831500da539c04d400d89fe15fc07f84ff010e30bc01c85571b8a15ecaa58dc70872047426992110a0a320c3e887cb01da22a40c3876d0e72408ca8d8da50646357410c80f9001a07d48c78293012e2efa08ecdc7087203746e18087185e155c9328c8325c2039c29092110e6e13643a78daf023a063424d411d8272477c08e80230692113a07fcd9507ca4b8464183eb01fe0c140ba8d9a87d713fc2bf43e589fe15fc6ca848116a2155c3a087d307fe371c39e8765010e30bc09b80d507d60f9224dd55b177d12062ab87410fa60ffc39c87590e7a1d941f28481009602e42828bbf08fa371426c8dae8903371c0438c2f0aae06ac66c813701ba0fae7ca8ca30466357469c830721f50f9627f857a82370fac08d43dd818202ec5a890f5177d046e2078daa810f046c6e187e70af6048c1ee8c8301d203e43a087df0e6e1d3c3f38db90aae04fc6e2852122420f94043859709a61384228845316a22efc6d790f51b5603546d482d185a2128a1eecdc30fce36e41ee8bbf0246039440043dd8fce36e42ab817316a20f7409180e5090236bc2148dc308ae126c9ec80f88903033c07281230fce05cc5a887ab1b5600c4240880707ba36e42bd8655027e36a407c821105a21cf47ae84371b8d201e3d58dab0fce4ae494047ab8fce36e42ab817316a21eac6e148018ff61ffe89492a28ff705cc5a847e79b8a15d442f8dbe823733646e2811b0b011e065608b3a8237105c5df87810aae046c0d6478189c2187a391c1b11b8d105e6e180bb2631021e1ee806b08ae1c8c04341bb9b8636fc2b381330f022efc05d92070376001c6dc84171b891e060c98dc50d4f217c61741bb9b7e370c0ac81bb02ee366c0ab8567034e1e4417f83091a7215fc75e86dd04e106ee6e18dbf0ace04cc5a880c103561d5c7d181bb0d4e498c5df46a78eb61f340c98c2f2172187e23e8dae837736fc0998dc30ace03040d587591f3636e421a92a31f422efc0c981ba8bf7370c98c8dc48b0b032405d8db91d862efa291cdc50aba370a238c2391b5108de2ae84448363114411b82391b2a04c41198d39045a35740e1847125ba463439c825b0eb243d45a880c1081206c2238c237047236541198d390eca1cf496e44098aba37120eec1dd055f136c7d041dd8ac615846eb41c1860a2f6a0bdcec90bf60edc0bd91f720863d0415783b70496201c11780df05b505ee0bd815d85f6057480e417b812a0edc12581dd100e3d04117861f0d8a102473981c102f5102604a83b70496201c7a0822f0c3e1b148a5815d02f7077416d80db08e205ec2048584893326dc1c4c6a722b226ec29184af137212644e3854f071227143b8cfab13851a9e4da8523095e26e424c8389036e1c0480a4523871227140db8523138e1a9c4e189c10c1200542be8491093226e49f6882b12ee26bc29891d3137d14c631385c70a6250da24cd159137612a40db86a7138200542be8491071227144e1867706aa127c4d789b50a824f347738325106e05144df87bd227244041eb83df010644c424c46a7836e3a84471801d1381148e4e189c10712271433b868b0dc245644dd87010a46210c42087e90e1e4f3481e89b48ccf211442187fd0fd2190ca4286ac8a4706dca1788e313710e260db89b7000651dc4e089490c1a19ac4e386b90c4a270c2be849107ee1fc41c483a3136626fc120944b0b0e171c4d7946b1b0a202c40489b906f239a421d942f1efa26ea1c4c9c3136e2704001866b138e1894a3b89490c1a0fdc3f883a31366512c4d7856912ee148c1c485b10cce26ea335c6fd1d41148e1d189c1129218344bb82d7071216c416285228c9f000c37e91511d3d072e3188f1f0c0a20040e541d98d2e426a0b2c16503b117ae2f58a4e8b9f115c44545bb89c21364629459f81d20cc40814599866253f4918457797620cb45c845478c6a51547414545a30e1c9229ccf8d003a15fa288c0391fbd1396257867f28250e162478de509090dc680e8e711ce50c361b4804485d347741eb866b07724d22170c6fd229d09a648493d11479019e1708a3b0d2a1b845228a390cfe09a451f940d0a9a0e8c1de83b9136a) (ReplayFast.packedGroup 6 0x8440068dbf026a01ac617801f19b204145a88dc3021e025c2b3875b000a36ac08c8db9086a0782082c01f19b205444834097803e33646e1810f24b501ae0438dbf01d204d4030874501fe0412030c73925c100960458087004a3364098806116a23714035847d1b72158c2e78dc280d733640358327177d0186043802519b204c40068dc500c230bc6e1855d02722efc87a819901663e246d2924d098101866e2802519b20514045821100c60184080819d08fa43d46dc80c90ac63ec41cb84d305a236aa012c087003e011c6178097177e06446d2832b0e8a1ce43a8802516a205e49468d9a804b011c0a280251b85025e043806d012e2d446e2801f185e370c2908392812f007c617812702f2370c6cd830507c214846e2408b9b5e041c641809719b2021c00f8c2f01d204840b88b511b861d143a88dc50a42022c0c88da502f2053c1c18d9a82e3021c6d7809719b2041c641801f185e049c6e28dc3029b01ac8844121803e30bc0938105023b13846e24097820e021c0988c83012e01840068dc3023a2efc0a684a51b71047608e8b510182041c0438131190636bc01a82111b8a15747af888b085a1c8a08ec097001a370c0908171177e047487a4171810e04c40838c831b5e02ec0a68db9023236ac2138170829b05347d2931282e3021c098803504223d7a090c1072751047697f81b8820f021c1b18daf023a30bc0938107185e05cc0c4818b16a22efc2f98dc509c22aea08ec193003e336404b8063001a370c0dd815b0372499c11186d8812f36bc043821108a2370c04b801f19b204c40908c8303262efc6e280bb0aba49ac08e8b51090e119c6d54121803e336404381311b861144108810f0812007c66c888b03562d443ae87b7023a36ac08c917f1b71047601a842723a1043e0a2801f19b2370c00680c9018236e45a88dc508c21574290853714d1025e6e18daf010e30bc093809719b2041c64180e921be3712083cc2f1b8a336404381271b8615742708107177e065c6d2945106f9041e6e1848d046d025e0438c2f024e36bc1b18097177e043c641818b0be6371427081070e921ccc93187fa821f025c6e18daf01172efc0368087185e049c0454097810e30bc0938dc308a236bc1b18191031237142f98c8309c203a408387450e9a1d443d2929b1b7200945a8811908b90096641806b0049021e6ca808719b2025c0908db9019208e4087806100c63abc6ae80330422370c5aa811c829b10046e141219b2a08e404b81191b56043c6e3806100c63abc6ae800d094a11440908daf07da1ecc91541219b2a08e404b8061010e33646e1810f00c63abc6ae8033042211f46e28bbf0aba02ec08ec12b23a1046600685d2821f371c0068437086636e42e98daa812f3654043817d012e021c66c8b51018206542fd8c2e812f021c66c8b51046234e403080631d5e35740e182391b8e08446d28097177e0464095810e823310dc216861f1b71043e0608d5d00663d7a07fc4db1b89025e0608d5d0066371c034829d24621cc43b5918f03ee0c8c19885a30a1230bc4278dbf0266227a043c06100c63abc6ae8231010e06240b9818b02ea2efc5a88b3b03a9021e023801f185e01840318eaf1aba320c04b817916a2370c091806b1b8a021c2908bbf029a06443a98da50e8e167a050c0b90b31025e641801f185e08c469c806100c63abc6ae8d9b06122f6c23b83310e6e370c6d2874f032237145df85210b2d022e8848dc4808f007c0728c2e804b320c6e285210299007e09b800d15ea099c0208bbf003e063ca5494af234a02dc06a90e11b722d446ca812d008e320c7858dc306a20d3495184b30e4e009438d8dbf056a416a023c137001a099c00f818f295246946dc8bbf01aa2d44023872707b5011e00f800d031e52bc8708d95025a1cec893401f801a099c5df81371b4a007c045818719063714073806d010e366c1c1814b0ea61d5439d8733251a365403690e70142011c14e93ad1aba0bfc934408b801a099c5df8137037e469406a8096810f320c03680e702f22d446e180b90a4205343aa8733044d007e09b8039001a007c0769265030e46940b981751b86021c7428d9b1b86003457a902f0bd606e48f0833f21ed021e1798e91073241648b381b8803f026401c800d003e021c179839b04aa0e842fb860304ae022c0878eb9004e44ac1f781791d1a370c23a81b8811717dc09b8039001a46940bc8e8d0df2370c797808a803f36946418137001a0e0c6cd801f234a05e404bcdb906e62d4200fcda50072003408a8dc524a2007c52e8a7d0a9e4ea4534401f803e299c2a493a914e5007e2a5854d0792296c4c3801f2a3d021e0068905143204546e29251142a1534511402581723eb49514021804a29ca006c00d004204bc6df4021801a00840db8dc3012e320c6e285210aea36e4006804d0242021c61785570232134c28584eb1b5e03fc2a84119812e370c6418dc50a4200340908087185e046408dc0f10a6a243a04bc00d010e30bc04b811b19b204bc6df84eb0aea047208dc12b0019025e0438c2f001a4994010c12b19b100366e18087185e155c0068dbf0276008466c811b1906160403b8bbf017611143ab87591f461ce404b81951b4a05c46c1809f24c6026c14e8b51000e35740bb83451b3645bc6ca4171810e30bc08d8c83012e)) (q (ReplayFast.packedGroup 6 0x2c7400b8175174e12b409180e51db24ffc0308756802f00e45c88b9700262c7401e8bcf17c2048c043401380122f140238bc3007a2f3c01d8bb100722e4402a80530032015c0208177064205e45cb8bab174e2f840918213002e004c228917d179a00fc5ec814300f1005e1dd827906ea00141918880801300ec5d880391722002400f801707523e3c5d581eb10b5005e00b8ba7012e00e45c8800905fe11dc39f87a302e6014c02b83ad04b6222480d82d504a21d84002408b9fde001200fc0090d0222da004c03b176200e45c8801900ae030c7c78bab03da4bfc45b809700762ec401c8b9101863e3c5d58057003207b404a888d002e2e9c04b817317c200ec5d880391722030c7c78bab00ae00640f692ff012a033c1d38277000a085409180e5172e00f45e7854101f2007c39b873d179a1d3c3b487c50b2a022c0a98be5009600242d2917b05921742067c87710da1504438924f10e5030e0238bc30032096c2498bab061221aa04bcb1d008e2f0c01e8bcf00762ec401c8b9100aa025c5d580c3019e16545f285a52a7a4e6c45340cf80722e4417f84770e7a00ec5d880971756011c5e1830f0246005c5d383a3007a2f3c02b8041214216545f28219085a432c8ae800481872f3401c8b910246039401e8bcf003f1ebc07c40178746069c0c28017003e2eac02b801903da00ec5d88277000a08540638039172200f45e7808b179a109c46c408b807a2f3c01c8b910b2a35b45f2401f80722e44092803d179e00ec5d8805500ae084c0458bcd01863e3c00f825b0e7a00fca808bd8818700ec5d8803917222c7404bc2631f1d022e01d8bb1042600e45c88125007a2f3c020842701162c7431782631f8e11645f0408b80762ec401c8b91007a2f3c02a805300ae3e3c12d801308a245f200bc03d179e00ec5d88039172201540298057011618bc0638143000a005c5d58f8f04b600fc04b8012802f00f45e780391722015400b805704ee356c01f809788a245f45e6408b85fe00e45c884770e7a1eb4092803d179e00ec5d8871717ca022c5d5859508062f32045c2ff00722e4423b873d0eca00ec87d8bb080f310a42034047807600e45c8857700f2011c00c805705fe0c1c5d581ed011609fc1828bc48117015c17f8019060e2eac0f68079007600e42bb8bb1042e2e44093803d179e010458e8343060a1d245e28275000a030c8658b53084e2f942ca8bcc810f05345f1407980722e4401e8bcf09c22f8a023d0d1068500ae8a582da803f0c2423b400d8e860d0a002cdc5000a36fc0158cd9003e1a9a002cdc30056336409f8005001a4694023802b19b2001400680791b7200ac66c8047000a0034752845700563364067835c808f36540238d9b0056336409f801f185e0014006830523d22f6ca79873d064617cc6ae8729010e36e40458b5101aa4fca045c08303d24a8c59d8783177d021e0158cd9000a00348d240478056336400f8c2f1b2a049c0158cd9027e00140068179234a49bc5a880471b721ffc5df407996a2035475240638e3e027a015c005001a148c48840258e6a439a002c02519b2001401581bb190500ae0158bbf010e36e40128cd900f22d4406080051b7e018c617812501d211f46d794bb2431021e0028dbf086a009466c856b00f22d440608063185e0abc6e24079810e022c3a687d3000a36fc0128cd900c630bc092807919061b946dc81191b56370c21885670a0901e600280788117018c40e8c2e810f018c617800501fe36fa002c005004a148c66c400580c630bc0158bbf000a021c6dc8ec30282022c23e881d023a36ba045c063185e03946ca802519b21d143a187390eae45bc6cd808b01822d440bb92331905022e0318c2f004a4c5c66c408780c630bc072802506a63362031cdc5004a33640318087011636fc2b081ac8117009466c800502761612043c063004a3d4466c40638eb200ac5df819319060094a688cd880c30bfc3a18375064645b2015c02519b2018c641802b032a30bc20b8dc48057009466c80631906021c0458c2f1b8a01843ac80970e721d5c7d1813b1b4a0614987802519b202ec0029311246236e46ae80d90055025e0bb8dc316a21574148408b804a336409280bb03521d5c3a18101010e001407293ff22da0bfc1918fdd0be5021e0318c8300f300940434063804a3364095807880c3009466c80bb1ea100966e28005004a36fc09f8061177e00dc067806480c3007c617800500c213846d7803d25f5018600292fb00c2007c6178c83007a36bc03187491039018e39987b524c64c4c41d8b511b7204646d5406183122efc0308db9062a062c6d280251b7e04fc00f8c2f000a048c0728aad1b5e00f46d4929316a2498c398873b0e8e0cac0818d9506464a1c1bd4061831636940c48bbf004a36fc09f801f185e001406e8da9005601946d78d5d056e138414e833110ca1df442e4025803e30bc26d8025190603a443c80610e8900960128d95027a062c6d28189177e007c61784db09fe0014a8c8db901ba019401585111aba0adc14e8864804b062c6d2801f08dd0016002801f004900160028c8300c6021e0dd8cd880d70bfc4644063811600340319561185d009661780051906021c1b1818b02ea17cc0e08d9a800b00140128c2f00c7018c006950a804b0014045800d2ac100160128451010e) (q (ReplayFast.packedGroup 6 0x50203ac075024200740838103008e0d549c8866b149e025416b8138812b030c82b83bf012a3a6433094991f6a06440a1c197030104861aa89f6820f0d544fb86350d820172081c635008e186c360843f0c0a44e41eb8121020651dc12c8073020d04e64c289ef057227c44a68549058a36f2090c0470c6a186c360843f0c0a0d540e38e8113d901d60238f8d0dfa02bc31a93f90d42186c21f83550d82048403a89ed261a12bc33f83fb0b8603ccaa141218206011c30d843f020f103423a410386aa27b2080c5c70ec64d7c2d640f786ee14046f0864b1ca501263638047808e00cc5294047808e411401980f715120d540819453143a27dc4c783c505ce1c2450e8a891d3a402c5368a430a82183c13080490242259a023c103006628741aa89f701ee263c1e282e7151229fc0808f8d150e298433b8107027217147f28121115e259c1d4804682730b9c35e913b287a12a40a2924f14d9041e4fb89c104de041a090c8ab051d04061aa803301ee040c50e8a890e12263c53f862b13ee0f14173813914c21a8428584af1e8e4f940808411024104e654386771d3a29b44c78a7f0c5627dc32883c505ce1af425492ed0d3244ec1378779106a171477d93cd201607f42fe40f7a29e0f7c9f680b322721c2407b85730e19017621f8001011e017207bd15127c103ce34292cb0ce5030e04a863a815f00dc01e80b129320bc202ecfe50d563a02024d0a90186011a019c049020600cc09c82e700ba1a7453d8a4f14f20f0c1ef86090cee262c023800104e1017609c81b700ba00e401b9257114e22dc45880b10a4e1824248853110c501760db813900921af41aa853900ba2a3452b8e9d002a00041c48a710afa4f541bb86f30922291c305843d015e1a7c89c93e10786264c1998627048a1e642f7900115fa148457c40af86aa295c74e8a8d0bbe2a0c9f68531132501760db85390272012431a86c10c12050c07b801d0ae600549f69277067a261402e84990d0a03cc0cc80af259613a48028f7526a103de0a1860906aa06dc09c8049020615f49ea849102a2053c0a983bb093201744c889851306263474e80f70515054e1e080010c1205c452a415186aa0f7c9f093ed1ede45440a8414f8c12053c0b8800102a60e2402e898282e326142988a5082a7182474e800107120ddc1d3805d06ca03dc6e44151a70611320a7c991114a05420a1c609036e012409c869f27c2053c0a1899100ba05464e1800114a9053e84b801d27a9050e09c86910d3e4f843048355036e01240818143003a15f40a78985130e260c74e8001131203dc4bb83770de212a457c850c829f1a7c9f0860906aa017424c8685000228e430382a703d64c8c30383a30c4e124434886770c1217142d38643050e203440580830fd239f43dd91010d5e20145268363028a0c620a1c69f27c2040c1aa94150e963c7c8fa8985149a28e48d981cd00ba181c04b83a30f7d04e6019804906aa27ec304813927da49dc0a1897882730d544fc860913e61af431a801d13de1a3c0db857d27aa12444f5813907be44e40a6c05913e904e61aa860912f204e44fa913902870f0c85489af028300044f6413993f20a2c2a082b313d904c61aa89f3036e14e2019c04906aa155c34e870907be411474f8f8d026227ec4bc89f9006627d2098c5570e123e3400e90450d3a0f7c1aa813113262a345328a8303e6171c2808d79041a3952098c5570e123e3400e8e9f0cd21984822869d07be0f0c024810306aa04c429f85430a8e0a045268a3d032207fc26341318c124114098949514a24eec00089be826304c45318653130d04c630482e7208a0c944c8805d03e6270c09381fd20be17141068e9904be36042708d70824f1bdc08ec2d70009012608183550092155c38490451f1a28844f18a1f023a286c1928a14823b040c510853f023a3a7450b41218d3607cc2d5411d88c64e4451340498092040c0008a1282334f44526410f82062882024c1031442040c0878a1b208a1c241aa810322720f0c4f18499143e19ec199883500923ecc07c90f1142e4f34508410f82060d5431a81191ea64fb438489e3143e26cc2e386770c460d94087902d0a1625fa08cc35513c600743118a1f0b8e26cc087c60928be20a43fe86430922435450c4107874e4bda02cc1ef0fea2034059805926ee08f4a3340598b0e188c2e381ef0fe61fd41bc880d08763bb2019c5c70c4e00743048677020e475ca268419204a00cc14b81f1106a0b2428180590fd21c648e241078cd2198429f8e830996280a082c2e7078a0914313943f0b8e50dc0f98145232e1fe4080871305460692081c10307ae041434e83d7227218d41aa900527aa213c0ac819e820b0f5c32f924c8207477431a93f9020604140db8a4f20a64542082c3d7059d040e1eb85570d3903fe4dc89ef06ca298a07cd3d10721033e67b817316b9030e4db946f012f0e444db849904e226cc04b89b9283a2714a40854b138a14fc24c8f30812f025c13884990721025e87b89c50a92023c3b89538811f0254206863a810f2bcc19b407f8a961f6c42295270a51013e33f804f002a41ba03cc4ef1e3e42b408982ef206901862a284ed20f5011e31086cc80833cf432c403f811e01fa00fc43d0555005e0769062802719841a5400980122f140238bc300722e4402a80570026) (ReplayFast.packedGroup 6 0x540098a4314da1af40098075087a263c53086130b6a0b5c1e2877714fe411437e8a770a7a15246e040158026011c00a8f8d229e29842fe8a531d3a18fc016864f09cd00b629e85491cad005602382c300261bf4016801514a500b61ef80b3051251e4a154015805a011c74e86fd00262a1c1aa86350bfa139c31f853d14c220442a485010fb21f543e387eb09c615c42b68411034e124424285f5002900b6023867f0dfa02bc31a86c127da1a849fc84af09ca01e4016922306260444243848f1e4e12940e48e1d1e0500b6009804727da17f437e84e71d3a18fc29e86c10c6a4fe425786a106aa00b49678479184219fc0c286d7077a550a016c04709ca18d493b84d30dfa02bc0098355005a06440c7848b25860ddc1379121186900b6023927700260d5400a86d7257e43d40a1401588d20ddc1378ce51bc6158c6ec401386aa18d4360804700263e3493b93ed0d424fe402e802d00be12bc2728015000213cc27b8cdd0c2a18140c784790551017e4c282c512b900b602e804700263e3437e80af27da0b5c3509277005a026433880a7002a52c402f40a7814e06d40c784f721023b7a04cc05d008e004c9f682d724ee3e3437e802d09ca026405381b3036a06440c786c9259e4afc9ab8486814f017c82d802f1f3102660238f8d0dfa4fb41aa8f1f27de46cc1f993ea80bb011c0098f8d0dfa4fb416b863527f2505493b83550d82139c527867f095e139403c86fd14f2293c25786a10dc2005400084f709e60ddc36d8195018610449ba8101157d004e31a805d0132480495f8047002644e41ef82d7208a1bf400e802d06aa1b8423480a7031602dc268810501a636cc2ac8db481a7157c2b28dc0816f0ddc16b84e70db617fa053c04706aa4afc234837707be0b5c37081df0552139c36d8d911b16363466280c3086a0774611409980ba011c009913907be0b5c82286fd003a00b41aa90f5032206640cb82a909ce06041de83770db636446c58d8d18461bd463c405d808e004c82286fd005a1294069805d0d82011c0168013208a1bf425280dd06aa1a7c834867d2312067406c913907be0b5c00e805f043e16dc280815b063e18fc4608b7280bf0d5c6dd8dbd0aba334202ec02d0026011c82286fd094a03741aa805d0b8a4de405b849122720f7c16b83c300ea139c53c8a4f0b5a000440686db06661e44662405d808e0d54009913907be1a7c31a85bd23663c0a009c02d008e0d5431a801307be0b8402e8f69014d0176059870c80270074016804700ea18d49e8866b0132017407b848b02060aa40c88fb50026017a081c0f70c6a00b4023801d0cd6026402e8a4f0002004c0818fb481ef18d40168047003a19ac04c805d05d20b5c03a83550d8241a40838a4f09ce29e433f80010b3a0ddc36d8d911b1a361c611843101ed041e023801d0cd64f440168121008e4f4416b801d005a0d5408394830209041e0168047003a19ac16b8106820b0ddc6dd8dbd1b1a176429e854914750266023801d0cd64f4401683550c6a1b0437085f50c06112c234809903ce11e423d810506ee0b5c27386db1b2236345d98b3f1b121364343410585ae0414090c21f0b6e0c7c31f8501210904160828107a59e0d5a082c3771b7636345dc8b490bb214f49354099808e11a400e809902061c741544103808e0d541bb801d0cd60ba416b80750dc2139c53c86db1b22362c6c684350186308c07bc4db07662adc4ce943f145d030e0cc8195039d0266023801d0cd64f4401680751f6a19a404c9151149d026600e8f3500bf28e424a860b02e20b5c00e86f700be269c4cf831d21d5017e37b84950c16189c323880b1e3629344088a4a80bb3a641c2402d808e186c01686610dbe1b6437786a10d3e007402e805f087e0d544c280b31dfe030c011817728e5017e206801280bb01d402380f7005a1a7c02f805d078a0ba44ac85331435017e33086ef1ed501761aa8075008e18d407b802d0526186c360843f0c0a1a7c8f886a1003a1984580805d05d228640828a7480bb0a4c16b805d1b46367c2ac8da080bb0a4c2db82c50a021dec4b2402da7c218d4360802d00ba2612016c1030c1a011c9f082d71f6a0f0c31a8f2d00ea03dc348861b0d8210fc30283550c4e0b149e8939700be020c141802d06ca19e48e385c51e0500b64db89b3261a0e8c016405f86ee0b14313860d047a11448b384910c8e202c404877505420264935805f15a22d345678b4b0bb2147c1bc41039f6a0f0c02393e10c6a3cb407b8075128625644ae930d07463e7455489650f320ccc9cb894881ef18d4360805d14a9030e023861b087e4fb4059816d1d3211d203ac0750242011c9f0869f0d1219841ef83550c6a4f441749057018627a44f2894b0d7603da061c121008e030c03a93ed27c21a7c34483df06aa18d44fc86bd27a203dc4a8895312ae140446084a9129e074c9cb894681ef18340a640c380ea048402382e127c21a7c34483df06aa18d417489e714f2293c50486bd28ee01643068954812b14042a488110a7a1f643ea87c70fd642dc271407586aa27dc023835501861bf44f9804701861bf404a807506aa18d44fc897913d626bc1ca862727a227c421e853d118227bc93b93f90786278c22d879b236e2534a3b89ec818702541aa8f8d003a04c44fc89ef27a203da04ac12106aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c778803710f6225c354850b015500de34a903b078647b44294009807a0204370805500a600ec01b80570e0222dc45888ab0cee1824345862500020dfc435800905ba03dc002903b16d20f0c15b40098102189444480190162124480e8e7305e60f0c43d834f06ca21149b78037001200ec01c8c871872358c0368062807b1fc4444948328ee1fc4050867507860204458886b10b64264455402b805601a444880b100a6129404c930c805700ac04a80808057214c05788a700d200ac4518019006e00e40ce80b1015e02040298675094a110c370803d0076015c38385d7113a152c0e8406980d222da057c03d007618c497a4069803202043708703006e002402b805500d20dfc01e803b0072214c458886b01861a2c33b80af10f63bc41b28c871872358c6ea806d066203a4876814b0c9253a43a940af90d6015c02a837f007600e433a820307860f3c43192fd111101a60408069016e02bc05c88531162030c1ec868b0cee218ca0288410e1e513445540b981021b84034870305d602e435480cf09f212bc46840b981021b8438188f511da015428c80b911b9033e17f80550072146428d84d304f642ba05cc657010102be05b80810dc201a438182eb00aa3f6c34486a90a32383c0578104816f01a417583c3116e3f6c34486a9015f006404080b1092200dc01c88a310a622c444b80c3033619dc280854d034e1fb42b74095812a21ea034c0690143020443d8889012b12dc4584069807a006480d80372255018e14c9416805702c49cb82f0803322440158063114601a445b8019290651dc74e889d0a7a14bc44640698a7e150c44e889122a62232031c02b0162018c45b80691d3a2242034c89d0a8201a2031c145010202c401e803900c613d444b88ab012a2274155843d00d3127c44640638ae6034a015c0b100aa014c01e80390056069c0318069031619340df84f50af2040c42a4069807a00dc01c80cf1c22310c7028bc700d202e4072812309c243f404d4063805605cc040803b006e00e442981b702b6228c44e854b1af6315c5ef8b7900d20282015c85302b222240ad814526b20f0c040802b015e018c083889c80c7155c05780810dc21c0403140af9eee212404080b1007a00e405b810d0ae613d408780af11ae0d3c46d410f91d20d3c472410d81a615fa05bcf771092020405b88df1e422384086942711c9043601d854d1e3e234a05bcf77109200ec4d280b70a96235478f8f2111d502de7bb88490f3a1c44295402ba6b20f0c04080b100a600ec01b803900ae227405b81070d7e04340878d7b18ae2f7c691812509ae3704252802b05b9043e040854b114504360408697096e0b9c1c685ed1dde152c53c41078786043408384b711e9043645186e90a961f5a083c3c311da220c16c854b07b2197443340b78aae02dc031c081006e00e40048d2718b602ec09281ab0eae3e8c03182be81a7000c06989390db102de04080b1007a00e42b984f5112e02be34a8814810322f404080b1006e00e40578579016e149c4294095812a214a05bc081016e02c405780390af2495c01b88530c6a4fdc08640b7816e02ba07bc3ab10b502de04080b1006e00e42bc85af10a5020608388bd00ae020407b80b724ae00f401d803910c6229c455887b03e63e342eb8ce3112e00746b785bb1afd03de1ea80f68103020408783a302260f04a879257007600dc45b88a71156222443d886b0c46229443186370e2a0b0c28988b0821f043c089c8ab00022242087d50f021e5044040875f00ae01541ba8039022621fc43e801d0a59044e01d8039187e359c1968dcc821f495c01b8039036e453c086c19d028a222445388ab10c621ec671943c81034bfc029805705ba4bfc01e803b006e4934895950f0026020411d901081a701540694107815e22f2082c8ed11ba140447a4103807a00e41c741018cf62244000886a816f1a8c1e880b681ef54544c08f4e81e706dc2c040d3a936145a061c8a30a7e150c44e888d1ec2224205bc2f31fb502ae25784f8814f10f419a40998772222204ac037007206dc465407d8cfe4c7203cc68320dd01d634591cf069d012603a90ad1e3e08b43528631278201e4292813b00ca0124243932b01560fc2024c0790a4a04ec856851b0d4a18c49e08f1f045a019402484a11d8646440d78683088e112c0308673230e03cc01382f909dd01e6257851b095e12ec3318f1f0d4a18c49e0804900f2121484a92a90bea3c9c0e285a080f319b43318f1f0c6241a421f8617091e181415881ca80eb01248568f1f045a1a9431893c10e9640142878a0d127e01942428487255217d405583f12366198c2d04049a15a3c7c11686a50c624f048698113008212ec28785c0805b42b478f822d0a220434506878e802b0b5ca5c8004802700540098355008e00b49cb826e805b017400a80470c3600b47c08e9d0c6a0d540098049150e10fc03a939706ee01f450e8a7714da203c53086bd00f101f69f6807d09c901e628085490952192457e91be80bb0ba40234049808e0054986802d8026294a00ac049002a043c00a801305d2287200ac01500261ad200ac6bd0702005400980750d82011c016927727da0f0c5218a6d131e294c30985b5087a19fc27284af0eee01e453f402d808e004c01680b305c229dc5368a4314c20254543402d808e) (ReplayFast.packedGroup 6 0x134c00c8451004637e42338184804704cc0648f908033002c6f983ef09e2003c67980251bfa04cc700856109a62c142078683230e008c6fc80c9086a3e4428287c9003200d487a81030c32120a01acb5b08ae37fa011c00b1be60fbc2078683001e33cc0128dfd026638042b0847d178a00643ab844480330064700800f19e600946fe8561122204545e280bb001637cc27884d31f461f84873809f0aaa322414986e1032a034c1c3400b801e33cc0128dfd026638042b0801909a610ac28287c90f961ec47cd883b082a37c400580351bf2012c0118a78809733cc228846703b62d6a011c0351bf2134c0128dfd0856003c67981331c02158428287c90f6220ec6f8841b0f9e008c98d80c7018202ec6cd8b5b01b62f12011c2110b96008c06f8e03000a165410d8d3e806b134c0128dfd0856003c67981331c02158428287c90f62106c2d187cf0f6e03240b2849d042217242eb8e02804b003c679812b001e33cc70080251bf2158c064804b09d637cc00c84d3006a24440078cf31c02064c070836f191100d60078cf3178a42443ae8444804b00940078cf300a200d406380c10176366c5ad8bc5009205bc06d4035801e33cc700806b09d637cc00c84d3122204ec01a8dfe809700942758df309da04ec269800f19e63804582804b009a10a42138df91be245042628dff01de157401a872506ce0bd402b814e804b003c6798e0100d6293c00cc019001e160200cc00f0afe134c275850b1be600940078cf3025604ec6ff80390aae06ac03b81850eae1d643ae8bc501b21ec47d187392122026c00c883b085a001c6f88e0301f648bc0558fd680a3003c0958cf28073031c06080bb1b362d6c5e2849f01b500d60078cf31c0206ac3ab875d1f461f842a88521191206540c98def178a424404f842d0536380c0298d9a804b003c0bf401b801e0244679400f801e37f409780351bf210d4700855f0036134c28287cb1f3600946448173079a2d6c5e292a31bfd00d601a8113007232247008dff0a42003c6fe8559003614ec01a8115031e281c6f793fb15860f1c1e58a3108d6268a012ce01004a37fa01cc035030e044a01ac01b001e04dc6ff80351912061c819817316b601e424f8a3908b247046f840358036051429d8dff28b63802012c1450a76148403c8a4c8037003c70092651912006c8ef80f11bfe14d429090711499006e9328c89001e37f4700818d178a01b464480e71bfe4b8429092b0801f003c0db8dff1c02006c9328c890a42046c8ef401b801e06dc700800f0aae15d46fc84d309d637cc00d8dff02e6322429d8d64803737fc9228b5a801f01bc00d800f02221932007c01b1f2a02d400b8c8900de13b427584d3026e045c0c6818f1bde2f1403680dd1be60094002829b017a02740078731085a1cec70180f70466373490b8d3e804b37cc11a80af062e119401c91f91b9a380c6b38fd7065212e2007cbc500da084401a809b004a1cc4007871b025a373411c82350456380c142876f1acd006e05a8017191201bc2758df309a638046fc8429003606345e280bf0fca4a6c6ff401b80de13ac6f98df9085202d400b803509da134c09b8b050e4a01840778685019a0c4400280cb013237c441d87b924e6373400d812d00a103367008df91bde4fec1cd88ad0ab637fa05acdff00de045470089110ab619346fc4099a282146a037d265030603548b080988037373410b8221044a08740118d671b36380c69f801b1be1008e6e6821d004634fa006c06f019a038c05a847d1be63804006818d249630fa006c0cd094a155c03780e321ea141c05a804701b6380423e8df3000a33cc063817f0256064c9148159035630fc6f78af10eae1384191800c81c743d430c90f5048e2c1490f40dba1ea2c14136827d243d02466ff855d1c0101ae2ae8dfe8047373411285951c05006e2c9822f160a036c0578dfd0036373409e84711be6008c8c38c3f09ba01ac1bf4023868e16ca00dc0af1bfa04d41b1843101c6006c011809123fa09dc5ad817508b237fa0bad15b080905c621b84351c0602bc6fe416f8c2e1a0c20691f30bae3f9201cc22f007105b62b1920681bf037c42c40e18192038200bc187002d05a6488890f0a7e24620b3c633040a398408782c1084202b4034416581924c6a00ac7050029054e02491d280fb000c03e405f85ae017c00241518a962442009c5070025053ea0c913502fd053633d86771386000454340858a7e021203dc4a90a9e01ea0a5c1e325764c940fc934482870f0c1994141893223fa09cc0d1150d04c67dd891a824b1aa4197406780ce2922090c557156a2b142a48abc822704dc8d2410f822a42f2086c3cf1f1100b62118049005a13d2024c4230091041e2058026801300240bd410580120592081c00904990406004851481ef0024aa440e980121caa069c00902cd033e0048168818700240b740918012024205cc00903ad029600480a4816f002450640b180120802057c0092a4502ae00491e4814300241ad409980123b7a04ac009051d020600493b880d300249d0406580124e72031c00904b9015e00484be80ab00241b640538012433201ec009224500ee0048fea807300247c3403780121102015c0091e55009e004802680330194004c891007a00ac00c808100120e0445b88ab0c121894080800110d6)) (q (ReplayFast.packedGroup 6 0x5140ab838b01d21e6434c90d3150900f60db857d1b0a3e2c23e84250342068c0aa8157021202a401e84c880c3005c73383a30a0e014ca418059003201bc0db8d8500ce182c0308a6f0116298c21e8e790b62161c04d899080c3182c24c86bd0d1622fc03d898907b215a40308a6a80f7126434588bf0cf2182c1718d850aae10f403d809d013715a404d409d887a182c31286bd0aae261c43089431fa212a42a7801f0482210c0a381490e4212ac2c5870a8137263452f83d91252007a03dc67905c6189435e858700f622544af824128864af4414880900d901f65268a3914b229544db860b087a19e4171850712ba0e9400b85b1130a0284525856900f62942031c01900de016428380532906018c5118a1f142e26cc50989590c4a1a2c33c860d002e06dc6c28a151fa2211442187fd0fd2103480685c52791018e03780590a0e520c0318017000606dc9ea406394b229544db895d2132005c1e4948c80a73a14031806f00ce4e4402940639d0a01f425e8451081e50e400c806f27a23a0c03183e706c238a49f540638c2a018a04cc0d70605014e74e80528123000452c4059a906141c4b38059143a01bc5458a870d1600644e082e3074a19e4881898f00d229b400b80a114c201ec2b48a7e80d34f4400b40598032501c00b4019802e00641dc81592155006600b86bf00de18541fb83a30132034428382bd0c1a024402c88430fd21e14a5a84b708d21264a2f80190b8a19bc5094059a96a12dca18834f07862bc41d794b50d721bac31c8059143601a4058820b0a9e2852048c091290626ba048c09b00de0fdc1d1809901a2141c4f182bd296a42649018af107861834a18809122b2082c2a793af13dd0246a5a86b90dd60244525942f0231026e03783f707460264068850713c60af4a5a9099240606dc57883c305c609044208e7d13310266a5a8a1f13f22a1c312944b0a0e25a2048c0b10c720164528408d8e0201bc384408b8a0e25a411f824113224d2c50f408184920bd40a540238046001203cc2e30cf23e9a03bc001137501c60ac801680df1bf4023801680d719444fb40698c62112427d90db099a107c06740618c72016202bcae90635006e00d8f4a809f102c0468026801f003c0878e61049e094c17b9360809702844c2401d86ee379a00bc915002e0184487890b0096000c488804f121a007448d86251fa2210478d881112121c1c8fd404f80ae005c485804b0006244427f8061121e00bc48b930d121214f4743804e80af005c485804b00060184487805702a2013a025c01709fe018448589190096015c2858049122e05a4812891280af0074977404b92320184487890b009615040b4900b1211012e48c801700c2243c485804b1222142c486801d122e413c48d404b8aae246400b89170e12190448d8f8d0039005e48b804b00d220bc00b890b000201ac03c8061121e2464484854111fe01a441b87f7106a2434244876700ad01ae2ee890a80d3246433b8061121e242c9e69077121200041c8800908a9005e48d868b0c4a012c3808061121e242c73487ef069e50c41e1815125de12bc3a589130b8e16a43b1841109e613d476986a904d615fc3c480172181012e030890b122e012c488806b123601a4734943123aa4bba034c91700962444035891b0d161894485800111fe19e428388f90c1a19fc030890f10a2202441087f1120a09ac84c82e3078604c403689131ee2398499782531f1601a2036c68b0cf218342e3807b26ee4714a3586ad059a0b2c186406b8c9e242a025c9170a0e23e4306890b0cfe0184487804b12122304486903707fa01ac027c04f1235012e48580010d7e4c34025890a80d710f429e849527ba01fa030ce9d1215015e489829f2272050c4804053a63e1124361861723d641248d893e7093e11cc25e807101ea462c04092ab049e400a003c6ff000d0146211804909e9013616382c91eb9012e21f8fe51d0218f4355863102dd00e616b808a806b0f0487b800680631af427e40258d7a1f72011c5b714c1006e0508100803319e4185400f87b2059a006c1b70f51002e35c8338800f002c00680070a590036006800f19e600642ab800724f230fa007c00d1bfe38042ba8df9027e001c61f81230062003c39b873d0e861ca440e84e11be606dc0de80a50422006c0b98b5b018a07a47ae843702e21e04701401b9bfe380464485212752243a007c007226630fa006c007187e38040068df9001e33cc09f950a801f0394064816c801b0034269800a801b38040038c3f001a37cc270800a801b414c6ff8007187e33cc2ae92790176008a005c007224230fa003c00d001e33cc0038dfd0266006c005872d1789002e700800f19e6006c00695031912001c00580250b06293c74e80ed06b2064c08f90b512590096003800f0afe001c00d800f149e13242e98184801b001c00d800f19e6032406080bb003237e45ad8bc5149e003423384c8800f003c679800b2abe006400d8051000e06aa011c47d1789001e3ac87390eae3e8c00d800b001e33cc9039233000e322404d92591789006606480391bf1002e00c8df1001637e4700800f19e600946fe8561026603242698f9108a637fa005c0251bfa003c679813309a638042b080191be210c428287cd0eb6002c6f9847d088a2f1200cce01001e33cc0128dfd0ac2) (q (ReplayFast.packedGroup 6 0x243688009147a0be43458009076e039407185c5004e28fa071d0ef01c30f0c058cf89002d025e0738009149102460168017266e025a042c08500bf01ec000805e810b0214040801707a6024438380f11425024600b93d1010a005c04080910162000400b83d326da284451686250f26285a058c3d30c120f0c74280e126da02c45088a1b0c4601ec0788591019620dc41787fd1cd2190c790878d146d0386248809f80f603ca048c085002e02441e980ae812f03c40444085810a0004044409180f600b2042c08101220f0c00086250c222572040c033002d01f603d80fa80bb1a542a7867b118d01665398a171de227c2023c041008e1aca020c6b3296a01f42ec861d01c2014402c80d101fe01042cd805c80b352d403e85d901c21b6c069805880fb4f44359405d8a9e231c005404181fe1acc070807d0082270c33b84990db639d402e94b4808301f4070867b0082002437d8f49296a4f8c359404181c20eac4b48365008101f60708097074e1b5203ac43f093e4f9c95c9003091618c474c936880e70be403e4051829a275201bc67b00a100ae30c8080801f038c03a400b80e62a2c529800b13ee021400b810b013e2ae417981591e664cdc80e8a610746263c01b8a870a9e5082005c0731516003c00b8085036e056400583b502fd002e00b8085001e0034005800f0216027c529898f14fe18b41e5874b14c2153ca3188411e363ce4015400b802e0214007800d0216027c0808a61131e0504254867b00150406529800f002e034603d947a810b28740428a53001e005c6c2809f13b603444fb8ef1028103460398a8a810b01cc545807b001e005c0db901514c2027c543867702163d245214073808e005a035c3ab0281003e00b804714a6043c00b806b150e003c545809f0cee12bc0858073010a39ec9e681010a7e1b2c01b80d10012290a080c20912ea002454e4085905e39a4042820914160564794815313522b8499985e51e010216085854b010901ce08589dd0a9601cc4178e69010b3d9c0a98a7e80e7027c83f8100801f01ac08780170216027c039808513c2152c0078f0902010216087801700d601cc545809f02162ae42a5800f108202141d38a1c801f042c543854b0dc63d9c3168a7f001e263a039cab9013e01cc56589dd1466016c05089a880d7034c543810f095e005c269810b013e0bfc03581130a7e04441044113821e005c069811300d604e2089c4af161e0492035cf431572034c085851d076a3b5c035816b1516404c6c04111822a09ec092410f802e011c0874037806e027a087ca6114ee042c28e8121013e043c7d58a86821f294c015c02b1485040608089d282171ad45364103a4e212c4342919f0776133c39789de820300ac4e74073813e00ac1f14037915e00ae0158e811fca08cc2068617087e05bc047900708ea0bf431894e10cda0d7a015ce8103ca3f94206861705fa19b425a802b006e11d40398ec71eb103ee8618371005903e600b815b00d903de03d800481e3000401a40278c320574807820f081602940138161271503a606c85410a862762065d3cd149901d604b89ba808b182435b868d0b8e188c33c834f105a3c94169803f21de01d442182150aca032c1b4830109aa0112061c5e110820e9c2f38f731ced00a6074802900ca29ba014c0f11386019c07483b700f60b0c7a08a4501ea00a441b867b018626443138609076e0b0c5868337052a2f84801828c81eb15041cf8a6e81870edc77a8f8927c627e41e194b5209a15040618a6e81e303a4077c07123cd021678d870f010903b6236806e81d714fc15240e980f6049a073c05d002d008e03d802281cb152c29f88e681ab54e4067404186820322016c0d50239001e01680408007000c003401580060052019c0030065038e00180f8812f000c04b40e180061bca06fc00304e1037600181b881b7000c1fa40d98006130a051c0030145035e0018a9281ab000c7f740d380061c12067c003148d033600188b48193000c4fd40c78006264a062c003154103060018ac6817f000c54140bd80062b2205dc003141d02d60018acc815f000c51040ab80062a4204fc0031511027600189c48137000c500409980062742046c003153d022e0018ab28113000c52b407d85f6009a03dc003011901be0018a7a80db000c538406780062a32028c2e30d6e210c4208fa70e1e176a024c05100923c7c856810b0afa08b405b4035800600d2031c00314c901860b0901c808f000c023403980061c1401c402385ae008a02cc53f0111004e3838e568007000c00980168007000c4eb40539bd6321c2908de6807f18943bf86428007000c817403d85ae18fc0024019815a00fa001c7f100a6520c02c801900de155c03180031446287c50b89b31422284c44386250c16141c4ac80171b0a28547e8884510861dcc3fe87e907ee0e8c01e806d143615a44be82c5013100f63128fd110861fa442287fd0fee007c2a7843d0c161a2c32d80eb05ca191419b897d048615a450d86790d16171c3b193b726ee4714a3586ad082608541b492e880071854283806f00320164a41805300c601f433f80031cce0e8c0308a8f138e2924539867905c6182c00b81b71b0a299c34784a90afa00f424883c307b24f2ca5c899510164fa201ecd8514ce06dc4b68241007a1e1c25483a30d7a) (ReplayFast.packedGroup 6 0x16c4c4867b0c4a0f649e98a6b0b0e1a4c7b3850d094e007c3548e9314dd007e52d84df27324c2a00dc02b000e189401380050c12178c461854b002e00b450a89b914ba3bc402d81b713de261c1ec9393048e50949858155003e006a016c0070c12009c01580050c4a230c00b802d0bc6152c2a0803901a226f44f980430dd900e66c280a114f2037c2608264805b26dc5098a4b1de2016c02589ec8057001c3128069000a000406d8a4d0bc6230c2a58fff002e00a652581b70092294424b8a54803f07ec08480b6800f005c019807b00ce02ac04480070056013c42287fd0052024400f91b9011e001200fc00709a6019c2e285c7003d00a603380ab000e00ac02788430fd2134c0448001013a19e4014402b800e022403d806f28f6005a014c0c9008e517c8e285c5003f00ec05f400780ce0224000809d0cf202ac345862500f60334031800700de013442187e9003e1abc0208091004e02bc01f82e30cf21a2c35c84a9008a01e400b8145036e00a200fc5c501123f9400280ab0c4a018c003806f009a210c000809d00f601a4036801f028a00ac078802d001a005a015c4a900de019c34586b9019a009c10780af00f20294014400780c6019c0448001013a19e4055868b00f61404833884310821fa478d86832a5200e47798041000a17142e380910056001c05f924f041e01542179145242a4f3a027cfc500da03e429d404d9fa200fe034806c807742b403140398002027433c91b50d59004e01c803b0026081c98f8a4a8027155c009403b8c12155c38391531cae14fc539862500764ad4537403b8a7e000401f40398c12155c38380391cae00ec000915300ee29cc33d8625113200fe07587c10012285a01dc5570e0e395c1039391002d00e62ab870706d500562ab851d0a7e005201bc3c30f8500a62c58589286a2b7a008c58b0b122b740088ae4800f018c408806c800b002c0408a490016005c51c80cf00520f0c00393d71f1200e40ac8255007e00ec01b9513020a0014161804d0b8a037407e404d82b209547c493d725e24ccc1288d97067617c42fa8073154602b44018aae807f4cdc57582d701ed00de003802907864f5c7c48039006d00ee01486e10bf100de03480cf0c1200fc03d882f28f639a451d942f147900a60038a390d06005c01480270002005c0348a3d036e001c0ac80cf007200dc1fc91c92602153c3448693147602e402489fe806f033c33d8140805328e400080cf0c12001c3708707005200dc0868a3f147a26d44f5867b03b100de00386e10e0e00a43708707000e001404980dd1c2900163708707000e00147808aea80530564418806507a6024c5758004800f002c0038a11019e182451c8001001e00ea003c00700d200a451d854f1479001e00b8269009a001c50880cf0142002c51d90550d2a12a451c803700020502014c01701420132003c0cf1422291433b80070792260c00b804d147200a451f80cf1cea3a7451e4029814228ea003c061142201340278a3b0d52033c00380c3138642fc420870f14721a0c06a89c30d16033c02880291e32036416f879e80c3001c0278a3b009a1b84a8e806101ae004a030c04d000e013c51d86e123c2034c5884007809a013c51d8a1100c2293c0388007153501c606786291e42184442089710bc202544e54061809e28ec2a58017282a28f2027c04f0a9e15340348a98809f28e402680cf1422030c34a86e7147e210c3f4804f138601447798e750b8a2724927815f02c602a44e685c70015013e02684d3019e284434a86e710820ab451f88430fd2291433b95291cea0d8c20e83a307761e5c4b78145020501364f58a11096e291201cc9b50576033a00ac0e70e0e009c01c803d002a049c2a58640807f0144366403b9126260a014c0510d9d003e1d3800e804f03bc005807101ce009c80e82f32969009e01480510012009c07083b7007e00ea022c4a90bd20aaa01fc24b011900ee52280f5209a27e2013c0e100761a2c3128097076e00a4028860904ca0d3c420870f279a41fc1cf80cb00f629a444d8045004e29ac2e285d5014a199a01dc3b7073e0182014c24b011a00ec02680290b8a009c0454029809a02ec01f86970012031430580171f120e741e1802905a50136023803f012e19e4312803b002e3e240db83c300f60fac358403b807600fe07380aa8077002406783b70012019403f860b009a293c05883c30076028c01f403b82ba092c36285c50b8e02f430c868322ee00ea026c0b1092a182c1db800900ca01fc345862502ba0f0c782803f108a17143fe946d0586013406b868328e20a348bb804e809b18941db8009012e019403f868b07863c1442287fd28da182c24a803f01ce000c1258083009a4cf403e806d028a029a026c6250d163c1442187e90f16173433c838104b60ec43d080e707d2031c06680c905be04a40264083873a005a03fc0e7016a03040628a790c4a10f429e860b092a01fc3de87fd08be51b404182c30519025e04e81411386039c00483b701c20e7c07485bf105e39a41a789c6804f1a0c1db9177004d018600480610cee19e404c406184960184046d33d002d018602380091472025c07185c502ba1a0c046947122ee0184083408d8c32025c004815d04961b1417982f901ca026404d836501c6171c01d808c81cb025c00489b505e6)))) (q (q (ReplayFast.packedGroup 4 0x3e00b80330e0e0e0400280f1149d00160018005011e293a002c0170066000c0038005001b152c00940058006023c52c4003810201a400280070006005c00680db149a178c21e90dd0a9600a47ff400d802e001c001800f00d2001400689610a82178c21e90dd0a96257c0688962801b000400b80070006003c03480050036004400e801f0a8210f486e807b00460034078401f80f603c4006803c803b18940348005000e182406e801f00ee19ec00e401f800e178c21e90dd0a96297200eca691132296a00dc003001e01a40028007054a0eac03585e30a9626f2008c001002e003c034807b28f603c406e8ab9008e0072001c00f00d200145398a59002e25b40088a67000e00044e383ab00050046003854112da00044e3908b105e3a6c3ea8837087a20447ec8a7d028a06dc008800d006e4cea008c0070a8225b4304899505ae529c313823f010d003e0348005000e182435b8027003629cc45d8a591446150421e8001001e271c33d82e30da620d441787d5002e007c53384a910223f6434c8a7d028a2a140db8011004a00c42dc401f803629640138001000e288c0078017000752d425786a91b0a0454001802f09ed006e0138069000e1824015801b1376285c02c805b1312091c00b80070c1246744178e69106a1fa441b87fd0fee) (ReplayFast.packedGroup 3 0x2ae4023837700a50026013805f213e005a000c0e70a3a000c003843f002600040048015093e00444af89b91cf620bc734860125de3d2c0114011800600243128fd11082006c00889b680371c3c0038e7b0022257200ac007001a2974076805d137900060068001149e0ed41768003087e43c424f92b9002a01d412893fd203605cc02b857c802b3d2c02f401381ce003453e801101ce2962008d00b000500360018007002e00340048159002a3c0457080b307a608a48ae81a0801b005c0028003000e00cc0068a22800b000c00b8005001f127c04f4005802e0e04002800f0a3a00cc38380f10006001c52c8fff0025)) (q (ReplayFast.packedGroup 2 0xc0038a73001a1c1c87889612892522c00b400d810200045398625000a001c3048a6f0416003c17f83a700b6467401a8265131220dc00b83c3048e1fdc3fe93d30019003e0008077149900362c78a6a801301ec01e4005800201a450b40018006003400280011432003c00b40018002002403d801702b2) (q (ReplayFast.packedGroup 1 0x29cc312800913e21a5c15289bb0cf640ec0108019107a19949d18072801f02149eb4009800a00040068017266e0022006c027000b01a404080050002) (ReplayFast.packedGroup 0 0xb00060014a008005001a005c007815901ce000400180070c12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33892 : (runProg 6 (evenMask 217) (s33892,get4 s33892 0) p33892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h15 h32 h42 h64 h74 h78 h96 h100 h103 h110 h111 h114 h120 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33892 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5452,Z956,Z956⟩,⟨(R (R Z1735 u2 2) u50 50),Z7194,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u117 Z2750 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R Z4359 u124 124),Z225,Z225⟩,⟨Z1120,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1120,Z1120⟩,⟨(R u103 Z2016 103),Z7341,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z2979 121)⟩,⟨⟨Z493,(R (R (R Z4953 u15 15) u32 32) u96 96),Z493,Z493⟩,⟨Z1289,(R Z6529 u64 64),Z1289,Z1289⟩,⟨Z2248,(R Z7464 u110 110),Z2248,Z2248⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5228,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1447,(R (R Z6882 u64 64) u111 111),Z1447,Z1447⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7631 u64 64) u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z5519 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z7225,Z1805,Z1805⟩,⟨Z2806,(R Z7807 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z4443 u32 32) u96 96),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1153,(R Z5705 u124 124),Z1153,Z1153⟩,⟨(R u103 Z2060 103),Z7401,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z3037 121)⟩,⟨⟨Z546,(R Z4995 u15 15),Z546,Z546⟩,⟨(R Z1340 u74 74),Z6752,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2299,(R Z7482 u64 64),Z2299,Z2299⟩,Z3359⟩,⟨⟨(R Z755 u111 111),Z5284,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1499,Z6940,Z1499,Z1499⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7656 u110 110),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3602⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z7259,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R (R Z7837 u110 110) u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),Z4482,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R Z5819 u120 120),Z1181,Z1181⟩,⟨Z2131,Z7421,Z2131,Z2131⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z592 68),(R Z5050 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z6820,Z1373,Z1373⟩,⟨Z2356,Z7537,Z2356,Z2356⟩,Z3420⟩,⟨⟨Z811,(R (R (R Z5348 u32 32) u96 96) u120 120),Z811,Z811⟩,⟨(R Z1548 u96 96),Z6990,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2663 u113 113),(R (R Z7682 u110 110) u111 111),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4203 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1090,Z1090⟩,⟨Z1954,(R Z7292 u64 64),Z1954,Z1954⟩,(R u121 Z2930 121)⟩,⟨⟨Z384,Z4632,Z384,Z384⟩,⟨(R u57 Z1239 57),Z6305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z7438,Z2207,Z2207⟩,Z3211⟩,⟨⟨(R u78 Z633 78),(R (R Z5119 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1393,(R Z6855 u64 64),Z1393,Z1393⟩,⟨Z2461,Z7586,Z2461,Z2461⟩,Z3489⟩,⟨⟨(R u114 Z894 114),(R Z5414 u120 120),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1600 u96 96),(R (R Z7033 u64 64) u110 110),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u53 Z2725 53),(R Z7726 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,Z5489,Z966,Z966⟩,⟨(R u114 Z1744 114),(R Z7198 u110 110),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2755 53),(R Z7784 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z4372 u32 32) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1124,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1124,Z1124⟩,⟨(R u103 Z2026 103),(R Z7361 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2999⟩,⟨⟨Z525,(R (R (R Z4979 u15 15) u32 32) u96 96),Z525,Z525⟩,⟨(R u10 Z1305 10),(R Z6672 u64 64),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R Z2268 u42 42),Z7468,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z733,(R (R Z5239 u32 32) u96 96),Z733,Z733⟩,⟨Z1471,Z6905,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7636,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3862,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5548 u42 42) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z7233,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),(R Z7819 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 Z316 103),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1160,(R (R Z5764 u42 42) u120 120),Z1160,Z1160⟩,⟨(R u57 Z2095 57),Z7405,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5017 u15 15) u42 42) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,Z6767,Z1346,Z1346⟩,⟨Z2316,(R Z7486 u111 111),Z2316,Z2316⟩,Z3376⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5294 u120 120),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1509,Z6957,Z1509,Z1509⟩,⟨Z2635,(R Z7663 u110 110),Z2635,Z2635⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7276,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2884 u64 64),(R (R Z7841 u64 64) u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4574 u42 42) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1192,Z5845,Z1192,Z1192⟩,⟨(R (R Z2184 u74 74) u110 110),Z7425,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3175⟩,⟨⟨Z619,(R (R Z5075 u32 32) u96 96),Z619,Z619⟩,⟨Z1377,Z6824,Z1377,Z1377⟩,⟨Z2402,(R Z7553 u110 110),Z2402,Z2402⟩,Z3427⟩,⟨⟨(R u65 Z845 65),Z5355,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,Z7007,Z1568,Z1568⟩,⟨Z2673,(R Z7693 u110 110),Z2673,Z2673⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4262 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1101,(R (R Z5625 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1966,Z7300,Z1966,Z1966⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z398 1),(R Z4640 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),Z6344,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,Z7442,Z2223,Z2223⟩,(R Z3235 u64 64)⟩,⟨⟨Z638,(R (R (R Z5124 u32 32) u96 96) u124 124),Z638,Z638⟩,⟨Z1410,(R Z6868 u64 64),Z1410,Z1410⟩,⟨Z2469,Z7599,Z2469,Z2469⟩,Z3498⟩,⟨⟨(R u114 Z905 114),(R Z5428 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1604 u96 96),Z7174,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u53 Z2731 53),(R Z7730 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3830,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z970,(R (R Z5509 u32 32) u96 96),Z970,Z970⟩,⟨Z1765,Z7204,Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R (R Z7791 u110 110) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4432 u32 32) u42 42) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1128,(R (R Z5652 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2030,Z7386,Z2030,Z2030⟩,(R u57 Z3003 57)⟩,⟨⟨Z532,(R (R (R Z4984 u15 15) u32 32) u96 96),Z532,Z532⟩,⟨Z1319,(R (R Z6708 u64 64) u111 111),Z1319,Z1319⟩,⟨Z2281,Z7474,Z2281,Z2281⟩,Z3337⟩,⟨⟨Z739,(R (R (R Z5244 u32 32) u96 96) u124 124),Z739,Z739⟩,⟨Z1476,(R Z6916 u64 64),Z1476,Z1476⟩,⟨(R u114 Z2600 114),(R Z7640 u111 111),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5559,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z7238,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7825,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1167,(R Z5781 u42 42),Z1167,Z1167⟩,⟨(R u121 Z2115 121),Z7409,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z5028 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,Z6788,Z1358,Z1358⟩,⟨Z2321,(R Z7500 u64 64),Z2321,Z2321⟩,Z3385⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5322,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6970 u64 64),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2647,Z7673,Z2647,Z2647⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5612 u32 32) u42 42) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R Z7282 u64 64),Z1924,Z1924⟩,⟨(R u57 Z2917 57),(R (R Z7845 u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4584 u42 42),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1209,Z5983,Z1209,Z1209⟩,⟨(R (R Z2188 u74 74) u110 110),Z7429,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5093,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1384,(R Z6828 u64 64),Z1384,Z1384⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z7563 u64 64) u110 110),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3443⟩,⟨⟨(R Z859 u113 113),Z5361,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1592,Z7022,Z1592,Z1592⟩,⟨(R Z2689 u50 50),Z7703,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4276 u42 42),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,(R (R Z5630 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1973,Z7308,Z1973,Z1973⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z428 65),Z4708,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z6448 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z7451,Z2235,Z2235⟩,Z3246⟩,⟨⟨Z651,Z5131,Z651,Z651⟩,⟨Z1422,(R Z6873 u64 64),Z1422,Z1422⟩,⟨(R Z2477 u64 64),(R Z7617 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3527⟩,⟨⟨Z924,(R (R Z5435 u32 32) u96 96),Z924,Z924⟩,⟨(R u65 Z1692 65),Z7186,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),(R Z7747 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R Z5514 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z7213,Z1789,Z1789⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7796 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z281,(R (R Z4438 u32 32) u96 96),Z281,Z281⟩,⟨Z1135,Z5680,Z1135,Z1135⟩,⟨Z2047,(R Z7397 u64 64),Z2047,Z2047⟩,(R u57 Z3013 57)⟩,⟨⟨Z541,(R (R (R Z4989 u15 15) u32 32) u96 96),Z541,Z541⟩,⟨Z1336,Z6719,Z1336,Z1336⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7478 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3352⟩,⟨⟨Z748,(R (R Z5273 u42 42) u120 120),Z748,Z748⟩,⟨Z1495,Z6932,Z1495,Z1495⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7646,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5588 u32 32) u42 42) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z7247 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7833 u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4466 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R Z5798 u120 120),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z7415,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),(R Z5035 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z6804,Z1367,Z1367⟩,⟨(R Z2346 u110 110),(R Z7511 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3413⟩,⟨⟨Z793,(R (R Z5343 u32 32) u96 96),Z793,Z793⟩,⟨(R u78 Z1536 78),Z6977,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2659,(R Z7677 u64 64),Z2659,Z2659⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4138 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1070,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1070,Z1070⟩,⟨Z1942,(R Z7288 u110 110),Z1942,Z1942⟩,⟨(R u57 Z2922 57),(R (R Z7851 u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4610 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6229 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2194,(R Z7433 u64 64),Z2194,Z2194⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z628 78),(R (R Z5102 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1389,Z6842,Z1389,Z1389⟩,⟨Z2455,Z7572,Z2455,Z2455⟩,Z3470⟩,⟨⟨(R (R Z888 u2 2) u50 50),Z5390,(R (R Z888 u2 2) u50 50),(R (R Z888 u2 2) u50 50)⟩,⟨Z1596,(R Z7026 u64 64),Z1596,Z1596⟩,⟨(R u53 Z2721 53),(R Z7719 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4318 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1116,Z1116⟩,⟨(R u103 Z2004 103),Z7332,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R (R (R Z4908 u15 15) u32 32) u96 96),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z462 u2 2) 10) u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z6517 u110 110),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z7459,Z2239,Z2239⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z692 78),(R (R Z5209 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z6878 u110 110) u111 111),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2500,(R Z7626 u64 64),Z2500,Z2500⟩,Z3539⟩,⟨⟨Z945,(R (R (R Z5440 u32 32) u96 96) u124 124),Z945,Z945⟩,⟨(R u65 Z1703 65),Z7190,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2743 117),(R Z7758 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5465 u42 42),Z958,Z958⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),Z7195,(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R u117 Z2751 117),(R Z7768 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z4364,Z228,Z228⟩,⟨Z1121,(R (R Z5645 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u103 Z2022 103),(R Z7342 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z514 u15 15),(R Z4959 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1299,(R Z6532 u64 64),Z1299,Z1299⟩,⟨Z2259,(R Z7465 u111 111),Z2259,Z2259⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z5235 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1450,(R Z6883 u64 64),Z1450,Z1450⟩,⟨(R Z2505 u111 111),(R Z7632 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5520 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),Z7227,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2807 53),(R (R Z7812 u110 110) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z310,(R (R Z4444 u32 32) u96 96),Z310,Z310⟩,⟨Z1155,(R (R Z5757 u42 42) u120 120),Z1155,Z1155⟩,⟨(R u103 Z2065 103),Z7402,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R Z5000 u15 15),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨Z1341,Z6758,Z1341,Z1341⟩,⟨Z2304,(R (R Z7483 u110 110) u111 111),Z2304,Z2304⟩,Z3372⟩,⟨⟨(R Z756 u111 111),Z5285,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1500,Z6941,Z1500,Z1500⟩,⟨Z2613,(R Z7657 u111 111),Z2613,Z2613⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3883,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),(R Z7261 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),(R Z7838 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4498 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5822,Z1182,Z1182⟩,⟨Z2164,(R Z7422 u64 64),Z2164,Z2164⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z595 u74 74),(R (R Z5060 u32 32) u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1374,Z6821,Z1374,Z1374⟩,⟨Z2362,Z7539,Z2362,Z2362⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R Z6991 u64 64),Z1553,Z1553⟩,⟨(R Z2665 u113 113),(R (R Z7684 u64 64) u110 110),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4204 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1093,Z1093⟩,⟨Z1957,Z7295,Z1957,Z1957⟩,(R u121 Z2933 121)⟩,⟨⟨Z387,(R Z4634 u120 120),Z387,Z387⟩,⟨(R u57 Z1242 57),Z6328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z7439,Z2210,Z2210⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z634 78),(R (R Z5120 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1394,(R Z6860 u111 111),Z1394,Z1394⟩,⟨Z2463,(R Z7587 u64 64),Z2463,Z2463⟩,Z3491⟩,⟨⟨(R u114 Z897 114),(R (R Z5418 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1601 u96 96),(R (R Z7035 u64 64) u111 111),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7727 u110 110) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,(R Z5490 u120 120),Z967,Z967⟩,⟨(R u114 Z1746 114),Z7200,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u53 Z2756 53),Z7785,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4411 u124 124),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1125,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1125,Z1125⟩,⟨(R (R u103 Z2027 103) u111 111),Z7368,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨Z526,(R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96),Z526,Z526⟩,⟨Z1310,(R Z6688 u64 64),Z1310,Z1310⟩,⟨Z2269,(R Z7470 u110 110),Z2269,Z2269⟩,Z3317⟩,⟨⟨Z734,(R (R Z5240 u32 32) u96 96),Z734,Z734⟩,⟨Z1472,Z6911,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7637,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5549 u42 42),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z7234 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2819 53),(R Z7820 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1161,(R Z5766 u42 42),Z1161,Z1161⟩,⟨(R u57 Z2097 57),Z7406,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3072⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z5019 u15 15) u42 42),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨Z1347,Z6781,Z1347,Z1347⟩,⟨Z2318,(R (R Z7487 u64 64) u111 111),Z2318,Z2318⟩,Z3378⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5297,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1518,(R Z6958 u64 64),Z1518,Z1518⟩,⟨Z2639,(R Z7666 u64 64),Z2639,Z2639⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3935 u42 42),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5608 u32 32) u42 42) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7278,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2885 u64 64),(R Z7842 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4576 u42 42) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1195,(R Z5849 u120 120),Z1195,Z1195⟩,⟨(R (R Z2185 u74 74) u110 110),Z7426,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5088,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1378,(R Z6825 u110 110),Z1378,Z1378⟩,⟨Z2404,(R Z7554 u111 111),Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u65 Z849 65),Z5356,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,(R Z7008 u64 64),Z1571,Z1571⟩,⟨Z2675,Z7695,Z2675,Z2675⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4264 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,(R (R Z5627 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1969,Z7301,Z1969,Z1969⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z404 1),Z4656,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1265 121),(R Z6345 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,(R Z7443 u64 64),Z2224,Z2224⟩,Z3237⟩,⟨⟨Z639,(R (R Z5125 u32 32) u96 96),Z639,Z639⟩,⟨(R Z1415 u32 32),Z6869,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z7600,Z2472,Z2472⟩,Z3501⟩,⟨⟨(R u114 Z908 114),(R (R Z5431 u32 32) u96 96),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1659,Z7176,Z1659,Z1659⟩,⟨(R u53 Z2732 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5511 u32 32) u42 42) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1779,Z7205,Z1779,Z1779⟩,⟨(R u53 Z2763 53),(R Z7792 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4434 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1129,(R Z5664 u42 42),Z1129,Z1129⟩,⟨Z2042,(R Z7387 u64 64),Z2042,Z2042⟩,(R u57 Z3010 57)⟩,⟨⟨Z535,(R (R (R Z4986 u15 15) u32 32) u96 96),Z535,Z535⟩,⟨Z1325,(R Z6712 u64 64),Z1325,Z1325⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7475 u110 110),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3339⟩,⟨⟨Z742,(R (R Z5245 u32 32) u96 96),Z742,Z742⟩,⟨Z1479,Z6920,Z1479,Z1479⟩,⟨(R u114 Z2601 114),Z7641,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5568 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z7242,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2845 117),(R (R Z7829 u64 64) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z4462 u32 32) u96 96),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1169,(R (R Z5786 u42 42) u124 124),Z1169,Z1169⟩,⟨(R u121 Z2117 121),(R Z7410 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3076⟩,⟨⟨(R u4 Z564 4),(R Z5029 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,Z6791,Z1363,Z1363⟩,⟨(R (R Z2342 u110 110) u111 111),Z7504,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3386⟩,⟨⟨(R u78 Z785 78),(R (R Z5327 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6971,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2648,(R Z7674 u110 110),Z2648,Z2648⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,Z7285,Z1935,Z1935⟩,⟨(R u57 Z2918 57),(R (R Z7847 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4592,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1211,Z6021,Z1211,Z1211⟩,⟨Z2189,(R Z7430 u110 110),Z2189,Z2189⟩,Z3183⟩,⟨⟨(R Z624 u14 14),Z5094,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1386,Z6834,Z1386,Z1386⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z7566 u64 64),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3445⟩,⟨⟨Z864,(R (R Z5378 u42 42) u120 120),Z864,Z864⟩,⟨Z1593,(R Z7023 u110 110),Z1593,Z1593⟩,⟨(R Z2690 u50 50),(R Z7704 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4284,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z5631 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z1974 u110 110),Z7318,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u65 Z430 65),(R Z4722 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z6477 u110 110),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u111 111),(R Z7452 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z680 78),(R Z5134 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1423,(R Z6874 u110 110),Z1423,Z1423⟩,⟨Z2497,Z7621,Z2497,Z2497⟩,Z3531⟩,⟨⟨Z935,(R (R Z5436 u32 32) u96 96),Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z7187 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2739 117),(R Z7753 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5516 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u39 39),Z7215,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2787 117),Z7797,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4439 u32 32) u96 96),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1137,Z5688,Z1137,Z1137⟩,⟨(R Z2052 u39 39),Z7398,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z3014 57)⟩,⟨⟨Z543,(R (R (R Z4990 u15 15) u32 32) u96 96),Z543,Z543⟩,⟨(R Z1337 u74 74),Z6725,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z7479 u110 110),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3353⟩,⟨⟨Z752,(R (R Z5274 u42 42) u124 124),Z752,Z752⟩,⟨Z1496,Z6934,Z1496,Z1496⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7651 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R (R Z5589 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1871,Z7251,Z1871,Z1871⟩,⟨Z2866,(R Z7834 u111 111),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4467 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5810,Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z7416,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z5037 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1368,(R Z6805 u64 64),Z1368,Z1368⟩,⟨(R Z2347 u111 111),Z7514,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3415⟩,⟨⟨(R u78 Z797 78),(R (R Z5344 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1543 78),(R Z6978 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2660 u113 113),(R Z7678 u110 110),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4140 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R (R Z5617 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1945,(R (R Z7289 u64 64) u110 110),Z1945,Z1945⟩,⟨(R u57 Z2927 57),(R (R Z7852 u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4612 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6232 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2196,Z7434,Z2196,Z2196⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z629 78),(R (R Z5115 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1390,(R Z6847 u64 64),Z1390,Z1390⟩,⟨Z2456,Z7576,Z2456,Z2456⟩,Z3471⟩,⟨⟨(R (R Z889 u2 2) u50 50),(R Z5393 u120 120),(R (R Z889 u2 2) u50 50),(R (R Z889 u2 2) u50 50)⟩,⟨Z1597,(R Z7027 u110 110),Z1597,Z1597⟩,⟨(R u53 Z2722 53),(R Z7720 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4320 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R (R Z5636 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u103 Z2007 103),Z7337,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R (R Z4924 u15 15) u32 32) u96 96),(R (R u10 (R Z464 u2 2) 10) u42 42),(R (R u10 (R Z464 u2 2) 10) u42 42)⟩,⟨(R u121 Z1280 121),(R Z6519 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),(R Z7460 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5215,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R Z1444 u124 124),(R Z6879 u110 110),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z7627 u110 110) u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3540⟩,⟨⟨Z948,(R (R Z5441 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1706 u113 113),Z7191,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2744 117),Z7761,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z961,(R Z5478 u124 124),Z961,Z961⟩,⟨(R (R (R Z1738 u2 2) u42 42) u50 50),Z7196,(R (R (R Z1738 u2 2) u42 42) u50 50),(R (R (R Z1738 u2 2) u42 42) u50 50)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7778 u110 110),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z4370 u32 32) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1122,(R (R Z5646 u32 32) u96 96),Z1122,Z1122⟩,⟨(R (R u103 Z2024 103) u111 111),Z7351,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u10 Z1300 10),(R Z6568 u64 64),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R Z2264 u42 42),Z7466,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z5237 u32 32) u42 42) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1469,Z6902,Z1469,Z1469⟩,⟨(R Z2506 u110 110),Z7634,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5522 u42 42),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1815 u100 100),Z7229,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2808 53),(R (R Z7814 u64 64) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u103 Z311 103),(R (R Z4450 u32 32) u96 96),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1157,(R Z5759 u42 42),Z1157,Z1157⟩,⟨(R (R Z2082 u100 100) u120 120),Z7403,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5013 u15 15) u42 42),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1343,Z6762,Z1343,Z1343⟩,⟨Z2308,(R Z7484 u110 110),Z2308,Z2308⟩,Z3373⟩,⟨⟨(R Z757 u111 111),(R Z5288 u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1505,Z6944,Z1505,Z1505⟩,⟨Z2623,(R Z7659 u64 64),Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3884,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z7263,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R (R Z7839 u64 64) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4502 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z5834 u120 120),Z1186,Z1186⟩,⟨Z2176,Z7423,Z2176,Z2176⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z599,(R Z5069 u120 120),Z599,Z599⟩,⟨Z1375,Z6822,Z1375,Z1375⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7551 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R (R Z5350 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R Z7000 u64 64),Z1564,Z1564⟩,⟨Z2666,(R (R Z7686 u64 64) u111 111),Z2666,Z2666⟩,Z3692⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4220,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1098,(R (R Z5623 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1962,Z7296,Z1962,Z1962⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4636 u120 120),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u57 Z1244 57),(R Z6333 u110 110),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R Z7440 u110 110),Z2217,Z2217⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z635 78),(R (R Z5122 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,(R Z6862 u64 64),Z1398,Z1398⟩,⟨Z2465,Z7595,Z2465,Z2465⟩,Z3493⟩,⟨⟨(R u114 Z899 114),Z5423,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1602 u96 96),(R Z7036 u64 64),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u53 Z2728 53),(R Z7728 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z968,Z5493,Z968,Z968⟩,⟨(R u114 Z1755 114),(R Z7201 u64 64),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u53 Z2757 53),(R Z7786 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4424 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1126,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1126,Z1126⟩,⟨(R (R u103 Z2028 103) u111 111),Z7377,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨Z529,(R (R (R Z4982 u15 15) u32 32) u96 96),Z529,Z529⟩,⟨Z1315,(R (R Z6697 u64 64) u110 110),Z1315,Z1315⟩,⟨Z2272,Z7472,Z2272,Z2272⟩,Z3323⟩,⟨⟨Z736,(R (R Z5242 u32 32) u96 96),Z736,Z736⟩,⟨Z1473,(R Z6913 u110 110),Z1473,Z1473⟩,⟨(R u114 Z2598 114),Z7638,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5550 u42 42),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z7236,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),Z7821,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z321,(R (R (R Z4458 u32 32) u96 96) u124 124),Z321,Z321⟩,⟨Z1163,(R Z5772 u42 42),Z1163,Z1163⟩,⟨(R u57 Z2099 57),(R Z7407 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R Z5021 u15 15),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1349,Z6782,Z1349,Z1349⟩,⟨Z2319,(R Z7488 u64 64),Z2319,Z2319⟩,Z3382⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5306,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6961,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2645,Z7667,Z2645,Z2645⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4056 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5609 u32 32) u42 42) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R Z7279 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),(R (R Z7843 u110 110) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4579 u42 42) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1198,(R Z5872 u124 124),Z1198,Z1198⟩,⟨(R Z2186 u74 74),Z7427,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5089 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1379,(R Z6826 u111 111),Z1379,Z1379⟩,⟨Z2407,Z7555,Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u65 Z851 65),Z5358,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1590,(R Z7015 u64 64),Z1590,Z1590⟩,⟨Z2683,(R Z7696 u64 64),Z2683,Z2683⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4268,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z7305,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z424 65),Z4668,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z6348 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z7445,Z2225,Z2225⟩,Z3242⟩,⟨⟨Z640,(R (R Z5126 u32 32) u96 96),Z640,Z640⟩,⟨(R Z1419 u32 32),(R Z6871 u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2475 u64 64),Z7603,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩,⟨⟨Z911,(R (R (R Z5433 u32 32) u42 42) u96 96),Z911,Z911⟩,⟨(R u1 Z1663 1),Z7177,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R Z7732 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z5512 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),Z7208,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7793 u64 64) u110 110),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4435 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1132,(R Z5665 u42 42),Z1132,Z1132⟩,⟨Z2044,Z7390,Z2044,Z2044⟩,(R u57 Z3011 57)⟩,⟨⟨Z538,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z538,Z538⟩,⟨Z1329,Z6714,Z1329,Z1329⟩,⟨(R Z2290 u100 100),(R Z7476 u111 111),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3341⟩,⟨⟨Z743,(R (R Z5246 u32 32) u96 96),Z743,Z743⟩,⟨Z1481,Z6926,Z1481,Z1481⟩,⟨(R u114 Z2602 114),(R Z7642 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z5571,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z7244 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7831 u64 64) u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z328,(R (R Z4463 u32 32) u96 96),Z328,Z328⟩,⟨Z1172,(R Z5792 u120 120),Z1172,Z1172⟩,⟨(R u121 Z2119 121),Z7411,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5032 u15 15) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,(R Z6792 u64 64),Z1364,Z1364⟩,⟨(R (R Z2344 u110 110) u111 111),Z7506,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3390⟩,⟨⟨(R u78 Z786 78),(R (R Z5340 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1532 78),Z6972,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2649,(R Z7675 u111 111),Z2649,Z2649⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4088 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R Z7286 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z7848 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4596,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z6028 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2191,(R Z7431 u111 111),Z2191,Z2191⟩,Z3197⟩,⟨⟨(R u78 Z626 78),Z5095,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1387,Z6837,Z1387,Z1387⟩,⟨(R (R Z2426 u15 15) u39 39),Z7567,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3446⟩,⟨⟨(R Z885 u2 2),(R (R Z5379 u42 42) u124 124),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1594,(R Z7024 u111 111),Z1594,Z1594⟩,⟨(R u114 Z2696 114),(R Z7717 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4303 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5633 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1975 u110 110),(R Z7319 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2946⟩,⟨⟨(R u65 Z431 65),(R Z4724 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z6492 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u111 111),Z7455,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3259⟩,⟨⟨(R u78 Z681 78),(R Z5174 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1441 u96 96),Z6876,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2498,(R Z7622 u64 64),Z2498,Z2498⟩,Z3536⟩,⟨⟨Z938,(R (R Z5438 u32 32) u96 96),Z938,Z938⟩,⟨(R u65 Z1698 65),Z7188,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),Z7754,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1802 103),Z7220,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2788 117),Z7801,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4440 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1146,(R Z5689 u120 120),Z1146,Z1146⟩,⟨(R Z2055 u39 39),Z7399,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z3015 57)⟩,⟨⟨Z544,(R (R Z4992 u15 15) u42 42),Z544,Z544⟩,⟨(R Z1338 u74 74),(R Z6730 u64 64),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2295,(R Z7480 u111 111),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R Z753 u111 111),Z5278,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1497,Z6935,Z1497,Z1497⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7654,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5590 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z7255,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2872,Z7835,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4468 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R Z5813 u120 120),Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z7417,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z5040 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,Z6816,Z1370,Z1370⟩,⟨Z2350,Z7520,Z2350,Z2350⟩,Z3417⟩,⟨⟨(R u78 Z799 78),(R (R Z5345 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1545 78),Z6980,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2661 u113 113),(R Z7679 u111 111),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4196,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1087,(R (R Z5618 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1947,(R Z7290 u111 111),Z1947,Z1947⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z378 68),Z4616,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6277 u110 110),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2198,Z7435,Z2198,Z2198⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5117 u32 32) u42 42) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1391,(R Z6852 u110 110),Z1391,Z1391⟩,⟨Z2458,(R Z7577 u64 64),Z2458,Z2458⟩,Z3472⟩,⟨⟨(R (R Z890 u2 2) u50 50),(R Z5399 u120 120),(R (R Z890 u2 2) u50 50),(R (R Z890 u2 2) u50 50)⟩,⟨Z1598,(R Z7030 u64 64),Z1598,Z1598⟩,⟨(R u53 Z2723 53),Z7721,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4336,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5637 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u103 Z2010 103),Z7338,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),(R Z4936 u15 15),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z465 u2 2) 10) u14 14) u42 42)⟩,⟨Z1282,(R Z6521 u111 111),Z1282,Z1282⟩,⟨(R Z2241 u111 111),Z7461,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3293⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z5222 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z6880 u64 64) u110 110),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7628 u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3543⟩,⟨⟨Z952,(R (R Z5442 u32 32) u96 96),Z952,Z952⟩,⟨Z1712,Z7192,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z7762 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z5481,Z964,Z964⟩,⟨Z1743,Z7197,Z1743,Z1743⟩,⟨Z2753,(R Z7783 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z4371 u32 32) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1123,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1123,Z1123⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7352 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z518 u15 15),(R Z4972 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u10 Z1302 10),Z6668,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R Z2266 u42 42),(R Z7467 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z732,(R (R Z5238 u32 32) u96 96),Z732,Z732⟩,⟨Z1470,Z6904,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7635,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5543 u42 42),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z7232,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2810 53),Z7818,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,(R (R Z4452 u32 32) u96 96),Z315,Z315⟩,⟨Z1158,(R Z5761 u42 42),Z1158,Z1158⟩,⟨Z2083,Z7404,Z2083,Z2083⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5014 u15 15) u42 42),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1344,(R Z6763 u64 64),Z1344,Z1344⟩,⟨Z2310,(R (R Z7485 u64 64) u110 110),Z2310,Z2310⟩,Z3375⟩,⟨⟨Z758,(R Z5289 u124 124),Z758,Z758⟩,⟨Z1507,(R Z6945 u64 64),Z1507,Z1507⟩,⟨Z2634,Z7661,Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z5596 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7272,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2883 u64 64),(R Z7840 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4506,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1189,(R Z5835 u124 124),Z1189,Z1189⟩,⟨(R Z2183 u110 110),Z7424,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3158⟩,⟨⟨Z618,Z5073,Z618,Z618⟩,⟨Z1376,Z6823,Z1376,Z1376⟩,⟨(R (R Z2374 u14 14) u42 42),Z7552,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R (R Z5351 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R Z7005 u110 110),Z1566,Z1566⟩,⟨Z2671,(R Z7687 u64 64),Z2671,Z2671⟩,Z3719⟩⟩,⟨⟨⟨Z175,Z4248,Z175,Z175⟩,⟨Z1100,(R (R Z5624 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1963,Z7299,Z1963,Z1963⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4638 u124 124),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u57 Z1248 57),(R Z6337 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z7441 u111 111),Z2219,Z2219⟩,(R Z3234 u64 64)⟩,⟨⟨Z637,(R (R (R Z5123 u32 32) u96 96) u120 120),Z637,Z637⟩,⟨Z1404,Z6867,Z1404,Z1404⟩,⟨Z2467,(R Z7596 u64 64),Z2467,Z2467⟩,Z3495⟩,⟨⟨(R u114 Z903 114),Z5424,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1603 u96 96),Z7173,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2729 53),(R (R Z7729 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z5506 u124 124),Z969,Z969⟩,⟨(R Z1760 u100 100),Z7203,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u53 Z2761 53),(R Z7790 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4430 u32 32) u42 42) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1127,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7382 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨Z531,(R (R (R Z4983 u15 15) u32 32) u96 96),Z531,Z531⟩,⟨Z1316,(R (R Z6700 u64 64) u110 110),Z1316,Z1316⟩,⟨Z2275,(R Z7473 u64 64),Z2275,Z2275⟩,Z3331⟩,⟨⟨Z737,(R (R (R Z5243 u32 32) u96 96) u120 120),Z737,Z737⟩,⟨Z1474,Z6915,Z1474,Z1474⟩,⟨(R u114 Z2599 114),(R Z7639 u110 110),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5552,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z7237 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R Z7822 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u103 Z322 103),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1164,(R (R Z5779 u42 42) u120 120),Z1164,Z1164⟩,⟨(R u121 Z2112 121),(R Z7408 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R Z5022 u15 15),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨Z1351,Z6787,Z1351,Z1351⟩,⟨Z2320,Z7499,Z2320,Z2320⟩,Z3384⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5314 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6969,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2646,(R Z7672 u64 64),Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5610 u32 32) u42 42) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z7281,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),(R Z7844 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4583 u42 42),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),Z5981,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7428,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5090,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1381,Z6827,Z1381,Z1381⟩,⟨Z2413,(R Z7556 u64 64),Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u65 Z854 65),(R Z5359 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1591,(R Z7021 u64 64),Z1591,Z1591⟩,⟨Z2684,Z7699,Z2684,Z2684⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4275 u42 42),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1107,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1107,Z1107⟩,⟨(R Z1972 u110 110),(R Z7306 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z427 65),(R Z4699 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z6400 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z7447,Z2230,Z2230⟩,Z3244⟩,⟨⟨Z641,Z5130,Z641,Z641⟩,⟨(R Z1420 u32 32),Z6872,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2476,Z7616,Z2476,Z2476⟩,Z3506⟩,⟨⟨Z917,(R (R Z5434 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1689 65),Z7182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R Z7740 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z5513 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u39 39),Z7209,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7794 u111 111),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z277,(R (R Z4436 u32 32) u96 96),Z277,Z277⟩,⟨Z1134,(R Z5670 u42 42),Z1134,Z1134⟩,⟨Z2046,(R (R Z7394 u64 64) u110 110),Z2046,Z2046⟩,(R u57 Z3012 57)⟩,⟨⟨Z540,(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),Z540,Z540⟩,⟨(R Z1335 u74 74),Z6716,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7477,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3351⟩,⟨⟨Z745,(R Z5268 u42 42),Z745,Z745⟩,⟨Z1485,(R Z6931 u64 64),Z1485,Z1485⟩,⟨(R u114 Z2605 114),Z7643,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5585 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z7246,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2847 117),(R Z7832 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R (R Z4464 u32 32) u96 96),Z334,Z334⟩,⟨Z1176,Z5797,Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z7412,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z577 68),(R Z5034 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1365,Z6800,Z1365,Z1365⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7508 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3412⟩,⟨⟨(R u78 Z788 78),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u78 Z1534 78),Z6976,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2658,Z7676,Z2658,Z2658⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4091 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5615 u32 32) u42 42) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,(R (R Z7287 u110 110) u111 111),Z1939,Z1939⟩,⟨(R u57 Z2921 57),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4608 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6100 u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2193,Z7432,Z2193,Z2193⟩,Z3199⟩,⟨⟨(R u78 Z627 78),Z5097,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1388,(R Z6838 u64 64),Z1388,Z1388⟩,⟨Z2454,Z7568,Z2454,Z2454⟩,Z3469⟩,⟨⟨(R (R Z887 u2 2) u50 50),(R Z5386 u120 120),(R (R Z887 u2 2) u50 50),(R (R Z887 u2 2) u50 50)⟩,⟨Z1595,Z7025,Z1595,Z1595⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7718,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4308,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1114,Z1114⟩,⟨(R Z1976 u110 110),Z7330,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z436 u74 74),(R Z4727 u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1277 121),Z6512,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u111 111),(R Z7457 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z686 78),(R (R Z5195 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6877 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2499,Z7625,Z2499,Z2499⟩,Z3538⟩,⟨⟨Z940,(R (R (R Z5439 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u65 Z1700 65),Z7189,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),Z7757,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1803 103),Z7221,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2789 117),(R Z7805 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4442 u32 32) u96 96),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1151,Z5700,Z1151,Z1151⟩,⟨(R u103 Z2058 103),Z7400,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z3036 121)⟩,⟨⟨Z545,(R Z4994 u15 15),Z545,Z545⟩,⟨(R Z1339 u74 74),Z6749,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2297,Z7481,Z2297,Z2297⟩,Z3357⟩,⟨⟨(R Z754 u111 111),(R Z5282 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1498,Z6938,Z1498,Z1498⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7655,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3881,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z5591 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7256 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2875,(R Z7836 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z341 4),Z4478,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,Z5818,Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z7419 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z590 68),(R Z5041 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z6818,Z1372,Z1372⟩,⟨Z2351,(R Z7530 u64 64),Z2351,Z2351⟩,Z3418⟩,⟨⟨(R Z809 u96 96),(R (R Z5347 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u78 Z1546 78),(R Z6981 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2662 u113 113),(R Z7681 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4202 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5620 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1948,(R (R Z7291 u64 64) u111 111),Z1948,Z1948⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z379 68),Z4624,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z6289 u64 64),Z1235,Z1235⟩,⟨Z2200,Z7437,Z2200,Z2200⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z632 78),(R (R Z5118 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,Z6854,Z1392,Z1392⟩,⟨Z2459,Z7582,Z2459,Z2459⟩,Z3488⟩,⟨⟨Z892,(R Z5408 u120 120),Z892,Z892⟩,⟨Z1599,(R (R Z7031 u110 110) u111 111),Z1599,Z1599⟩,⟨(R u53 Z2724 53),(R Z7722 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4356 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1119,Z1119⟩,⟨(R u103 Z2013 103),(R Z7339 u110 110),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),(R (R (R Z4939 u15 15) u32 32) u96 96),(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42),(R (R (R u10 (R Z466 u2 2) 10) u14 14) u42 42)⟩,⟨Z1288,Z6528,Z1288,Z1288⟩,⟨Z2242,Z7462,Z2242,Z2242⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z5225 u42 42),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6881 u111 111),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7630 u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3545⟩,⟨⟨Z954,Z5449,Z954,Z954⟩,⟨(R (R Z1734 u2 2) u42 42),Z7193,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R u117 Z2749 117),(R (R Z7765 u64 64) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33892 ok33892)
