import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s39942 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980517089) (lf 6789140490831622602772) (lf 155653)) (node (lf 7046766631) (lf 1035930175722176519) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 927840487338524724) (lf 5436416071) (lf 5436416071)) (node (lf 123160269373654) (lf 8855446081551400173658) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 1138699) (lf 3375413) (lf 882793498230161434) (lf 1138699)) (node (lf 11879669903) (lf 138546787287045) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 1008908577555513402) (lf 1695823) (lf 1695823)) (node (lf 135805726941383) (lf 1022413882368851988) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161240211) (lf 3162463) (lf 120960239009872) (lf 14161240211)) (node (lf 134702591025301) (lf 1135033558256893959) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 963882478497087564) (lf 6107603027) (lf 6107603027)) (node (lf 8389501005) (lf 124809335144496) (lf 8389501005) (lf 8389501005))) (node (node (lf 4228079639) (lf 810742494416699399) (lf 990906279982137406) (lf 4228079639)) (node (lf 1564735) (lf 1080958476085788716) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 1135020364251758670) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023603) (lf 846777894411108364) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1044938477575929876) (lf 1204363)) (node (lf 8560118009301034123428) (lf 112159112495180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 963869284357554228) (lf 14564335817) (lf 14564335817)) (node (lf 123710025113761) (lf 1135026961321525338) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3020038157) (lf 3375425) (lf 990899680496353306) (lf 3020038157)) (node (lf 1071953479747289230) (lf 1080981567239487574) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 113813078204559) (lf 8412697184591615311930) (lf 113813078204559) (lf 113813078204559)) (node (lf 108807751488355205353373736) (lf 1022435872735952918) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838659603) (lf 3457383) (lf 846773498109362214) (lf 5838659603)) (node (lf 12416508055) (lf 138546921832455) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623764) (lf 8855473095452583051340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523751535) (lf 124809335308356) (lf 8523751535) (lf 8523751535))) (node (node (lf 15033704600) (lf 1026915279751708679) (lf 999920076843630662) (lf 15033704600)) (node (lf 13624713411) (lf 981879284820557868) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825607806998102042) (lf 1035951066443415636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7852564565) (lf 990910674673270796) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 3277079) (lf 792721505414152214) (lf 122887)) (node (lf 1417261) (lf 981897977524863054) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 1026919679543509044) (lf 14698537163) (lf 14698537163)) (node (lf 811043) (lf 1080989263351119972) (lf 811043) (lf 811043))) (node (node (lf 13892722831) (lf 3342663) (lf 855780696961564720) (lf 13892722831)) (node (lf 1080961228892078224) (lf 119855693889626) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62127843434569) (lf 1026922978078392378) (lf 62127843434569) (lf 62127843434569)) (node (lf 893003) (lf 124805711134758) (lf 893003) (lf 893003))) (node (node (lf 12416393367) (lf 3424627) (lf 120958896963632) (lf 12416393367)) (node (lf 8120639541) (lf 8043618180232095678508) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 113257751412814) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 1044959923018727518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88253503491431971867082756) (lf 837768490630152199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1080958477025542188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890977997) (lf 131949851967572) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023639) (lf 855771899660582926) (lf 2023639) (lf 2023639)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 120958896750614) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1135020364855738446) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 9003074085041039229124) (lf 1022425976460066828) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940557) (lf 3490133) (lf 127555966599272) (lf 14026940557)) (node (lf 12550824083) (lf 1035953265466703877) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 9298086866831360507980) (lf 132506252353743) (lf 132506252353743)) (node (lf 1958091) (lf 16846127264) (lf 1958091) (lf 1958091))) (node (node (lf 6107389979) (lf 3416479) (lf 8560262128882793775160) (lf 6107389979)) (node (lf 103916399648923) (lf 9298077842039919706156) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 981897976920883278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958515) (lf 747685508469276684) (lf 958515) (lf 958515))) (node (node (lf 8412526040113757855876) (lf 98964099989509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 918833285667848244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338127) (lf 8486529212276024311894) (lf 6510338127) (lf 6510338127)) (node (lf 1711436586065756268) (lf 8191237152325639897102) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 286727) (lf 1966304) (lf 6789194534027151147028) (lf 286727)) (node (lf 3825606697) (lf 1135009369605242938) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 981883680853753908) (lf 5973286981) (lf 5973286981)) (node (lf 1843297) (lf 8486529214475047567450) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3506485) (lf 999887088542007322) (lf 9597722763)) (node (lf 12819243151) (lf 8926511188) (lf 12819243151) (lf 12819243151)) (node (lf 52232104501263) (lf 102262635135034) (lf 52232104501263) (lf 52232104501263)) (node (lf 1908841) (lf 1022431474555158548) (lf 1908841) (lf 1908841))) (node (node (lf 3556941843) (lf 3408225) (lf 999917875270238296) (lf 3556941843)) (node (lf 6936804533563976614036) (lf 131950321795184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586627) (lf 8486484170782192386124) (lf 6107586627) (lf 6107586627)) (node (lf 16980517101) (lf 124807724630084) (lf 16980517101) (lf 16980517101))) (node (node (lf 6375858203) (lf 918828891043889196) (lf 8191246189211708604484) (lf 6375858203)) (node (lf 8523341883) (lf 8043744281021662281772) (lf 8523341883) (lf 8523341883)) (node (lf 123709622509769) (lf 1080981565829988436) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859795) (lf 972880883000999948) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597587) (lf 3195149) (lf 990899680093700116) (lf 1597587)) (node (lf 3959775267) (lf 112158642372613) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 8486484157588052852788) (lf 5302231115) (lf 5302231115)) (node (lf 123709890961569) (lf 1035951068054077536) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112711552835723) (lf 3506497) (lf 990910675612794906) (lf 112711552835723)) (node (lf 1450033) (lf 1135024762768031830) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 9298140900131284402234) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789404873) (lf 124805308432410) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14429659287) (lf 3359083) (lf 120958896881702) (lf 14429659287)) (node (lf 12013854871) (lf 810742496564248620) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1080976068808933452) (lf 1761367) (lf 1761367)) (node (lf 8523735119) (lf 1022439174492110918) (lf 8523735119) (lf 8523735119))) (node (node (lf 2617548835) (lf 1035922479140667399) (lf 999920077514719312) (lf 2617548835)) (node (lf 14161633475) (lf 1008900882584829996) (lf 14161633475) (lf 14161633475)) (node (lf 121510733439179) (lf 123153758814292) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549813) (lf 720657313769357326) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171591) (lf 3391773) (lf 882793497961725974) (lf 1171591)) (node (lf 11068262641749675245580) (lf 1026933973798649934) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 1080962874669400116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859747) (lf 1080990362460094566) (lf 1859747) (lf 1859747))) (node (node (lf 1140973581) (lf 3457357) (lf 999895885037682736) (lf 1140973581)) (node (lf 3557187603) (lf 1135026961187028999) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 1035930177333149754) (lf 62127843418129) (lf 62127843418129)) (node (lf 909355) (lf 16845865120) (lf 909355) (lf 909355))) (node (node (lf 14563877013) (lf 3252619) (lf 990899681972748336) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8855274919476792344620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507191877809) (lf 6789068428839538032652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125905424130211) (lf 98964972666932) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840344261) (lf 7527109350565335220276) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160135155916) (lf 8265123247394833252438) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164312) (lf 999887087736700942) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1646727) (lf 3326247) (lf 8191237156723686408214) (lf 1646727)) (node (lf 130304007577741) (lf 117656670355540) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 927843783457488954) (lf 130306960662733) (lf 130306960662733)) (node (lf 9003074083391570215076) (lf 1022439170599796748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3490135) (lf 999903581619077182) (lf 1204243)) (node (lf 11363716797751741530148) (lf 1135032458745249797) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353741) (lf 1008918473160163404) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056395) (lf 1022408385884373028) (lf 2056395) (lf 2056395))) (node (node (lf 119857170497674) (lf 3539325) (lf 999903583498125374) (lf 119857170497674)) (node (lf 9224227824150620029082) (lf 8043708252224643252268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1026933972792016974) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 855771899526365196) (lf 974899) (lf 974899))) (node (node (lf 1324114368224616454) (lf 1135006071070359604) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 118211393167559) (lf 8412634130898297126964) (lf 118211393167559) (lf 118211393167559)) (node (lf 69825364451407) (lf 1026938371241181270) (lf 69825364451407) (lf 69825364451407)) (node (lf 1711436586065756268) (lf 1044956069359321102) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548899) (lf 3293443) (lf 7010591491709087449108) (lf 548899)) (node (lf 12416524455) (lf 927853682484691020) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1080962874132299828) (lf 7047159881) (lf 7047159881)) (node (lf 1585320401457315920) (lf 8855473103149164445786) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10403045515) (lf 3326265) (lf 846773497304055834) (lf 10403045515)) (node (lf 11476983951) (lf 981902375437156438) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 8265105217603160948794) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642343) (lf 1044959918052671508) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840614172431630340) (lf 3391845) (lf 846773497975144484) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 138546787581957) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 8486511192379956658252) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 15235514556) (lf 15906676941) (lf 15906676941))) (node (node (lf 6375858191) (lf 963864884028997637) (lf 8560226106682844512324) (lf 6375858191)) (node (lf 21475344440) (lf 8855401020266358947884) (lf 21475344440) (lf 21475344440)) (node (lf 123159866687640) (lf 1008926169741606996) (lf 123159866687640) (lf 123159866687640)) (node (lf 2007157) (lf 990896381021896716) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 3244303) (lf 990906277163565076) (lf 172037)) (node (lf 11611234467) (lf 113258623828046) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 981883683269722164) (lf 6107553867) (lf 6107553867)) (node (lf 15101272273) (lf 123153759010912) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 103365100175396) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 1008926172358901850) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 8855446063959214129210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080992019110461640) (lf 1022425977399590938) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1677910037) (lf 3375473) (lf 7969822198936891752496) (lf 1677910037)) (node (lf 16577257623) (lf 8486313016404165951532) (lf 16577257623) (lf 16577257623)) (node (lf 48934106488855) (lf 112158642733132) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911055) (lf 1022439175163199568) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476967587) (lf 94566926450732) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 1026915281094344748) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245066907) (lf 1135032458745249876) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 846759202847375374) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 139271) (lf 3522845) (lf 120957017702422) (lf 139271)) (node (lf 11068532859376786243596) (lf 1080977169192976462) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 1135006070600597556) (lf 59928820162573) (lf 59928820162573)) (node (lf 107598678076773038304280612) (lf 126452293894246) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3211601) (lf 120958628397112) (lf 5435957261)) (node (lf 1482931) (lf 119855223881735) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 1135009369001230394) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 109412288176133264657432618) (lf 138001998151750) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269787) (lf 3449251) (lf 8560262124484747264048) (lf 1269787)) (node (lf 1531963) (lf 918828887621337132) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 963883578008715342) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057660081) (lf 7969660049559096819724) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99517413531813) (lf 981883680853491719) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 8043618184630142189620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 138553499295948) (lf 981902374564741206) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024123) (lf 990888684574605326) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646725) (lf 3440941) (lf 990910675344359446) (lf 1646725)) (node (lf 6936768500368374268044) (lf 123154362794068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 8412643141396086767674) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214782563847118798886) (lf 1022408384407977998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3293529) (lf 120959433703492) (lf 10134659219)) (node (lf 101716973740197) (lf 125353386295396) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 112158239785036) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1941613) (lf 138003474579492) (lf 1941613) (lf 1941613))) (node (node (lf 981886983751221386) (lf 3441023) (lf 1044942878306795588) (lf 981886983751221386)) (node (lf 103916399665325) (lf 927836089292013612) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526963769431) (lf 1035941172046774350) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023669) (lf 120957017620492) (lf 2023669) (lf 2023669))) (node (node (lf 1368227) (lf 918836587491065914) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 918833288486420532) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376054863) (lf 1035945570495938646) (lf 6376054863) (lf 6376054863)) (node (lf 16980484285) (lf 720660612706942996) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 855787293226024980) (lf 1138823)) (node (lf 15637749925) (lf 1026932874152804428) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 8043744285419708792884) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179345) (lf 1080983765390327898) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 120958896783386) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 1026938371845161046) (lf 16040386703) (lf 16040386703)) (node (lf 114912858267791) (lf 963872582892437562) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500738633) (lf 1022408384944848918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 98966046916740) (lf 3539301) (lf 990893084097576996) (lf 98966046916740)) (node (lf 12416606359) (lf 8926511224) (lf 12416606359) (lf 12416606359)) (node (lf 48933972369429) (lf 8855464088253328293964) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906480301) (lf 1022424880303865918) (lf 15906480301) (lf 15906480301))) (node (node (lf 1288081174635397134) (lf 981879285692973100) (lf 1044956072983199812) (lf 1288081174635397134)) (node (lf 5033746499) (lf 8265123224305089069100) (lf 5033746499) (lf 5033746499)) (node (lf 12765696389844703002698) (lf 119854821228628) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8121131061) (lf 8191237151226128269324) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1044956069761974292) (lf 1220741)) (node (lf 1532075) (lf 963883579015348302) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 1008905281033994292) (lf 13758980291) (lf 13758980291)) (node (lf 1859683) (lf 9298194966416557129828) (lf 1859683) (lf 1859683))) (node (node (lf 5301739535) (lf 3162439) (lf 972868789715271718) (lf 5301739535)) (node (lf 16174686381) (lf 1035947769988956250) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 8486529196882861523002) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992019110232232) (lf 138003474497562) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972893717) (lf 3482023) (lf 882808892869345328) (lf 5972893717)) (node (lf 1107986675349635222) (lf 7527109346167288709164) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511405016791359471638) (lf 1008919572671791182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129454063665) (lf 1044959922616074328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528357404707) (lf 94566456066055) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042054213) (lf 1035922480349102124) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224371956933029675162) (lf 1135033558256894036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 846761401870663694) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598033) (lf 3178789) (lf 8191102048734865047574) (lf 598033)) (node (lf 103915460059301) (lf 113258758340686) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 8043699252721969889338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 134705812644005) (lf 1135039055949430896) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456911) (lf 3375445) (lf 114361827065936) (lf 11879456911)) (node (lf 1532083) (lf 123154362990688) (lf 1532083) (lf 1532083)) (node (lf 123709085573325) (lf 7896134317226884448332) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941707) (lf 124809066578008) (lf 1941707) (lf 1941707))) (node (node (lf 3959644171) (lf 3187075) (lf 990896383974686776) (lf 3959644171)) (node (lf 11585104751532957843482) (lf 8412634126500250615852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135804653068439) (lf 8486484171881704013902) (lf 135804653068439) (lf 135804653068439)) (node (lf 16174948529) (lf 846759202713157644) (lf 16174948529) (lf 16174948529))) (node (node (lf 6641602578041397330052) (lf 1035926877187244037) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151028807) (lf 8855274923874838855732) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338139) (lf 8486511197877514797142) (lf 6510338139) (lf 6510338139)) (node (lf 2072827) (lf 990896381156114446) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384601) (lf 3211569) (lf 792721505682587674) (lf 1384601)) (node (lf 8707709974640019669132) (lf 126450682986503) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9298086856935755857978) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407277777063) (lf 1130525561790906382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3440987) (lf 972886381901316166) (lf 10403111059)) (node (lf 103916265447573) (lf 126452763656294) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906933904) (lf 8265105227498765598796) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194605) (lf 1044959919260631078) (lf 7584194605) (lf 7584194605))) (node (node (lf 19059130380) (lf 126452763508743) (lf 120960776110168) (lf 19059130380)) (node (lf 103916332548268) (lf 981879282807242796) (lf 103916332548268) (lf 103916332548268)) (node (lf 66526426865737) (lf 9298239990318203011150) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007219) (lf 7231862344203410636812) (lf 2007219) (lf 2007219))) (node (node (lf 1384489) (lf 963872583764852794) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 8265069185507607035956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025195735) (lf 1135024762164019286) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902529086) (lf 972865490375082004) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 286725) (lf 16913400032) (lf 846766899831537684) (lf 286725)) (node (lf 3288670245) (lf 1080966174076698682) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 9298086853637220974644) (lf 5973286983) (lf 5973286983)) (node (lf 123160269373646) (lf 1008926171352268890) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1006739467) (lf 3391797) (lf 936836693758705690) (lf 1006739467)) (node (lf 12819243175) (lf 138547391594580) (lf 12819243175) (lf 12819243175)) (node (lf 52232238784583) (lf 1026922976333430842) (lf 52232238784583) (lf 52232238784583)) (node (lf 9076870068535266394310) (lf 1022418280415428628) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 999913477223727184) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 126452293746693) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933443) (lf 9298122895628379537484) (lf 5704933443) (lf 5704933443)) (node (lf 8389500973) (lf 1022424879901212728) (lf 8389500973) (lf 8389500973))) (node (node (lf 6375563287) (lf 837764092583575557) (lf 990910678028714046) (lf 6375563287)) (node (lf 516155) (lf 94566053740588) (lf 516155) (lf 516155)) (node (lf 103972048106303450790821912) (lf 981902372551442516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056419) (lf 7231952416195958210572) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335435) (lf 3260681) (lf 990896381558767636) (lf 1335435)) (node (lf 1400875) (lf 1135019264605519877) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 963869284760207412) (lf 15638077641) (lf 15638077641)) (node (lf 15101321377) (lf 1026943868396666976) (lf 15101321377) (lf 15101321377))) (node (node (lf 5167521805) (lf 3408193) (lf 990900780007997466) (lf 5167521805)) (node (lf 1071961176731369614) (lf 1080981567373705302) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609439694991) (lf 8486484160886587736122) (lf 122609439694991) (lf 122609439694991)) (node (lf 132506789404901) (lf 124809334931478) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10256777027746147745798) (lf 3228009) (lf 990888686185218086) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 138547525828732) (lf 16577405095) (lf 16577405095)) (node (lf 102762974708232082422267924) (lf 1035940072535146572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023))) (node (node (lf 15033704592) (lf 1026915282100977708) (lf 990910679236673616) (lf 15033704592)) (node (lf 14161584323) (lf 981879285223211052) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350227) (lf 1080987063388209236) (lf 122610379350227) (lf 122610379350227)) (node (lf 7852564533) (lf 8191327223218675843084) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 3293463) (lf 828750302433181718) (lf 188423)) (node (lf 26941055131685) (lf 1008919575154917454) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 8855473082258443518004) (lf 13893197963) (lf 13893197963)) (node (lf 1876195) (lf 1135032458745413732) (lf 1876195) (lf 1876195))) (node (node (lf 13892706443) (lf 3375437) (lf 936845490254381104) (lf 13892706443)) (node (lf 1466419) (lf 119855828107354) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 8855473085556978401338) (lf 62128917192783) (lf 62128917192783)) (node (lf 892971) (lf 124806382223408) (lf 892971) (lf 892971))) (node (node (lf 14563877015) (lf 3473779) (lf 999902483181191216) (lf 14563877015)) (node (lf 66524279119913) (lf 8264979109117012951084) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 1135020364117213262) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 720654015100207116) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414891845003001860) (lf 918833288956182580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 1135001672419835948) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 139103322218715) (lf 138546787582036) (lf 139103322218715) (lf 139103322218715)) (node (lf 66528440164409) (lf 936836692953399310) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1187975) (lf 3162407) (lf 999902481436360726) (lf 1187975)) (node (lf 130304007577765) (lf 113258624172110) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 918836586618650682) (lf 121509793849485) (lf 121509793849485)) (node (lf 9003074085041039229092) (lf 1022431474018287628) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879587985) (lf 3539285) (lf 882809991307231294) (lf 11879587985)) (node (lf 1482805) (lf 1035953267547095140) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 927853681880711244) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958059) (lf 124809469231198) (lf 1958059) (lf 1958059))) (node (node (lf 120409073868947) (lf 3441021) (lf 999920075904106552) (lf 120409073868947)) (node (lf 103916399583387) (lf 918828890439909420) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076770979996205891734) (lf 1008919574282502222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007735) (lf 792721504743063564) (lf 1007735) (lf 1007735))) (node (node (lf 1368103) (lf 98964972961844) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 7896125296833490157620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523620447) (lf 8855464093750886432854) (lf 8523620447) (lf 8523620447)) (node (lf 1711436586065756268) (lf 990910674807488526) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548875) (lf 3162371) (lf 846773496901402644) (lf 548875)) (node (lf 7046832169) (lf 102263507894330) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1008905279020630068) (lf 7047028805) (lf 7047028805)) (node (lf 53332690018385) (lf 1026940569861783642) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10403029131) (lf 3522869) (lf 1044923084815794202) (lf 10403029131)) (node (lf 16040583345) (lf 8456404999) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465414) (lf 1135009369000935482) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454243941) (lf 1022435872601735188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5704425491) (lf 3490145) (lf 122060555944030) (lf 5704425491)) (node (lf 9002857885867424759972) (lf 131950456012912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 981896877006602316) (lf 14698602707) (lf 14698602707)) (node (lf 16175177933) (lf 118759873077336) (lf 16175177933) (lf 16175177933))) (node (node (lf 4228046863) (lf 927836090164428844) (lf 7969930296323065118788) (lf 4228046863)) (node (lf 1564859) (lf 8265105209906579554348) (lf 1564859) (lf 1564859)) (node (lf 123709622509721) (lf 117655797940308) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859763) (lf 120958896668684) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597603) (lf 3244301) (lf 8560172037099036901396) (lf 1597603)) (node (lf 3959775243) (lf 112159112544332) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 8855419039062914973748) (lf 5167996995) (lf 5167996995)) (node (lf 15101305041) (lf 1080987063925211232) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3522881) (lf 8191327230915257237530) (lf 112711552868493)) (node (lf 3288702993) (lf 1135024762163740679) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 981886981804605498) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789404841) (lf 137999447965722) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14429642899) (lf 3457387) (lf 7674728331454972461094) (lf 14429642899)) (node (lf 12819161239) (lf 8043591158634331406380) (lf 12819161239) (lf 12819161239)) (node (lf 48934106587207) (lf 9298239989218691383372) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194343) (lf 1044959921408114758) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422855203) (lf 1080958476085460997) (lf 999920078051590232) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 1008900882987483180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 121510733439131) (lf 1035953265466703956) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443547829) (lf 990873291411587086) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1237127) (lf 3440925) (lf 891800697216483350) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1035941170838618117) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 1080962875072053300) (lf 1679437) (lf 1679437)) (node (lf 1876069) (lf 9298240003512342544486) (lf 1876069) (lf 1876069))) (node (node (lf 3288473615) (lf 3490125) (lf 1044931881311469616) (lf 3288473615)) (node (lf 3959840803) (lf 1135026961925505114) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192721) (lf 1080966173204283450) (lf 62128917192721) (lf 62128917192721)) (node (lf 811083) (lf 124807321747518) (lf 811083) (lf 811083))) (node (node (lf 12416458905) (lf 3375481) (lf 8560181059691454447664) (lf 12416458905)) (node (lf 12416622761) (lf 837764096744439852) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 8412679181188222074958) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 846758103201513484) (lf 16175177961) (lf 16175177961))) (node (node (lf 99517413499043) (lf 963869282075574277) (lf 99517413499043) (lf 99517413499043)) (node (lf 918844288368394372) (lf 7600896326860307644468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138553499295962) (lf 8412697199984778100822) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466164280) (lf 990882087504740366) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1187973) (lf 3195179) (lf 990900779739562006) (lf 1187973)) (node (lf 103915460010125) (lf 117653516222471) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 7896134307331279798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 1892455) (lf 1130488178395004942) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3178841) (lf 1044939577892864062) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 1135032459349426276) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085556881) (lf 1026932871938080844) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056363) (lf 1022413883442593828) (lf 2056363) (lf 2056363))) (node (node (lf 119859250946194) (lf 3359103) (lf 972885284268736580) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 8265069181109560524844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 9298185947122674466894) (lf 53332287348821) (lf 53332287348821)) (node (lf 811059) (lf 882793497290637324) (lf 811059) (lf 811059))) (node (node (lf 11342766243) (lf 98964502642693) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 8486421107193269551156) (lf 118211393151171) (lf 118211393151171)) (node (lf 6376087631) (lf 8855473100950141190230) (lf 6376087631) (lf 6376087631)) (node (lf 16980549853) (lf 720658413683654676) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 7969822183543728963604) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 112159112200268) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 98964100251700) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212121) (lf 1035947769116541018) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 13624270987) (lf 3359035) (lf 990888685379911706) (lf 13624270987)) (node (lf 12819193999) (lf 981902375571374166) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644899552838074382) (lf 8412679170193105797178) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66527500755017) (lf 1130488178931875862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 810731505810817156) (lf 3424613) (lf 990888686051000356) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 138547391594616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 1008918474770874444) (lf 14698569875) (lf 14698569875)) (node (lf 15906676909) (lf 16846127292) (lf 15906676909) (lf 15906676909))) (node (node (lf 1288063580033433614) (lf 963864887183458348) (lf 990910678431367236) (lf 1288063580033433614)) (node (lf 21475344432) (lf 963864886311043116) (lf 21475344432) (lf 21475344432)) (node (lf 119311374549144) (lf 1026940568519524436) (lf 119311374549144) (lf 119311374549144)) (node (lf 8389599349) (lf 8191210129628363997196) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 303109) (lf 3326223) (lf 8191291198819703324692) (lf 303109)) (node (lf 12550774955) (lf 113255335444487) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 8486511179185817124916) (lf 6107521091) (lf 6107521091)) (node (lf 15101272225) (lf 1135030259856408672) (lf 15101272225) (lf 15101272225))) (node (node (lf 918828891447050372) (lf 3195205) (lf 120957286219812) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 1026940570734198874) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125265038) (lf 1008908579166224442) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080992019110461608) (lf 1022431474957811738) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3825410071) (lf 3408241) (lf 990893084902883376) (lf 3825410071)) (node (lf 855785096216887446) (lf 8855247897879028072492) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232641372183) (lf 1135019264740130892) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958119) (lf 1044959922079203408) (lf 1958119) (lf 1958119))) (node (node (lf 12013838499) (lf 1135001673023848492) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 9298185928430976794668) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245001371) (lf 125352782102612) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 990874390923231246) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335879) (lf 3359007) (lf 999887088273571862) (lf 335879)) (node (lf 97318390292645) (lf 1080977169327194190) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 7600977394952135344186) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 107598678076771388835266596) (lf 1135033558391292006) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3244369) (lf 999900283084193848) (lf 5436219409)) (node (lf 12550840499) (lf 119855828156506) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 102263038083130) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958125) (lf 124808529707088) (lf 1958125) (lf 1958125))) (node (node (lf 221203) (lf 3473785) (lf 999920075367235632) (lf 221203)) (node (lf 32439015923739) (lf 7896125292435443646508) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 9298122896727891165262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175145169) (lf 990873291277369356) (lf 16175145169) (lf 16175145169))) (node (node (lf 125905692598437) (lf 1008905281503756340) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878649892996) (lf 8264979113515059462196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 8560081961807954444302) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253521) (lf 3457325) (lf 999920073622405142) (lf 1253521)) (node (lf 8707709976289488486564) (lf 125353251864660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 8486430117691059191866) (lf 130306960629901) (lf 130306960629901)) (node (lf 108202919607636519910162470) (lf 1130507969604599822) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 10403094675) (lf 3342681) (lf 999906880153960516) (lf 10403094675)) (node (lf 103915996995749) (lf 1080990361923141637) (lf 103915996995749) (lf 103915996995749)) (node (lf 8265082710607389065360) (lf 1135019264605585484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194661) (lf 1044959919126413348) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111373) (lf 3473791) (lf 120959568150598) (lf 1812111373)) (node (lf 139100906021045) (lf 9298086849239174463532) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287332425) (lf 9298194954321929224270) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056437) (lf 999887087602483212) (lf 2056437) (lf 2056437))) (node (node (lf 15503515811) (lf 927843786745823290) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 927840484922605620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604055) (lf 1080981566367072342) (lf 8523604055) (lf 8523604055)) (node (lf 16980353213) (lf 990876590349172756) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 882808890990297108) (lf 1204359)) (node (lf 12416589993) (lf 1035940071326973957) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 8265105214304626065460) (lf 14027399365) (lf 14027399365)) (node (lf 15101321433) (lf 1080983765792981082) (lf 15101321433) (lf 15101321433))) (node (node (lf 1155085) (lf 3506491) (lf 1044938477978583066) (lf 1155085)) (node (lf 16040583311) (lf 1035945568885194757) (lf 16040583311) (lf 16040583311)) (node (lf 122609573945487) (lf 9298122885732774887482) (lf 122609573945487) (lf 122609573945487)) (node (lf 66527500738601) (lf 138001326981142) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 98966248267908) (lf 3359079) (lf 972880884611612708) (lf 98966248267908)) (node (lf 12819308711) (lf 9060728952) (lf 12819308711) (lf 12819308711)) (node (lf 48933972254741) (lf 1026932873280389196) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 1022435875420307518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960982613441822734) (lf 981879282806915079) (lf 990910678565584966) (lf 10551960982613441822734)) (node (lf 5570617411) (lf 8412697176895033917484) (lf 5570617411) (lf 5570617411)) (node (lf 12765696389844703002650) (lf 1135026961187029076) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389566565) (lf 8560172032700990390284) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3326229) (lf 720660612841160726) (lf 1351813)) (node (lf 1400971) (lf 981897974504865797) (lf 1400971) (lf 1400971)) (node (lf 14698520779) (lf 8486529193584326639668) (lf 14698520779) (lf 14698520779)) (node (lf 827491) (lf 1035953267077333092) (lf 827491) (lf 827491))) (node (node (lf 5301723147) (lf 3211591) (lf 120957420437542) (lf 5301723147)) (node (lf 16174686377) (lf 1035947767908483079) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 8855464078357723643962) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080992018976014504) (lf 1022439171539320858) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5973155865) (lf 3539313) (lf 891816092124102704) (lf 5973155865)) (node (lf 1107989974287171734) (lf 7600896322462261133356) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038389123694614) (lf 1026933971449708622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992464) (lf 124809469722718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 55528357437477) (lf 94567060717612) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 9298194935630231552044) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956933029609626) (lf 126452293746772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798679) (lf 990876589946519566) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335897) (lf 3195173) (lf 846773497035620374) (lf 335897)) (node (lf 95119232770189) (lf 1135020364117164037) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 8265060181606887161914) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108474179749) (lf 138546921832568) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940559) (lf 3391829) (lf 118759873577048) (lf 14026940559)) (node (lf 1466531) (lf 123153758814213) (lf 1466531) (lf 1466531)) (node (lf 132505178595533) (lf 8486430127586663841868) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941675) (lf 118757994225752) (lf 1941675) (lf 1941675))) (node (node (lf 6107389979) (lf 3219847) (lf 990899682509619256) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 8486421102795223040044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135804116066455) (lf 8855419053356566134862) (lf 135804116066455) (lf 135804116066455)) (node (lf 8892402629997261095088) (lf 990874390789013516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412490009117514285188) (lf 1035926879268028468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834057990211) (lf 837768494790950964) (lf 47834057990211) (lf 47834057990211)) (node (lf 69825498701911) (lf 8855446079352376918102) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056411) (lf 7305793436785970806798) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646745) (lf 3244337) (lf 828750302701617178) (lf 1646745)) (node (lf 8707709976289488437388) (lf 131950321729620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 927843786276061242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 135805324288199) (lf 1044959917650018318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013723795) (lf 3473755) (lf 120959567921222) (lf 12013723795)) (node (lf 134702859493557) (lf 126451891093511) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609772716176) (lf 8412679180088710447180) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 156132396138508) (lf 8926511111) (lf 122060556173406) (lf 156132396138508)) (node (lf 138551150198964) (lf 1008900880974118956) (lf 138551150198964) (lf 138551150198964)) (node (lf 66526426865689) (lf 1080977168723214414) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056439) (lf 990883186882166796) (lf 2056439) (lf 2056439))) (node (node (lf 2751782949) (lf 981886982274367546) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 8412643138097551884340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025195727) (lf 117656200872022) (lf 123710025195727) (lf 123710025195727)) (node (lf 14093884496544902398014) (lf 120957017686036) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548869) (lf 2064624) (lf 7010501419716539875348) (lf 548869)) (node (lf 3825541157) (lf 102263507845178) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 927840487741177908) (lf 7047028807) (lf 7047028807)) (node (lf 123160269340878) (lf 9298167939321234718810) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1812045835) (lf 3424565) (lf 972865490777735194) (lf 1812045835)) (node (lf 11879637135) (lf 138546787287047) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 1035930175722389562) (lf 44535523106831) (lf 44535523106831)) (node (lf 9076870068535266394278) (lf 1022421578950361108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 3342687) (lf 1044949473497514064) (lf 1220629)) (node (lf 134702859460773) (lf 126452763705446) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933395) (lf 963882478899740748) (lf 5704933395) (lf 5704933395)) (node (lf 7315497005) (lf 124809335210040) (lf 7315497005) (lf 7315497005))) (node (node (lf 4228079631) (lf 837764097616855084) (lf 999920076306759742) (lf 4228079631)) (node (lf 8523341883) (lf 1135001672419541036) (lf 8523341883) (lf 8523341883)) (node (lf 103972048137830297584074776) (lf 1008923970718318676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 990893082486964236) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597579) (lf 3293449) (lf 8560145015501272629268) (lf 1597579)) (node (lf 3020251171) (lf 1135019265209892940) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 8265123228703135580212) (lf 15638143177) (lf 15638143177)) (node (lf 123709890961617) (lf 1026943868799320160) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167751181) (lf 3440961) (lf 990906277566218266) (lf 5167751181)) (node (lf 1071961176731336846) (lf 117656804851798) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439662223) (lf 8855419042361449857082) (lf 122609439662223) (lf 122609439662223)) (node (lf 128108608659657) (lf 1022439171270885398) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893331) (lf 3260777) (lf 8560081975002093977638) (lf 10268893331)) (node (lf 16577405079) (lf 6862999537914772619308) (lf 16577405079) (lf 16577405079)) (node (lf 12544308434414017740820) (lf 9298194953222417596492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523735143) (lf 1022435875957178438) (lf 8523735143) (lf 8523735143))) (node (node (lf 123156108083344) (lf 1035922479140667397) (lf 8191327260602071187536) (lf 123156108083344)) (node (lf 13624729795) (lf 8412724198492798189612) (lf 13624729795) (lf 13624729795)) (node (lf 122610379350219) (lf 123153356161108) (lf 122610379350219) (lf 122610379350219)) (node (lf 7852433461) (lf 999920072951316492) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 319495) (lf 3326231) (lf 103364831658006) (lf 319495)) (node (lf 24741897609229) (lf 1008919575289135182) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1035926878395613236) (lf 14698504387) (lf 14698504387)) (node (lf 1892579) (lf 125352782266468) (lf 1892579) (lf 1892579))) (node (node (lf 927820697673220230) (lf 3391821) (lf 972874287273410608) (lf 927820697673220230)) (node (lf 3959857203) (lf 1135026961187028997) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 1035930176930496570) (lf 62127843418185) (lf 62127843418185)) (node (lf 909411) (lf 124806919094328) (lf 909411) (lf 909411))) (node (node (lf 10805780629) (lf 3506547) (lf 1044938479454978096) (lf 10805780629)) (node (lf 8120639529) (lf 8412553061706957799468) (lf 8120639529) (lf 8120639529)) (node (lf 135804653084887) (lf 113258154065998) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194321) (lf 990869992742436876) (lf 16175194321) (lf 16175194321))) (node (node (lf 88255274414894044227608580) (lf 927840488210939956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907571876035) (lf 94566456688684) (lf 125907571876035) (lf 125907571876035)) (node (lf 139103053766861) (lf 8456699988) (lf 139103053766861) (lf 139103053766861)) (node (lf 66528305946681) (lf 972865489972428814) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1253511) (lf 3260711) (lf 990896381692985366) (lf 1253511)) (node (lf 103915728511117) (lf 113258154016775) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 9298077849736501100602) (lf 121510062301381) (lf 121510062301381)) (node (lf 8707908163813707907236) (lf 1022435872064864268) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027071633) (lf 3424599) (lf 972881983854805054) (lf 14027071633)) (node (lf 31339638579237) (lf 1080989263820882020) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595473) (lf 963882476215369804) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859787) (lf 138003608764510) (lf 1859787) (lf 1859787))) (node (node (lf 120409073868939) (lf 3473789) (lf 1044956072177893432) (lf 120409073868939)) (node (lf 105015911211163) (lf 927836086876094508) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061472918) (lf 1008919574685155406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974947) (lf 828750301762093068) (lf 974947) (lf 974947))) (node (node (lf 1324080283297005574) (lf 98964099989511) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 98531217821732469624815622) (lf 8043699249423435006004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69825364451415) (lf 1026938370838528086) (lf 69825364451415) (lf 69825364451415)) (node (lf 208915598884980) (lf 8191327224318187470862) (lf 208915598884980) (lf 208915598884980))))) (node (node (node (node (lf 286739) (lf 3195139) (lf 990888684977258516) (lf 286739)) (node (lf 7046897705) (lf 102263642112058) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1026919677798547508) (lf 5973352521) (lf 5973352521)) (node (lf 193520556818520) (lf 9298185953719744233562) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 11476770955) (lf 3178809) (lf 990882088310046746) (lf 11476770955)) (node (lf 16040468623) (lf 9060728916) (lf 16040468623) (lf 16040468623)) (node (lf 100948774286038799349235726) (lf 102263037788218) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66527500755045) (lf 124809334915092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5704458261) (lf 3514795) (lf 127558114082920) (lf 5704458261)) (node (lf 9002857885867424759956) (lf 131950321844336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 981896877409255500) (lf 14430134467) (lf 14430134467)) (node (lf 16175177901) (lf 124809066807384) (lf 16175177901) (lf 16175177901))) (node (node (lf 6375530511) (lf 94566926155820) (lf 990906280384790596) (lf 6375530511)) (node (lf 4228325425) (lf 8412679162496524402732) (lf 4228325425) (lf 4228325425)) (node (lf 123159866687688) (lf 1135024762163740756) (lf 123159866687688) (lf 123159866687688)) (node (lf 1728691) (lf 999902480765272076) (lf 1728691) (lf 1728691)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 990900779605344276) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 112158642372615) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107537483) (lf 981883682867068980) (lf 6107537483) (lf 6107537483)) (node (lf 123709890896033) (lf 1080987064327864416) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 774698310208405636) (lf 3547567) (lf 999920073890840602) (lf 774698310208405636)) (node (lf 7583703085) (lf 117656670683222) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 8412724206189379584058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132506789388489) (lf 138001327013914) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963853893275631750) (lf 3539307) (lf 8191291208715307974694) (lf 963853893275631750)) (node (lf 16577454247) (lf 8264952087519248678956) (lf 16577454247) (lf 16577454247)) (node (lf 52232775721031) (lf 1080976069211586636) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194319) (lf 1022435876628267088) (lf 16175194319) (lf 16175194319))) (node (node (lf 87650737709102135901454371) (lf 1080958477495304236) (lf 1044957174105440350) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 121510733373595) (lf 1080989262411497556) (lf 121510733373595) (lf 121510733373595)) (node (lf 138554908639412) (lf 8191020979543525720078) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1368199) (lf 3473693) (lf 936836693490270230) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1035941172919189582) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 1135006070466347060) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731139018789) (lf 1080990362862747750) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957263) (lf 3457359) (lf 103366442352696) (lf 5435957263)) (node (lf 3959840787) (lf 119855223881733) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298487368) (lf 9298239979323086733370) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 811051) (lf 124807724400708) (lf 811051) (lf 811051))) (node (node (lf 14563942553) (lf 3408249) (lf 990906279042613296) (lf 14563942553)) (node (lf 12416622745) (lf 837764097147093036) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 8486466157483194499150) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177937) (lf 7010429357724455305228) (lf 16175177937) (lf 16175177937))) (node (node (lf 125905692565667) (lf 981883680853491717) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 837768492375031860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135030266232520908) (lf 8486484176279750525014) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466033208) (lf 846773496498749454) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253509) (lf 3375405) (lf 8191246163922941165590) (lf 1253509)) (node (lf 130304812884133) (lf 119855693643860) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 8043708259921224646714) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273252903) (lf 124805308334094) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3227993) (lf 936856485370658884) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 1135032458745249799) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 132506252353737) (lf 1035940071327039564) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 1022418281489170468) (lf 1663147) (lf 1663147))) (node (node (lf 119859250946186) (lf 3383707) (lf 120959433932868) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 8412643133699505373228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882133) (lf 1026933973194670158) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 936836692819181580) (lf 679987) (lf 679987))) (node (node (lf 1384615) (lf 98964973010996) (lf 1384615) (lf 1384615)) (node (lf 127007486173379) (lf 8855355988668131672116) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523604059) (lf 1035945570093285462) (lf 8523604059) (lf 8523604059)) (node (lf 16980549821) (lf 846759203250028564) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 990893083023835156) (lf 1138821)) (node (lf 11879653541) (lf 963882479369502796) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 1135006070466052148) (lf 14027399367) (lf 14027399367)) (node (lf 15101321437) (lf 9298194960918998990938) (lf 15101321437) (lf 15101321437))) (node (node (lf 11476885643) (lf 3391803) (lf 990893083426488346) (lf 11476885643)) (node (lf 12819161231) (lf 1008923973335646294) (lf 12819161231) (lf 12819161231)) (node (lf 114912858300559) (lf 8486466146488078221370) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500754985) (lf 124805308399638) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83572884127876) (lf 3457381) (lf 8560081973902582349860) (lf 83572884127876)) (node (lf 12819308723) (lf 138546787581959) (lf 12819308723) (lf 12819308723)) (node (lf 981902380672499858) (lf 1008918475173527628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980484301) (lf 127555966140515) (lf 16980484301) (lf 16980484301))) (node (node (lf 1288081174635429910) (lf 963864884028997639) (lf 8560262135479863541828) (lf 1288081174635429910)) (node (lf 21475295280) (lf 9298122878036193493036) (lf 21475295280) (lf 21475295280)) (node (lf 123159866572952) (lf 1035947767908483156) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121131109) (lf 7969876222341210996748) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 565253) (lf 3178773) (lf 990910675210141716) (lf 565253)) (node (lf 11611234443) (lf 113258758045774) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 8855446060660679245876) (lf 6107521035) (lf 6107521035)) (node (lf 15101206689) (lf 8855473108646722584676) (lf 15101206689) (lf 15101206689))) (node (node (lf 918828891648401540) (lf 3260741) (lf 999889287967916068) (lf 918828891648401540)) (node (lf 11879686313) (lf 1026940570868416602) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855486620552901755048) (lf 1022435873004388378) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893719) (lf 3441009) (lf 8560118009296671146032) (lf 5972893719)) (node (lf 1107989974287270054) (lf 810742498980167724) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151174) (lf 963883575726997582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958095) (lf 124809335472216) (lf 1958095) (lf 1958095))) (node (node (lf 8338730055520019054755) (lf 94566456066053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1026915281496997932) (lf 46734412161093) (lf 46734412161093)) (node (lf 120410684874907) (lf 1080990361923141716) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147479) (lf 8191029986742780477454) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204817) (lf 3490079) (lf 1044923084547358742) (lf 204817)) (node (lf 103915728511147) (lf 113258624122958) (lf 103915728511147) (lf 103915728511147)) (node (lf 12248998395249496195084) (lf 918836584202731578) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307766132901) (lf 1135039055815180400) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3260753) (lf 104466222415934) (lf 9731956877)) (node (lf 12148170915) (lf 1035951066443415557) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1135009369135480890) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941731) (lf 138002669240400) (lf 1941731) (lf 1941731))) (node (node (lf 483355) (lf 3506553) (lf 1044956071641022512) (lf 483355)) (node (lf 11585104751532957909034) (lf 8043699245025388494892) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135804653068487) (lf 963883578411368526) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175145137) (lf 8191020978444014092300) (lf 16175145137) (lf 16175145137))) (node (node (lf 125906229469349) (lf 1008905281637974068) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8412553066105004310580) (lf 1630279) (lf 1630279)) (node (lf 53332690034767) (lf 981902374967394390) (lf 53332690034767) (lf 53332690034767)) (node (lf 1007707) (lf 990893082621181966) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384593) (lf 3506477) (lf 1044956069896192022) (lf 1384593)) (node (lf 8707655931444491223180) (lf 126450682986501) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8855364999165921312826) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108203214755541699262988326) (lf 124809334865934) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013707411) (lf 3359067) (lf 1044942876427747396) (lf 12013707411)) (node (lf 103915996995733) (lf 1080990363332509798) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855378520966094717072) (lf 112158642438220) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805))) (node (node (lf 156132396138508) (lf 3506559) (lf 972891881338503248) (lf 156132396138508)) (node (lf 139100906021037) (lf 927836089694666796) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526963769429) (lf 1035941172449427534) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007267) (lf 1044923083876270092) (lf 2007267) (lf 2007267))) (node (node (lf 15503515811) (lf 927843786880041018) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 7896134304032744914996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604047) (lf 9298239994716249522262) (lf 8523604047) (lf 8523604047)) (node (lf 9335178535360133824700) (lf 828750302298963988) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 120958896734228) (lf 1335431)) (node (lf 15637815465) (lf 1035940073407561804) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 8486466143189543338036) (lf 14564270277) (lf 14564270277)) (node (lf 123710025179297) (lf 1135026961187274842) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3020005387) (lf 3522875) (lf 7231979445490303877146) (lf 3020005387)) (node (lf 855780697633505422) (lf 1035945570965700694) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967695) (lf 963872583295090746) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528037642313) (lf 1130507970141470742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 3408231) (lf 120958896865316) (lf 1237015)) (node (lf 12819308695) (lf 138546921832453) (lf 12819308695) (lf 12819308695)) (node (lf 12544308436063486623812) (lf 9298185946023162839116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1957999) (lf 1022439173955239998) (lf 1957999) (lf 1957999))) (node (node (lf 10805772432) (lf 1026915279751708677) (lf 8191327255104513048646) (lf 10805772432)) (node (lf 97322144410151951708749891) (lf 8486484153190006341676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 12765696389844702937114) (lf 119855223881812) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389566549) (lf 990900779068473356) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1613957) (lf 3162391) (lf 846761402407534614) (lf 1613957)) (node (lf 12550758563) (lf 981897977390645326) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8855464075059188760628) (lf 13758980235) (lf 13758980235)) (node (lf 843875) (lf 1080989262948466788) (lf 843875) (lf 843875))) (node (node (lf 9961593089371192508422) (lf 3227975) (lf 999890387479543846) (lf 9961593089371192508422)) (node (lf 16174686353) (lf 1080983766262743130) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 1026922977675739194) (lf 62127843434573) (lf 62127843434573)) (node (lf 909421) (lf 1130525562596212762) (lf 909421) (lf 909421))) (node (node (lf 10268893333) (lf 3359091) (lf 936852088397889584) (lf 10268893333)) (node (lf 1107989973884518550) (lf 837764094328520748) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610110882003) (lf 1035941170838667342) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992432) (lf 138003609256030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 55528894308389) (lf 837768490630152197) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 1035922480751755308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224362949183415074970) (lf 131949449314388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 792721504877281294) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598041) (lf 3227941) (lf 8191147084731138834454) (lf 598041)) (node (lf 103915460059277) (lf 1135020364721520718) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 8412634134196832010298) (lf 121510062301387) (lf 121510062301387)) (node (lf 134706081079461) (lf 124805308317708) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10805715085) (lf 3424597) (lf 14765490336) (lf 10805715085)) (node (lf 1466515) (lf 123154228822112) (lf 1466515) (lf 1466515)) (node (lf 123709085573321) (lf 8855365009061525962828) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958115) (lf 14765260899) (lf 1958115) (lf 1958115))) (node (node (lf 3959644179) (lf 3375485) (lf 7969930289725995352120) (lf 3959644179)) (node (lf 94905178124557991190806554) (lf 8855355984270085161004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571270) (lf 981897976518230094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 8191029985643268849676) (lf 974965) (lf 974965))) (node (node (lf 8412526037914533249156) (lf 1035926877187244039) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151012419) (lf 9297996781644673400884) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338135) (lf 1008923972329013334) (lf 6510338135) (lf 6510338135)) (node (lf 2056379) (lf 7674728318260832927758) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646761) (lf 3309873) (lf 103364831690778) (lf 1646761)) (node (lf 11879669927) (lf 8926462036) (lf 11879669927) (lf 11879669927)) (node (lf 8707854107422429315212) (lf 963872580610719802) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805324288167) (lf 124805308383252) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161207443) (lf 3490139) (lf 999907979665588294) (lf 14161207443)) (node (lf 101716973625493) (lf 1135033558256893957) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8486466156383682871372) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 124807187660848) (lf 7315693645) (lf 7315693645))) (node (node (lf 19059081228) (lf 810742494416699397) (lf 127558114312296) (lf 19059081228)) (node (lf 138551150198956) (lf 1026915279752036396) (lf 138551150198956) (lf 138551150198956)) (node (lf 66526963769417) (lf 1135020364117508174) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023651) (lf 846773496364531724) (lf 2023651) (lf 2023651))) (node (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 8486430114392524308532) (lf 1646665) (lf 1646665)) (node (lf 123710025162959) (lf 1135024762298269782) (lf 123710025162959) (lf 123710025162959)) (node (lf 14093884496544365527102) (lf 999887088139354132) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90119) (lf 2064608) (lf 990882087907393556) (lf 90119)) (node (lf 7046766629) (lf 102263642062906) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 963869282075836468) (lf 5436416069) (lf 5436416069)) (node (lf 122610177982670) (lf 1008926171754922074) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1812062219) (lf 3473717) (lf 120957017735194) (lf 1812062219)) (node (lf 16040468647) (lf 8456404997) (lf 16040468647) (lf 16040468647)) (node (lf 52232238784527) (lf 1080966172667183162) (lf 52232238784527) (lf 52232238784527)) (node (lf 9076870067985174806694) (lf 1022425976996937748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46730922074131) (lf 3375457) (lf 120960775880792) (lf 46730922074131)) (node (lf 134702322458773) (lf 126452293746695) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 1044959920468590648) (lf 16175177957) (lf 16175177957))) (node (node (lf 6375563279) (lf 918828890909671468) (lf 7674737355146901635140) (lf 6375563279)) (node (lf 1040447) (lf 94566456393772) (lf 1040447) (lf 1040447)) (node (lf 103972048137830297449857048) (lf 1026938369496236116) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056371) (lf 882808890453426188) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335443) (lf 3326217) (lf 7969876226739257507860) (lf 1335443)) (node (lf 3959791659) (lf 1135019264605519879) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 8412697181293080428596) (lf 1663051) (lf 1663051)) (node (lf 15101305049) (lf 1035951067651424352) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 8191291202118238208026) (lf 81000834017446539126980612)) (node (lf 1071961176328683662) (lf 1135024762163740677) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532684431) (lf 981886981401952314) (lf 131405532684431) (lf 131405532684431)) (node (lf 128108608659625) (lf 1130525562327777302) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118207768879251) (lf 3309929) (lf 8560118003799113007142) (lf 118207768879251)) (node (lf 12819259543) (lf 7527082324569524437036) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486509076) (lf 1035940072937799756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7449927759) (lf 124809335324742) (lf 7449927759) (lf 7449927759))) (node (node (lf 123156108083344) (lf 1035922481221517356) (lf 8560262142076933308496) (lf 123156108083344)) (node (lf 14161600707) (lf 8486511174787770613804) (lf 14161600707) (lf 14161600707)) (node (lf 122610379350171) (lf 1135030259721961556) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549861) (lf 1044956069225103372) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 581639) (lf 3375389) (lf 855771900197453846) (lf 581639)) (node (lf 26941055082509) (lf 1026933973664432206) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 1035926878798266420) (lf 14698504331) (lf 14698504331)) (node (lf 1859779) (lf 1135032458879664228) (lf 1859779) (lf 1859779))) (node (node (lf 1187857) (lf 3440973) (lf 120958091526192) (lf 1187857)) (node (lf 3557187619) (lf 1135026961791287386) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 9298194943326812946490) (lf 62128917192781) (lf 62128917192781)) (node (lf 909387) (lf 15235252384) (lf 909387) (lf 909387))) (node (node (lf 12416393365) (lf 3539315) (lf 990896383437815856) (lf 12416393365)) (node (lf 8120639513) (lf 8486340038001930223660) (lf 8120639513) (lf 8120639513)) (node (lf 122610110881943) (lf 8043744299713359953998) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194289) (lf 720657313635139596) (lf 16175194289) (lf 16175194289))) (node (node (lf 95119098552483) (lf 927840488345157684) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 1135001672554086444) (lf 125907840311491) (lf 125907840311491)) (node (lf 139103322218701) (lf 138546921832532) (lf 139103322218701) (lf 139103322218701)) (node (lf 66527500640313) (lf 120957017636878) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1384583) (lf 3309863) (lf 8191210135125922136086) (lf 1384583)) (node (lf 130304812916909) (lf 113258758389838) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 918836587021303866) (lf 114912724033677) (lf 114912724033677)) (node (lf 9003056068993060733092) (lf 124809334849548) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027202705) (lf 3473751) (lf 120959031050302) (lf 14027202705)) (node (lf 31339638464533) (lf 125353252028516) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 981896874993287244) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859755) (lf 127558583844968) (lf 1859755) (lf 1859755))) (node (node (lf 102264984453258) (lf 3506557) (lf 972881985733853246) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 7896134299634698403884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 8855464089352839921742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974931) (lf 103364831576076) (lf 974931) (lf 974931))) (node (node (lf 10847144904496058220550) (lf 98965107179572) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768226848774) (lf 8265060178308352278580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6376087639) (lf 9298185951520720978006) (lf 6376087639) (lf 6376087639)) (node (lf 208915598884972) (lf 999920073085534222) (lf 208915598884972) (lf 208915598884972))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 846777894947979284) (lf 548883)) (node (lf 11342766245) (lf 927853682350473292) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1035926877187506228) (lf 7047094345) (lf 7047094345)) (node (lf 193520556818512) (lf 1026940570264436826) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624254603) (lf 3227961) (lf 990883187821690906) (lf 13624254603)) (node (lf 12819194023) (lf 981902372551442437) (lf 12819194023) (lf 12819194023)) (node (lf 100949364581849158054887438) (lf 8043744288718243676218) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 57731273498665) (lf 1022439171136667668) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5704687637) (lf 3375461) (lf 1044957170078908510) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 131950456062064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 8412724216084984234060) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 14765490275) (lf 16980484325) (lf 16980484325))) (node (node (lf 6375858199) (lf 94563637493767) (lf 8191291225207982391364) (lf 6375858199)) (node (lf 175926021652528) (lf 8486466138791496826924) (lf 175926021652528) (lf 175926021652528)) (node (lf 1008925627905540248) (lf 117656200593492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 7231979437793722482700) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 106501) (lf 3211535) (lf 8191246162823429537812) (lf 106501)) (node (lf 1417387) (lf 112159246762060) (lf 1417387) (lf 1417387)) (node (lf 5167996939) (lf 9298140896832749518900) (lf 5167996939) (lf 5167996939)) (node (lf 15101304993) (lf 1135030259722158176) (lf 15101304993) (lf 15101304993))) (node (node (lf 918813498284261508) (lf 3424579) (lf 1044956070164627482) (lf 918813498284261508)) (node (lf 7583703081) (lf 117656804900950) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 8486511182484352008250) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506789388457) (lf 1130507970409906202) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1253401) (lf 3285391) (lf 846777896827027504) (lf 1253401)) (node (lf 16577454231) (lf 8412526040109193527340) (lf 16577454231) (lf 16577454231)) (node (lf 52232775720983) (lf 1135019264605880396) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974511) (lf 124809335406672) (lf 1974511) (lf 1974511))) (node (node (lf 11208532131) (lf 1080958476085460999) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 8855464070661142249516) (lf 46734412128323) (lf 46734412128323)) (node (lf 122610245066955) (lf 125352379449428) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023543) (lf 720658413281001486) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1630343) (lf 3490077) (lf 972865490509299734) (lf 1630343)) (node (lf 11068532857727317475340) (lf 1035941173053407310) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 98964503199796) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076773038304280644) (lf 1135033558257041510) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3178833) (lf 972878685319921720) (lf 3288473613)) (node (lf 11289668610479358230546) (lf 119855693938778) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 101553310987325458780586000) (lf 1080966173606936634) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 614443) (lf 124807858618438) (lf 614443) (lf 614443))) (node (node (lf 14564139161) (lf 3424633) (lf 990910677089189936) (lf 14564139161)) (node (lf 101716906541208) (lf 7600977387255553949740) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976631495) (lf 8855401038958056620110) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175177905) (lf 7231790286609372577804) (lf 16175177905) (lf 16175177905))) (node (node (lf 125906229436579) (lf 981883683739484212) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 7896044232040197341236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 138553297944780) (lf 8855419057754612645974) (lf 138553297944780) (lf 138553297944780)) (node (lf 13872496542763149099064) (lf 7674638246268285353998) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1384581) (lf 3391789) (lf 8191291199919214952470) (lf 1384581)) (node (lf 130304812884109) (lf 123154228576340) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 8265069188806141919290) (lf 121509793800333) (lf 121509793800333)) (node (lf 108203214782563847118798918) (lf 137999447867406) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422773267) (lf 3277145) (lf 972885282389688388) (lf 3422773267)) (node (lf 11363716797751741415444) (lf 125353252077668) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 132506252353681) (lf 1080976068271833164) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 124809335046180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 981886983751221386) (lf 3408255) (lf 999906882033008708) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 8855364991469339918380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106603545) (lf 8855473096552094679118) (lf 48934106603545) (lf 48934106603545)) (node (lf 111830139851395718072385586) (lf 972865489838211084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15503532199) (lf 98964502642695) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 918833288083767348) (lf 127008023044291) (lf 127008023044291)) (node (lf 69825364418639) (lf 9298194958719975735382) (lf 69825364418639) (lf 69825364418639)) (node (lf 16980484317) (lf 990874391325884436) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8560117993903508357140) (lf 1204357)) (node (lf 12416524453) (lf 963882479503720524) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 98964502904884) (lf 14564270279) (lf 14564270279)) (node (lf 123710025212065) (lf 1035947769519194202) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13624369291) (lf 3440955) (lf 972880883940524058) (lf 13624369291)) (node (lf 16040583335) (lf 1026938371710943318) (lf 16040583335) (lf 16040583335)) (node (lf 122609573945543) (lf 8855401027962940342330) (lf 122609573945543) (lf 122609573945543)) (node (lf 66528037642341) (lf 137999447932950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 3506533) (lf 846777896021721124) (lf 810731505810817156)) (node (lf 12416606375) (lf 138547525812344) (lf 12416606375) (lf 12416606375)) (node (lf 48933972369477) (lf 8486529206778466173004) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980484269) (lf 127558584074344) (lf 16980484269) (lf 16980484269))) (node (node (lf 1288081174635429902) (lf 981879282806915077) (lf 999920076709412932) (lf 1288081174635429902)) (node (lf 4765294659) (lf 963864886713696300) (lf 4765294659) (lf 4765294659)) (node (lf 1794139) (lf 1080983764853276756) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 990899679556829196) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1155205) (lf 3195157) (lf 999920073488187412) (lf 1155205)) (node (lf 1400995) (lf 963883578881130574) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 1008905280631341108) (lf 13893214411) (lf 13893214411)) (node (lf 8302034753247350751392) (lf 1035953266674679908) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1171471) (lf 3342661) (lf 1044925284241702948) (lf 1171471)) (node (lf 11879686289) (lf 1035947767908483077) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1008908579568877626) (lf 1712209) (lf 1712209)) (node (lf 1049465172316979368) (lf 124809334964250) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410069) (lf 3457393) (lf 855787295105073200) (lf 3825410069)) (node (lf 1107989974287270038) (lf 810742499382820908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215151126) (lf 981897974504915022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 1022439175700070488) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 94566926499884) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 8855473077860397006892) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956933029675210) (lf 126451891093588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 720660612304289806) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335889) (lf 3359011) (lf 8191093041535610290198) (lf 335889)) (node (lf 97318390292621) (lf 113257751363591) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 7896125300132025040954) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 134705812644037) (lf 131949852033136) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805715087) (lf 3342673) (lf 107764757299268) (lf 10805715087)) (node (lf 12148170899) (lf 123154228772960) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 927853679062138956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056429) (lf 118757994029144) (lf 2056429) (lf 2056429))) (node (node (lf 745499) (lf 3539321) (lf 120958897029176) (lf 745499)) (node (lf 11585104751532957909018) (lf 8265060173910305767468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122609976533143) (lf 8265123242996786741326) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506789224625) (lf 720658413146783756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125906229502117) (lf 1026919680013271092) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 8486340042399976734772) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825498701915) (lf 8412724221582542372950) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007675) (lf 120958896685070) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646737) (lf 3522861) (lf 8560289131788860375062) (lf 1646737)) (node (lf 8707709976289488486540) (lf 126452763508820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 927843785873408058) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214782563297027211302) (lf 138003474399246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161191059) (lf 3391835) (lf 936857584882286662) (lf 14161191059)) (node (lf 103916265447589) (lf 126451891093509) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966672) (lf 8043744298613848326220) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584194637) (lf 138003474595878) (lf 7584194637) (lf 7584194637))) (node (node (lf 19059130388) (lf 3539327) (lf 120960239239248) (lf 19059130388)) (node (lf 139100905971885) (lf 963864884029325356) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287332377) (lf 1080977168320561230) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007251) (lf 846766899294666764) (lf 2007251) (lf 2007251))) (node (node (lf 1892519) (lf 102263507550266) (lf 1892519) (lf 1892519)) (node (lf 8486466154191170060422) (lf 8043708256622689763380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 105785658228184424664186958) (lf 1080981566769725526) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14093884496544902529118) (lf 103364831641620) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 999902481302142996) (lf 1597575)) (node (lf 15637881001) (lf 1035940073541779532) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 8855401024664405458996) (lf 15638012101) (lf 15638012101)) (node (lf 15101321425) (lf 119855224127578) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217674763) (lf 3350935) (lf 990896381961420826) (lf 42334217674763)) (node (lf 1071961176731369638) (lf 1035945571099918422) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439695047) (lf 8265123232001670463546) (lf 122609439695047) (lf 122609439695047)) (node (lf 108807751488355205487591464) (lf 1022425977131155478) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838675991) (lf 3424615) (lf 6789194543922755797030) (lf 5838675991)) (node (lf 16577454265) (lf 138547391611004) (lf 16577454265) (lf 16577454265)) (node (lf 12544182333624451366932) (lf 1026932873683042380) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7584211047) (lf 1130525565012131902) (lf 7584211047) (lf 7584211047))) (node (node (lf 123156108083344) (lf 1026915281966759980) (lf 8560262136579375169606) (lf 123156108083344)) (node (lf 13356277955) (lf 8855419034664868462636) (lf 13356277955) (lf 13356277955)) (node (lf 12765696388194831515674) (lf 1026943867054456916) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389566517) (lf 990906276626694156) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1105927) (lf 3211543) (lf 990876590483390486) (lf 1105927)) (node (lf 12550758539) (lf 981897974504865799) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1026919679140855860) (lf 13893198019) (lf 13893198019)) (node (lf 811075) (lf 9298240002412830916708) (lf 811075) (lf 811075))) (node (node (lf 9731956875) (lf 3260743) (lf 103365905481776) (lf 9731956875)) (node (lf 132503030833297) (lf 1080983766396960858) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523155985) (lf 9298185936127558189114) (lf 44535523155985) (lf 44535523155985)) (node (lf 893027) (lf 124805576917028) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 3391859) (lf 972880885416919088) (lf 10805780631)) (node (lf 1515577) (lf 7896044227642150830124) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1080977167783460942) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510795824) (lf 127558584336488) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 55528894341157) (lf 837768495663366196) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1080958476622889004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956382669815962) (lf 1135039055815114836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 103364831592462) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598057) (lf 3260709) (lf 8191183113528157863958) (lf 598057)) (node (lf 103915728511141) (lf 1135020364117164039) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 8486421110491804434490) (lf 114912724082829) (lf 114912724082829)) (node (lf 134705543946405) (lf 1022424876948422668) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879456909) (lf 3473749) (lf 122058408460382) (lf 11879456909)) (node (lf 12550824099) (lf 123154363039840) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 927853681478058060) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056431) (lf 15235514528) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 3391869) (lf 990910677626060856) (lf 3959644171)) (node (lf 105016045559963) (lf 918828890037256236) (lf 105016045559963) (lf 105016045559963)) (node (lf 8191327264458147414166) (lf 9298140911126400680014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958547) (lf 990876589812301836) (lf 958547) (lf 958547))) (node (node (lf 8412526040113556504708) (lf 1080962875541815348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 837768495193604148) (lf 56630687948871) (lf 56630687948871)) (node (lf 69825498701903) (lf 1008923972731666518) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072701) (lf 990899679691046926) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7379454317793767374980) (lf 3227955) (lf 855771900465889306) (lf 7379454317793767374980)) (node (lf 12819243179) (lf 8053751815) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898083468) (lf 981886979388637242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608413863) (lf 1022408384810631188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3539291) (lf 972891879459455056) (lf 12013756563)) (node (lf 134702591025317) (lf 1135033558861054054) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 8855401037858544992332) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 138001327194160) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127759) (lf 810742499852582956) (lf 990899682912272446) (lf 1812127759)) (node (lf 138551150149804) (lf 1035922479140995116) (lf 138551150149804) (lf 138551150149804)) (node (lf 66526963769369) (lf 113258154360910) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023635) (lf 990888684440387596) (lf 2023635) (lf 2023635))) (node (node (lf 3825541159) (lf 1035930175722176517) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 8855364995867386429492) (lf 4899528773) (lf 4899528773)) (node (lf 122610245099727) (lf 8486511200076538052698) (lf 122610245099727) (lf 122610245099727)) (node (lf 115457101795695841518534718) (lf 1044923084413141012) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p39942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc6008c2d2393472461052db8c8a1cc41f887bd0d0d4b6621b929ea5af1f9496ac79d18254b4e94987e6a5534aa43db8c4ea587084c10786629253206c49486d0a56302947c948fd902e23f2902c96111ed205640a81af13c6083c0ec92c3189a1bd49028313252a1c843e987e712ba206c4b592b125a317b4616844124e94b3e22392c8a59b025c0b192c9888a00b2961c815062606bc4f1820f03b2481494a823313ce0dd496492c318014b2e21e843900594b263ee8443087e00b417092c787160d9a961c9e3102a06bc107831303b2481494a83750f4e1c4c3ee87f509020b6496152c58fee13de27b88f6a58708cc3ee836706da0a0c2d6809704ee118c22492c1805205a21d4c0970752040401652bf813609d295ec2e100594aee156873ca5734a3c4b852b78ece1fda95ac6470c9200b2959cc130e2a31343ce87e2a5631fdc3db92a8a55f1ee42f787f6a55b24e446452ab8df212f421480a508ad205640a92a983ee3112953c95f12c224ca952c7d311561fe2951c8a107254a868de8930a53f1c64924529d885a1f4c4b7881311ee25ac40d895d0fc21d7c2cc529b8e424a5e3e987f8923f0ab439f48158f6e18f439087d303c60e1c3fc896b12e2206c40a895d123e19c4344868b187e190c94d929718994a6e37a87e6a533190c94bc7a70e1e198a94ac6430e264922949d27112d54a4639a8c00a40b07b4902528f92a2247a946c3df0ced4a2e490893911cd4a2625b873ea50f1f542cc875f0fc94a0627f8534a4fb1bd493dc7d10fc149e62fd8c36a4ef1b7436992808fef1f4c3fb52058e3a1b7c36e81e30e661cbc6228c49189e18f43db927724f630843e0927d06524814616850b0f1e4a1c93c8c4ca50f1e443db87d30e3a1bd43fb9221a44225aa93cc7a7187e1a2c93c8670a4f749dc3998c45189e1edc3e9863d0e6a300438e81e307be49ea93ccc4f0e6631143db927724f149f693b8733188a313c3db87d30c7a1cbc624873518021c740f1927d240a30b428585f9186e130c3fb896b12e2206c40a8907123e19dc1ea85630ad21842902d205250b14046095205a4ee1ccc6228c4f0f6e1f4c38e9205189e49dc39a8c0108621f4c2cc52818f4e198a93fc96b12da230a902d20511ed49f693b8733188a313c14b871d03c649fc616927d09fa1e3419b92810aca4a0e0a7834ea4f31f4c38e9278a5031cd4600843124ee1ccc6228c4f0f6e1f4c31e871d03c60f5433b891d102623dc2cc527d8f6e1f4c31e927ca4ff1edc3e9863d0e3a142c93ec56707aa49ee33b9279923e20544b887f6a4ef313c39a92758bea3002939c8f524e325b44ae4823925e208a937c2dd0f1e03f419b526d873e0fd2189c03b041e06bc0ee430986121de4189526b81c6069a056c03704ca02b2934c50b0b71499e07b80f50f1d49961698366a4c71f0409652618e5e02d4056870b24bf023c11d86eea4bb0b4419b411380720b4416e811283471efc0d1453d8a7a15143c750f78806103487b525b8072051c03f5259835e076c0ec92578f560c3292ac1af03b5494e18683090f56086435b524f809e0e9421b83f2a1eb493c87a84072209494676784011da5127e24f83a507e5493e207840b21d949368d7924b07f20fdc24b839f08e9492e209841508e946be24f91aea4931f7411986eea48f1cc4922c4370ddd48ce1179232a4870134108807ea48303cc089523f82ce05a41b2923d8b661bba91dc0f3028e044a91cc22f0e32155621d86ee8a9f15542a7878ea46f052c0ce52358ea613ea919c733054148c6027841900fd48be13282c0a45b489c057871904e548ae1af8166a45303740ce5227806e02b242dc95b10b548960a581a49173256445c522389ce01fa910c81b243f25743f4521d8b3616743af921b8d821fa290cc35b242f1db42cf5215846609e4139836d0116037c05748c7837e231a909c42300fd48464a08951112d483e0788118a3d31f6c2fd91e8a41b1f4c1c491f323be1ffa463c3bb0f42029431d86531226205443888c7049e1b3c22c520b8e6a12d2904c96d1125481e4b68906a40b1fdc27bc81312dd13c6278807709ed480e25d842908ad48068d885be849f1c1412751d98c761e8c37f91d8a3ff0b4c18846618c8619828fec7c10f1d47ee3ed843b0b7947e63e9872908621fdc3b38598a3ef1f6c8e451f58fb21c5421d87f50eee16f28f9c7d3071205548f8c22706b1400e0879002915725dc1c98819903222aa8f7c2d90f1d47b68de8906a3d71f6c28585ff23d311042db51e78fb6142c2ff84410b7d47963ee82d906cd478e3e991e2a3bb1f4c8ee51e38ff61ff43ae86bd0fc547461ab876123a147863e9815523bb477440d895d0fca1d743b087fb06ae477e4b7889592c222528eec7d3112625ac1ab87690ff5093e052824ea3b70b6411c8366a3b306fc32951d786820e428eac6091011474e1dd916ca3a30d6436187e2a39f0e1c3fd51cd883e1ae28e5c7d311ea23dc40d881312ba25bc3f086bd0fed4726220850b0b7d471e3c987010fc547163cc83410f99470e3ea85010b3147063ea816106b146fe45091bd92da25aa8ddc7030fcd46e60528f66a36f16f43c6836ca36b02940bc51b38b7a46c628885130059068e322873303ee1a1a0d0c1a100e6068a8d7c3a507f51ace039807905811ac6358807d0d65) (ReplayFast.packedGroup 6 0x1b5c4f1916d07a20f4c288841b0b6e45dc26384bd24f1027e627859117b61bc436a86d3189a4a344b28939122a232404f8b350e261c3438c8c3f18922fbc31d879b0e424bc46108c1307764bac32786cf0d121a2c2298c45097a1ef460083f10d051fe64b588930a071f4c3fc876906a9027e627859117b6089c946896312a223744b289391192245437889e513c2304c3ce92eb0d8e1b1439087250e523124385870717de30fc1dd84530c9e194c22c80d1081e081c0dc809f0d3e248c49389491206234c412881109aa01842bb851d0a06141400952eb92ba25b44498c4f0b222f6c3e992eb0ed20e241aa52eb92d6313c2c88bdb0fa64baa978c95d12da25ac627859117b61f4c3dc92eb870a1fe2974c38923b94b5e3eb815506b14b4e904895ca58f1cf4154829ea57b257490bc96d112623d4484c7d70706058448483570d9e485a946c7d70de21f9a901c7d702c217642ce51cf81ce13ec48fc07d058124261c191c090374ad437748138df2247a401c9611211197631e928c8b23164447b881312de23d440d895d2406313432e838723c516463e9865d10064c243638591185a16643b391ce8b23200c98487291802480c62685910cba17fc61083872391200e40186f1240631343e992d2a5531edc39287f6a49307dc15051f981b20312401d203189a08e43ee880323f2190c322878b187e31141b7879b0df60e0497251f98fa6200c9548c2d0cba1f7411c92490b321d9c3af9203189a279c4f187e512ba206c4b591f926121fec600871d07021bbc1b7843f08860b7c95e52a9a406313411c87d30fba4aa4984896b1036257496b52b78dca1e242de52a98e3a1ca4377844118014a461ef866e9007200c0a89203189a08e43e985910cba1f744f389e3262630b42d9816502c617e495a8c210dde1ee43978c490dea4b4c980480382a2480c62682390b2219743ee89e713c64a1461685b302ca058c95a86ef0e5e200a942c90b256d4926213843125221bba901c38724063124924871726462cd2924c65d0fa6480c624872125e225ac40d890712de204c47b9249263e08e43ee87f50ef24b1a924d285185a170c2e28c3725d62fba901c387263e08e43e9865d0e121cbc9018b3505724ba492488f7102625bc3fd92a907160a7a924c2390fa6164432e87dd260e4a149248c2d0f16169c1b652e98e5e1c2411c87d30b2219743ee87f525d21dd43bc896f0dde0db4409842702a216cc47b859d18594c1e2c8865d0b4a4c1a901c7d30cba4ba43978709263e08e432e87dd12d625bc40d8813118623dc4008c3703424c847638c2d24061bba98fc375166a0e1c991931f18914c8e3e98721055a22ac978531f90020e1c0d0838b263d4c860ab8815256d480e220843b18022fbc38280a524054c7e3f990e6a63b1acc10d834ea63702941dd8458a633155c19e5279a4f2300298bc0a51f154c5626d84aea627164432e859d0b3610c42838c010bfa3082988c43708e94c3e20f807ea60f30b4942d285260d46de3ee91b306da46dc16f82e1259d4c363848808a617208c03051b38fba1bb411e823f2365223e4a4888ea6131f4c978530782ae166a982c67f0d6d4c0e40d886ca43f1c8490f5287a50e1fda980c7210fed4bfe49586d0a5a31c34964c44125b947263e887b90ff51f863ee878d05be0b8496485be8b234b448e4862f0b2219743f090e8a5f7144401651c98b2219748c287e1870e313a2c8c59106be4b4432e87e10c5e437a3f0c59106be19748bd45918702313c2c88c2d25f63134968865d0fba1f4c97f85c118262fbc3ce87010fc2257440d896b25c21fec60087b923914bfe3e98591185a4bec626865d0fba16ec220843b18022fbc970870125a54bf6409895ea5f74b4432e87dd13c6170c2dd85b90db2111c21d877717de1fd41ba8b35016602947d252f9897a1cfa2c8c1570b214a1e3ea896b12de206c409895d11ee4a1c36087e6a5ef1c34274847aa5eb08e4377521f8faa242c95b88f50fee206c3ae921ea5e725b447a45918cba1644626890b0faa313c95b88f51036257497886bd0fcd4ade3ea859d0b361b1c95b45918faa4b4432e8801189e3124390859125e319741c387fca5a3197496888070cba06843f9910aa5df1f4c3fe52ed80ee01ec0cf52eb898e183a974cc4f070e4b843fd92df18021ee46228c2125cf0fc40d152e18e521ff290ec72d2491242e3e8896b12de206c409895d11ee487240bc8171215476e3ee91daa5a3068486f5221816e065a40ac7d50b2325bc40988f7250a166a2c6c58d00f616423f4c7c10acd197611c8c4f0bea300439a92d124421f7416c836f0bea30042f98c210fa6174c4f389e30bda178c6168c3702ca058c28585b7256a170c60986ef189a1e7437887e912be204c499865d095612dc2708c490e42205414f82a90e7d19764f189e7256a1f741f5802d0cba47f22b2c5ed1859157e2b2877f0abd4b7639686eea443488496e5275888610fc01652218be6308493a83810ba61f744f389e30bda178c6168c37088205940b1850b18264ad42db85c30b8231345f7879d0e0248849708c4525cb1f4c3f092e3a5264b7a32ec7ad0e0e1974624881503694b861f887bd0d0e0a5425a52df8fa61edc39287f8a4431f4c398872d188a31243db9221253519de31e8676a5bb1f742e985f50bda)) (q (ReplayFast.packedGroup 6 0x29a091c043024504460188110817b010405e41e7808a079a0f2c04503c90f0e01a83c2838b00cc0e241e9808a07a21f1c04707c50f9602383e487c3011c1f043e7808e0f9a3fdc7d30ff519c631e867090df2584437484992c22122462c9611189236e4b088da92232584488482592da20920d6c96d035924364b6891a90a725b442948b5925e22d2432c92f10c9217e497885e91ab24bc49248bf925e235245ec92f117d0b3e4a482ce8027252400948ad929222f2445c8ad111521de456887690a322b442848e9921a23a2470c90d11c1232e48688ca90ab243442a484f921a213a482c93925fd240e49c8936873b25441ce490192a2253a442c951110923764a888dc91e72544489489f913e241245bc89f116d235e44f88f29183227c46b48b3913e2302457c903124d21f6481887c90cf240c433486192062182116c95b045920364ad880c90ff256c459480b92b2202a435c9591201218e4ac88628edf251c3b74857928a1dba413c9430edd209649e876e8da324b4368439d915e0e72167c87f059d08b6435822c835b215c0d64061904e018240fc82500c1207640f8060901f20740304013901e004a406c80d00254de61dd86fd0f42116404d8279036e194a47bc5ed071205841ab876d0fa60d6436787690d921ffc4b7896111ee1682970c7d325c10d563eb835486bb1f5c1ae43578fae0d5a1adc7d706b51f9e3e887e6a38f1f448e347ff8fa61ffa2cec7d50b3916863ea85a08b331f542cc459b8faa166a2cfc7d50b3d194631d86508ca718ec32948c78e0a231a9b3c04f26cd4d960249364a3f301248fc53378c8a4cda817c4db205d4d3e385934e93c3013c4f05219845e4862931c04b24c502b606f80aca587190c961526d809e49b2957c729255d49a63ed9268a4cb1f7493251af809e46ba24fc04f093d49561079254a47700e491d5241807249021fbc04f07ed0fee02783fa87eb013c1fa43f3809e0fca1fcc04f07f1076e01d81da8b771f6c2dd45b98fb616e21b7c7dd06dd16fe3ed85be8b6f1f6c2db45bd8fb616f28fac5c523e902ce01b80b2815f00dc05741b58c9206d21d5c6470755046601c8118822b00e408a46878c8a1a1a907c039241d04b6025812c818b012406240b1806e02c205ac0370169045e01c8116823700e408d46638c86198a333c6430ccd1a1632286848d07191434141d9807607620f0c03b03c1077601d81dc83bf00ec0ef43cd807a0f321e5c03d07950f4601e83d0879f00f41e743d3807a0f4a1b3c7dd06cd0da63ee836886d71f741b5436d8fba0db2332c6430cc919a632186688feb1f643fa536980924da29aec7d126b94cfe386933ea56f1f6c95b480b9016004a9bbc0930ddd4dd62d3816aa6e70fdc32383a70f1d4dc6373823f047a1e3c9b7c50d0a1e00b29b6c029004211229b5c7250ce14da606d849526c94d9e1d283f4a6cb024c062427d84fe09f419a536384720e2c151536180920134150535f8bea17cc6a94e058bc617b4702535d8faa1f4c710535b8c921b9c0ee8274a06705340d3502f8e5a10dc2584fada0663eb4242902ea6b30eec9815357a10e41440bf8fc6a6ab006400d8168a60740a485081731f2d257e8de890e9007200c4af47e38fa21f8a449d30311254d4e3cd86fb24f54d464438873927221ca9a7c037007a13a423f534d8862470a9a5c1731d514d2639684e1096549c68df83908fcb1f443f2425584aa1bba3fcc5070bca166a3f1c7e324e21fe2466c93911994d1e1c392e4a68b17943fb50e3807a438a9a1cf6702e641f229fc53f0f1d0ba616282e8a6830ba448ac9151272221a99fc03700760ae41178274a42348443b74ef983f63be299ec28105120dba99dc2b906fd4ce6397823907160a9a99bc72b0d094cd690488a0a66724e448a53318e4a19ba410c94910420182997c4d525d74bac030530980c24c240e0532d8f361bec31d830f036e19443f1932b922625444b14e979dca3aac737855702fe3a5a41ec95910794c960a59324927f258449f876e906f256c41b488f911e21ea994c4ef00fd4c9e025804d067925064a889410edd220e4b0888291db2524476482d92b220b2945c7bb0a6a4a2c33748d191a220a64ad8828a64b038c03f53238096013419c532181ca01fa98fc3ad0a394c4e55a8ab300fd4c2642d881ea60f18b40d352f18b0e208e030882311dd4bae410894911a54ace3ee837c90bb252442e529d95de2bc403f528d81b601fa93cd1bf071d486e0a7807e82db1f6c3ee816b82da00840b552198572481e39782a2966b470c3ce921a93cb0d6444e85a093c3142c1d383f292d70cf419a80f9028204b2495c2030381248e95b85bd0dde144c2888235046200b2490c2e105be4b2a44ec89d115a23fa47ad20711e923961138229038123264a888e48ffb1f5c0ad92188b2322b444e45659272248204fcc4f0b222f6c04f8c2d0aca31243868709166a3134113928d12ba25b4449838923811b5e36c86d30ff9159662786d7013e15923fec4ab0c62157a36bcc4f0e4216445ed87d30dae0e143fe46d7989e1f4c378896b12da257436b92b317dd1b5e4b989391256313c390809f185a16445ed87d30de210b494e8c4d0e1e1c5c61f8b350c76089c368409f813e1c24624870f0e2a1fc43f786d69023142c61046d7987e2fbc60983bb0db2) (q (ReplayFast.packedGroup 6 0x502aa83c7bf0e6607dc3425505872a1cf448188a6aa071b64376827288db1c5c3d487f48677117c23686ee86670cec3c08332aa0304e40758531024553fe2c784d907e553f607f878ea9f70b443c743078432009c933830729f319640ee54f78cb61aeaa7ad4e1208d53ce2a5812ca9e303cc08a4319864a0c643c7432986521e3aa77c65b079d53b604580aea9d702540b454e983ce539e4318858a9cb20d443181e6a9c720f409154e1831a3f02a6fc2dd0059537604180bca9b7195c1e748439086536643381e8a9af022406a80c48a0746f49048502a9ab228c4508895237a140aa69c78b0efa0ce2a68c7d70ed6241444c89730a051dae3b2876b299f4a5ca66d1df06a9532e04680e1015d532610a81dca98f085c0ed530f807a4c3aa62d30b00c221044598123001e0f82a61c089244d530646d894ca97f24043e554bd8f421e8c3ca8c12a9771e543d887cb12a6252c99991bd0c9e52e635e9296a96f1f543e98e1ea96b4cac32754b38ed20d52a58c0cb2185134e0668fbc899b07f40f44059899a016426954af8352079aa56cee71d8219b476754ab903e52a645786a0a94f01d4039834ea94b528c62787a51b89528e3cb8799182d52869b78560a76f1e7c9db549f8f6e4b7c95c892e8243104c090549d8f6e4b7c9c7949b920225c2a4cc1a90381525e3f587a7292b0f3c23a54938f364b92a48c6fb0e062e32a47c03d006e11e2a46c3d50a75522e9499402a9131f7416c91fca90f4d0c7fb54858292046aa41c77906d95206052817ca8bf0b64a2f547f870e4b82170c2e106d951f694987e4a8f7037405a54798e6207d434354778e621bbaa3ac08b02d151ce0db824ea8e302440b4546f910a0baaa36c10f05d551ae0878c1ea8d31e4c3f254678f3a4e0aa32c56b0c19518e37e9424a8c30b141ab545f871608e41b7545d885a1162a2dc10f0a4951669798846a8af1ec43fd545583ee0cf2a29c38723c5514606884d711a32344053544f8e021f9aa26c0f90259512e3b386c70b31478e4ba896723c551260db83ad0cd150fe47f88fd0b2225d4a1f544780e60452a22c1b70ca125b6169896ca8871cc43de83f10d0551060df87a30ca150fe1c492ef287b1fec364876906b950ee3ce87e4a42b1a3490a54398f662502a1bc6c324f550d61178276a86708bc15154318f561e3aa17c22f0ddd50b60b0835aa80b1c04a02542b8df61c0c5d7542982ae509e280859aa84b0eec329542383ae0c424b6c1d712d950861b0878ea83f13dc2ce541da4ea1bba9c2c7ab2709506e93d9419a5261feaa0bc7bd0f1d505626c8437279b1cc49e654138f561982a08c1570b35503e044802ca81b1e7c3ce8c10a8171e7c93d45378ada14daa04c56d0a39501e0eb8662a80b1c0c5ae490b92161feaa01c79f0fc950063c9879d1b794ffe03a8079033d4ff63448662903705940b1836510354fee03b83cca7f302dc0c953f78a6246829fac07309f54fce0aa8356a7e30b4c18653efa1be43a484493ed86be05aa136c26d0ddd4e7e27f939ea7d7075c3898668a7d31c441e753e786e61fd29f2c7350ddd4f8e27f851ca7c31ee42b593df8ff647b430653dd84660d9a9edc2d30f1d200e3ce856b0fca200c30652eba5d613423fcc7f9070e4f6647e89750ff54f263d8879327914f5e1199264a7ab023491353d38aba189425553bf8a024efa930c43b24c14f461ea855ca79f259c4278178a79b0fc425553cb87460f2a9e4d1cb0b321b0436393c7a4f64a4c3fb53bf8f3a25648e5859912de4efa9e2d1df0ff54f0e45688d2a78346f42cc93bf8d8e1fda9dec68907aa1a0a9ddc5690f914ee6949927a836706cc0ec53b7821e149493d93b591c2259a9d9c39f07e54ec693d92d306ad4ebe3ca85070ada48ba9d6c6870d06084c35d53ab847602fc15151f780f6142c8fb83e90b1215742af93a981f2498a9d3d2050b314e963ce933ca74702947b953a1877a22dc030539f8ada14d29cec9430f924e6e486894aa733240434487c8a72f1c441e48660a72b0cfc185537d8e1e4df2917c3bb245d4e4e97e894ca723053c2ca538f8f2a1a343e5538d843e1ae29c5c23906cd4e2634693878dfa4852917d22f23754e160eb830aa7071c0c93d4959a40a4bf44ac538182464dfe41e880ea6fb1e9c330537b812247e29b5c09101894d6e26c8437095523d647a860ca67b1c0493d5273a4e61f92998d27324f54cb622085c30b6d4c969698358a5ff03940cf52918a0e4a2e2168598a4c317042db5259842a0782926c4310b3148be28e88dd11f148b63cb85750f9148ae2fc850b0b6d48561dd864ea403087435c44ad8dc212b2090c39f07ed047e08f812123e3202c40751d18ada1f228ddc42d23852cd63e8932c92471f6c49149e58fae27924b6c7dd242925ae321935a92c318f494547fd885a1ff24add32712d525663e88b3492a300dc930494f8fb648024a4c03b24b1251e01b922c928b1f448e849438f764a4236bc5fd0dad24f6027924c927318f49b549378fba4cf2497c63d266124b610d93248ff31f4c3fc48e580662392495c7d723e1249e019892a924b1f448dd491b811648aa489c0df245d19d631e86748ce718f433943598fae0d62327c63b0c9d19be31e866e838700cc0e141c1806607021dfc035077d0ef601a83bc878300d41e040a7805e) (ReplayFast.packedGroup 6 0x2472b29c091256958e62e487f4a4d758e4935830caca31ce4769564faa1a3a52b26ce7d02723b6277cc6911b553ba67748ef91de5592e3aa86b0ac9300ec01b8278ac8f190c32494c8ac8b0454186563f8f8e3b9aa8cc6430c8a37cca8c8de4aa1b04f4a86526bac7e051493582768c731c5c3ba86392c821fd2b21c145034d5906a918ec6ac7f18bc0a280dd034d54863159520ac7b190c32396349dd3081c1008ee8a61306a4984563b828e53c2b1cc14b0c5e069c07180dd04ed58de0108114ac6b11bc1e8562d863650cab0ac01900c602ba73fc6dd0dca12ac73f8e8ea97b1df43c4855d0dba1b942558e7d1da63b3c76c9615297a3b8a738c045008239c2748d4d705413a0676c8ee30c163b4a73fc6451d223a247408e7f0e723a1c241866d1add582603d807d069d18e631c961a9bc3190c3228de11bda1a5c6f55543870a25ae37995428c7318e41bb8717029625ac0ce54bd890614b469a4639ac12586c31986389e3304fc0ce496b80d625aa742ce850a363c6279bcd9902b6322231cd62d2c3658241ba83770dca1e243f988010c4616dc79a86450c861ac431c8f3e987f051408d46398c7219143e39635187e52f479b8cc5188a394470982c502b6043c1c294b786ae05dc427889a9e6f52dc3458e191892332c72b8501058a0e143db89411e6d30fea5b86390c86191465e8e37187e382c72282c502b61e9428083850f6e48441ab56358c8619146de96339b5e1a2c6db563199e233b43468ceaa78714b49e1562f81e60462b16c7f31e0958ae20d9612ac53190c322821f0d6e01ec1a755fd8c861924afe5627a4122202b12c021015d588e45a8840ac43011c0218e9eac3f3cd43e38f04ac3b109435b561b8fe63b7ab0cc35b0d9e167ab0bc6430c9208640ee56159d9a146c76c56138c86191c1e748af915e207ab08c89506a958263f99608ac1f119420d83ccac1b084c19a560b82aa329ab04c1a11dbd4c8e3be878b264557ee01c95faac0f051c08d422183da0882b02c96f112a0d5ab01c6430c8e580620e83ceaa430384a9055ff8be617d46a455fd842e077279bc97125bd0b267948f370a623a92084c10905920baaafdc0f301164ad24b5c07501c603744b555f991fe16441ab55f782aa5182afac7a70fe94cd699a8392abe71c843d89296a80f1eaca03530588324c12411c8230b014f0e206860b09060f849e184ceabe31b4c36d82a2abdf100c1cb851b07ca160c45e88eeabdb1c4c33055eb828657a62a595e7882e164a982c213260957961cf83ceabc722d447755e1888212c2931c12d0ab7154c2ad878e8653498c19455df835e0762aeec0df244d576e16c87bf066d576616f823d06cd575e33482190cc1575638883c70cd1574e38c8278aaa71e54aa947519f92414c0c590e88e931d443a486eea5f71bb411e92fb0b6d57462c69108ab9f10ec2e085ba8fc31e343f055cd8dda08f411f894eab97052c1a755c992ba571e8de947f8bea51faae2c5f50fed570e21b84db2799570621d85b6ab7f085c0f055bd929646f4addc38728ad56e63469394928718f44a155b783163efaadac13f025956ce3f99106ab634bf4a8452a7a7064a9c95d539d8e4618f4348939c8fc316fc22387e0ab5f142c2ae55ad8396557aad5c3f10f7a15729a2c7b9268956a61c39296ab4f1a5c3e455a591fa25d4ad1c38725dd56860fa802ca48f191492351ef8fba47baacfc97112021f22aced1bd2551566e2c88977252d56662fc9268ab2f110425555558dfe0d040df9554ab2b1a2c38f92baab2717e4930559185a2563e3e0833690f30acc4148878ab1b55443e4558b85ae499c18855898bb21832ac3d2972b0b1b241aa4519910a24044a082eb0a321f32ac1c7cb2b03240449a557f855a092aabec34105d155ee3de8682aaf30e048f252bb8df24aeaabbc7c70a39209e4828826aaeb4ccc47d557388b255c64658916aadf107c1e9556d8e420e14a68556b87be4abc2f78973119a122aab4c7210dee131c39d5567844e0d52ab2c68905521cf2aa1c7210f621a5caa19296a6231364988539592e625c499989010ca21f2c0db9394928b05544a2556382a24772aa4d54912e555862fc855ca54b0e1c952555f85a647fc18581470229557637a87e6aab7075c3898272aab3244449954bfa97e25c2aabc6972aab1944aa887caaaa71a5c327555192222532a22d3332889553e8de9296aa9b09ec13b81cb046a00b2aa5c68b0c9d5526481873caa8f047419b5545a5421fdaa03c713280d550e950873aa9ff53fc1e54127804e008409394a0aa830fdc1f9924f28ed54fe07e80fb0f1d54f604480d5244e02bca6b953b886e1cd4a8d55398e660a7aa9bc0d7033954d6a88880ea9e7050ca7955338a3603ac088447f88fe1b6423b553188e6118c377552f85be08f41b6552d828a0452434c66d03ce0f9c4598868a48b0f3c1e58711248954ae01780d1101d54a633d854907ed549e36d86ed08f506f60de83c0aa4b1eac33444b38a360e5c1de44ad895a12caa91c62f034141b6023804320d921f640f887d0565548623584fa801b00340f2551f8da61b8423d551daa3a15d42b88b76aa3b2e0c2b58b92aa371c64a1755198d1637b2a8bc60903415456904951391420e42a88c86303c9543e03e807509f154360788114aa17101441055098dea)))) (q (q (ReplayFast.packedGroup 6 0x57ba02dc12520b606f4897820d228a0d0c20c913b084a44fc298841f22720e5c03b8205222207fc890805f00b603a40108efd1dfe0c1c1968123226e21040c588bd1f9a0f8424080c4868706f4897820d228a081488881ff2242049482d8efd1dfe0d0c079830721220cb40c09136868706f4897820d228a081488881f9004e00a477e8eff201653bc89c969703ba53e4325834305ba588cb5e878f0f82578ab5ec1bd225e07fc890812520b63bf477f877f020249bc84882952d6b05fc7e65623837a44bc01382dd041a4514092905b00be008400d801700523bf477f913f2bde44ecb59936f0f82153c2b055ef8a360e5ca80962307810d0e01481bd225e0814888820d228a53bc89c900b03fe4484092905b00b619ac33f913b2d6a44fc1808531068657bab5ad697037a44bc1069145040a444401381f903ba19540ec801b045e09dc85f96b1829a2342b4bc029037a44bc1029111041a4514a779139201607fc890812520b60b8c16b830d24a61dc43bb87a90cfe040c89d8301227e578c2b391410c4e0c92af1c5932b17053485f46798cf21cbc35c48b58cb61ada180c39700be016c18095330a36192c41c88b507810c06298805f00b654cc28d8835107220ec45c88b511ae0c042c0465fabc61602192c5a70b9506f6010801b002e009c0148efd1dfe0c9488881fb040e44848a28323037a19fcb59936f260a50c432f814f2d2d197e77f8efd064a44440fd912106460b740108027002e006c0148207228a06f433f96b326de1e3c982865722721e9c32580e9024a416c02d85290cbe048a0ded13b064a44440fd91210646081c8a282dd024a416c02f805b03f203a4010801b002e009c0148efd1dfe06f40a784252d5614a49b781230f1e2104a6d88bd22720e5c1f2866b0d6e50c4b4b41bda27606f489f430180be07e41cb83e107ca0ef433584bb0d6e108c89e41bd81d2049482d805b0a62048c41f887f106e0c9488881fb22420c6c89b8323040e451416e83012b1644e41cb96b500be016ca99851b0379562e092905b00523bf477f841f079e195cb58878e86030c9488881fb22420c8c1039145024a416c02d80291dfa3bfc171958b0f560c04805953322725ade20f83ce864b049482d805b01d200a419287bf06461f048908201228a5aac89f96b3227614c4091883f106e21fcb5b82e305fa402ca9996b9a9de44e2b5bc05f03f2009c0ee864b0cb644e41cb83c10a365ad6b03900aad6710641fb465fad6e44fa192ceff1dfa0b7419296b30f1e009c0fc82f103ba197c89c864b228a0804890831b226e049482d805f00b603a40109283227e5ad489d96b9024614bc0c59143217e3f3406b96bb894a0312b5cc02703f2077432f91390c96595cb5bd141108a235c41f887f024a416c02f805b2cb2402c081851b0786112c2e785d10b4e18248a1852f0b015ad61cb8531024620fc43f83c10a36596480556b3a28a0804890831b226e049482d96b18202060484855ed83b257b40ee56ad82e63df406e84b388de02ba192c4b306495aae0a796aa89673bf477f8307201600a417182f1069a143c08094ef212244e4259913f2d5710942c944b3824a416c02d80e9005254cc41a883d02465404297913b02fe450c20c96671f990c961928331829642fa192c1f9069d04960fc8efd1dfe04948978321064a448410081fb228a5a9c8884125824a3bf477f81ff040a08348909111228a0cc425953218036005c20d9320ace3112c268c0dd015d12ceb38953e824b07e407884b30612009c07d830d0f56076c12080292d5a4514a779139225e0b8c8058125217e07fc8909305227607e4b55801b002e01fc35d88d101ae039439b8f7d1f9a44f424284d089675ab48a284b303f23bf477f83210f7e4484b5381fb222112ce25991452d5b08041069121064244ba259c2e301e2402c02f805b03f203a40108efd1dfe5ab4a9f87ab09661adab57c0c51f995ab607880fb0ee20c9418656ab80be016c0748021096701dc20c8423084a107c89d913d227e44e428d8111107222d425996a98896113c0578f7cad4f03f4013953f05e253e2b52c51b079644e2a18c2d128615a8e1cf841307955a8620083e0ad3f0c9c197878ead3b54f47e6569b81120354057569981e204b218ac31f062a1e3ab4bc21f069d542e023950aad2b005c00d807ead27005400c807ead23499c08a42f185fe0bc43c7568f8802120c267568d80e601dc2ca568b88de0f2ab44c047072e4e8291ac4230c5648d2b43c21f0d6d5a163988684a4770be491d54ef883e53baaefc20f2bbd5a0e1cb866d07c5020e041844f014d5a060a1944cacff035491348d1806e037403f44d1880e0334227808311a21342b3ec3ff072e0f841de887f117559ee3c9927aacf30e14113850288db0ddc23644a787460f42250c4a1094e1bba146c281051a1bbab3bc3fd00ee22c4259844b015d094612380a6849309243618250aceb106433f9366a9ef107ca7b56738c2e067ab38c659062559be0d49535808a54d20f3c045080a19b440f886703cd59b62a8966b81fa04b2b34c62f0fe6201ab33c4a507e559960fd81a90385598e10f82170cc5598645e930b000a0f82b2fc4f909e65976385847ca427039c909565b806a102498556598602581ab2bc7a90f4e0772b2ac27304f2037c05749119222) (q (ReplayFast.packedGroup 6 0x16c0748021004e3bf477f84e302e601dc7be914109a254f4259844b1f9a44e4020930b103a20e443f83c3022118a61a1900b09c601ec063819d217d160e20a849907e511ce2ab8473082a44f406880cd1efa3f3425294d688cb11948a04343a0b6010c02f914505fe44fc2088055201600c402d80e90c5244ec29890bf068644e42c180c727010d0e17f913f00be4514208900b0686444432695ee8b07017c8a282ff227e104402a900b00b600a441a913d2642106c0a5912f0f8e450431684652d4a13ec1e685830e6e192ca5488f0907f119c0574835804220d441bcf7d0966450241ac05f228a0bfc89f80430822015402d80e929c654aa314d05b004218a403b8415082644f489c96a90cae0bfc89f900b0a36010c02f914508220154018805b004e4c2c40e883910fe54cc1e1c3c305c6192c32681dd22211966304819e8caf3bf477f80d10cb118a617f80210036005c0138629217e20d43e094a08c53416c3148657228642fc41ad1410cff185c0d0465785fe44fc02a80e90a5e048a314c02907e6010c02f914505fe44fc2088055201600c402d80210036005c42088452616235c063807f08e6450c2978629227a12647e680c91efa02bc23591408c53104430590bf0b0a052c3e3912e88e70fcc24b9667227a03347e642ffa17e0bfc8a1861d03410bfe314913b08e6416c021805f228a0bfc89e840f029a0154805803100b63bf477f85330906195c20e9139072e0f8445c867d901e54ac32cc0cd2d3a3df232bc01b002e01fc06b818d1f9918a6239905b029a006c00b841700fe035c7e68629031a450a314c417029a150c30e858e88e7402c1dfc0f921220c1c0a680dd228218a40cf4055a01604c482d80f921220154183c1731ef90bfe210830680ab402c098905b01f604dc8978139227e42fc02a805d025e017c8a280210036009c06e88d1082e1074210913b227244f41cb83012ce2195c45d88b910fe233c1df84cf0c9619343049111228207740ed84d108e60bfc12d926a8caf5a0c19091208a9b146c89c9141083e5a2a198c4990189020ea9f854d0b25017e041911120160cc4086810f217e19647be81732122450407c810101fe416c02f8657227e18a40a685948caf017c021803100b600a477e8eff0a365a9489c8465079e44f4325865701a210343c7930b103a210442d9665224219f43e095012d6644ea32cc021003603740578659227e146c89c846f2281196621296b08cab038423594cb128d0f0628d96a508de44e2198d0bf20160f04271905b010644448a086552d2a1964198913e8cb3039489e80c70262010c018805b01d21034985883902220b8c17395cb225d195680580830782138c82d86551efa45040988043222200c402d80e9029a052c89f912f06120b9c088883910be19640e081c52932004432591210cfe4c1489d467f880620da32cc05b01420294985965b081a44e489e84650c5a2f9c2be8bee84e309c436d827a8cab008406e9227045e251a271c01b01f242440b990bf1efa04fc46843c180ee0ff420c8423084a107c89d913d227e44e409c805f024a416a02fc425227e107c89c841922760e5c211913d07fa01dc010853100be22e4b50830189021214b5741258062016c0108efd1dfe03e484881731efa54f40578fcd0896138a041d00b0062016c010801b1dfa3bfc041905b01f2424409290bf027e0c041e081731efa450446880dd2a7a02bc23596ad08323f34225913d227244ec271c0cd2d110f0609f802929de44e428d913f22821094198c6290b290c0677e8eff027204dc89f912f2d4e1534b5541bd9f9a5aec8a141258106416c01483fd060244ec0de91390812101c89f913d0286152cb4a83f309c6163a041c125227610640de913901061024203913f227a42fc183c14d01ca5a52041c125227606f489c8419201604c4021803100b6006c0138331078201cc063882110560c1c85f88d101ca035c7be913d1f9a020c12081d903b60b5c92b43c1802e562c9184331824a44ec0de91390832402c013913f0782192c19881d90cb21954325851b083204c4074802100523bf477f867f078622c441e943504b602bcaa08529024519fe010844b015e3df42279141246a44f232cc51b0262010c018805b0036031c03088b7078642fc03988d101ca3df4227913c86630f0432c900b024a44ec0de91390262010c018805b002e0b8c16b9533061a20e4198930a8783049489d81bd227210648058131008600c402d802703ba0b8c16b9533106a20e4431930b0782494c335867f03d244821e0c0170663031c1989230868714c409880430062016c0108027072e146c41b953305c6077432583c1116221fc45c8343103920de298804300b6008441a883911724c2c1a1c3e1018e120405c96ae824b0494180c3ff037a44e2092d00b026200c4092913f106e0c04212804300b603a400d8017068520de212804300b603a400d80170a520d0e09188412616031cac5807e860f1094021805b01d2053cb4a96ab018e14a49c043018a66163430d9142837b00a4a774125804e00a4b5c9501107e20dc09895ef2a66192c17181dc80bf04c4021805b0042108c20f913d227254acb3b8f7c80b7009c0fc805f024a416c0de912f040a0834888914506861064212841f227644fc89c805b20160c0417181dd0c96) (ReplayFast.packedGroup 6 0x1b042d084fd0a0e52246c251ed870a056cacd8358913b22741ad51a58d7a1b0ca67519d884a16528a2c1a303ee4c628a1c7b11b491d5e10d921a84c3085413082c08847108c3ab821d0d7544be0a3912ea27f0f2c0e183cea27b1034069880ea277038405a51398e2a1fd289bc415092e0fe245ac41f116944beb2c9690a24314c4076812289c71cd4a6b4001808e14c4a6296610002138a888c043026a2082848c1d92826076a82dc07d00ee1cbc160400b801602f214cc23b05324dda7f2c04d2b413f3606d849b26d53df636c84b09dff196c0ee49618e1a1d6a4a3c0df0221233e37186ed096922f6070846b29d922ee14986ee916f087490948b1812e0254377487f85aa00b2434c72d086e217e38586ee90b7253c32fc16300590ef632f83bc907f1f749ed483b8852114a41cc41507e91d963b28d550bd637523b2c5f10bce35822a3c14503390a962a383ca853b0a94371829c8a7314d40c185388ec71d943b186d0906f18f438f8928906b068c66446558eee1fd2308c70f2be9153693287a90a971b6c3fa4547aa4e491223bc5bb0b7a142c3024087810e11d2239c7c10ac5119e0e681b488cb4fa423d43c188ee11ec38895e4877f1bccaa54307a60247b4308430181ae4daa17fc025005214440b385bc837b1de419b412581ba0446045922681f71eec2b6939c81eb3f948d284852339021e38c922708fd020e8de92ae80bf0f7c346896080bb4c2c02dc8ef0b09015602a807d00f2017c294885b01ea416c078900b01f2424402a807d0052016c8a083c1060d016e02f805b227614b4232405b80be00a402d805500fa14a41fb81ef00aa01f4014805f0a520fdc3df867c80b700a407a905b00aa01f402f852907ee19ac02e80f12016016c07482130432087c8909111225e06a417394e50221017e02e80f520b603c4805803100aa01f402d80e90052020c89d805f01f645141098219043e021c8909111225e44fc02282e7024a044441c883b2616235c239858122861824305913d22821d4ca90950f1efa12640648fcc824b03ec8a280832276021c89f80f520b603c480580f9212200a42a6830681f703ec89c80f520b603c480580f92122015403a802102e620da07dc0f520b604ac07d913f01ea416c078900b0a360eb434480832276015403e8029024a19f43b88d8b0f8e44bc10b91110cce19346c3412581f644fc07a905b01e2402c02a8211041e44bc88883090f8e0b9c61040fb8106021c89d405f81ea416c07d80fd00aa01e403e802900be44f409291450822102c89f91390a9653fa092c02901ea416c07e80fb00be44f402e80f1201603e4848805500ea016c07480210426086410f9121222244bc1738087227e0bfc088883910be5264120817308123df489c84670161021e07a95eb20b5020e07a905b00aa01e403e80291dfa3bfc043840307fe101489f9139228a536c041408780ba03d482d80f1201603e4848805500ea00840439121041e05cc85f91411efa5ab432a9139227a049428d83bf227d021e0438fcd01ea416c078900b01f2424477e8eff02e654f47be408780aa01d401080870602122489e9143217e015431093fe810f03d482d804700ba03c4805803100b6021c00883e11172203c06690bf037a44f2043c04700ba03d482d80f1201600c407c909100aa01d402d8021010e0f9c1f0866d072e451489c8219043e44448978547103e218441a83068a8f015403a8021019a03242a3408781ea416c07c9091010e011c02e80f1201600c402a807500b603a401088bb117220344078397019a032489c8547a27a20fc7be405d81ea416c078900b01f2424402a807900ea01f402d802100ba04e409b913f225e0844af48217043e448489d9111228a06a42c985290a8e450c31481871f9918a6062848110d103d607a805500fa14a403c862910b7164c89f484585ba040a33ec3f32d0a0fda32bc10129f918a607a852f08cb450c02a807900ea18a485f40f581ea42fc0dec63503790bfe02a807d0052146cb528465227106f69ff805481eb44f407a8135227e015403e80790262402c099912f0b2642fc079909101ee047403a80210f8206f4912861d0acd070e388866281eb070c80580f3212203d402a8075004205fcb5740f58cae00a40e1900b01ea03dc02f848101e64244021805500ea016c0748021037a44ecb3084e2838700c4021805500b600a433e885f0cae0bfc9859139081e45141098219043e4484888912f03520b9c0e1864b2d6d20d617394990482489a33ec84101d2048a314d6732281138e4208122878706a40f24343867602ba17fc035080e4c2a02ac055217d017e1fe840f0802451489d8efd1dfe101c2069139068644fa02ac055028a017c17f96948687536ca94878e85ff03cc84880f120b6035cb5a405f80ee01540a281a700be18cc89f405f80ee0154078905b01e64244010805f227606f60c1817f0379017e02a82ff227a0d0c89c80f120b614c409a83fd00ee010c02d802100be54ac41b434381e2416c29883fd00ee00841cb834311720c041f04343806a03c482d81350086016c77e8eff0cf90bfe02a814501ca4c1c8a0405f80aa03c482d80e929c50156010900b068603e484890bf05fe44fc02a851b22725ab48a04055a17e18a41a180f92122017c8a282ff227e104402a900b0062))) (q (ReplayFast.packedGroup 6 0x39345de8c472d870ab41a09132ad331c7c348856d01f61f24b4c8b74ad730e04b5c91daad830a7c8fc82a6ad7f009406256bd85be52a41b756b986ea0dcc3f9870f0f4e0e043ee82d90472517c82d85152a961a943bf87bf264216dc93086e12bae01dc03e96b126ca0b04b5ac1f10541145638787a70c8652a49aa96b10a2a1f043df96b92d765ad419980f9025a05a4359809105395aee377809702d203e414f931d06655ae60f695df2c1b1ae4331505ba8be08e416c837506e61fcc38787a70c861f7430f960d0bf617e4352816502c616cc3df86ef2d7201dc82d96b1018a07c414e56b98e1e1e9cb5c802b03e2575ca8f93192bba0a72b5cd6b52d760ccc09680730d66031414e560d8e1e1e9c32194a926aa5a0cb5885150f82181c39a86ef087e4912aebc3cb24ef575c35c86608d4b1c3c3d386430f1e142c2da895b0dde577c93b960d0d4a19e228ac70f0f4e5a0c01e96b10c861e3c32b83a907461bbc28a96b9066a5aeeaef867924ed5ae63d3870f2d62598c0ec834f24ee04a433c833cad635a0c03e841f2d615ad638787a72c12598c9c681d924ed5ac60ec8662ad5f0e048ed539b8f661c7c348867127361f2ab56c6f904995aa696196a78cc6473433456a58e26097c3318669083e4802b06c6630cd2107c8e6938d2c195a86ac087c8ad3b036416040fb8f2e03eab4cd58125755a5e087968b91fe5a264288176ad0b57343f0836ead0719a4aeb81d8acff0b64a2f850b02ca14444ad81f1005959de2f5859aace31ec43dc8d8aa3930e1c2f991c8acc31c2c3968437205e12ac98c930708f159661c385ed0ff5591621b870b205e4c6423d5623870e17b497746d1885a1b44482859111f61ff29d3d3450a0e17949d3896eabeb022c05951398b8e44e2af7c6970de64ccc439890327d209342278740a88b1a5c3ca86f329f257cc1548973288a09caa63c2d32bde03cc8ff94c7061957be169955f03b601e410b9644abd3106435d55e585a2072cacd55e3828204b2ae5c1f70f7e541c19a8689067e1f2aab2c733053e559434255a188761c2c40d559b846e07c40da449faa0e068c20c89e1093e16f2ac9d35312ba48248de879b0df64ec41ac87690d924a5aac5ccf1014a2e0aac1c6fb0f361942967c43b0b750b5e3c682d7259e16faabec7b10f26228c450956ba5fa46f4a5cd4b924f55556223802caaa707d40da554b8a2211142db554984720b4c0f981cb03695506385843b24c254ce3c486eeaa5f13bca76522389d6488a942c5ed02ae4a12a94c72d0bf612c2a90d4a92a5d543e34b9501a97e57caa7fd60929fb087c35d54f98e421bccaf986972a9153de0df94352c4e484aa72c6f329ca224ca1a54e5837e089cabf52c78e66541c0fb8689258d25b64ae86c912d9538e11991e4a9bb08bc38686eea9b717b40b092ef0ff61b24363876713c9533e0d19507299310641f9521d8e1a110490e54c58a16564aa58c7192ba6532413b54a98046009c0b45499ab061cf27bbc0a51eed525ea4d95f2a7734ee494b532989da4ca2a3cc5ed1b2d50d616295669df31a5c77c411f8086047a40dc7dd103500062018000877b10241de41e78402079a97dc23f25f550c63d19554a8571c54a4b53e18bb64f829b8c7dd26e14dce0279372a46b1eac91a53e38f3a4f8a093c06d024d48be394956a8ed71b143b549498f4248ba107c20f1291448609a912084a3033c128540588165a0a9c7c643286119e61098678a3ef188c0d042ff888a0bfa320c7b3271d18fe2fd91f6835b19040d6439d8c7e0e72130c0df04c122d610c88b49dff086477f454d86e6153209ec13d2d314ffe10c94f6a7d707eca4c53e98de6554a4a1c72712854f6e3df9478a7670324a6e539d819a52c2269c0d309a54dde37a9404a65b1bd4a1553218bf64cb249cc7b7127124be3db892e9227086c4895319811259fa985c14529e14c1e20995e4a4db1eac9f5526b88264eca92bc41324d9495601d9254a4a71a8c404487f85ae21fa91ac1d727d611bcae9521b913623f42cf52138f3255f28f6d51b08c209d2046c08d101146c60f18334a2870ae4a1a4ce992d21f924b6d20906a91a0e3569396811b02346d44503861e543419c408da3621af4361896d190202343418769058a47b46058d910a06369c2e2846c8a070e1436186bd0d061d84281895d0fc91a0e1c28682811b25b46408385011a302c1628683a286469213dd6a30d05023667487011b4e1bf46cf87a712da32041c291b10de211b41bb940703ae4fac35186ad0eaa09ec1e58da104e6023425980290f6e01cc8d2811505860c424b6d1b10d7a1bc45378233242633a438086fd1b4e367c1ba95791b4a1ec494b89771032475c4b68c0aa42736943ee91b10466484c6d386fb1b3e190c4348d390d7a1e4c3d8947d2b89484e8d882330fba1b0435e83750c7221a469c8da52af21ec494b896f12ee481440c921323ae302a909c375046611b416985c506da36440a885e90b3946c63978b7b0e06369c6d48da50f621bfc6cf86430fb21c1467486bd0de21b0c5388a6f2426364421d85c50dde08e411b823b19020e1494b896f112a0d640a891b10b79484e5bd87031b4e36a46d287b10dfe367c32187d90e0a33a435e86c323da320411c88691a7217a4ae2896f240a055c36186bd0f6247b464086430f4e) (q (ReplayFast.packedGroup 6 0x7c496686ef0e0e485472345558e161552108d45f04220a1c40081570a02165c39782391cb61e5c3ee96af071654e49b18e5301221ecc0b480f924ba1df43e086ef1bfa109c9b4856d0b3e1d6c9cc88f8adc70dc48ed56af8e1a1c2c5e38d33014a5b74a2c817884230a1c400821128bd0c8e424817884230cfc0ab85970e5e08e45918b1f0fba4b04b5796e323b60d7c17d82a3053e4c64048821102d20404a9c834d06464ca432b938f0eb61b94b4396b700ee11e491b85cf1dbd5b8e5e385970e5e1c2c38396e31a66173c1e88e47070202941dd82a326323e5ab57c70d06e209dcb57809b072205e442488a2adc71404378870b0e0e5b8c6998e47085a0eec2cf88fb11fe4ab440c8459048e0e3ab71c70b0e0e5b8c69956f38d121a8cb795703a94e48dab80c2ef02f606dc95f56ff82a22224b7ec84f02ed5bee43496f98c865982b7bc0a50e0a0932b7ac309061a08543d581daade71f2c3d98e52a0f31c1ca925041a19241e40c19040ade3072c13c4fc5a09e06347e256ef9f7e41140c690dea47b1e94087923caddb3f1c828818d22153ea67f58ffd031a3ea2b75c23305a60dc41b653d786e24f5ab3bc5012ced4be639192f8add3136425856e7ab9a1f841b656e59c7e1a347254471a01a424c0b98f7e88c3118423886ee850f0a1cb6c8804adc7391cadfc7a1077656fcb6ec5012db95b864528390aaaf1bccaab56df9c1e347cb6ec42d0b3d5b661ba91daadaf497c05756cfa98a05a2b66d655011609e2b64c3bb21e15b1e379869727d2576eaac873cab7f55d43294287850e20121d0c3a10ddd1a9606f80b48a2b0e2c96342878a2a0a1c35254ff87420f42812c715262140465da8bc1178a2e8c5b190058f421bcc34b8501077610b4802864e8d4b1a948ed5005aaea167a2a5c54b06d91a963f98373200a517c1af86a4a00b517c1af962f204a53fc6258e411cae043c0df8341200a56fc80854ff855a576a812cbb517822cdc5e28697021e0d0481294ff20215b164a6888305d5145628a91daad87043c7fb56b9a17e18bc8a051db8716476a960c0252581145628a83731009576e860862f228d416e03088c1099d1456143837f0fe6517c1af85150d4b5aec87345158fe6517c1b1835f05b21c3c3d387dd2a72145482d86a52a961dfc93095d721ce50c603b939b80f6067298ecd3106822fc2937cc310682387a92cc7b50ada1f3291ec2eb0722220c4515161a02a42540b98f84850f0a1cb57515d8d2e5b528a8c04f07de00b28a5c691221945160708110a26315b48834287850e2012809d2551e0754341874e838de61a2caca955928810a1eb5c87dd0fda1fc43f9837306ea3a0c8a582871bf6313c72b8bc51c8a2c6c58c88c70472517c698816502c610ec95a86ef0e3a1cd43998d7f1ca20f7c3dd868b2b2a19bc4868930850f0e0411c945f02ca058c14394a7263a3c0caa58fd3009a08440f8834f00da00b2781d45f047217ec2d8936b053a0a8c19186dd23dd0a1e1c0914b28be58bc0b18165050e312c5878b0d1bee0d0408792b50f6a15b48098f0328610a1e1c0945f02c6059411c82d9294a1f74143861b2d025b74aa5833706661ebc0f1804d03e25b5c016834113d90a1e1c091310d6604b419b83330efa07b4143923d228944c61c095390d6249642b690c50c6a44c41a0838d18821a5c8a85131a262458439c915ca4b337a46118b970d2e0d041569134a29717e428585b70dca5222741c37506e61fcc7418c4f1cae2f1472282ad037e043c8a586b302364964803514ba01a444c08c802703bd3a0e1b994a506ea1fcc3f887ed07023a0c19f94a72c0e4c7411c945f2a725b343d994312dae078c7e9c29f053a1cd49b54e8385b20e04741863328be5b747e987c1066e150476f94889fa71ac4a528381123e5a04b6283330f66078ca18939b0d220e348654f038fba1efcaed926f028604b2741c2d9294a0e043ee8e831e061f0419b83350256078c11c945f03ee07b40b486b101224514b6282a30f661b7439a855b28621a449cd91ad06820e346028fd30912452a8a2d6bb0582039c31b4f0387021f7411c945f2c5e5b6478196bb2a725b148a286b10d220d041c696c722a15aee35993af81c606728a2d62f294a54e4b6286b12d861a449cd87351e0e078cb5d4f03ac5e5b641c086372d921acc07382c103da51341994e8385b252941c087dd0c46187ca2f962f275e1f0419b8335228a1544094812b06521ac40b486472da60f4479a963f1d06146c78153afa8be58bc11c85d305b20e043ee86072db21cd4b6486b3289a0cdcaed83330f5e1df40f196d70dde0d0421b8c411862308c9d78bf0ad934314b6496ceaa7307dca9c491f8d66247c2c956c3ad861eccb6256dd834657acaed56db843a0b02b6ccc4b1bee043c2b69034ad9f43142b696cf172d51563df9454a863312c5e08e411c9a1a34a1856d7a736311c5de8e3b0d2e50c2862d0cf071a4312a99d5330b6d5b563488e3aada7025c045847a923f01dc48f515fa2be405428d915aad735ae4402543384ee5a6ca1956d1ad46198420c9276ad971474a60d4c10f915b0eb6196cb189d5b0eb6694a50d225a64b618c232c124e340879038ad875a6461196c3172d5b2eb658bc4ad9f0ab489956cd9c9a2ef462396cb821e0ab480656c986825b1e2b68c22ad8b) (ReplayFast.packedGroup 6 0x1a24082852291b710ec23e84750c3e038408895ce916f531421d834b069a0bdc91195d52a4a198c23d83c9271a5aac46894cf0bf618da41ac7b523a10a96084971b2e560a941bc44238cd2198413088b708fd08763318669043a5a8c0d191cc854b1cdc402972b0fe61fc43f681092e362d3415686f90fb21e5c48f82a5195610eca628c9d09fe1ed42b6972d1982108ca93809b08fa11ec1e4861f09b249844f096991069108e3cb833f05ee1f34a92894d075a236c28e42a582121cdc402971b2e561fb43f887f3123e2d3415686f90fb21e5c2cb85010846190ca8295270136452c08283032baa549433183ad07921a2429288df12061d0439e84b70e3a1c8c1528c7aa297026c1688a0d14161cdc18781d52e7e1acc16080e3244611fc9ff950722963322b9fd00d02e65ce60b59092aa4f0b445a686f90f2e549ca928663061e0eb434481050a4a237c43989032e6a5ab2a93cb4d0df2283450587370f2e06dc0e781d5049221c443b88dd12765ce433083ad0a3a15b464e87c1271e143c96595270d660984911847aaa4f549c89957398d12196c39e93112e71549e3cb866122aa0eb4abb550585a22834505834b069a0bdc91195d52a4a198c1e4938d0f7e4e3c489809b08f6549c21e84372aa64dbca674913aa0a244c4968f70aa0b3dfc46890c688471cdc40282d10fe61fc43f68b4d055a1f6466086972e7606dca82830f2db61acca78811500520084056973f08465adc23f573f8d2e055c85754c19e0a53048b2573d9cce3e9ca60d4c12d215b6e78091550d621efcb48807b00f21aea7c2cf852266459406f96daae771be4328891911e621dc49a824b2e6b1b2439e5505969a0ab437c8a0d14160cfc1a5834d24465cd404d847b2a0a10dcb9cc72318f55cd619f82ad0df20e54a8288a70d9221cc12654c18f7e1ac248fcb4d055a1be43ec8c67014a5cd465594c11982247c17f96ae923f2d340528a0d14161cdc0db81cf049221d446592ab18f6110499091eb0bf614442898c9d0b7600b42b6808b1f42247c7bf54c1858e1b1ca605735969a319c05282d1055a1be439b842d298233041e297352e6e0c0cb578025005202cc08a86b31efd5cde80686a51ea55cd605282ad020a0c3c0db82492e3e21b21e2c2f72d5e549433183c507464e343df938ea9830eecab993e88a475304291572d8d2e1f244a9933312064fa43a083ad096e11d2b95c1092e362d341568737100a1e5cb958bdf06825ccc66087a72272319c08780a52e5a046c08c86b300a95cce37c81bf0d2e555c328876926815cae084971b169a0ab439b88050f520b4489c8c67014a5c842e18cab2e560cfc18681052e615cae6338b4d014a0b44156972b2e63055ca2c572f863e44bab96d00b0d4a3d2aa2cd6dd28b205eab95c0a5020a0c440db82492e5321cc4538394ae4345043528f8aae371cdc40281092e362f7c1a097210fe6043cb949015187e4342b94d4a72c0e48dc7fd57278de61a5c39d5039ac12581ca7e9038ae4b12f439d57218e6e201438b81092e4232ac2e186110fea33043bb932118f65c8c633843b298a498464e861f08ea49ac07d8834ae471c8c34b86f3077612f49f49559aab21ceab90c1092e362f7c1a08737100a043cb8e97210b8e319ab90cbdf02ae5a5cb6e571fa5e6055cb6e571da2ae581c80e571b8e6e201438b87d902121ea423683772272170c6338cab2df233040ab9004adf30b4493694072df24e14b3187bf2399227644e96dcae3318c431a9106a51321b443b92f31276167c21386c7251211eab8bd4f126161acc8635335a66a24aab8ad0952c5e4052b89c0f70b715c460eb96c7004a5952b87c7bb12815c360f1833f06690d763eb88f911fe25042c886cd06b914663cb8518ae17146c3e75709a2c6061c7ea51ed845e47b41d056e982aa41fa8f6c719045e190c93681d723d90e86321871324da0e84b6348bb886e22ecb745707855a0e4a90dc345104147062808161085a486c8e0444d889a1cfab57d5252d5e198ab82c37d2d715bfe012802902cd5be69369407271e0e8cb5745378f6a14da273c4e7079d5b1e93694072d5f107c1e5542389b24e6621b847aa42b195c0b851f98f56508a163c3bb2d8d0a1e3d98211aa0e394a084c2871002396c084945f05a60a1c400821105722f1c15e82bb0eb21d543a782a90e5e08e472d8b23163e1f7408882c71c4205940b192b50aaa1bbc69984410b6616b40528d8123f23d147cf84871f490b1e5e381510e5e165ca5482c711f623fc2b28851103205dc0bc839507260414052833f070234cca838e530f6648543ba864303b60c3a90ac72f16462c7c3778869012e4b2c6c096c101f21c9c0f1925d0cee1f041ef8dfc858f14042cf96dd2cee166c2138d331b02174cb7c86ee84230a1c4008e5b04220426a2f8c51021e0d0439782390f2e2c8c58f87dd02a258bc0848e212dfe05dc17782eb109606dc3b682c30ed2237448087cb0a4a19348ed959b1c8e0dfc96692948213043c1a08797163a2c8428096af02ee212c423884f11ba221497988a90a42042417782eb0b3e5b741ca857b058e109c21984351a66080c377880b09d244f47444211a8be0a1c40082111c421cbc11c8e5b0f2e2c8c58f87dd02a205940b192b50aaa34ccb718bc7014a1c140bc884d26660e2ca9c829f1ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x424c49690868ffb1cdc40287a9074e1f64178886f0ffa238c130821503b60b04015807709d621aa471c6b305a20c3ca8694f1235a1ac40aa90ae90df0bc439b952a90d70f3c23f47fd85a25b6c8aa830f0d620864af481a28e830c0c9ff900d2292146c40644c58d12198c17b9075226506b63da856d03590ebe0fb833484fb383c4718e16835b54941d6852282b30a940e283a705a21cdc40287a90fb21e5c08490210fe21ff432183c510d61be4113926302b228ac51783af25761c7438f8723035a349c671821d0f7e46b40e7938f04fa03f4a0e43af926a24cc46e886f049606dca9396af0a020bfc68641ad8e3e1c8c6938ce3034646b41f895eb1a0a15b48a74159844e1be416887370f2e0294b7b8f8510e221b443a8877068a0d1c4809209119624ec95d87410d8e1c7c26484c508b20eb401a83af2a4a06dc18197370216146c3e487690f5e0d6c1aa815907020cd40f181f7035a2c1c8f85263844e1be434486910cc61984a8381b7075a5a8c693824b014a21b443a92f3119645c4955845908b6385c6ba8427096e247a435c737078a190c1688b6322be1bdc43586b3043a0754160807729821cf4499920522e22e8c17f95d70f7e068c8d6938f01fa498aa60c2d10e3e1c8c5de8b750f7e068c8d683f12cd64e3a435d15f16c61e5c8aa915d1efe530449a89331202481444a917117460bfcb5783030cb640348a481730a3621ac3e454c196c61bdc39e87410e3e113c5de91492d46068a8aed47b218d41d63e3880da29e18cc86347fd85a21ea43ec873705e254aca7e86f9044e203468f96f710da21d443b92f32412232c49d87fd25561d0439e8e0f1ada12dc38e871f264217ec2208e3b0efe54cc25881f705260cd2406c2f105a21cdc3cb90a1037206ec8ae81b700661acc352830f29820454a78973d2a1a0d1c01480e9235a0f443589199215e41d41dc83b3010a010c40680a1103954ae1a5890d0d6245549c6c2c101c644328d6c7bf03ee0ce28aec2d10e6e1a5c85096db036e0c3a810c2d10f521cdc308902106160bc48a0821522fa0b0403b86baa1431a5cb9d50218c221cdc17889b5921a1ac48be490da71a541a471d5952b0219021d3c2d10e6e20143d487d90e2e18e423683770b8e170c31796f9074e0c3418581d120410e9e39b96f905a20cfc1a6822f05e20e9c0db84cd1a1a383c16383bb0e3a1bbca7f90d6899b1e5c280815b099a347cb6f86f711f623e447f89031202164439e87cb0d921da41ad44cd8de61944aab890f0ed20ed697992092c310e9e18896372ca90bc6344950722b9071639b88050f520a943ec879702120ab415782f122be0ed42e38715227207141d384cd075a238ca628b9709fe1ed42b696ca91c70b443cb8ba30a02056c47193ff2ba9238e1879527020a5a2447144cd82124c44a9288db16ea0c0c5d184310a02056c2cf88f911fe2404428859121410e9e39b88050f521c542e3844b055a0bc48af89b513720ac415782d10fb218245da86f3074e0d1c26683ad260e4fa40d1890f11e62ef4358890d126a1c7c3d9866f221a1cec2008623104246b4469968e899b1bcc31d89b513721f5c98888db16ea2e8c39184310a02056c2cf88fb11fe4ccc481890510a24fa439d8229045605e40bb83b3077254ac085880a874f457c39b91651e0a5cac35893110f7e068c0fb878f074e0ce42ad94ce838b26dc4dd82a905c61cdc19f834b069a0bdc911970b2e560f243258643116e198c35c8ba30cd61efc0fb815b242a423484781c529ce133290ad6d324295cae1d68bb5260e4fa40d19333177a254c320570b88ea11fc37686e126320a8418d82a2876b0ab415282f10e6e457c15482d1100a1ea43cb8b63076a170c3f98ba302b65b7447c88ff120221442c8886b0f965a6619f830d020a05da8afc6890d22541c5de486b8ed21ecc1ab835b177a0e041119538876b0ab415282f116c626d44dc8737100a1ea43ec81092a0a1fc4a7e83c52d32165c17f96af06060ed4b5193ff0796068c03b807b177a1a440ce910c876b0ac4157873722be0d1c43583b5103e219cb8586330c6a51ec8d1851b1ea65c6e2279030a347468c2278fa0ae1719847fd851b220e109493b866b03ee07a485d486b8c1243c431986230c6a464c8cb918d0ada44f425e886b0bed457e8af863321a15a661568b630dee0b4439b879717461404216815b2dba23ec47c88ff255a237448088510b22549c18190a1075a4ffc22987392bab05ac85750a18f2e198434495d5071a0d5c0bb87690f92146c0b590a0abab1e5c8ad87cf0a364052a93d525061e0eb40828524a9fb2d8c39b94fcaa0b2d8c39b861129fb2ed41dd972327d22dd448b88e129fa40465d1815b202153f63cb932123d613f4a048b9685e30aa41688737100a1ea43ec87170c7211b41bb85c70c5e5be48e882f103a20c34810c2fd2a0e457487042fd8d621aec3df807b2d210bc63d482a90e2e0ddc23685c70b861cdc3ec96f923a206dc31c8797067e0bf4a7e955720421ebc25382f0a9fb0aa43cb8e0f1a3e08bc0ad842d0dee09dcb6e809b11f623e4a2c92ad1202115c22c87392e15408619f87370f2e1bcc34b86512666254c3e790210d624e36a7e8419034545c60ad96dca043408428d9170a3a308bc139514b89b2247e2fd87350955148e3cb8663061e) (q (ReplayFast.packedGroup 6 0x541c72642118d121a34108415998a2200462540fb99aa200466740938e6e201415281590126171c2e187ef0fe603ec1258341058a0d74178424b97e2098461840fb8f2e0aa415680fb06820e9c1628b6304962e8a1d3c2c5045e09cc212883686bb108c275424ba2e2043ca3788f881f70ab45f887fd166e08bc1ae4093854a024c39b880502b203ec44f8341058a092c178c383110d092e16283410e2a1f6434482f12a0e190c3d3886f04965314a9d83a71039227e3fe8889870605541c988a71146240c44a83590d865cd2443c38f110e228c361961084971a248af86630df206dc12548358f2e20d2125c22704964d44909483bad424aea07dc2a5012620ec16283410f2e03ea443c38f114e228c48188952b0a1cf2211c2f10f4e108a43bc8a5072920ee0498159054a04245f8883b166e0de405297209077098461886f70ffa1cdc40287d90e2e18e4117827d180a1c8cb9184bd0e7a310449987a70c22231441d83ad0cd2097c8a68635218d098637b87fd0f2e45c40ad88fb11f223fc48189010b221cf4364871f06b60d6462382c304c10ed61c095ca838b0d0416280fb821e0bac44288a507060e3a049c159054a1cdc4028109055a024c07d8b3722be0de430881c481f71c5415487d90f2e18e4117953b01f60d041628877076a20da1d3c501058a1e5c34486912a0e35d4087815b08620bac1d3859e90ef1e5c17f94c5299e21bc08782eb1116255c32d87cb0f6637c2437c7970d2237c408796c50cb520de1a08797021e0bac4458957103a1f2c3d98e172a7220a61c0923c903b1a2434884c5aa0e385a07dc44b05620abc15682a90f2e27ac4f780fb186214040ad8c050862167c47c88ff120221442c884c50ffa1f2c3e48347071a15e41ac8179103a08ac41480a68ffb1a243489507188d1d0690288950da3167c359c6cf06b103ee17f94c504fa308ca6780fb1809196e3cb925888af0eb417ec4ff2811024e1568159054a1cdc402810901260de4a824093854a05641548737100a1f643cb81090e2e18e411782fd0f4e024c17f827d08ae2fc498e82c5021e0bac445895709d61f3c3e5856d0f66341469395990a1654e40a883152e2913ae3448691099b541c693445785620abc3cb86f7099a115c1a082c5021e0bac44388891116240c47089570f9e1f2c2b685790af61d9c292803509d617de391972489d7165c3048a651aaa0184acc85f9113e58bc2fb903688af1bdc1548c050e4612f4214873b126a24cc4808895118a212441d845709d605dc0a89599299e308c07dc0fb188d13ae3cb851b02e613143e444cd8dee1a2434887390cc61984a8381b7075a311c6ba92131076232c44440938f2e024c5f8931d1a1a0b141dac10f0a02056c175839d876a2202049c737100a1e9c11786390e2e0aa43ec879708460d741a082c5021e0bac440888b25e6255c8b887cf0f9615b43d98dd50126385a1aec6f705620abc154879713d627bc618850102b610b48b888fb11f223fc2b28903120221442c884c50f961f241a3838d0ada15e41ae835902ee018440782cb059a1b24115851b1166218c405873b03ca0e7425e867107cd13163b487b306ae311c1c0953881271ccc0d181f707de48cc37783f101261122212c1b72426485c44044238d121a443319507036e311c70b921322e20e9e979888085fb08bc39b88050c721c5c0ac82a50fb2042417883a705fe09f41e8842317e24c740e2810f0fda40e480a9165023601e417e442385e21e5c37b8423188235b41a082c5021e1c8c25e82eb0e76240c443442385e21cdc1dd9723233230143588341121a456a1d3c2f10e6e0e9c5f8931d084634321d3c2f10e6e0e9c0ea8c411c1e0d04211c10f02b640e4b8a43a78f2e243c48c92f3111645c4618926f043909f639a84410ddd0876162946c83ab0eec9f441c5868226d48ab4159854a1cdc40287a905a207141d381590b8e170c31787ef0fe6075413e86f9044e498c10e830d061654340db91ad049621b443b92f312764aec38f8d2722e2385a10ec227067e42fc10e81b72e52092a13ec79716c62e8c37b917102b623ec47c88ff120624042c8915f0e7a1b2438f835906b62ef4130c3810ed2572a0eac2d10fae1cdc3cb90110df2089c17881d5061a0c2ca8681b7235a42843588d1f1c1e38ec78a871f0da1075617882d10e6e0cfc1a6890d0d6209f40ad84cd213606dca78831082b30a940e283a70e6e20143d487d70fb2056438a91390ffa109437c822710de13143598741007606dc0ea826104960b04436806309d6108c23d865b084e10eca8388371c2e14040ad92888e8354941e488b6898b21bc89984c5068a45543a0864b05a20b8ca92830f222654348d691cd03da448cb3281a92a222162437c2d106960d3417b959b2a4a198c01e83c9239a1efc0d1938f009e488c489809b08f610f49b7924e884b0a940e281590ffa1cdc40287150f5244e41d387d9021226ec4db915f10de10943598423079222dc0ea93ff271922de32182d10cc60c3c90087bf2d2110960848737100a1f6415287a9038a0e9c0ac871522721ff4437915f0c860b448aa88b706064ffc80688db22922e8c28d815b229e424c3188425242a1efc93b48b7861e0554b8b909290df26dc4dd864306960d3417b88b7244654943318ba3079247340ad87bf242a) (ReplayFast.packedGroup 6 0x462143c2db2b35092e22085fb0b750846084805519a620143ec87a91a6208442e187ef0fe6387c0ad842d22e223ec47f9333255a21448da8bc5045e5be49bc8e44842301544028d310212334c58c8b1b0fb211b45e28227055a5bdc052886d10ea5c8421192f311961fc435291712556399c70f8d7f05fe4c8413e8513035b08ec11b802c82b3195c0b340fb8f421bdcaed938681271a2434595071ca10156084809301f60e0c049810901f601541088801054a05640d682d10b8e11b438a87d904960cfc1438e1b05fe53141e286450f7e1ccc0fb94cf066a17ec45d42a58f2e0d04162810f05d6220444592f32412255c32d8df7298a386c280815b2c3106b6049810901f60e0c049810901f6015410888010b8e1c543d4846d054a2f04168824b067e148c70d82ff298a236c6fb93ff2d6e13fc0d645238a02056c495889b11fa213c2cf817702f2109c082809b08fa4ffc18742a59782541c152838d078a386c280815b1256226c47e884f0b3e05e42138431013635ec26c847a878b39343d98bc1298a236c6fb812109fe15b41d38d7b07be05542f8892b0a6a23a444d43a78876452a152c3830497092c70d850102b61d044518390849753146fb865b12ae20641c842118212024c07d821102b20d0412582c50f2e043c175888510ed092e049821102b2015440284e9021203ec1e285c104963882108c055100a13a4084809301f608442e08e21049638841c1828782b614043a088a30725092e1c1870b05521cbc3ad8689050e089c152421180aa201438584e90212024c07d824b0eaa0ae41be82bd04221f6c21d847b128e4adc4a8421185a21c2c5918b1f1c42056c8be909904225b4c0b78e47004e03cc29190dd125a5bd2125c3a700aa2014084809301f65c141258e2102b65ce2291c7ab0d050e9e02a88050e1613a4084809301f60aa41d3872f0eb60df41c182d10d122f1c113870b09d20a9471087db05fe531446d96b729de37f432187ab06160c442b696ab2e5e459a152c15b054913ae28d9106854b14041ac8741113624744a688fd106a167c2cd82a51bf9109637f864e874f0aa42748241049638841c182878e160aa4397875b0d12056c2808b1d16421d0448e894d106a37f4143889b11fa167c2cd82a5884e1b1c21885d31b02570c2558e5307aa1ecc33742878a02056c3a0894d0f2e0d5c1ac87690d9e1f2c3e4859f068a0d1c2bc88ff10fa21440678178849713a4168870b16460bfc21d94c525ee11d46fe80ab075a13fc3da856d049653bcb5b87ab0d5e148c1a6930e84971d6ca03872b0e5a391c98383cf1ca6360420e868d07be467a0e2c09b02f10156084809301f61e5c0e280550fb220043f585c30fde1fcc6968e1b02b610b48b888fb11f223fc99992ad110a21448da8bc10496056410ec3410439092e696822f26f25be472040558212024c07d87d7100a34cc125815906820b1415280550eaa0ae4a838287178e394c113863d0a3221c4b7b405586f60154087811920150a96084809301f6201412581590e5e0d0469981c50c560aa415283a7084a2f1c1c19434884b024c1258159021203ec4028d3306820714315872f05520a943a582c5045e0dec4149432874f1a243cb8899112e4ccc48093872de6391a152c75b12c21c1c5e384eb1c8d092e6998805038a18bc084809301f6092c15c83a68497042404980fb038a173c69988050c56189c30a824b084a1d0c152424b8212092cb8244258e5e2582125c1c50b9e042404980fb1a662014315862f0c4e1854154872f04960a941d3cbc706fa0bc605281551ece57d483e42a58d121f6c3cb822f23da391c9c3890f2666214c4a988351bfa1f04285855d0ac24c1408e82a1070605549fc424b8e5e0aa44b0875b06fa1c1c723821121c1083eab8945c838b042404980fb0f2e083c152824b038a0562125c8011a5a1f643d4846d1782089c38280a52dee5c84438886d0fe2240497991711c36092c72082f10d120e9a211d15d1efd0a960848093084620141078109012603ec15282b91a662f1c1be86a5262d0a968a082a506f9083e084809301f61e5c107815906820b1421287d910022c3c5868d2d021e0bacb8e888111161fb41bc92f312ae18e48b8865b1c3637dc17f87c10a1656642fc878f0cae16dc16d955489d71c143cb81bf0776484c48a8652884b0424049820f084705641e2c34106f6043cb8e435d8e4e2412127c57910f9083e084809301f6083c3ec88010f5211b46968bc1044e029438282d1049639043878611078a0bc4344835d1c360bfcb5781b7049e21c448083a7906a37dc3e0850b271d0d76052822702b645c4a2c88fb020a21cca39830e85e334b438280a5044e541c33186612da206dc1d6824f10da21d497988cb22e2116422d8e1b084e10a425b891f1af5092e3cb83bb0496193c487891726664bcc465895322e2116441a8e1b085237dc8f58d7a841f0aa4084809301f6201469982d10e5e0a945e3837d014a3c4c7888f8b12a24c640598073004208ec9d5811505420c6c1078308854b1cbc38682a52d8e47b4012802905fe05bc710815b1d710a9611782d11a661e5c72383bb0dfa0844327890f122e4ccc97988cb12a645c441a8e211bfa1f6c17f87c10bf2142c1e8953322da3c84213878f08b20c1495f42618a161e3a125c6890d1a))) (q (ReplayFast.packedGroup 6 0x25944b4881912ce213c4b189010aca1f745678ad31c3e1cbc11c838b28be2cdcb5e8151258235840bc809b01260cfc050843d25965b0407c81e31e2a49743d987270f8219dc1ef8dd481431bbc23c86431db25adcb1f4093871608e43978395055254e43ad8e170d12024a04ec92d086a01543ce852319560bbc5d1938312ce213c4b285650e061f745688acd1c3e1c2c27487d10e5e08e41c5945f166e0544b698d6102ee05e4b60810d0216026c050809d03c63c5423d863d0f661c9c2138671120a19dc3498695044a20da177ce1f0e161e74b71926f18621f94087896311ba221448082ef05d606dc3b687690a4a1f2c1d686890c9a28a221ac92d1116148c02a879d0fca25749798b2312c62374280870b09d21f7c21a837d10ea31ec21b9645205e18bc98c8479075a14940b5934290eb01543ce8888886b222c02a879d0fca2574979843510ea31ea841c6a3280d10d62918437048201543ce892d1116148c3f28967109e25749798cd30a0213a422587370c1205ac0ab859f02f210d404d92f70c4e18bc84290830af25142445d11300aa222c3ef8886a227148c44580550f3a24b43f28967109e2574979914d10ea444a8a6c23305b21f74274872d10d21df41c5945f05724864048816912c203e4b148336a2273e14602488b8a46222ca2f509b8f824dc259bc70b09d21cb421b92472df618542fe893d2846299698c84ae911701543ce87e512ba4bcc4b1890112ca159416987dd0a0224b438584e902a2167ca139677084e1b1c2e9872f23b608e41c586ef06e25bec32286430efa35fc6ba8d6d0f66222a516cb3706822f12291c92d00aa1e743ef8523145a34c46868bf1263a14043f2896311ba221448085cf021e0bbc175971d0a4a06dc3b4837f075a1f2c38686890c9a199468f4a2d8a460154496879d0fbe1c0493d8963110a240484d8e1f24de30c42e7810f05de0bacb8e81b70eda1da41bf93b70f961c341d683bb0d1228a63328e0e906f0f748f8452394ca34340ab8055125a1f7c2e78a651a62319c686879d0fca257497996e316c6148c280859f284e59dc21385d319c6138439684b128be030c0b4818f0bce040407c8d0520a21f0488945238a4614045168a290f3a1f944b4881912ce213c4ae92f30e6e18242cf94272cee109c2e98ce309c21cb425884ab2d365a8c1c58f91230245fc050840709ae20dc1c888d3021a486a532c0550f3a24b43f28967109e2574979896526661c0484d8cab14ca2e8c8a5c0a52293517c899c15102f1448e0528f131f16447692f80b2a137426c02a51138c66158284dc79d126541d634483ad07763304383941294cb1c3411996eb06e25b34b888151036e5b745325039ad4655ea810cf8b048e447280ac09b202305540bc44e788f6139c23e488f8fca25a440c8967109e05541c891b502f205dc1c9813701460824159888f06914036372878ea017104402e4f85821e20da499c70112650b5e93696c7007a007c72942d585aa0b5a78dc15b0b3d3c560fb8e169d0b21fc3c74e53804a00ac17f84450c2a253a3a0c79d0fa213fc3a0449fa99e127caa54d33888216ea628cc510c2a188c86e4c51a1be18bc8bd4c4783e655921b5c36f06d60b4c1bf4bc79642439a5e0c1731ee12c8e2e9942896430d7c86e4b1d821e27b2583c73509612996a128e0e93d71a241d68660937709c413b81b70e26509462049b5ad320e42499d27b2e3e2572496c055123f1f7c402491d9d0a3c6a48cc95d24120554495491382fe3f9a474d2bd0fc9238e95e927a918b1f2428b93e8916f4824979850102b61b42451c50b23d6189cad5489f8d12541a44ec15112552196026804f0d0d21060f288651081222e320868d067e46c43384889a4e621d2443c37f23b521de1a0865a90eb17ac9a64871821e5c02437c7ab107d20de0ab8176905305440bb4825adfa259a40ec71f0d221ecc33847fd906a2e22357c7130cc91a0e1c690e68a470544a2f4423806200d429243c58d22024e3d987ca80ab015404988011cb508460aa868282130584b3b409380aa395c049810919a61f5c72d85c70e2a0844a528c4f058a055421185231c3e53146fd84ff0d5e225c3a08e51078a541a3a0c63d2e1d1abe0aa8c4f0d070e0ca304523821e0b14280852306b61b3cb45859e8a47140444b889b11ba23f442785250b3e05ec1d68427013611f2211c0550212334c10894a5189e043c72b809302aa0b1472d85c70fb21f5c1568bc50c7254ec6bf85232cee387ca6282ff1bf6533c27f8e510c7a1eec41289411102225c2114523858a23e447f88850b22108e175838d28c1084602a8e570126396c2e3810919a611b45e280fb855a05541c193348127042402a8cd3042220146988c4f0126170c07d8e1e812701541088805189e043c698810919a60b1437b94a50fb2108c2918e1f0126391432187a70e1e18441bc822f04fa35fc39184bd08521cfc49a8933110a2314176944908a5148e37b850102b645c4a2c889d11f623e4364890311ba1cfc227852488470154627810f0fb2042466982ad178a1c5c31c822f01f6387c13e8d7f097a108c31a8c3f2061108e7fd91012c5e046430f971281f7056cb4b91708127192c049938701f6243c364871f0e4648247288d7f06aa1efc0fb890d26420e043c68334878b1a2444442a5a4ce) (q (ReplayFast.packedGroup 6 0x3d9c86c844f21ad0d76262809d06a201543ef849f06fa1c04049943b12ca1f441d0835c898b115c04e835100aa1f7c24f837d125a024ca1d895d2412258c46e896526661f6c0a895f5098a189c317862b0b5621d44958537172e15b49f19175089e3e2243ac38d2d7221c686d8755101b1f1c87044c588ae02741a880550fbe127c1be8701125a50ec4b4881912ce213c4ae920912c623744b293330f3a203449593b1145a1db416184c5176a1eac4da480d871a450486e87550c6645f43e391788a6f1c043ce892b276228b43b687c1098a4e3c5da435d86a20bfc12595991e1e533c1ae449f80aa1c0404e892d012650ec39789631202259499983510fb61e74386933f045e0ae49b084570682203429b8e53093e1854313862b0eb61a2441a938710e2308c8f68de890e308bc39782b926c24cfc3ed87df0a16479c3e085bf02aa15742b086e5088e4ec420c812b05860fd4016855b0d4657943d6449f901a14dc22b892d05721cbc02a943b12c624044b2933301261e74125959910e20d043ed8c23093e47b45de480d8706027229bc15108ae24b415c870d00aa1c04397809d287625749048963120223744b285652666024c3ed879d06b24ec4364876d0ed2131429b86150c4e18ac2d685ab0eb6537434486450c861df441a8e3b1bd24f44337453780aa1e74496809d28762594999896311ba115c3b684c5058605441a0833f045e1cbc15c9361267e1c040498967109e24041a887db0fbe0bfc40691ed0a6e37a4438c56d106a1a24b8c89608a6f17e428591eb2456111c29b480d86f607144dd453798821f04af2802d01f246b4a5085670b124d9a22bc055013a50ec4b4881907060e4221ac56d21b50e862b691790c6643721aecb971aaa37c4113842906b90bbe27f8536849f10d45b1409d812624b402a879d013a1f944b188dd049e13a43858456849f01543ce892d013a1f944b4881912c624044b2933301261f6c3ef8c67049e196c1d08c9d0bf2142cacc91e70b7e18bc31586e5088e0bbc1be8b4d01664d0c0528f4b1f021f0489742ef8dda21d42b4872f057225843e0855d072259d41c0829e849f1f6c3ce834117be093c64e850b0f824e3c66093870d121a3417743a182a20154496809d18ce1c043ce87e512ce213c4b18901110a2594999872f01261f6c3ef880d074246d45a643a182a2319c397822f057221c45ef83a1198250949c381b70d1209d4a978960901b196c64e8c670e1a1d2c383837d169a57d466080a50c820eec7c3903919910276496872f01261f6c11c8ad1013a13a438585c10876236c2aa847b0c8e190c95b96b7128e1d6a04ed45f00aa24b40498ad1101a222419f862f0c4e185411c872f0fb61f7c0a885ad0b560b648ed838b06fe027437787750c861df492e9013066902761c5833f00aa1e74496809d12ce213c4b28565266608e4397874f0e961c1ca9c829f03c649546938b370ada2c12693cb631a3e349c34681792196091c85b4b37966e2ef66f493891be12cde19f87c10aba0f5458287c70f864e1c33a8e3a960b43148724889a8be203431380550f3a24b4568809d12ce213c4b1890104721cbc04987db02a257d42d68b370dde191c322864307a2222458280a51cca05ec28d8e5e966f054402a879d125a2b4404e8967109e258c48082390e9e1c1c1c59539111246d4582cd1f0c82349a444cbb50c822ef2406d45f111201543ce892d15a202744b2933304721cbc04987df02ca476c1c5837f101a2cdc22096c1009a07c40fb81ed259a01c401e803b00d601b45158b052a4a4e2494e4b378fb654cc3778f150c3615b479a480d812624b402a879d0db21d3c383922b101a15b43e38de9270e3412444c0550f3a2b4404e8969103208e43ef888915a2024c496872f047201543ce809d12c6240432d8b371e2a111c22087df23b60e2c1bf96c120ea01340f88aad259941d616985b50882111c11c87db07161f04b609327271e07c40fb92cd160a19045774f158fb648ac3778d05172e4adc05295f51ccd2cde02a879d125a02744b189010cb6024c36c874b0e0e48ac6f486412a0e37c2591d6c103e24b32568c92d01262b3611c872f05724d8499f87db0716517c14f816502c607c495a92cd29b928a6274870b0b8227ae21d847a88af170421d94c508ea115c64e488b8c36441a406c80d071a2f1c319917906be460a444c36b07020e4243ac7cd0f9e1ecc34482efaa0e3322127c90111ba15b441a907527c502769c191c716c5024e49680550f3a024c17784e9013a387c3f2895d2412093c5d1883782aa10d61c1892a849f1cdc3978ad1159a090415c89610d121e743f289691032259c427895d2412258c4808155070640441c8835707260d1c1a28769019e093c3e443b98256143c08141bb83760ecc1dc82ab068e47c2177c05501261e743f28963110a027470f82ef043a30c2177c92d013a343470f80550f3a024c3f28967109e259499983510fbe173c39784351c1e190c41b82ef17460df489148378e1a08bc15c81d70a47405413a44c5a70e0eecabb4435a70e1a2434684c485df1d2c38395071c1e4e2470b42258d46541a085c63d287102862b6883513d6147204ec0550f3a23a4049c92d00aa1f7c291843519560bbc44380550f3a10d4496852319560bbc04e86270c5e13a43858ba32706) (ReplayFast.packedGroup 6 0x79c3d49638977b079c3cb8d151c0e32dc71987e512ba4bcc8b84adb834243724ddc5e92699220e2e287f48faf1cb426d875a8ed71f4c3b54663858a1f5c1a087b50ada13fc3cb865b129a220c49f92130c7618f478581b71c4a38a440487ed0d46198a49ec5e5277d1dbe95b89bb0b790aae3df933683cf1dbc3cb880703ce0aac49e89b50ada13fc0d087b10b1a0e1c2f987fb12e2232448085350cb60f541a08dff0876171476c910910121814396921d14c926d63d88c1b06820e1c1c888a5114224048de87cb25be1a24a838dd8927b0aac3d881e7100e1dbc1c389b509fe15b42f987fb12e2232429a83d5127a2022155c1e70ede16346ef8c390ada0d040d0810f1779079e40387150ede16343d481a103ce1ec415583730fea17143008adb178b17cc2b6910895b741d46e442ab90120aac2b684ff070e1ec42f987fb12e2232429a83d5127b06843ec858d0e5e24f421d85c50a462994302910894cb136c5328948927b1ec484b8f8117890aae1c38c9110121f643978f811b9210ec2e28523171647cc2c8897728ae174c58295fe83cf201c0d087a90e2a1dbc2c68ddf0ada079c1b987f50b8a180470385e72211079e3b78ddf0ada163440381a11dae3b6c76c87b509fe2b6c16887150fb21e5c65b838302aa439486d908506ee05ac5d5843b0b8a24ac404889724121cbc480894111421554458865b106a0b2c1c9828f02ce0cfc1a382ab217203e428991ad03ce16dc49e90f89acb0d04abe8390936b306c85b8c908edf35941c388090f821dbc2858807222610ec2e285bd02c605948f58715136a1f6c891514b8c861e9c8f7512385b20e2c71d93272569444e3b7850b0876201c2e285b70ba635943d887fb12ee20644b78895222616f40a891230c72432c4045123a18a475c5e951138ede142c40385c503421f6c3e082d10f523b7c3c74f15aa9e25726b2c76f0a1610ec3e088070b8a1c548f585b70b7a20240a885d31aca2b7456f87db1e2a32dc0b28163256a38ea78ac79707061cbc2918bab1256226444b889b241215944428855114208740ca83911872047419f82d1271e0ce48d68e2503c638a43d987271e29431685b90c4a1971f6c39792388edf394c3b74dffa0ea30923b7d0cb0f6237fc1c3876e9c031fcc8034dffa0ea38023b7c76f0f6241d46ff50e18f6241d26ffcc2506820e4445091bd1bfd1dbe3b78f0f100d432e3b788071e1e30e408781a128be476cb1787f31ff53c3e1b991da8edf1dbc729c73710111dbe7878e530ede42fe3d890968edf1dbc40350b7870a1ec43e990b6986b225c865476f870a1ec43e98797217e140461a82c50ed71dac3b789410b22432e4b89586986b0e143ec8c350e5e17b40b09659287e16844b78427112a148c862c92b165942fe1c287b10fa6309485bc341058a42dc28c876b8d9a1daa85bc341070a5b82729cf0f1ca53c5634686709e1f201c0b58f0f0f62425c1c18f14a12f327c83ac5ed2cb240e60ab901389ee509a78ac8091e2a3e062f68161287e509a78ac1a102aa41f41bb8b99125616444bb8dffa8ae4b7c2e98d572b8637fa787c16b034232dc70381611076397e3f9907c9ca732dc703839d873a30e26abce530bea17b46ab4e539c0e17ac6b2410982c250fc0844e3b8e5e4bd26f4c703277134c62f693be9a4f1cbca6e4d1f825246720d6c5610abe1e143c4850f0a1a013c0d64c4182ca058c95a4bf1916205625e2c35102d606842c68dc902aa15b48424bbda19e581c7fc4b4d8a26059a59bc3630ddd2c1626d964495a31a8c3ad4877992221dc5e94a2d87060d624ddc5110a2606b60d686ee936b01c401e803700d6597ca4749498e16136c9cc492d89b610dc23c439d82b614043cb82c5073a0872491c37529c523d60d0816b11b7055483e488f861644bc188488982ae41f243ad53104ed20ee1a8883a90e30dd49ee483b834205ac3a0c155210d14f647a94268a6f0d04b9945238e2e18e4a1744cd883a0f4a262c71f0d221ecc41d449f844e0e0c8e044578a7a163216bc03d007619a2127c5d5269902762808948812758249c8405580aa1e744968093013a093c274870b0b8210ec23d809b0fca259c42782d72022334a16bc4e90b821c2c21d847b01362c6458d87db226646cc95b872f0aa9093e04e80550f3a34c4380927b12ce213c1278cd305ae2f141a9c15523690b5e496809d00aa024c698824f19a61e74380927b12c622144b2933316322c6c3ef870d0e5e08bc15c84571ca60d4c315875b0d124e1c72282d7189e0dec162810f04e606dc17643538f3a49ec4b1896516322c6c3e889232b32092c2138dfb1afe533c72883fb06a5115e39b81510e0249ec4ae92090706518444743538c7a0f7c393874121460d4c482424f80aa1e7404e892d1a621c0493d8967109e024c566914b17890276049892d00aa027412784e90b821c2c21d847b013650ec4b3835d909e4042127c055013a024c3ed892d0f3a50ec4b2896312ba259c99988852412213c1ae821d17e2115c0aa824e88af1cbc386822f057247b468f84572b0606dc29144578d121a34266435d80aa027449680932876257490483510fbe127c1be8457098a0d7430a86270c5e18ac29b8875071a21c485f487586a21f7c1be8155212e24ac2b68b968a6f142c2df844701661f042ae96a30743)))) (q (q (ReplayFast.packedGroup 6 0x224cb7b425384a6098c37751758e7a1cec89e87c8a2e317f4a0a43c78e224b2c01683c708e902863cb80a0a2cb1f940aa9324a2bf22c49b7515d814a3e1a8add1a5277145462d9881aa2271cd429147d182ae17b4a1346c58c8a444a35fc7d10d7e1b149dc44358e5610d28a7d1510d0d404e2f6815720261fda27cc6d32a3e11f420d84f8a29b0b4c18880f32abd448e0879036a227142ca0b48838876171444190f98eee16da872c9710ffd431601381669e9b02940878f4ca17f1c243d3827aa12f142c2df909724d1311e11b8c46a1735a6c13a50978876174283ac22f2ab53e26113946725a60d52786c6972b1a4fa249fc79727111f463e8893f128225bc4b194b89e171a443374f098f624c0276dc4f7268938a639093449c4b136cb3040a189fe0282268c08b09a137660968332922b245417648838e2a220a6ebc72902aa0e242fa96050ffd32de1628227037e0d6cb1382ec996b1f041524c918f7e10d2637c38923e617cc9e24c398a165222596c8b102cd23160aa83892c0a4a5a172c6970de61ec43cb897312e2231499989010ca20b943e548c58d2e18ec3d887d30f2e25cc4b89333120223144a046cb965a519a175c501021e1e5c162815b05d6167c36786cb24220d6a619c7970af61f34099819498371c1c3304bf9858a1daa43bd54b2aaa16da42bd1bd2412561a3e1c33503c6198a366c1f12d8119de39495c48cc71a3449c45358e1a09da290c7250ced1466998934c85d70b143cb88f911fe23f446e88850b221484175835b0f861b3442b44358f6a15b427f88c9120214d49de8834873b0764b58960c843b035c06241e7900e079cb6c821c83cf10d410e839d0fb614643318c9103ce32d438b8639196e21dc4a591bd255e31bc117827c83cf079c3318c5b0a3210d43cb933d272621da331c5190b1a0874403871717f242dc3318dde97f3087431c8717086a0e7461c8c1b0f6213fc2b687db045e09f45fc85ef255e25c4464853507aa0f7c0d18c328a331f041ce850b100e1464404821d073a18e43ed822f0e5e0ae499f852326c211142238d110fda1e3a688c2db29bd14661ce821d086a202431c87170fb608bc13e872f0572148c9b0827304ee14641898e908a3318e438b87db0f4e07343c782dd0a312f9ea0396c703ae1d5401280af04e118f6a7f84a70b7d10d6403821d06ee0e7431c883b1012079c4da863d043a1e5c6ec81a10b1a10d46eb49b585a25b1c9c291f900521d061a681148c7b0e74403821d0c7220ec2c683770c7a11b228cc6ed088a111cb24802c843b08743a0837f0fe614642c687410f2e068489889b51bbd146610e874106f20dfc1ce851917ce2eaa28cc39d043a1d041bf83790f82142c8a581e717ce1462656c0b32bea023c2de4be78a161fcc3f6948903424adc1af8bd3870e3b2a3a0c741043a2d0e1b9880690db59e44364741843a0df43f98bd3070e0684688858d16861d040a88cad03ce24ac44d8591109e25dc5f385f328ad2d0e2c681a1168534460d0821d06fa0e7476f883a97a727545e9815103ce32dc5d58d151a1f24ac052835d113532b68988b8a97cf0d4c67c4bd3843a0df40d08cb702aa2e663f990868e8316340d08741168744c4648474183421d02596d2d3125527561c18387196d274e20d84aa8c7b079c4ea8cf88a33345471288c718710bc62d390dc843b476c1788b4303ce201c10e85190b1a32442b68b4318b602947c4947b21b514661c381e7073a274c5e987b106821f042858c5b0fa61f6c40488c7195a190c3d382250f1e32bc161863d25be14644b849d38f82142c62d87db10764e3c3238b9919590bc610e90b7100e0e740f382f1165a1ea476b89d30b1a2e2c4eac56d1a1d274e5ab87db0a161f0441d938f0c8e2e645d242f185e2202241dc7db0a161f0461242f1843a0e1411388070e1220ec5f387051b9242dc3d8839d0fb61cbc1788c1b13a627545fc8d11088217cc3b78e290ff50bc60f3821d100e20ec5f387a905e23b5a719c03b00720c425f3c58d216e079c5f38cf90f5215b476b8d0faa46436a41dc8070f2e079c1ce87db043a0e1485b850b0f8220ec11387051b92343c68891eb17f138a60a8896f112a43126e4c72908525342688c1e705e3548c1784d0f8fb61ea461296411dad30963d494fa90771ec45f387a905a24e3c3c78d0f0c8a1bfc68895b925bd087641d8807073a1f6c0f38d15196e2eac10e8c390f523b5c0528c250b1a377c2b688090fde3c347c48d0781661cbc92f4c258fb6142c3e08c24843b1e5ca1a8897110a0872612cd150f520b449c7878f1c4a191c5ccc3bb07a23c2241dc383196d0e76403839d2db220ea499c5c908d920ee49990e1107524ce1ce81e7126617246128b991a0e0294087945f2c5e57d47a94933900e0e740f383730f52372241dce29073a20ec703893306e60dd461c8bab014a043cb9849339c52381c3cb89331c6509ee395827a9daf4c343fa4e2983ce345241dd1db073b20ec85f839c9bff4b148dd483b83ce172441d4859abe6257c0ea427b8d4609ec330480b859a0b2c40588590381376637e83bb0e121f6439782b90a4608bc213950304ee06dc04d95732849372640487092c712ef60b085ed287e166a24fc5f31b910e760f38bbd1a2a381c65b8dd9073a0ddc24f8baa9bb3381c1ce88090e12) (q (ReplayFast.packedGroup 6 0x1eac1148aed199250eca8386890f621e443bc896312ba24048de95cb106a0e0494b86c90e5231c49739165192531c68b28c7090370d9440d96cd03964b321d7c7790ee20eba704d4552bd6068a6d8c7a9276d35ae02380450a41345e01880350a4d2bb65768cc9998601540f34cc58e1638ea576caed070208a43c8838b198a332487a4cc5a8fa4b7a65cc5c123f52bb63d882291986079c3d587a90f220e1c6628d6b15da08e49eb836b02a21f944ae8967237a213caf992df252e1fec71a8bad0e3a174c70482390ee655048da8d1695db1e443ba8cb925ca1bd43808703197631743978aec9ad708a4664ccc91a6325bc68ed2fd287533263d88791252e1b248b24cc58f6234c41144cc38c1232fe3d48806995f178c9ef4c958e161c345ac4aed994248e45a24ae98f221f92114c7a9100e1ea43d58c95197e391c6d882291f023832114ccc308821ea43d58c95197e391c1c481551c8636c43d88ae915da1e443bc87750ee632bc4b9897112de25dc2b289031192240444a8849103247cc1ac817707222ecc36186c90452043419f83451a4e38fc6628e3925ce46b46f3811d0be60bba662c81d0d220794431917499871ea43d58c95197e391c1c481551c8636c43d88ae915da1de43b88d6b0e5217d490687ff12e625c44ba89770aca240442a8819186650e41c98197032a0cfc1a280cb023a46b419c8e3903c62074338869310f932563d487ab192a1ddc6d88e431c8e438470692611a3a330c66281510b7216fcb758447176602cc05295231ee533163d487ab1c86391c6d890e11c1a32bc4b78849192a1ddc9308d1d236a5b8c5d94cc38f521eac7218e471b6243847068caf12de212464a877724c234743ba85f30bea379c6b591e702a246d45d9921d100932be1c387b128ae19dc96f85f31ad638e44518de699471ca42f487f6992b174c3d587a91c8e390c3bc8771070e515c4ba885528be0e2c8ed815105f6551c0ca4c858f6252fc7844c739b5a36f43468db4915f3be4b19469f9b7e370c34b8db0848b091422c451d915e1a7a050d0f5198e505c657880101410b961728f0881433324661872118e6321428e8c5f0142328c8dd88fd12ea588a050d417195e43d466385c305fe330c28e8c5f199231cc6428cc50f623c244b989712666237448081d519721c3c3d395d7014201dc03d8c95033a17e4885451d99921c84a0b8caf18e643d46638c85198a1ec4784901312e2328ca628c9509fe15b428e5417998a33243d88c850aea31cc9efc38727bd4fe68dd957526e131ce87a8cc71992178c2f985f50bda32bc64a8c7327a2328a87ac803195e43d42f18cc8a1eb32144018caf0f3a1f944b388170c1a15d46624bd78bb250a2401cc850f3a200c64a93f913ff51f48e448039006317ca628ca3190a4fe42f694171989200e64293a512ba4bcc4018ca3237617b42ec89fe968f1c842f987b90fed28062ee9464900732149d2895d237a200c639947f199127fe02a8cae900732149d289691032259c427895d237a2594999844b100632bc4ff8c95239201524ffccaf0902112c6428a0113fe47ac8f3863f02a25bfc1e5817702f2043c08680a501462f5c5a396c719720eec9b39371040e1a2402a862f0c560e1c87a90ed07261ce499748038fbe321430485d123d632542ee8802a87f0d04a1cc38724e2515aa1ac721055a4a92a19c5f525c150be0ab9088a84b13a423f541f86821e643e5541d8bb61ee498040a18ada486c0508cb8a82f14049e454158f621fdaa09c23704f94bde4ac896e8a3b1e5c46e89010a3a486c3e483ad25ee32e2a04c3872be54fe602a8c84a7cb1d6c3848806a7a3142c990530983f64c229e2c265128d1d5e20e803d009203643ab5241828a49029dec70b0eb613a440353b780aa201a9d5c43709b611d29cac0b32bea08fc1b6539184724f929c6d58326564d4a85cc72f045e0ae485c48938e5e08bc15c889304ed42e685c82a0a71310b448252118712484271dc7dd1c7530963ec8c24a70f1e84a1252398fb648e213ec7db04f915563ed8554a6fb1384a94412780ca049a568c70715a146663dc9198a6f31f6c362486f8c8621ba9b8c7a128c514863db8520925b1c2c49645238fb2148a9b3c7a1270d4d4616d9552a68b1e549ca4629840218a29a0c0332cdd4cde03a86baa66b1bfca2081bf268147b637f868d2882554432043d78e5e0ae48f640bb885212f43918491091602e405d83d6a663136c2555327896e11ea992c6910d1a30f216bc70f05ad4c760f9829ea62f1a3449f95512459228e2fc88a2a61b57d40528f9090eb1c2439787d90c7211b415c822f06ee21d297cc3ad25ef1a249be52d38dee4be2261c72309865c9a8cfc7bd233d4b1611782b905412f9e15c89608613075c5f396c7061201cc0148114a57f36442b88d82a57b0e7c1e652ab8e5a12ba94ec7210e754a263ed86450e6648e2568c72b15a149be4a6956b1295498e396941ca4b35a6c258524f82a2491e22085fb0b7d48f6370847ca4371e54ad351138fb2444a90ac7950dfa19428ced19d0bd2507a908c8f723be536a8f8c5f31ba50f5e1eb91f0a40316444bb889b11fa141c2f287ff0d8e16828e6c72f054147063488942a3630d441bc519f87e2159a8cec7290bd21ffa8ccc7290bde1ffa8bec22f0541224eb4d82a084c7) (ReplayFast.packedGroup 6 0x38266ae95c90fc92ef671b8d99013a08a43c887750ee61f944b2895d266646f411c88691a164d9c3448bbc9b5b02947cb4bbd870e472496f8dd12886384a461c09d11ce0ebc3c888c319661f944ae91bd070e51fc8e492df18ee326445180a09187027447382290df61e449a9895d237a230c6d2838728fe47249728d411b16228c6db48c38f52201c71b88c30896027411488e726a625949999371036e238c3c886fb0776259c427895d237a4ab43bb8bbd014a116421386c72b46174c89985be977b0e1ca3f91c925ca2dc45c988a31771230e04e88e704521bec3c888c31a261f944ae91bd070e51fc8e492e519be34044518d22927b25bc97e93529187230c71b48e79b8a015471848e38466239a1d7c229013a1bec3c88dad1cb60ebc4718e1e875f0274114838526a625748de92091176174c1d748bba5de1fec36494b2875f027411483852b260d4479b809d04524d4c4ae9209237a1bec3c883af070a22ec36492ef0bda51fc6ae48bb8fc60d54394876d177a35721d7ce370e5e0274114935312ca4ccc1c286fb0f224b943ba87731f0e541c97386891c6a193c1d7893d0e1622ea49ecd0b127a34021d7c77928aa0ebc704813d05f6459c28d90189f0f48447094e5b9b5a38c49088e029b5b027411486fb1c6e1e443bb87751b5a38c46d2838525ca564c71381512a0e1a2471a8d130876432c2df8ba90ba63e243b4941a9b5b02741148929070a25460aa9592925301546e248e78e1a5bac1b896cc91871dd445bc70b0a7310ec71d451d8e16083e21b8e3a813b1ea404e8e5a821314041dd8524813b1ea41078d7d0bea147466883891c6e02746e18775021238748658bc323e616444bb92e0841f1ea43b98775013a54ec5e1851d19a247cc3d48e37013a08a43b987752a762f0c37f851d19a21e4444c889b2666213c10786890c9e0eb480a892c841f16444bb83892a0e4b7c727409d8f5214741078dc31c6e08a43d587750ee634bc1dd88b7118635f404e85ed0be6178c70e8df91c5e11049be863f1a4e5a6c1e98bc3014a0df47c3409d8f5208a46e1820f1a5e22dc4618d7d0a3a334471b8b1516221cdc3c887750ee6027470e84411a4e2f0c29c8e4f0f6e1c9490645398f5208a46e18d2f0a724ccc6d645398f5208a46e1820f1a5e22dc4618d7d0882147466887771132239c0d192e707aa37e451687b909fe054429c85bf0ad617ec71748c38dfa1f4c31d8729085217d44948905121e25cc9b387ff0d121edca838e4e916f1ea4a0b851d870e1ea410787d31b8638dc114863b0f561e443ba88b71a5e0eec37e851d1c3a25444038f8d1afa1ca421489291186116405294489f1b1ea46978e370eee1dd490e8441178602942fd937d1f1a5a6c7c94f8d888217ec9be85bf2d360d7c7c649519a5e17d42f985e31afa37e4717921d23ce18fc5e195f507a602947c3835f1f1d14766e18d2f162a2c4439b85ed013b10b428086fd07761f4c31d93f92376027447d88f926664ab448288dd26ce116422987250a4a081c20780d10272147245bc2391c6e1cbc10787d30f52370c114863b0eea1dcc43485551afa38742f4872908620e2c9a693d711f62f0c37f8904841f1ea46e18e370eea1dcc11186c9217238741078bc3116e029469788691afa17a4ad2934c916f0e1c3d4820f1786089c66882230d921b3c85c8e1d1b86140445b8e370ef21dd43b9838b06de3e440a885cf0b3e21a447e8d7d12ea17a497748b79c6e1ea41078bc30e5e089c66887750ee64c644a882bd26c5083e3d48dc3217238741118e370e1a0ae4107830506e209d4668809b070a22dc4239010841f38dc3d482b90ee61dd4693872f0e1a370c85c8e1d0a021b3c361822304521e441398277036e026c1078d2f10d2117c6be89610bd21a242cc95750ca1083e1dd820f26e142e63d48dc31c6e08a43ba90b919a25104a24cacd17855106a2f81510d9e1b0c111872f0aaa34bc9c3c3bb014a05e422c884da55a213285cc7730eea38dc3d482271786349c22382b921961c3439782230f564e1c18290b904ea02bc0f681f700ee038435b8960a70f1ea471b8223044e2f0c3ba870d0ee6349c6e18229219634bc1dd82b90d9e1b0ca818277036e026cab99386a86f05549dc8769276150a61c29592a82f0e1466853df8f72374249ec7b912794eb639887ab0eee1dc42fe95ab07e216249d641098bd20422948c72125dd38e671c8dbca2eb1a2c4a150f58d16464277cc5e72521391e9a982289c7301547154e378f52201271ad367265649ea6d6c89f26cd33269db8dc495d3225497e943706b1246648c946684532ba43d58e4515d21eac6d68cbd04521e4463891db1c6e0dc43db872519922ec26d6c7ab15d236bc11483851a6251fc8e492df1ad237949738e3699071e449dc4ae995d21eac6418db28ce3258c48089650aca1ecc3c887790ee219c4b8687ca99071ec43d5822915d21e443ba8e3519060e1471c8d931b5a59ec97293b912ba36ac39491bd034634ec8e483f11b0d36b637a87010e0636b467590cb16f938fe39785549c732ba43d58e352422320a71ac7b10f5608a4574879118e2476c6d583710e4a2df4664c3871bd12bb622085be95d308a45768ae898e30e2c8ed82fb075d2bb66388cc90f622bb43c8877912c62404706c38b2b950ed61da87fa98e3))) (q (ReplayFast.packedGroup 6 0x4ab41dd8e3526e2116422986990d36034412382fd265d2b2621a87250e3a1b2404e820f00be178c0f383870bea1e4411489510df61dd43b98ac918663844a9d84e10572342458089609867083c114805f0be617d41c384350d921c9456486fb0f221dd43b992e72a76541c67b8b018d1238d2564c7911ab231c48b28c6c950315b45404ac58eee4eb42708f3695030eec9d293b527c5289ea4b921a944731c46b949518df61a5c9a988e78e421ec44b2896312ba240c48091bd0e7a1f2c1c695f283ab075444ed32b2749198e3bb87712a1a04542c5856089ef1a5cb92420f997e198c10784f7070e08a437d809d0f621e449a992e512ba46f494b87291a7a31c4634466389ee0e1c4a88228841f13dc1c382290eee198c923820f02a2564a331c05f0ba602743d882290f221ddc3b8852525ce198c405c68d1007527c96f83d512e2157448093ba8cc717b46ca45258bda17cc6c1420f89ee0e1c11486fb041e027402f85d30f221ddc3ba8773248e11040a8935325ca25744b391bd109e57cc33185251a4e202c9e68c711005202e5bf91b519d9200e2f98c7c8cc7027427b838704524d4c4ae91bd2be61bec3c892e509c214966438c711b6913de04e805f0ba608a43d487770ee217b42f985f5070e366c6c68d4323d2110445187351b721a34a4f83d527a5083e02f85d30f521ddc930820f0bda366a107c05f0ba61ddc930809d0f6208a43c886fb041e0e149dc87210e5251e421785ed1a6d10be3d587750ee654ec712420f80be174c3bb92610eea0e1c21787210e5251e438585ed18fe083c69b4435870e10be11486fb013a1ec4641442ba5e64f02127c24f09ee328a1eec95f127d0bf61a3838e83d31ec4292419b8aea079a02fc05f033640e41ee405f9c6e391c04e82290f521de43b8805f11ce25cc4b882fd0aca24040f484351c290bf602f8e47013a330c0cd81e704521ea43c887790ee225cc4b893330aca237448081e908560bf421784358c82198c19f81e307160cd2217cd251bde1c2c27485c1087615b427f931f08e90bf61dd893f05fa37ba215c09d1986066c0f3805f0bf20e1c1c591db07674614b3490e883d331c402fce4703d202740cd87b104521ea4654805f070e31941d987fa80bf0274661819b03ce170402f4013885e10ac0dc801287bb02743d8965880bf391c0f487a9013a330c0cd81e70f6208a43bb877123d2531463c8c9b0e5219dc2b684ff00be25c421a8cc6876725cc999893f26ce1a2472d43a7927a4aa20f4c09d0f6208a429281e9013a1ec40cd87a910060e9c47982292a0e1a24480838505c61e44a2b87cb12de0d14902889502aa0d641ab86c30d9e1db432785a1006a0ecc564880a83d302743d8819b0eee1ea466181e7100623241d381a307aa4e7c47982292a0e1a249b381f712020e143c8877928ae1f2c3e4896f067e0d141a38579112a46b40f48d03251232e444e8b9483d35314094855703d21cdc40241e9944a289c511804f0cd634ac35593292462031c40f882110ce234c0f484d722590e9e540809d03361ddc3d48cc303ce200c48087910f6208a434687c90ad24a3c331864103fe1c9433783d5106a23cc49f8d6b070a1fec4b788950ee20e9c580855d0bfa198c32081ff0e4a1a343d8866f1ad60b8c47b8ac51abe0f745c2c155101728b4495880b06ad2c0647b8dd2874f0f54114809d0d1a1ea417187910eee2a146818aa719720e9c0a88d53145a24ac1ab83dd10171b0c115880b0ca12a163bb87712ac12a0604e87b10f520e143fd896f112a1ddc661819b03ce200c48088f3045223dc70a8a851a4a2a04364872906b2493c6b94a858f5202743d883850ff625bc44a88f71c2a1ddc661819b03ce200c48082290f561dd4a628cb91bde05442b6883512563e1cb7290cb17752a0657e8b0126ce075434c869b0f621fec4ba885512de212444a92a502aa47cc0bc80cf186621f2493c96f112a4b5a401c38512e2515a3e1c043265d0ed6220937c833702743d88229033614940cd87c319860ed46404525a6a625748de8524876b027411486fb0f621e443bc9353278e258c4ae8725120246f41da880283371f0c3d48c8b03361ea404e8389170a1ec43fd869f92de22548f9419b8f521f0c6458389013a2a0454287b104521eac17187910482066c6df869f1e121bcc7c394f92a1e25ac4b9896f0276103410480d32666225440f865110c2239449382cb06a9066e3d4809d0f86322c1c487b10452066c0fb8f8d1b724a3c39290e4833708bc3d4809d0f86322c15c87730eea349c397870d07121ec43c887790ee20a8405b93690eb6515c344897112ea240442a87cb067e0ce408e815503353e360f181f70cc636e23e1ce4711ce25cc2b2809d04521ea43bc877123b631c41c582fb0f8636e2723c8e712de4bf47234f878f623c24a4d921a9cb7541c05048e7ab760272292c3850ff514162f1824d870a22ea083d29325dd0276661809c8027116c126840f01a6135499788d3002614140838524918705aca76823304ed09163678244875f0e241ac409d8452027449e88c3013a239c1d78e5b19120e1c2f696230d8e2ef272dc8c311ce17b472d4f3787e2467c9e693db025649d272dc09d11ce4aa446183872c461b1c5de8c711b6d2ef68e188fd23c5230e461809d11ce0ebc3c88ca7177a) (q (ReplayFast.packedGroup 6 0x1a641a2896512ba259c99992f32412213c37d864f07622a2c5438ef91b3a017c646945f159a05441dbd1b5170d017e1c18b8480af38dc114801302ba2a3454481d5013a1e4434c8965266648540db80570f921f3c3d9833f1b761de43b8828700be46b202bc01302ba32fc34c89650aca02740ea8229266648543d48dc70df61e4432783b7086a351421483b1036e257497988cd00ae182471b8a8d15121ddc3b8856907ca19043e58dbb0ece123425c8560891b174c2fc924d1b390f962b48529002605745458a87013a0d141a388230b0202e447588b9091e174c24684910e4e0f92247c01302ba2a3454487770ee215742b083d5091e1c9c6dd84b9850e017a21ac1d50f220274294860902ba004c11487770ee217f421a8dbb0f6619043e48345068e15a42c0855d11e20f54433867480af14a465f86091c6e1cdc0ae81d50026027411487910eee1dc425c8d450bfa10d46dd87b30c821f242b4840d027615742c083d511e223bc43388bf09aa015c34c89652666159490a8675878619d225cc15d002614a465f860915162a1c0ea809d0f2212e425f869b0f921f2c09d834510451a6e11480130f5205746e386fb03aa1e4434c896512ce4ccc427864f089e1a6c8088c8c8d370574009809d0f6631c46dd469980261ea40ae8dc70f224cf231fc33f0c8113de39184f68af34bf499e4435802605745468a890bfa2b12182c70d22850b1e1d68807056b1c2c27482458876170423a4221913a4d9a08fc3db023d0756114809d0d1a004c44f81d4841f206c9eb41d58f524edc6dd41c582a207120e8c7b5273d057e02a8dc682bb004c6d840bf8bc2358202fd5070d56068c20c81f70e5604a4095807f229e0af405f823b0541004e1c381d1013a004c11486fb00be174c0ae8777041e178c0f392610be61ec43c881d502be1104923873526a64b944ae8a1d19fa287c8de95f3252e3484364937d09c2459404884ab18be0fac42d8287060a476a0afc1d503a2027402f85d302ba1ddc10785e303ce49842fa85f319b2057c66d41d583aa074404e801300be174c0ae8777041e178c0f392610bea1ec4114879126a625748de92970d9245946388c5283ab074404e801300be174c0ae8777041e178c0f392610be61ec4114879103764d4c4ae91bd252e1b248b28c7118ad07463c8809d0f62083c009822907764e944b188dd120208844b2933326e24d9c34d869912ba46f495681d50df6017c2f185f505c60744019845908a6034426a88d310ba4cbc00480a5038108862bd87cd026e149a0e8c6c72b51004e02f85f502ba083c04e82290f52200c00982c7044211040e8422198f235e41c4885883a3017c2e9877702ba16dc122809d041e178c0f387710e6a4f4c39a877700be174c0ae824503760b1c00988030bea17cc107809d04521ea41ea804f03a2578425b8221086a550c0504221927e244417e41d18f520b1c02f85d302ba1ddc04e820f0bc6079c93087ab0af21c6c12281bb0d6218fc00985bf0eea1dcc3b8953d012203040b3801701f215842c5807f056a074413882fb044115e63bb805f0ba605741228735013a083c2f181e70b6e004c2df87790eea1dcc3b886ef1162059c07c85610c4a5784148829306790b1e114809d041e0e1c40183dd0e6e09141dd805f0ba605743bb85e303ce49842fa87b10f561ea43c88779058e297452f8a5b14c235cca8381f70d1255bc35486ab26ce52ec999833f068e0d144a991ad0f9204a42bc932900fe031c997881f29b244aa163c229013a083c1c3880307ba091400983bb00be174c0ae87770bc6079c93087ab0f521dd43b98441037618fc9be8d2707a654f41be915d17750916009820f0452200c1dd805f0ba605743bb809d0bc6079c93085f30f561ea43bc87750ee64d7c64d8441248e0e24b7f885907a237d49be809102ce03e41ee8def1a4e03048d6837d246e435a009c05f1006027410785f504521ea41c383dd144602743d8838700264a5c36387770f52017c2e9815d0bea08a4107880307ba17cc3c882c7086a1bf42f181e70eea491c90e8151101606ec5dd8245109a4c6a405c6fd270e2e52009c7770f52017c2e9815d0bea08a404e820f10060e1c1ee85f30f220b1c21a85e303ce49844b9897112de4ccc956887311ba21249b393710d3606dc4718013248e054412281bb236a2e52122d1b51775004e01983bb0dfa297c5b980a526360914009480380be174c0ae8777013a083c2f181e724c217d42f987a919c2340c0dd8d25070e057a163c3bb0f621c8434b93e9058e243c99991bd12a64a5c1c687ca886b37d46bc81bb1c9510be3d88a2687bb0f7496f42fd8d1a24ba0ddc8a32886467c68f95aa82bf017c2e9809d04521a340af415d80be17b40ae415f8f621e443bb87711005057602f85d3013a1ec411487a90f221ddc3b8815d1c0a2b1c56585f30bea0e1c6e98d5f158a202c70a415d84521bec04e820f00be1ec43c885f5070e10d43928ac905fa28ec51f8d5916d231c4a83938318da1a24abe896512c61b2c7c49333120205740af82cb2b06193c3e581bb07250bf604e820f00be17cc3c8822912a21bec2e982fd25ce541c6e78689085e38d467b42fd959210d439286c7013a083c02f85e3070e17d43c8822912a21bec2e98ab715762e747089383085e55f44b28d092666) (ReplayFast.packedGroup 6 0x225422c8ccb1612552c0b28b0b02c600b416f897510aa065408e897710320e4419f86ff22f634a41af8375177e02cc95846ffa4c2220c3bf86a986be0cda25cc5f30bea37cc8f58d7688b324aca308bbf08da31221aece570b7656642dc95cf04961b642238df30eee144c6de8d291aee17c43dc867712de4bf49d28e550fea0d745df80a501663e921aecdbd06ee312408c912286a71fec96f92e10f7239246bb92e71be50c2602a8dbc80bf10dc58340138d5212e4701869b1c5e004c2e2805f186e11b41a98ba880bf12e4701869b1c5e004c2e28e3100be32ccafb91df1015004e1848c371b4a1e9402f8cb3058a004c1aa859112ee394c7158d131c621a6c71784b91c061dcc96f84ff0ba6389c6ee87bf0a1606ec85f8d631c461bf46e4401380263692176d2df257224e2009c69b1c5e0d7402f8cb30dfe088c7298e2b0e120ae436786c3061230dc1628d130f4a043c0098275036e0bb444092090421004e34d8e2f0e12004c465809b04d611641d683bb0fda19a471146ff86ba394c71582b90e5e1a6c717852300be32cc1848c37058a1c2471888932a0636940db83130f4a043c37f82ed0623221461a430986ba394c7158d130d3638bc00988cb06ee36943f183090d861b3c22c809b06090c2634d8e2f1ca638ac1ae86390972380c3ed83091ac61104693430980be32cc34d8e2f1ca638ac1ae837700ae344c7188dc90dfa388cb6381d706120b44014874106210d766898ba9014a017c659835d002521d63dc85f30ffd1c9e3dd872690bf015c3ed86e5088e3a12426c7db201a16fa27fc4ff0f721daa41bc7b70ffd12e641b805f1966056c00988fd097120de2f68e308d670e142f287b90a0e056c2d092010d651b062f5859c88b725a49a9445588b61b0422a481b8c8a190c35b47e3875a0eec9368e2286a71f8c2c8897706a638c4405c05f19660e243b985f50be6358c8f58ddc86a7017c6598013109e17141a98d128fc7017c41b8cb28f9f4e9499593708ed3089c1c287e30ed21d84a664769a52e1d743f140138026226c02f8cb31c620e149f9472b8d860d52009c05f19660e0c7188769002638ac4ba929a8027202c61b80570f9e38bc3ec80130c7225d4718805f19660e1496f8e270f7e0b443c7872b08da148c43a85a90b91202e02f8cb3113638c41c295f68f9f259ca1d8da480272ea44ba8e3100be32cc1c280130ee64b7c94b8e270e52068c6b183f10be637723d4c8fd12ea23fc2c8824c8d0b1a1c34283a5299114e610c81da80bf517c1c587a91c062b5c56c816302ca4ad435481a121aa1a6c71783730f9e1c2429c81a10d52017c5d48d132bea200e0528f688f9f1ea4701805f175238ac35481a1055a4354860837f128e3da405290e70b8a344a3d4ce310bda1aa43b9896f240a054425c4773a5c21fec9548d630f72389c9738ddc8ec74bcc8de859d0b361b1c3b387fe8e4f1c9c32e471b8fe24ff439e42e1823258bc17046ff8f5e1edc85f8e268d530e1c718469b8fbe201a34cc7012815017e02f8375100d19d68de929a80bf0b6402f8c371b4a043c119836d2c5e06847fb467186e25bac16991f92c764e1202fc05f10111306045802c80bf1cbc56c870d06e22b5c260805f1c06344cb7582332d9a075c7118151036e1bf4adf8da48b3f4f642ce44c19c621c3456b8ad906e25bac02b87dd09821edc3dc8e271bba453432294890396457a260c59f1c5e18e4260459fa7ae0e0426086450c86389c71185798df6524a260d3d72dd62b6456b95a11c060e040a882330fba21a494f8d63084e467217dc37105f512e6a138da484c31f6c130401380261ee46ee87b71c4e4b9c6b187290e66541c32282270ed2201c4049253070a1f6438495671c461bbc2c886ff084e1d8a009c7b71c4e19143dc8ddd0f5e1da43ae8ad915ae1bac3719507034607dc11b823b0d120fbc9b7914f1a221e3c0958013235a30dc19f9253266a388a247c3890bea1ffa246c76d0ece1d7c1c28435a34a456c4b6927a87cb066c718856b1bf50ec602b803b00720c3a1adc057111d0bee02b82d31c66017a163c7f322d508a621b9330841f06a4a7493ea83ab1a344a1415d82c250b43b6859a813b1db42d0405f841e5baa02bc15d00261ea46e3822926a625a440c805f170e027464680571b820e0cb8340578f52004c0ae805719ea0bec6ce81d50f22371c11493530df6259499982c70c9d0bee1ad809d8026057402f8b8703aa02743d48dc704524d4c4b293332b0606dc481805719ea2a3454487790eea1dcc3b891db18e2517c143838b04720bec6dd83372b2a19c407c8dc10e3a4b2c42f435b80261ea40ae8dc700be2e1c0ea8791013a08a49a989631202257490492f30ef23234113815b06b20d6c1c0876d0ed2572c2cf8dbb0d8e19c202fc15d00261ea46e3822926a6257490492f300be0dc464683b1121236721d8c2410452075400987a902ba371c04e935312ca4cccac189631202240c2b2805719ea1bec5458a8705c61dd43b9953b219648e49448d451b821c746dd873d0e76190440e82b109820d1c984405f8f5220140ae801303aa1ea46e3822926a625949999583036e015c67a87750ee61cbca8d82b92a05015e00987a902ba371c3c880570af2253202bc09d03aa1e44009815d00ae363c3da87cb1c6e08a43d48dc705c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202402a8dbb1012015450f8a3b150e1dd4551877d0f16190c3229595126a4a3c40e88e703c6140a551c643147f01546d944c590122a1c50f86dd0dca190c2b486330c62186c5138a3f096213145518d6d1e663d042438e7a898b1b7437284b10c8a2b147998f411cf6121c6ba8b751afe1e542624ac995462b1634b868b1ca12a8e32186452daa3912545c0dd0a8d28ee324864314762a1c0ef4a3b8c86192451d821503b62a1e31c8804947f1df43c58289050a0cd251dc78b0eea28ec18686e70c861b545438145147e49549148276950f28ec7634a5f8efa1e2431186330ab9296e321864904be294e10a81da947f1df43c58339027e1b743739537054128ee3218649100a18e43f981db00f201d40ce8ede944f3b9cb288ec294470cac1514a1f904220224b6c63320652546777864d1e41106e37286430daa191c20d847b07a124e607c965292231cbc9b1490f83ce36a2210c4212519148695492b90a4123c60f3801291d71c0cb3d48e7982e36ec5c38dc11d0636ca465c6d31ef922fe0f38a6e916734448fe489391262cec2fa88b2912722fc4498b40917f17b4459c0551679224e8f58b3d167e17cc02a47e98ee21ddc4844773a3523f9c24291a08e83142cae046ff8a161fa22c7c06900ca163a342c72d009e012421b93148cc71ca4a0a42fb80ca01a42ca42dfa1f6121488041cf8dea1e4c473967a83771ccc0fb86850a4501663a0805903760b7c0e785f31be9073e2e986ff1106238c0e782fb2642170c33185110c220f442f991d31bc51bfe0e785c30fe21bfc0b1816506c622fc46588e3256a09f237fc24b11c5198e2f98d8885f717cc67f42df916606ee16f8e590f822c34587850b0ba60b648a588f11c82174c02b8c4b1b82043c0dd8e2d298a170c696954b2b320eec1e8962f205106ee6e084b90a16174c2f08d7b23d606ec2e28e4d1a5a1ecc98b42df8dfe174c1c385f5100a531428593210b863374aa595992456058c36c82df06be0dd49868b6e85bf337469f87f50c22015c3318d6707a22ffc1dd810f203501663a0877300b223ac1c385d30a161f0448482d9298a1f6c16f8057107e1b1442686470c921b5436e816302ca00b417d8a7b15ea4ddc44949098096013c2b348ff94a6294401642dfa98a17d447f88a319ba2ffc34c89691032475c16f48ff8bea531447f8bed1a424b8ca0148ffa81a1c0499e92e512ce36d46218d6f109e043c41491e691e330e4620884c91d71dcc37fc5e31b46079c16f40598e821dcc02c81cf8be6178c6ed40598e821dcc2f9874128be058c6c488eb00b2046460f810f203a0d7c811818f1fde56d47fd40598e821dcc47184410ba623ac2db877f0f1a1ddca2f8163119622fc0b2954b005a4bec6c4879d0c1212044788cff09b223fc02c835f06e22e441c38de90e064b945e3871d1bd65aec98e405999fe00b46c4879d2abe1bfc8bb81b7035e073c5c88059225252446f1938311a6259445693330ca2194c34483ad280a021c8b980770cf923c63a08773117e232ca2f85d311d6058c0b2954b11e200b247fc7b105bd23c66c4879d02a21c0493d8967109e4d1c8da8deb2a922e42475c7410ee6517c45f81651196058c95a81510fb617042d58cff0e02362416c879d268e1f946f589670f7e213c3c7817700ae51aa471c5f30bea353a465c5f3154122fe2f98aa28ee737043ce877302a222fc625810f02ee214467448bf961e1dcc0b18b0d02ca4ad402b8c39116737046fb85dd00aa38b244ec5c109b211fa3b9c7df0ee6208602a8dc08ee7174c71690970bba37da3a0cccf0e821dcc6668ccf104217042f985f5192e31d445180a118c21c0464388938f3a4d1a447c10f104a1a62410cccf0fc6333c8f5882091031c649884773999e1dcc410c5f3192d202e1dd8dac8ee71dcc2e18ccf23d61f8e2fa8c748ee7333c3a0c5e319611bfe95a87db00ae1e3c28895ad00591a0605780b50e1a497a32ec5d90bc6387a2cec7170fe90b7e72b85e305bd12e68ea82de891f0504a264353a2da407428d917885bf38e41c3801305be38642f6835300260b7c70c8dbd097239542478c4912de21247c244b99c720e1c6de801305be38642f692f706a5123e02b8dbd00260b7c70c8e390bda12e46658373227234a424791ba897336f400982df1c323e0471c448f91fa004c16f8e191c7217b44ba838706a50f8e216859c8017018441088b31062002c1f14459886e136425743098e2e0dd411994830fe90b7e16f85c31caa17046948701280249ec4ae91bd06120e1c8e492e528fe37cc72488a31aed0b7e72b838705bd0d7631196c285bf395c16f85f91be617ec6bb919906ba39542e9896f112a1164665919912ee20644ba885512e6159439487b9254a0e44154833f0472517c1c5953902a239240ca865d023a078c199445982aa11621d5c38923c10d76a008e5705be17ec6bb87290bf237cc3dc85d316162c241ae8ccb091e10ec25c80570dfe2efc38c96eb06e219c49eb91c922a216c40b28163229a38f44b986dd036e072c37d9333107e194c01683ad0756091434091368dff500438193c68973312472b82df0bf237cca4591c8891f395c16f85f90bf635dca0087291be61ee42e98d290e024f1a1aecdf30e521ee4247896f071250040aa8ae885bf0d740a88e57100a0e1c25c835312de) (ReplayFast.packedGroup 6 0x1c644dc85211351128620992bc852301047da829101ae414a14cca870e724172148c0411f6a011482c906d1d4e3a94148829909420312543c04520b201041428fb49477521402b9690944f1f643ee837a91af095c9ea485d90ba463c242918890bb1224243918690573c040658e748eaf00dc3248647170919ce1cb83e08cb3196419096208cb3011c0228ef48c530e1c2bc44b389663c9a20dc1e71815086e3be878b052a0cda042cb09010a235c10d4251aa323784348868d1bc5086e584841b010a39d43178658810b106c58486430c8e39b4b5b962b1dce28ec75f82070066012401e8ed3081e1d5cb018ed904363b0c5b780d3010a21748888e9501e24ad4044867306423b0459d93ea810b2a1c754882b1dbe190c323963507a23974225808504a1086e3ab8ed3009200f43248647144e034472e8089005a03c426287570092191c324803d1da6289c0688e5d011200b40788e952c063b6451d8ebf050a3b040d480d91dce103c10d925b08263b3c2988628944f28ec14287571d8201147738ed3081e3afc1038033144e207c4338ec11dce081c3219307295a52ba513d6031db204d4b2747579dce3b4c2078e7d186639740688a27186e04dc09c8ec50eae3b6261bca3b1d7e0a1476081a91dce081c01982852a6a3b02513cc331dce28ec36e86e70c861b543228a270eb619cc13a8baf158a2eda619d69b08de3b7a5b7cec51dce1f1c5b74a3b9dce28ec762962b2c063b643e38b6f14b63b1a5b7c6dd0daa289c3ad84b8947757f417b8ec691af30cca9b468f9e661214795467f81ca067232cd2ed2c2512ce79a85311d45106e58484b308361964b1e8ede8cb3010405b86dd0dca190c3238e5d005e28ec06496031dbe3b1c76c88d718d21aa487b8ed3095e3b3c1e896b71d8a12142258ee702761f1c61b441b896602dc58486dd0dca1a3c20d960311ae31a42578c830cb2584ca86867f0c12185c1648b6f189119fe03b96428cb32c2405b841b18d2196464186e511ae1b742578c710cfe2c2446b9603193605cc7328e6318be39a264dcb0911ae580c7448e8f1d16317e2428c5e990731a4b01877d0f1219fc2ae4c719cc205cc7434c698c864c1a32ccb090836235c75980b71d62121432c961298bf14b43058c488cb33ac43728b0911ae1b7425796031d6a1df43c4807700f61964b39855d1d7614b4624468f8d1e2c22619c07b2c251a3e06e939b2c2512ce619868f18be312c58484b31e7606347514c5f9612317c20dc41b2c25317e05b8b090dba1b9432288d70962495c62f8b6f96de3cc42428f2898bf2c24b01864524ae1e243be855d17520b2462486090c862c2432392ed079d31263178d4885930b24624852d0a5e3a7a624cf250a663a825d4c13f28991a3e6198ba9008202dc584877d0dba1b943c486430c8a3b8c73e8031189212c47699257019a121c76792511dbe580c76c8e810aba04e42968d4b1a9a3b1c3f98d530df61e6c9a989652666193c345868f265d12ce3218647011611bc9fd84b29897012c07c84c09893235c76f4c33a3ee3b1c76f85a7186530de32186451ae235a4345868f25d530ce30a8bbf8fe6172a5d4cb0901e6584c03d811496df121c2448f2296133c845848b6e970b0124a074b75814232641ef8c7696df06847664b3b85c6483a586c46b22752c2e0a292fe950f01245434b098c5e3b32260c6490c8e00dc2604b018eb20b02574c0d7246d2b66135931895af02240564acb83fe0792564c8ab25bd288e36e86e714452b16346868b097124de49b837c954701e40ce454781ae151a543c0390c92191c04880f30059297e0d08eca91af190c323960e8d530be4b03445b8fe63b1a0dcc45b037220040d086a88b0f091c2c38efc8d53586c763445b88b6057c403445b88b60cfc3218645276e36cc6dd8dc50d524d4a448d33f136d1aa69c986408ce7397476182471d7d116e37386d511ae22443398ec708b609d41be8ec51d860e341c58eca88b7224446b8ec708b600dc991877d0f16192432387752bf6022c187802d06f603e4354445b9122235c763878b0eea3aa404d864328be0dec187810502aa05f466a8cc110a2116a50fce070eab01546ce46738ce606e450f875494774d2c73e4a1f83720ae426288d70f161dd4781837e8eab1d5478b48919122131409f93ae912306e436e86e50f12190c50f81a1112218d4311862f0b6e4c1452f84ab0eca3cea50fc78b0efa0ce409f81b9100e22440ce807700ea206a473c20504123baa46bc6730372235cb239617143d235e0dc878b0c8619243ba88e7061a235c10a81db057e151c76346c188621b0246bc8e70ce606e478b821911ae3b1a50fc80711223b9a473c67306061e2c3218775276e371c59a8db291af068444894311035224636e86d50c6a1d6a446c27506f919ce3218673276e36ca339c645276e36ec3468dc4898b1df43c583370506534a1a4c84d0b9d06e6404864300aa36cc3398a1f1012201431c8055098a06e419f86450de61e541a48dbb0e3e1ecca4c4673925220222c3c7f31e01140e38f92a68373191432186b1037113163228ac886930ab45c341b9950e202402a8b87101201543228a1f147613145518ac51e0e3ce409d8ef3040a18240df81b90a0639441a4871f2b2a2234448893510c6235c94781e50b0e100c33945038c8a)) (q (ReplayFast.packedGroup 6 0x202c4eb4993807200f44c983bb021e40a24c9c039006e267c052810f1ea501462e8851b0ada01424c5c039006e00f47a9971b2051150e2a180a512f726cc99f88048c3b00e401e90370a36465a2e8c037007a46ac8c9861f2345150e036807116262a0c22580370a8616540cd85d11f41150e037806d00d601c401f8b13150600e401b803d0a8615b4554861d1eaa146c7cc461d80de01b40358071007e1a6458987b1150617f42fc8a5d158e1ca46ff454380de01b40358071007e25ec036806b006e00540388fa51f42164c30e86190bfa150c52e80c505be3d124bdc0370c4e18547d1497993ae1a5c4ef495b80864e02474caff134e276c0df938c913b517c16c92e703ee1efc4ad489194a24cfc4c5488f8bbe198a43ccabd0d2e2aca437c7070cd120a699f8ae4904b3fe47b781732109057690186cf02b91fa60c3817f20a51e967e481831f5d1bfe11c8017002a05a41b746c5abf2166a275c039007a13aa35acffb1782421a275d0f109d63fea34cca8900aa2c64544806d007601c42ca819b1012201c44882d715de1a643f98291223606fc4f646999632066c036806b034e441a333d0850a363fc231fc3df250114861be82908a2b541c53b4299867e0d044e482d1076105c61ba81ec80a32a7454b8a37089600f427a86b5154212f487a403f80a200fc03f96932d2a05c414c8515018a18fca628521141e17d4515463f8c7e17d42f88aac8c7f298c2f98a368a43174c28585210bea199c52e869902ce27cc2df838902aa1b9431f852313891a6629085f50cce2974380879d0a161f043ed945f23b60d8493d896512ce4ccc4278829021e271402b938f0d8a2954523893f1499199e29085f50ba60a6401e85c305ae49a4523816707760e2c7ef819122fd18fe16287a50e024ec2290c1b90a460a6401c803d163a148458f85c305ae40a41dd8aee8a471f0402b82d104c114864f68b1d0d32259c427882928be282c0aa81768a2b5a54b49803f00fe01440b882990a4614543e0850b23ce1484990815102ce06e458f91ef00ae223c4f645158a460144b4a9693007e01fc0b882990a2a0152291c03f00fe0144b4a969302e20a642918a2b0be6148450a4523806e00f444e45158be6110439a83870c7e264c117933f0a462a8455487210dea1e7493d92e5286e259454e89f91206145231fc299006e174c052863f1552170c2dd8f910716059a31fd4671232259c4fc884f2291148602884410e6a5a54b49803f00fe05c414c87c1298a142c8f3932102a2059c1c5863f0a420e1c3e08039006e199c1dd8aeb10de4a544f48f4d1365199e0ce90e28a4300fc03f805102e25a54b49829923ce059c3ce87c1298a142c99091e702a218fc380927b12ce213c0bb87c1298a142c973932123ce054431f838b021e199c29089da8ccf1e7438093468c7f0e2c512943b104a043c4e1852180ae47bc0ce8bd285330a642f188f08a07043c412940a85330a64220873503722b742ee8aad23ce47ac28185c510760b5c8898a2b13da2bbc46389b68a0705440dc8b1f0a0628ac91c89b702ce519c61c896700ae213c58e81768a07112c2e84171807e01fc544803f00fe05c42f18a6e85330a642fa85e314850a6653185e115b905c601f807f02e22a242fa8a3082e300fc03f8051151217cc53494c50a164b9c509932114ee2a0c3808a7d0f264d1a028c03f00fe5a4cb4a8051053205c42f68a890bda2c7c3ce816928be23a45054171807e01fcb4a969300a20a642f685d915ba00fc03f82d72d2a5a4c142817100a20a6401e85ed14162a245778161070642741dd909f0b8e28aa16bc7a705ad0a66567829906a20e240b8819d2dd10a664fd828582d2517a028c03f00fe0e041c58051050a27ec56785f30bea2a4451e92e715721edc3928299158e4a5c4b792fd28d22b0214cc7c107021f645368ac1216e4b7c4e7897105a24e3c1d889010c7e2aca148c05705a238ca142c03f00fe17b414241ed845e1c5cb244051807e01fc02881ed050b176456e8055151107b601f807f0bda01463bb838b007600f44fd8acf0be617d45488a3d25ce29b455c80511566199c33486890e261c1c3878999157a2b1c3ce850280a31edc53683810f42014419f949d158101463c684fd07622fe44e7403f8ba6012c024804f0346014401f8a67095a482c22084370db2029c5698a2f071628342f385d902c22abc56f87c10ace1fa427093cb24ee2c3c58d8a8d200a2bc201fc051007d029e02680490dda1b84153405180a2029c058c5f30bea28e2053c04f0096174c3e085670a16014e2f685f51481014602781a3009a012402585d30e6a482c2208437119e4d8436c82a705520e0402887c10ace4f2c2e987e9009e012425685ed0bc62ac42709277157e2b0ca7c8ab480a317cc2f68a92807f013c02585d30bd617c456986ff155d001e0208fb5000e3d7406a803e800f001c120906300823ed40229059052a419c142905d048e415caef82f7071a417a01fc00704820104a618fb4800f418c14880411f6a001c7ae80d5011209bc4d480b0800f011482c81ed03ee01047da829520ce0a1482e906d000e0144029803f071a414c82f80d70296148403f9231082a26e483b906f014e0a6443c4521808a011c4bd852112f126e620a841320de113c83449a9808a41640fb8291008e) (q (ReplayFast.packedGroup 6 0x1ac01b803d00de01c401f8109074e4efc4b2895d266646f4784866302de1a24a838af5157229344968a1d07762a0404291d9153a148c4ed416f8d32005c01c806f00da01ac038803f0f6204244ae91bd0ff60e044b1890112ca4ccc01d8793074e18ec00a82410fbe1f4c21287cb0f920cfc28b89410586572c1d888e88213005c00a87032cf600e201dc0150d32005c01c87930f621f7c036806b00de01c49c1896312ba24048de803f1e124aa4a2b866307020e1408486890f960d040b788050e0e00ea0b7c9fd15c62274523403b807600f4112952513b5042601d803d2a0e2bd457187070cc9005600b80390d3205c400a81cf0d121a440d3401582e21a6400b80390f261ec4036806b007600f40378071135a042400a899f0cca549434486a312fe269c1a087cb129600fcace4015821205c44d6816f0d32005c01c87b100da01ac00a806f00e200fc0f493bf074e269c0fb89851332191499c823904fa0312084c171135a05bc00b80390e0e1c2c084898704421a2434681a7aa0e269a0b8d33f123e005a0b7c039002e1a6401d803d131a4cfc53d81cf0d121a5c3578a72821320a44cf4039802e29f43ce869900da01ac0378071007226c49c1895d237a482401f8109047209345024109821212e43978699002e29f43ce803913624e0c4ae91bd25e61c0c9548af90c8a05bc51091bb1582571c52a827d0e0e2b9c44f8e3482df1e7401b803d125a155452a85191581042634c801714fa1e7401c89b1270625748de806d00d601bc0388721254e1a24a83803f25522be201cc01714fa1e7499f84b90dea49ec00b933f09721bd434c8721045e01b4035806f00e225944ae8903237a00fc954929115f20e0496340178d3200dc01d801702de069c3ec803914fa28844d881ed045e574c31c817115820ddca9d8a050a02278c52a815b070a0b142f486c48073005c0b781a7050a091c34c87b105ae00e40b8898d133e04244c3816f135a26340d38699006e00f40f68999125a2244127880111e1042634c806d00d601bc038803f05c900e60d382d7002e05bc142824702120d04037806d069e00e403889fd130a27dc99f8a030d761a5c087901682131a6485b810914e5091e16b8699006e00ec4eb897f138608bc99f871904ea05c44ef82a9048e26fa142c1a705ae05bc00b829106e60ddc4c2898d130e0a644cf4247870a53e20d3c97b02df1a640b78b13150609040d38a09216e14844f441a782de069c4f482d30716005c512803d100e201415a86fe834f05bc12082e3110d05be00b824702de01bc03681a705c60d3c0df803b050a0d0488b428580760d043f9911882df069c0df8039007629f40b7810f1c01069e34c806d00d601bc03881a714fa28844f1829106e628141c281ed1582056c495889b11fa00fca1341ed8e2a00dc01e8284834f069c14889c303da476c4df41ed8d321ec4036806b00de01c41c2803f0ff625bc44a892b02a247d40ad89ce834f1e5434c87b100da01ac0378071034e270c1b989f1070a00fc16887fb076225c419f89010f9619040f641a780da01ac03882eb09d60b1c28a8595034e066cad9451580e201ac03782d70482171c9a786bb0582277c4bc82ad22a90b1e1b987950d321ec4036806b006e00f40378071007e0b4416383b11f0e0cfc50187cd125a20044a589f3117e46f444744eb93920dcc4fb42eb848246c4084829985a20ec419f8699070a0a62163c037007a066c2e3847f0c3e187214cc06f00da01ac038803f0f2a1a643d887fb2a1e25c448087cb0f9a1904344819b2a0e171c9a78af4848f0b5c00b869900da01ac037807115ce28643d8824713ae0a441b989fd007e0b441c283b10ff60cfc938424785ae2b9c34c8a7300da01bc17190b706820d3c4fe91db048201ac01c8037007600f4037810f1e92400412387f320122c0423f42858876171423e41ed8d12541c50e416f94fa00e401d9002802f150c00b805180a229f2084c7950d321ec4037806d00d601c401f8299070a1fec4b889010f961904344851480a301bc036806b00e200fc34c82992871005e037806d00d601c401f80510d3205bc0f682d7007200f400b89cf1566043c46383bb13324cfc43c86bb2055005e34c87b105ae1f4c00b80150212275c175828513f90426037806d00d601c401f91bb11f2237447d93330f2e0eec37e893f0c9e0424344810f2a0e276a0f6c2d715ce278c56087a1077614048dd88f911ba516a0b7c29106ee0dcc00b801502de0b5c036806b00de01c40f69313133e27f4280842d02b6089c1c289e483db00e401b803d0fe64d62028c05100da01c416b85c30b2a13ac1638ae713c6231c4d887f303d90b1e16b8039006e00f40cd82c7204e3d443f983bb014a07b44cf42c785ae00f408789d707760b1a275c7f30521014616b8039006e00f40288ae7077640a47cb810f014a45b44f1837713610146036806b00e2202c16883b100a22004912859509d5014640582d1076211b4037806d00d601c401f82d7006e00ec48682c100a202147338eef0b0e0eec4cf405180da01c42918593101201442e885fb0c39014616b880900a220ec372922a80a301ac038844b09ea262c036806f0b260142405c2d7089601ac038880b045e4cfc31c871704fa13d44c5810f13ae277cb9189c4901700dc01e899312fe) (ReplayFast.packedGroup 6 0x4bf44a243bf8f420efa25dc94325724aba0bdc033006225f44ce89830f460b1448a884a81072bdc04184bb1435020e58187b110a22bf4019817b01062bcc39084f701420e1494b897112ee221440c9707242626941bb89d889ef2c0c4288afd06ea50d44d2408390a22bf4041880115a905ee4288afd02f62adc0418ad50b8618445708795006a00cc37e865311e624d42908a9b23d6292c40084f715e514863ca803500661bf4329891711c229d42b68d1689772c0c3d8817b156e214457e808315aa170c01a94c5153612ec3088a7515c220042b6852715e512ee58187b110a22bf401984bb06ee0dd44ec80a1058a484c1c28310897705ec55b808315aa531454d8b0310a22bf425d80a106e627641a085f3287112ee4d2817b156e020c56a94c51536147c581445582aa1482041cb030976292c0418847237a223c57b408388aa2a6c0418a7488ab05ec55b885115fa115450d85c5005e00c4285892d23f5020e25d8a4b160600d4018856b048e020c46c44bb82f62adc4288afd08aa286c2e28b03006a00c48f58a9b0f72176c53a856b048e23648de930109222bca22ac17b156e2c0c57b84bb149611043d8844b0c12214457e87d9006a0214017803314ea24e446f88e126664ab44aa937108aa48b457084b7098e1a243d3870f0cc22bccb51872d095e0a343ad44bb805e00d425d888f24fe115249cc0350062066c123484b806600d43d1865282f705ec53a879715ed05ee017803102ae05ec42588dd14ea14042114851805e00c40be885112d250ec53a492d82a205d2210c13502723fba00ac0150841248600a893890bf005442f48b3802a22ca486c0152d0923fe00a8f3691f7005493148f9802a453a1e3c015078d23c600a96e691d300546884877802a21da3b7c0150edd22fe00a909a835b00540d6489f802a59fa44ec01524450b5600a82d491230054994487f802a3f9243cc01510fd216e00a885a90bb005497d483f802a573241dc0152a991f8600a87e090530054a50480b802a4dba1d4c01507511f3600a91b28f5b00548db47ab802a49d23b9c01525991cae00a92ca8e0b00544a746ff802a490a016c015005901fe00a807e84ef09dc11a823302cd1b161af837a8893025c22446bb8e4e4ae48cc46afa4e6166a083c10724f919ce3ce916483771efc0dd44f78de613da2e8c72d0ba108f604a823c897f1e140a44285897a0a12107c7dd272107ee0fd820e88871e5425f433181b60cc21ffc3ff0ce5026622180988d330e2c44e43c383f60f0a341c5c72049198e3838c9487730b741dc465f80ae4fc2327c057107d0c2e02b830a861b015c186464d80ae1eb2003c043000d02ee2f880ba8c83015c9a2461d80ae531a2efc20326811756458923e89f31b8427c45d1886e29922cac7132e21161e3ca90a08aab584c922454380ae2cd229bc19b257d149e3ca8f0c8a431e8c65b451f8f7231ba13dc70704f514663cc85368a2f1be4abf45158f565aba282c7db2a6513ae34190c689b71ec4a8044bf8f62543a000c135000105668f7815889231cb426d870b08761f6c2e291eb129211d41d680852a7a497c2578121260e2b440568610879b4bf444a82c50e56502a19ec3750c2103f619e833501fa578a0d2c01502ca1b842208b2280a7005462092b6803f3c244af93e8803b007439a8049009e0074257844100ca018c024804b033e4d549ab401d803a299c032804900d22c6c5468595033606947f1401d803a01940318049033e06947e3401d803a124400f8069149212fc5308053079a28440328063033e58547b89101089e43c2029c053003e01a421d8715292912fe49e85e3009e4aa40d18a4e834b0194031804f034a0b7a254d0fb08e712147e3401d8d36007432180530a46018c032819f0c0a02c4885401d88e600743088b16803b11cc52c8b170922014c00e8a070952279a00ec70f0f4e018c00c801d003e01a41ba92272d0627ac1e544a98bbe0e24970848392de2254afb4473892211cc4e38483033628d2241c7b10906178c026801b0032007400f8049237a014478489f5267223fa241c94b238911ce24885df00a6019403184730c0a0694241447380ca013c02580690a161654239449191e229c2245c3730c2102e621484bf0172124220bc7b12b3e19da029c603082e019403181a500a6442a241c04f0092440c7e4848521f9105e3018adf15a6299c2ea804f00921dca20ad2612b9e10eca62926b13c2105420b924b08fe18dc38c8124884b13649ad84ad09c6547a11ec015047a197a1b0c4a909461bba18cc37d06fe0d84187c057061d05060a0966d06310ec63138806874f193428d8c0c85d700bc064880e84d344ec057826924bd0b9603b80750d710b5e3d887b71c250b1e3c9879d1b310ad63c9879f25a90a66018802f1e8d05260a48a3a852300546208260850b10a4391848a84e300543c3892125e9093e04596cf29d9026611d80c30131091e293875f0a3d07b638b827104ee06c40ee41e985b20cf20d3d0cd0fe643420b8c85d1fba3f842418fda82df1cb427085fb2b2d0426a6a839280e3015c8ff406fabe601b64b792fd24f901ae698947e80a348248de8504807f0e1c948403d8e421cf201dc239071654e201cc96f112a084201bc7212575005e382931a802b014401d80150d32005c01c87b100da)))) (q (q (ReplayFast.packedGroup 6 0x449249fd0d303fe42f245fc2d9117d24f64368d228fd31ef42b147e792de055c90287e682ff3efc83e817f20891e9649e87e90f4924f67db903b031a422232ad3210b86195249ccb510ad62d4a229c6f712064ab422992f90e7524d602b86450f7e53ea2cdc5070bce166a389c22f0c861c4c37742718f1609c2160c21504be0b0212dc25b036306c40ec492d841a00c409b950a922b04e409d8ff4914b035cb3384a52d7d228ea9f95b48d7b015c9f3442b8856257435e46b38f521aca25dd22f0e7212ea331d5f723be21d224fc663093e377c2f38e0690bf3e948568173206d12be21b8731095d211e8ef92908a83150419c43d38942274c1e947df8db21b4c024804f0969127e2f6849e8f6b010c07593808ec7055c5a046638bc617742ec8dd48bff00d4019802f1ef1152e4ee8d6b13dd105e2f085dd1aa90f3614993690ddd057644a920502b9014e02b82d306e6152a028c05100a60e2c5a242918f7217cc3fd4053976201441c08bb500a62e942f1893512de0a4448a8bb2852301441c08bb500a62e942f1892d171a24d44bb88190f8248441c88b9b0682142c5978c25176a19145d6872500a20e040298ba50bc624b45c6893512ee20641c88347068a48445cd83930f6225d442a899d134206840aa88c51dc606540cb8761059a17fc065938116da1a4c2be841680a701441c08bb505222cbc0298bb3079a25344b792df175a541c5d886890f62507a029c80100a50a46029829110022eca148c05300a22ec4168872f00ae0e045da89a324222e6c3ed829116b2198ca6285c108762e343b785f32ac50a463c98bb50e02471c9a3895d175a46f49bc91c91719014e5da8bb1175e014c5c685f30f720a444bb881912ea21544b7889512e22404390805107020554afb8b2f05a2211c462819507221d8408e833f0f9246b4298949f1759014e5d7829112e224045da80530ad22ec45be87b10f2e211c3e44053975e2ed4390805107022ec40298bb30f264cb4a1b40538f822ebc148896f25fa014c4b988cd0ec62e6c2fc94c52b5e4f445ac83d5050a2db23b1cbaf052225bc97e8053240a058449c4291976a1c84028838110ea2e343b185ed0bea2e6c1488b6c8ec701441c092911769014e3da8bb480a3014c5a28bb517621ec40288bb30f2612341c2876b16fa0b0c337926f0e4a24fa148c8a3127901465d88051171a014c5a28bb5070a1ec490881550be62e6ca2b943912e225bc4ba8977067e0d04480889510aa20645978357145a06540cb839305a21d84111811d016e0aa4ae5925d066657c45d6877d03c609f435d8b6c80a301445d28bb50f62014c5a289a30f8248440aa8b9b0b86142c9e8922b05fe2db442f8729117a2cba028c053168a2ed430487df17360a445c6876300a222823b1c053168a2ed41c2839106822cbc52f852285232ed40298b45070a1d8a029c05317621e4c3cc8bb31e1e2cba029cbb1176a22945d9869b05222e341538053239122965da838723b60dcc5978341176a1ec416c8391114a228448091bd2b9624f249fd5cb175924f696f8bac8fbf1f7c5d84939a84e2df249ad457176124b63dc85db070e1fec4ba881714022df247fc05706e63b5a45bc44510bd211e34486912a0e2eb23efc7df0a022df23efc5d92822182497989072b12066c5be405392de481447f8bad12de4bf44b88901108e2e941488b8d238e2d642e08053175e1a4441a8b7c80a7268c02988b685230a444b7920525fa23fca62944f16b11ed62f685e30be617d45cd8ba5171a2db4a6293d116b22df49d28bb285231f0416c87df13461ed42f685f517362db48f3864d0521211e423891792de245697e946891ff4a145cd48478bc61ed695482a717591d8e9f08b7c8cdf3c54a1d452b8bda0e1c7c281570ec6211a085c7b5251e2404085866f0a561f2229ec19b0a7923ce5178b0f098e2b7a470c44b048242c4a3d8f76889b1c8411382ad070a59e425394d112621132153c73304720e2c0fb945f0d325b0404882a691bf01ec9fa421f8432087c18748d981820adc8be48bd870a4a5c8ef946091530bdc0ec44678462119a44dd3ff116a1d0c3434343a4be0d0a447c0432242100c9bf48858f62175c3fb486d8a1617fc00a4865885a214639093a6834b08e4a2f838b014e06923f3c5ed0b351abe3ae87670d5d1af63f387e50d7a1d7494344cd8bae13343fd92ef11fa512a425c2d106151e8e22091eb0bfe22f492c44cd8bae25d444d88bb099a1e8c304884b0142517c0d08bc6909725d42eb87fb113622ec3dc92e128ae22a41c982a90076212a3eac15b12551aae3b68356899b25d42eb87fb0f724b843ea84cd28ae21440b086aa906f20dc7274851a3b6058442544cd8c12165c2e587f309991f562cb8609177d133626689750faa175ca2b92e10ff61ee48ed884b99324b9c63b48379bf24b9c6be47d5899a25d4355c5d70d561e8e39288368d57476c05044cd8bae25d444d943d0bae25d497744a7844e1c84156886d2d590aae25084a7099a1572109c683260e10920f7ce5f210d050e0f786ab05550056a2192db042607d41f887bf0e62219447f855d233e04ac0a187ab002a12d23d0c121095d1bf63ea93888cc302cc05a8021288d194e01780351f363e0c3e38f948a4f3e747bd866d1f4d1486045816689ef0e1494b896f112a) (q (ReplayFast.packedGroup 6 0x51145f44add952e2a6c25e8aac95ab46fc94b4ad3a19e04dc7fc4acf880e103c8ca4411881210448c84acb9012171c4024ac780aa305a561cfed207a05cc7ac4ac1a60e158a20dc41b00252afe2068822824f046c08c9485024d161620685848c17182c86c48d781be235ca9849d382e6407222fc45f13a52ae655c8abd896e28ac3f990df0c16436a55cd1010fe64362530c1732069215e3d88341058a0e1442b95128f772954052951c8c7f1eec31f49f5ac5e046428991fa8ad715ac53045a18de627d2283c5070b41231e70588c71a152ade1c69184956b1ad41af90e6811f1cb498c902f011d2ace3c9879f18412ac64929469289e2d7a556c05519e92aa611c92c69543034482d45e980aa363a04ec72902b610c42f4809c8e7f55b439f809b084e4c9a54ec1cd050d2a6e40088208f535434a4343d3a9fe0f4a215c7b90bca141c215409d8f52027453e4a9780aa3512548c3d716a12a360e88c868da314bc296906a8d571aac36849b38882286c11a89b295130474a4642718e5e4d8413840a7888e1114053802c950f1b3c25d46758cea2572508c79d142106c63838c1b10de1d0c0d84a838d6a1fcca434a8186ea167253ec3852c0a4bba342c6852c2929ee2e292ce94ef3fd47b2817320f529d68858a738fe6437a374c04105d512c636f86e9096129c63ed86d90dc210ecb6b4a6fa0fa060c8224a4b949643a2536c52f0a5a412a52cca5920fe063c81d4161979e058460c45759a6a15d46a84a6982623fe24a0c085075a2502532d0d11ff60b9c8594a63806200bc7a54a619a8215c469a4a5594aa33942ba8d0094bf297c2ba856b1841297e60385711825160e0c2908686630cc4012858294bb1b6c371875a94b3060c0c4904694ab15c42b58cf093931d3c4e449b38fb611044d98a1a838f071c0da4a519272131c5c0856b1721271e34b86408f43271c87343c187821e82527c135149d29360708a4d2275293e09d9042949b4f5419d4a4ba112060482944a189422b440904a498e2a27aa0dec77103791c4e39a8712948f01dc99b4a4380ae53ea293c02f0a4e020a520c133209d28f6326865694771cbc3b745a18e423b6c2d04a37a0a243ec298910687cb0f946c785710ad6371251ac4910c091da637a87210ed128c63818768945f1cbc15c830529ae5ad2515d1072216182c8804a25842a4242510c231005928760798b2c86b71f6c96841cb83960d6a359c5e50d65226e3a2889a94371c3496e408fa63202cc89d808f09611bfe811909f02e63e42275cffd1ee605cc84441e989d643420a7c2d9066e053ca5396090dfe07a2489d073122642b244dc74d0ddd06be77f81af1135286686380cf1ee12856024804f09590af61c390e885770aec15e807e94270e1c2f18a1292b325645de896f0d8e588a509c60d102e478a508c79f18151f5e38587d6899b0fac114415d82ba0e144b784cc941f008c862486b861e0dfa23dd365051910e623d843910d50a2e37a921e84ff09fc14586ee941b061c7e04a0ba4660de2257c3f1095d282621b936493af03e4a3a41078e42041a07ec78d01f91e6e37d879a882f178c20b47a38f46479a226c6f7089910562e0841481bb03744eb42298e5a08a2454c217115112fe3bf84be92430124490471b8f4e1c6a47cc389286d227e1c5889e8edf1f6c3b748b98f7a23e2423c389108d0ffe45c83fe940f27dc0b540bf9aae178c05f4a0590f21e3a423c84706ad280e81690a302e63e72500d3cb2d46159a4fec2f3090e276a4fdc35f132527e637286dd096127de3ee9420905b07f4aef882c93eb556432849f3a3523e94227919693e3535cb4d931913df10dc88949eda5364a8401e4881ad36220498c49e593ca429239ccf9f0e723e9a4f4d0c901a6440a4f2d0930e7242ba3d0c4af0f41274e4e9914493c7551439f49df8de61be402849db9f563d140b98fba8f4310dca8f87a108fd276684390510306442a4ebd6252a59264e1be837b04d60c3a4bec97d00a125ee4bd8992836306c437749d38e32097437749cf8da648f24e4c4a305191a9613286a486d70dac1be42f3a0623e7c0b990a483670bcc0d9499fa9524d540b487ab133d271e828818b1f8d2716aa592c0938703143d2446588fe009421e8464937f0b4c9ca44758daa1b9423a49b986be0df22e6c5a70b9926de168830c936708c438249b190f20c324d6d055221e060c84543a380fa01e42c94267883a0e8c89f425584ce0952347c68f1cf526a682890e70302421a043c0a90156021a4d3c30304e9269604380ae84db3ffc7ba81732115096612c826c93471c6423d49a1806200d40178f4e862f0c5c3c786e7054526664cc80d3019e3db24cfc0910961261e4c38fc2933b060483e4983896212b421f83f689a7134c0698982905b0814106911485d70bac41693b2835306a456549999ec6034486149939f7a03247b1498b9316263606880cd1e85262e7b680c91f85261e826818d2205134e9ce84d31f9d1e6e9a9879b296926165af84bd16e1260e0658fc292ff013c209807e92fb1a5c3458bb892f7032c0678f42826304e4098904e92f31c2c9d5495f806a4e824aac7870ef60cda4a7c7850ef604fc0a68560817f176405f494d8fb618024a0c6d50dca11e20fec941129a082c0fe9126929b250488f8201226925060ff820d0412) (ReplayFast.packedGroup 6 0x213408188050eb65a1c0dc8419063a15741c384768a43021401a84a1a0b63b4a081c78b0f12040c3ab87a4892f190c324826b0606077a248ced301a63b0a23bc085075a3c7448e8524862f0c6c18b445788ae239c1018eec880f021420384091e5911ae424817c88c7086ca69445791ce3bea21fc6e50c92191c0b2885a8837198431c85ce87db3b6409a8e94808b01140218e9887d709ac45443258f16190c324853910d50bae75b8e6702e63a320a0c2eb003a01c40d880572a1a05044db42f981f21482175c7d9100d01c600e8ec900e206c417c82eb064a1b4c371841b15fd0c9606f88d70d010be6038953d0362015c17583eb064a0b4429182f887d754f40d880570c0218142d285a30e5a1a1407092ab27ca106440387090b8a497c88e8681094249b403a86b70cf60fb450243258e8a0386070846b0d010be630185c90a9e118c9554071803a01c4a4382f9064a0fac40387d9225e1f0430043eb836256443004325803a01c4a4388070fb25cbc0d8805700e2007440387d905f2521c168845705a2015c30086030f822bf42a781f10132158a17cc07105f2007423b42f98362148c038801d100e1c24192829302fd01c61f58071003a169c0d8805705f24dd4300810129110fae00e90dc85f305aca75926480e301c407982eb02da169c57f85d50e121c2c2e642eb803a06c402b8ed7100d01c60b6801d0362015c86e82f126ea2bfca9093550cbe01c417c83eb05d6294a1f5c16d04a60ea418a42f9842e4dd41b2816d003a06c402b853503b60bae38385d502020c5212dd293124900760d0801c80cf01a4033881a803b096c0d0843f003a1f64959401d83622d0c0d8843f09220df43f987f110120be443782eb092e015c00e860315fe155492f854f07d621e224bc50b092d15563018aff0ba2447217cc43f06fa1fc424882eb03622a0c17c82f5060654340d888092b22015c29187c115fa0a1c3019267009a0a3c47d449183622d0c2484497a3f632b2248c43f06fa1fc43f982eb1012180430284410e5a12442de911d0a262a0c08a806514750bae0d88b4305d615ac0d842eb83620bac2c688070fe60dcc3f88809064a0a4c87389d5220e0e1c1f242eb8362201c1b987f1101215540d8880706e6202421f82eb2bea28d40b542eb8362201c1b987f10fe616340d88057101205acb7f8605064a16cc248872d165a03e432b813105d6125c13f87a0892f4aac58796b314b90bae2408fc700821d643a9849709be25ec863910d21f60f2c105840513420bac005866d0f420a3c7b045558aaa0c922b1c56313a65a42334c5230b9115d62ac85510c9d15ae291816a864b253419245558dc61bac36d8a1c88df15ac2ba44559f422984854443f83620ddc403441b8a460c9212dd61b100d06c60d8825b28bd0c9630092c90c09096e0d0825b1d8e201c0d0961b04b72024192825b0fde1fac2d394a925824d540d887dd15fe22c45348600864b0c9412dc1a121ba2024403870903620d7c1b181a10fba096c9aa94a915fe180c4bf83610f5603e43d0425b8362201c38485b312fe1cb430287ed187106c60d0843f06f23b1c40488070fb210fc0d8931906f22b6c0d0870908362bfc526911d24be489caee807700ea1d6c86e87eb08de54c412d8601095e180a20dc7090fb20de48fa8d068363202421f837903422b6ca4390dd1d92201c3f581b1196a18020d8c80715b610fc1bc81a121ba1faca43948521b64d0c76485a523ea046c08c82a500f601e401483cb0362106c7b387c10f75106e009841b03ce32046cf845516f511de86a899d208910fe21f81a11d8e155421f81a121ba1f6423b86032a7617222aac43f034243742e58477887e068476384768687532c1a14477887e068486e87db0b4a349c404443f944e0dec31c87ed162632d4589847706f61fb43f98a2715b6068435a826504d6097438b86391012180c57f8685068621a450d925f12c25b5c21f807700ea5a342aa86690d6e1ef496d8af52a7e21fa57ad2db15ea07d44054b138c0211de404837b0fe61fb431c8a2715b611dc152877f0b7a1104589447786f61fcc17f87ed0c72289c56d81a10d6a09741a1835b08ee007430284470b5e22ca56dcb1906f24dd456d4b1983422c649ba90dc963320240b6816b0b660dec31c8d26962f17144fa42f185e2521a589c7c10c092c2623584f088ef4adc1ad8476874f1c2c4f542e785ce0e9a560d6011581293e5688b089483293c52090ce961f297433d92aa961319349bc4b038c8a1f6c2209476960303cc2904aff8e5a180a57ec7c106712be692583f495ef1f1c25c4af587e21fa2579c29306c12bc62e387152845231e6168d99118e2e82577c35f06f12bae8bb84871fad2b9e0ff813312b52b9699790fe93a7019440543438e121f643a280e1068521be3a28a4c84b7096c43786b68c17436c30590de92ff1f7459b4829890e4cba137c25d04de1bba37fc6ff071a11c2353c55f009e20a2209c7710eee15821e3cf8b13a64262043c47f0e56021a0e4cad50721070e02796a308260e7c4bf9257079e0f1c35381c903852b3e2068401233514fe2a4853e94d3202c4594131826229a409a8fea88231f1c805440b959e10448d3840b23152b8e57190ff081243b2571c40d080e43ba567c40d159d2b4e87f87c72209245648a8ad295c3))) (q (ReplayFast.packedGroup 6 0x5a6c05b816f0e5a11043048105000e0df4004c7a906d5001e0228aed0a2613f4396844109021f6c39b8351121a20fc47883810dde0dfc3a787070e960b8c4cc840b000e17cc20c80091a0636345ca845b1bcd00263d8840b0f2655f435f8507072203bc19f8347068a2b4c32984d5265e234c00482ce88332e4c6f28d8b08b63402003c99909d654341818115000e41044d685ff025e082c9979102820b057c5568cc90f26125c99e815512ce213c08293b71919041602285130a221dfc3ed890d107e1bbc3a5810503061064195812d00f619f2082c4eb020a4edca408b86894301142e7816f076a1cb422086150fb6182425084b50e1a48741468b2d0eb65bfcb5986a30cf628f225ac0912d3612d41be816701e6437c86b90db0be60e847fb851b19c912d602285cf096a0544b4d80b70882120439b84d70be60e1c107874f0e9626642838d03172a14861d080a513723da2283cae3070e2ac4abe895d0722214c19f8347068a2b4c0c986530f8513a642791b489af01142e784b50882083c3a584c5a21250e43e3910e896b054426285f3096913166c58b931bf23404a1d84c1814a4f3a25ac3870967437c4dc90e8894301140a884410fb6057c5568d27092f33243c9933d076f259c42793b7076d005e24b8bc31a5e37e46be8dc3002e390a24bd4191561124653f92f088f71c3411782b9134e0c1223bcdfd0bce3882149c2932d360c5c3d2832b0e5e4b12149c70d09d6314409e837b0f4a292c1818289052609d223ac5f31a8d118e2fc85ce802f46642148973255a005a22dc0a507763daa22bc15b0d5510fe3d983ea851717b4145441b8bda4a1447e945288333d5c826844f2091036602280d908f5101e2f691f087db543408d81192c5e01cc010851315da270a1f5c71f1e150f967e29108877b0df4b77439788822c1a1b8c32b22f90dae5378c5086932964525432598ee12f463143218bea354218bc317064206240c88fb686430c5c84481851f910c5e8748a0d20fd0bf605980b5004201cc09687a485d70114b4f42c9808a30e215ec0450b5627da138c41913c1099e022826f223909462f28506843708e413842138c120f92101c5e3057902163bf808480cf082403340fd8efe03f20dcc5c5149104d63bb82668017010400541038b8e084a078c135111d0376304853c810b144c44f4067867e20b2030c3890cc5011602281a1020501160818045010a0eb437286d50c8a191c0788f3f0372018423a93110c4213a457c806680c30214081804500c2399c10180dd008a040c61f8085075a190c78886a90606587c4a88d1a8407011479a8103010a3a3428d821b01bb113c31a8f2e80c3040c06e820300c103c60228085075a06e4128847501e106e6319810281e3191432186b10e6e182402280851e6a10241018e6704a23cbc22780d109ae234c02286450c861ac410180851e6a10240818035037254b461f80f11d46444478886a906063c141028eee8373011479a80851d1a0bac28d81390371094631a81028373191432186b1100218246768ceb19e233cc3ca86fb24f625942b2825107aa0bf40dc4251808a3cd408180851e4e0e5c1de8529175212ca101c0452d3639d40208f35020603747468139010a51ec12084090e6e00d478886a504d63c044158eef040621f210dc6430c8a58c2088cceb0af233b2081c0451dbd019e0228f3b0c8a190c3588f3f1e6a1df43c4855d1e4e14b412840618c8a190c3588045010a3cd479f8e8d0a360182022c10300ce011403192252645019e02281030222019c027804d00961df43c486451212163c16494ad153d0446081801d1d8d040e31586dd008a0124372804f0c2a12d43c4877d1212019c02586430c8a189c1648aa515322a7c51c868d0d1d01160818ec70fe601144034103834201163158627008901863218645115e0182022c62f08b618bc0228ec680c3190c3228c72808b0184a86861500c20114081923b098a040c4a086e70daa173cb17843f06062232081c9410efa1e243c587750691018602289410c2a1b943c485cf0b7e10fc0308921131659342038609010a00d43c586430c8a0dec081964b14b60c3c1908e711dd2201439b8ed31cda20a477141038dba1b9c51182a080c301841be82b91009018637386d506fa0dec13a82f708c61e243be8561010a0eb4322864713f20feca5e40458c2a0184afd804515ae54343d24045aa1a125c354861502061e94a6b844b07da115c24884070c12021401a84810436011425041038f121df43c58775109a106a030c6150dce1e2c0308a5b278a09941bf836b02060c7418740618c2a1df43c4878b0eea044418b8c4b109a173c225878b0eea1e243be8c4b109a593420386090dba1b9c36a864513260dbc1c088050e6e1d6c3448325037209ac1b8845700c2535c240935b07aa527c1f589dd157614ac53c43eb88ae12442904061892259342038085006a288c73880611182135c769431782221df43c5831713f60cda18bc61502050446248964d0c2a182436e86430daa191432483eb08ee130407483170b8220143ad96872c5201dc088837102d50c5e6258407010a00d43be86dd0f121e0c32286470eea5a6ca7695f513f201dc03a83f510360c5c32c82c912c23ba44ad8e7f1d42146c41144778c2a1df436e87890f16190c36a86450eea) (q (ReplayFast.packedGroup 6 0x349a1dbc04510d10e86022864e86d7011492f428d808a0a3219dc0450cad0c560228314865301143a44323808a156a17ec04506510bde02291ee85770114a9e4293808a546a10dc045067505de022854e825b011437740c3808a1e3a03ec1431121001e02280070b82030c0bb8e1d1b3604b403e821b195202cc0b590b70f823aac83e8c2f100a0df45218d272bca10f4405421b8b820e1c10d8d5f0bea18541c590e88437011421b8cc5100905de061812d00fa001c2e081570bda05dc0b58615211105de1c385ed02ae14a410d817711fa25d4add947f25be20da10dc0450fba17f484490e9100a0d9443441778d82509c6a140c3825a001c2e080c305260b1c0bb87e512ba46f4904821b0f6219dc636815509ee1b241d7421b858e38220bbc0070b8204b414982c7018605dc565421982561a9a0bbc70b1c121ec4a34838702ee09b44ae926f055217d48de821b25be38346ac40c380fa001c2fe880504520fa4266872d205e1c2c21b80c101861f040d6812902560aec03f802d0fae08641434293883604b2133cd930c523652096c15f000e17043aa8cc928d22574979880502ae1b0454b812d276e485c646412d808a147203ec0070b821854402807d025a099c6cd8dd3178a3872133c19302ae0bdc3d882671b1a0a4c80942f79bf21ee43fc4293870e1b1c2cf412d8e16106c02282c7025a1ec41498d83070e09b433785f50d92351c3398437041e323a149c2c7025a0a2e2f9826d922e56ea03ec2fd02be3324a34895d25e61d542f3807c84cf166c47e89752b7505de1c3957d072504b64ff8dd081df1abc48540b582ae0a2a03ec157284e166c6c7405b9c9e0f7c6fc40098e5e2f9a003c045000e182440287370c2a173c077863d0c961c1c08283cb00ee01ec03e83fd083e0024b6383ed069e016cb4d80af14e21e9401085bf0a1604b2004c1050c1202d4004864b06fe145418182f700b709b42758825122a29dc10687c719921a842f988d500b50416012802b088a1c12077c0450b9e201400396a302de1f6c30a85ad01de5bfc1e5807700f64dac0bb8d27077903be0228007100a18542e785ad0fb6349c02285cf2d4605bc07781048327101c23b41799c36179c6fb417781f24ea4ad7812c82a723e43ae8761118903be5428c388167055c0aa8ca8814751a4a1d944f19e101ae566888680bb1ecc1a286950f95001e0038529100a1cdc231806b0b9e142c02e838715c6028c077815102aa479c2df844702ee25dc40c839107260d1c1a28341055207142fa90f302a627a401a969b01663f24120804110f905de28585bf23ce0e1ca3f92df18f235cc3f088f10f7a293c45b933a81df2b8c1c3852901de064c4b7897512ee212442a881902ee05e41c88393006204dc0678345068207142fa87b50329071602285231805064e1c3850b28fe4b7c6a18d730f7a1584a8681930cce42020c9c04519c21f6c2d68d2716e657d429040ef870e1f6c29484410e5a0ed48f3886d0f4602dc077896f12ea25dc4248855103205dc0bc819307220e4c0188137019e03ac1a2895a81df011496f8d250742349c4dc88031775028e6e18d2f014605448f38d7d0bea51fc88490f3220625bc227851b08d5028e1c380a31afa17d4a3f90f3038a440a051c72d10da05bc72783d515924b7ca4f82a912de1a244b08849236a2f0a02ec0450b9e01ac402800708c614a4304838715c60174a34957d23ae25744b38391072646f4429884f068e0d14a3f80a302a205548f380ef0a462f2a077c50b034a16fa051c17702f203bc01880cf0f6901761c380a3289e01744ae896902a205548de881923ce51fc96f83931ae231dc15487e1149d028e1c38cf1287625748de947f25be24f466f405d870e14a439b944f12ba259c4b491bd109e2064a3f92df02ee05e48da8391072600c40518209026e099c52b805d15c9099e39b886d15f621f20e2c44f064625ba0bec5ed02ae4fba077c1790dd2064a00bc5ed002d01ae0228805000e118c2e7815f155a3324a27895d12d2482440c93b70a46305c10891d7191a0e044868151159a03ba00bc7b10f26472c9424007808a20140038017038a18542e787db0c1201ac0be826726be17d43c98cd90e024d1c6938d4d088a533a133c6150b9e0dac566829282fb18542e787db0be605f4b4d82670b5a0a4c1c5831684cf17cc38684c521be1d0c133417d8be60eda035c17d1aa2362c0358df882fb2b8c1c385f30f72442487991030ff600d44b7897725fa212440c839307220824069813b0922146ca1d817d089e34ba0e2ca9719920bf42f88aad02be1e4c99e89691032259c4278615076e5a6c0e28293062e5bac1c091d7158d0ede30a85cf06d613ac14996eb07d90dae02287db0b5a349a17ed3b71b1d005e00388050c2a173c1b582fd15c60edc1c380170832054c9af85f516ce34d448c945f18d5054e27594391ee64224881950d068e0d1401780d102a6256c82944198be650e4add8f73221243cc88187c512de15b422792fd0fca33ca00bc2fd002e35445c98d010bea4e8a00bc2fd0be61ee42758c51002e0fb41819078876f2a5c55693b7170e363c05285f11ee50bf6b4d82fc86d71854082c15101de0e1c259935f0be617d45588b6709823362077c15f155a0edc5584007808a201430a85cf0fb612844d98aed076a) (ReplayFast.packedGroup 6 0x82c1ed80ba8ad3185c2ba409f813e30b42b48bdb189e17b40ab88150c71163e44c8973117515a604f8c2d2422313a04fc643189a027c0d880130c7a163c483860d0ad2183c0d08abc8c87027c34d463d813e004c2f18c4e8b1f18f462744a9834229d204fcc13013e3134254895d00aa163c31e44a9a876304a04fcc130fb6027c2e18801189e12e41c3858f0c86188c30f85f90bf6440460084bd17de09140dc926b057612a22c7c5f31022163a321c5c32a96442c8c286350c6630fc8d590370a36465c32194310795190e93095cf110606e4289891a894f1c8437c82ad044e59e425389310e7d18f68de92090c7209345ed458f93ce178c2fa80131802163c8f44639a5520a9c622444f889e2a82314c3870706319a2a4c5490291188670f8d5d070e51fc4b78977112a20641c982ad17420dd42368ca7042230b2106c209041a1cf2309c155108d0dae00a92a481330dac04c45ff8a2a12d22fbc7d90e1210f22f7c1a102810fbe3e092c703ee068c3998c4704760fbc45c88e9025651522f2c40d0276207a2edc5d91861175660c85f318610e9601283a513491506b4d8293263103260648fc88a6b1c2420c451796424d5a26ec3870cdd05c60328063033903d60b88fad0a3603d21f8c4bf05a215020f3c1e700250f66348868b1979079e0f3801685230d1c1c8417d870a1ec44e689d1165605541f48bf70e5219dc2fa8dd7254a25cc4ba943905860b34104856510aa0cfc1a38195032e047406591ad185205f443e91c112b505f61ec8693293d02362f995bd0cb5014e30b8613000d00e6245861d00a5005e01c8c81011a005c6d4817d1b4e284415393471b4105f61488da30e1200e46408419002e36a41c381a1034a36440d8817c852300e4640829106ea2dec6d494350f6e0a9c6d042918072476c64040179b520fc46d38013011a59ec4ae91bd0522005c6c84291870e0a421f8c0391e1e320201cc8091b5200e404680130f2649ec1f8895c8073369c6d48039181606840a092111b22118c6c285f30a3e437c1bb8b7a80730e0c26e8da900720a4226ecd91242236a2148d2df2866368469c886d052236121f8c389237a4b7ca3f91c91b42068c6c283f11a710e5e37c82ad10e6240c28b43078dee17da00ac2ad16c60ab41cb8b39060e16fc00a846324222d5200ac721164e0b140aa9211118a29f45aa87b70ba617d42858b5b002a2d3a1cbc3070b7e0ab41cb888716c2118c05a8b54872f0ab418385bf23b63c3c5a88b270a562d543f682c8860f0e5c1568b39055a0c1c5a792af12de0e144bb881912ea215444a85ef0e4205541c88a2d14fa065419f86cf058604748d684bb16b50e5e1568307169e4abc4b98565055a0a9c5ad91c116bd0c1e15683070f720aa42ea8b55072e25bc29a439796ae2d4422085fb0fb61cd429492fd28762d8499085c30eee1e343bf85130496176c0b3809104760e5c150920b09ba07dc9b945db931202122eac2ad0e6a0aa42f28e290d6625d459c8855070e055c0cb85d1816e4d8a183c5db283a25d440b860d060e14a4156873714a10c1e2ed87b90a520ab449c83068b9b1a243488e5a8b7f34142e68d030b7e34043d8880119fe50d41c38b532be625bc4bb9205103217448eb846d17c5174668285cd1a0616fc2e18cf70fa233922e6c5cd1a0901be3c9806e8b9b173462b83870ba233ec68087932afa475c5f1867116a61c0c153934719f917461c385cd18ae15e41538cfc8b9b173467f86f50b9f1c840a945cd82aa0d442df8a1725d250a490885d30bea33ec67b810519b21c1c11287db09c20ed40b7844104fa5acc1468a5c8b8314e431b45bf9a02341467c87b114aa32ba0aec5d702b9163e317858e87631fcc1d88007100d145e28b85ad836e1c6a2d2c2351441168e2f585ed1afd167e0aa8157195515d6309853882f315d40bc458f8c4e14e22bac5ed0be6373a2b5c7010df6346223ac76508ea17b43b24563877a4da490c4539800e200429c455b8f4e1efc13d4539800e14e42ad85c302d6171c30a87f30ac6236c6538ca50f6231fc62c83872be62164a1a897719422d0440c91d7136a2f422b1c5ed285d156e2e1816b0fe622243aa4555858a043ca5b454fa4f257ca29fc7b1286914f61c08922842b01d410a88c28a73001c3f991da889316b4960844888f70dec23d837c820b5bfc08243f58bea337a03ec50b09c213b43e095af0ac20fd4094807c864317cc19044758bea11d214dc29b079914d61c3929a8a5b19d4aae452381b64daa003c62b000d01160228af28a4301142ba451d808a19a21a1c0450685038602280e080e301140384141808a050228ac04512fd141e022853e84df011413744f7808a21ba275c0451391135e0229412899b011471f41cb808a072a262c04514991306022889a86b701141ad44bf808a290a25ac045165909fe022827e8967011450344a1808a5b5a12ac04504a9125e0228bf088bf011422f4259808a09621e6c0450799124602288a288c301142304269808a09a21b0c04506c1083e022820e88ef01146624253808a094a0acc04502b111ae02284be88c701142914149808a052222dc045116509860228260887b011447d441f808a4b62152c045054910660228e3a880f011486543fd808a22c21f6c04524710fa6022953a84fb011413e43bd808a))))) (q (q (q (ReplayFast.packedGroup 6 0xdac3db8cec816b044467a87210dea042c62a80b517c254243cf8965120608e41c592c7268e33b205accf50222073c23180b503ad073e67a810b18aa33943dc811119ea1c84b71836a82230b1c6778cf5039e33941c3811119da1c9443a897510aa17cc3978210839f073c163cc5504f7042c67a41cf822233b467887b3039e33bc67a872504f62004679846303ae17b4943427b8f82005c67881cf19ea0b4c02b83a104c213f40eb85d70b9223fc9e48cf2839f33d45f08111039e33b2108c38728be05445648197055217420e7c38719e2056e1a0927125bd044667a810b054e3152085c11102161a241088111021633c4346869119d6056c677410b99e224043d88385283e2f840858cf10f6233bc94d81cf12e633cc481803716a20936236860510110846a838cec822333c43d88385112e25c412692df252e33b439481f719ae4b6c2f98ce48217056c6758cf110ae2f8416887950f620e1448087cb067e042c67981110a8654348d6410b99e2056c67587950f6224043e5833f11920e1442b8be102161db416887d9042233b449a81a3235a0f542a9811d19ca17cc29d421199e2240442b8be1070a4b7c4b788950422118c47b81d6842333c40ad8ceb0f2a1ec43e48a551002005a085c7950f621f4c21a8c350ed633cc27e87d9097e24d43e08ced19ca1c94346810a82b70e140ad896f04220b1c6794211870a123496f8ced0f7e09ec3c8805717c233c416287b10ed5056e44a92fd02b6028c679415b82b608445f0415b8ab633b41c292df12de22540ad42c78ab64b7c676415b870a0b1c677872102b6075c188866716a10c4602b83770b3a170c404415b82b61f541ac8b5104460ddc2ca42c78fb247cc54841d783ae185c40241d79b3a185c6cd81d716f21c0c1338c7f1b320b1c93d895d070a46f418841d79b3a185c6cd826718fe366416387b1091a0e14331876b18120b0c17486171b36099c63f83852afa0554330839102d6075c19f830f07ae11ec5458eaa8c2f11346cc452586820e0ca8a8210889b36742268b7904ce31fc1c2869f06211136174826718fe0ddc42b8c0885d3099c63f85250c2e366c3088d93089a2de42ce846d0e2e1e446048d99068236741c287b108860ba46cb81b705724742226cd9d0c2e366c292826718fe0e143158d97089a18e4673462b8a4a185c6cd86111b26099c63f87091b321fd4a7b80571811185e1338c7f0cd22de46ce8a310c2e1c9469b8d9525ce18aa334cd9d0cc6302448f82b920ea1982333c227055a0422292c26718fe181447a43118f62515c94b92df0e52365469b92e70a49099e6ce91db054e36543db838704ce365ca1a8b7925360dd4b71896f1b3656c46044267870e0a9c6ca87b70e4a099c6cd8f0f1812366456a91d684cf0a9ca2f94a90fba099c31587070f8210640588663097e3022174c2c5070a0c441744663870e35946cc462b870e360c8e489771032199c6048d83239225bc97e83870c56364c3318d9911d601bc5bc90831b2d198e1c38d9525be25dc40c86631812199e8eb8d988cc70e1c96f896f25fa22546cc88eb16f219c44a28c7e8c570e1c325862a8cc3364c1c3862b84ce4d4c4ae91bd2866472469b92e71b05033e86480cf1ee5122e24586058c2a18ac31786270b8112f62318604852701341494019803212f22b4c0190ad10fbe00c83ee8bef00642fb45c180321702029c01900a50ec600c83b08b4b00642d241058032041203ec01900f9001e00c80068a73006429c40878032021a32dc019136108f600c823c8cb3006445b445b8032116a32bc019121910f600c843c8ca70064478464f803223a2324c01910ed191e00c876e8abf006445f40858032021228bc01911390b5600c82d489f7006443c44f58032216a1f2c01911a10ea600c885c85f7006441d419f80324c3a0b8c019101502c600c83a880ff00643e6406980321eb2032c0190f55013e00c8772809b0064395404b80321c12024c01924b500b600c802c803701fc00cc019009a202200cc171009e01240258647003600640b381710092012c02793550b4e01c2031c6b521ba0d7c3d0404f80d2013c03280630092012c0cf82fa80d3013c0588a1500d20f9431a851687cb02c450a804900961e943168d3280d300640588a150036012402581690c6a1e92027c04f01621f7c02488cf009601a42af83e5155e17b413e8a9287cb013c05884f5142a01a402583e50c5a1b448cd853320e10f96034804f0092012c53683e489eb013c02580690abe13d42f985dd15bd13d654a85e3155d02c6024804b016205c417dc5170f4902c6027804b00d2157c058406985f613d427d806500d253142c944fb80ca018c00d80190092012c0b4819d0f4913d60b884f50096012431396ec89eb01240268063009e01a427d84ad00d2013403184f5009601243d289870a2e192447940b18162299c2f88aae809b05c402646498bc617d45224517803600640b380490096437c1af875080e3145c3d0404d80e2013400d801900924ce40b340718092012c3d280710c8f18549ab4645881a4cba321c37506d918f639089e28c731c54253400d907a218c006812287875994a7383c28c2f1ca4518460d8bea17ac71045758f62567caf944bd80ae21e406143db845e0ae418294d7240d0a161188a2e817712f494e92d3050a) (q (ReplayFast.packedGroup 6 0x71e0ab83e2838748141f141b58bba31f20bed1e723d61fac3f7849682eb0164652416582ae166a0acc60523d104d60b284f4815b2ad4055cfc70322442a04dc7e72c45021e225873708f6394c24685c7010e026c3e094c5015a0dd41198309058e0cf4a9082e12582186c3bb94b10156093c0958ac106a60272056c44b1ca6026ca6280870ba6123423d80ad0f6214f4120817c815b027c1c3809d252225bc44a95f70a56329a04dc135089611ec04d87b10f6e1ee49448dec813704d40438e530b8e1c5c04d861f13d5026e72981350136112c10b80ad02b2021c2e9847b0e421c5c0ba8163036a1efc050861f07b21fdc122897312e20eb49998565120224bc04e8b75106a0efc64941b58fb204d421d8e53010e02b40ba802902b20b7407c81b50fda0cea0dac48d0e2e44e43b8861f04e65824a15417581520564b6c816682b310ec2e38717197247d428985110942139a04dc0ad010e394c09a843b0ba6171c225847b0e2e0d4417f84e701360e1439087ff12de212480840ad810e394c09a843b0ba6171c246844b08f61c8439b87170fb21e9c19e861105fe27d4311861b0c3e06e4122809b015209ac05682bb04de0f2494c84d309421a2433c80e90a2616f40ac815105f21ebc3df81310fee5a9c4b7829d03f221241c081b5013e02740878174836b1c843fb8971120206d4a0f809d106a2f3a0dac7210fee25d442a896f112a25c4480897312060d641ab86c30ec20b1494e87c9081a06d441a8110836b272c4ad8194826b021c22582170c0d021e72985c704a24374729844b042e094409a81c3010d06be0f581c6810f0dd42e3848d0fb205ac0d787c1024e1ad41dc80ab04d6097410d84610b82021c2c4858b05b606d40f5801a838704d41ba82511ca6171c246844b042e07343e0816b024e1ad41dc80ab0152138c250850d0d6a02b41dc87c10fb21fb406181c3064e04a417e829c8387143401586a70ace162c31881c30749073609a82511ca6171c2258217035f11d48854135a51210ec72985c70b6e144caa587170e6e1fb43c685a50896085c28284a109ce0734016808104a204d453d852308fa1dfc24689f5082a1d04b528275035e074c28b812f03d20a5cb76897b091e07f453a90fb1f8e44348688405091202f43748831125a3d1a0f4c7a1091e07a20e6c1cd08ce4d440f596a6826b10ec2e385b70a26552c2d2874114f61c5c0dc82450b825b4c135841d074600b409a93510d71094672985c70e2e094421d848314f616dc1ba86352da62d32128ce5304a218cc31a848d187e171c3089139089611ec10b84310f62104c23a82e90a7b1c8423fd01301390ba6174853d184e30642b68f8688271ddc3b884130aba04a4983819d015611fa29ec10f203d10c604f809d021e10c46ae85f5203d10c62d1912284a30dd4729848d02d6171c225847b042e090429e817d039e1ec43048721242226f45e589c10bda055c9529013287210c415782b1068e094431a8633214e2afc855417d8fb2073c0be8bd08a7b18840ab85a321591286054826b050e00b223dce5300aa044215bd2e7093d085e4f78737049a11ec38b82b706ea08cc16c836d2d9a085c25095212cae2a0430285c889430adc1ba87170caa394a15bc47b0e2e1f642a182bb0e6a128415b962d0a79150e23d96070e2e08bc39a827d02d614ec541453d8e6a236229dc14b246e4ebc06b962d22f9120e87c859c88f71cdc404847b090612341c38717013e57cc4b788950c0a14ec5e4815524220ebc5f2822304f914ee38b837504660cf4570448d8c0a11b2241c2e308f61c5c24183750466195417080b5021e403c1a0852b1a15120e23d8721039e318c90880610b7e4f44685447b88722ab468a44398e6e475221ac2312de10196032911286271c8c2d042839822215c643427386720cdc189822f050609ca1ebc171072f1f0425f436b80ee10e2088c09d02223714a518c170682149464682a71b761c7c34883c512a6255c48188192576475c29e8b86858f0dd41634111813a02d439b811108da171c404411180ae1cdc0888373058f44e44044111991a03ec5c3409d8e6e202405a85c70fb20444163836b0f6214fc1cb846d179a0e14af9896f112a0fa45f98721013a075c9528155298a4a241d78c07150e303a1cbc7b10e421c543ec8b3d070a57cc4b7889524224a940aa81d7075e10eca6282230d9e04b45bb827d0e662d9425d8b7e86d71c5404f8c8908da129c5c142c7816a171c38a8387039e32242538b83058e36dc24192de858f1f641f48d41251202740eb41118e42044408582c686230e049c542c782221c841c392a507262b24b3888a11b6e45c48de947f1a81044608882ad058e5b645c142c78b8e1c5435e827b855a0e1caf989771032475c5948c0d045e0dd4a2241118b8e1c5435e833d02220ab45948b83039f0e1caf991bf23ad04462e3833d0e4204440e78973281208461538db70f6e50d20e7c5c70e2a1af43088721067a044437c87a710e6240c1cb803710261c6c1118689096e06dcaef93970492026c578951f08ca0e2cb6041119706042e3d892a4816b33d410881110216073c37c8b51016a5b64679410b816a33cc0888cf51276042c40c8c5523b60dd400a8387072508460858c54839f09ec62a80b519e6044467a872104720b641c58871258e) (ReplayFast.packedGroup 6 0x17c2df8dd508ea08946e687b7070e14b2112c6f70e420e1caae895d237a4a6c3ae869911f2323a0c9c05f0b7e375423a849f1002064c6e887010f621e4c1c3933d25ca4ee44ae8dcd0d321b249048c8f02aa0eba02fc475093e174c02f8801032618141148979075a0484a8382250d121e6c6e5405f9baa0e1c24f85d308ea18142128dd502f2017c1ea8dcd0242527c988868b0e22372a02fc2a702f2127c3028c8f08ea127c26c85d300be030421b8dd5046208344d183e9222605ac3c381551d563ab45459237132508c63b484a70e2a374a106c20d0bda17cc5c4420d9746179c5cb41fb870e514c4ac88fd016a4a2c380875f0ece506a0e5c0c5194e0e0c1138263125506be3dc92a4835b015c18a89b683530adc05f41738f820fc20b8cab521b905360b684b4829300cc4ed40df81be095a09ac04f026902661fe809882670e0c9f94123846206ba078c6f50ad503b6312820c81d704ec20840db886e0f0206ac03313f903160ab960a80871c1c1468ad0806b00cc75c8ee10342188c73b81871e7900ce019969b26321c6401a804304ba099415d84e329ae1f6c14f80c501aa036c311860081b71f6c79e849f262210940fb812081ab00cc77082ba818b00cc15d94d7018a17f40d08ee0818b00cc15d931909c61decb4d80d514121c6406281ad12da3b82062c03305760944770404589f600640e581708087010c12890dc808700d401993190576138c764853b12a900d6019803507024c6412082bb13e21f743ed82950b3e02cc77b8f1315b20dec77882e303f615e41e1403580663ae415d403381d6151c84380eb029a4374354814d21ba00cc00e814d01d654344ec4033829a434477090dd02e603ac01a86d92a1a06a414490c7018a4404019846b029216f4021854513b1010e23a8607221500ce770820905122864a8690510086441c3f880db216600cc2f288670089036e36c86d3060609641bf40c5829a05cc14490c704122864075950d20a204cc07680db018a0a5401290bb04d2441c00190fb066220e4294866b1086048a001c0f12242000c4204269829a03aca86861913b106a60a680eb1dc200d4a8686d90da609a40d485fd0c6e1524255426981d60534a868269094a2762134c14d006a4344075950d20a209a4880824b0db21b4c25590fb04de14c4445426f88020534075950d20a203b40b981571ee22a3c0688ae7052a42ea134c0eb029a543424d89d88353126436b4045852a06a485d403582e605347708045053603ac01a910b0c6e11ac0a485b90f8211d201ac14d1dc205cc14d814d21a201140b98289143203ac770950d21ba440430d803504d20a5419c42698ef20bd415240358efe441c2069051065a1efc3e090bb0c0e16f48d78269006a00cc0178527216622d47cb426981da28dc5734045829a3b840b98269040a011431b4269829a3b840b980eb02920cbc30d814d13b1081624e83cc8367055c0aa8ca482e703ac2a380eb2a1a26a20a6c54701d504be0aa87628227044cac740eb8d6a094407580d7025e3d4c7f7802f01da0f1c4b68455084248dc0d0807522c2188c31a885f05e614bc068840d12b608141049007036611c2097c0eb02e61ad41288f5b01d61ad40d086230306217a075c6b501ae067435a81a10d6a3d7c0a6814b22c20f1c097826901d5053635a814d08aa04fc81f807b0a5214bc29890ad114a280a134c0790412081484981b3211904be068826881d704bc35a813f207e3fcc7af80eb029a1154017895b081a09a631a90a484bf188c35a41b384be06ccb4e8801126d01d603a8aa284af131413482570435094609f9536849f1efc16e80c2848b0bfca6742438a2600b210bc605049508563cc83850682136a108c5e3007d0836316853883fb25749798bd6813b140478d40179e1e007c00b8dc1182251e4a1f84b8802f005c40081b10951005e00b85ed0c2d005e30b801f013a176454d8016813b305c6e2834103fa0274a53923721be20040d841fd953606840d883b12215027686688010341007e729860503fa192c00f8087013a1c5c1ba830903bb08ccb669521042a07720fec01f1ca6027438b83750c0a18442ce8c0d1b6636bc3bc8341062209ec2a7409d803e1234729403d8896044200fc03d003e027439b870f0f4e07ae16c945f07160a9ca54839d00f24b0cb31833327520cd204ecdaf00a214fc6d9403d803e185c39b803d00a236cc04e842d10a2361c6d787b1055a1be40f580170c0a15341c095f313da25cc34488af1206510c9698d3a83d7175c263863c807b122c404401f803e10e400b8b87007a015c1b9913903d507e634b82ad0de6161c0db830b067e0e3c45389032e6a57ba0f5ccf5170e26fc05286051f1500f660b85191b89007e30b803d003d07a621b820e807b1c8401e88850d2e25cc4819569016a1c540f4401f8c2e00f43ca809d0bda007a01ec2111705007e43286970de618ec3908f091f0e007c6428973081204ec99989030dfa1604328873b007a083447784c90486263cb2d41e98896175c379863b0e421f4c3d888850f2a1a5c7c3801f12e625bc64285710afe15f41d693330aca240c902820d0ca21cec261803d096e132cb3e83eb03d2109c219847912be4c645198a6b095e29e20f4c9050b32090c284898f12bd074e2f685d4839b1e5c3cc87951819))) (q (ReplayFast.packedGroup 6 0x46b456280a082b705d4085853f10020e1c0ad81c882eb042c29f8801039202341c387b10142541c344941f129646f4a2b965902e907260468bd8821714fc400810b1e1e0d441538c43287e01642f68e1082171c9429f82410f62200478791db0fda1fc4085868903d64c941a08387039107ae8ed87f10fda3c3c400929902c7577ca2f82390716476c0f582c902c608fc1608fd2847f01cca538dd88217517c0a8823907160d44120810b055208fc0f58059070e4aa4176897503c62154910829c847f19ac358838705da078c14e8fd301ae43aa085c7250215069604281a50b6d079694e81e510ce179201cc3732a4200e210dc16b2112178c2ec8caa83ef0b8c292801302d606840aa81b10cba42220a4c1490a32329a01bcf0912e625c44818901006e1ff20eac5eb0bda2a5a0e9c60d1abe17b46c041b9804e008419d804a82930e0ca7240ff8f1a0b6c07f8648805f00bc9088721005e17b4b11896f240a4a140e3814917ba021c5e441498c0a0522017c605186230ac0dc802f02922f420dcc38728fe4a4496f8bf703a64b9c614402f86a205ac0aa8c31070e30ac302897710320e4c1549099210e00cca1880750c6a00bc35c89e4829320140438102819718240d0860b15720dea046c805153606e41269211011a2e7c1c1851f23e6373c2c8897725be51fc70892e71ab502364028a9b0f6218140dc824d03aa1f6402b838308c605243fa808d0a3e47cc2c8897725be515c94b8deb11c61c7449a84410496144c2ff408d8f620e0c4d589af172217cc04681550ff60d141a3897112ea25dc464890110aa20640e88835032e0e4c20280cb10f905260dc8463100a2a6c12681d50f620e1436987150e1e05245ae8b9100a217cc1ee87fb176e32444b84149900a1c540dc8463153609341c2814902aa343a0eacb8124221134231851f1b1106e64028a9b06a206e485b82828373201454d8605182206e43b887770f4e1fb40ea92111855075661e8c11070a47a45ff94330bea25cc4b885651192075460f94c50bf22fb415583bb22dd07562fa81d503a2310c1ea81a283731e5c3d8838506a2484461582ff03720b0c0f68c1f0a3e15b42f98b330ff61c5c117897104fa23245ff94cf0c7e310a0f6c7c104c106e627f8dd7183e4f445ff41498b7e2d7428f8d2c81bf097c42f40d1aa1a123c18c40cf8306061c7d940cd80663f1a064d709212902be287899e8113032404480cd1dca0aea044c0891f92032c86480c91dca037c06487350e5e442c0768b088113033c0648089018e3b9405780cf01923b943768540819f138c064cf7301a2032488180ed221503267b980c901a2440c0a481b9019e3b940f684951dca127412a90de83db13c438c80d882933dcc0689103019e1d647b980c902920344881849509e2117488541b9819e3dcc0688759220505267b980d1220603240678ee505020a3419491cf1ee603448818469221502be10d80ae819b440c0668fc882371a241ec8e5a81cb05542aa40b181ca02c430f8140816303943a680b10236197c09e96ef026f4da420c411b823613bc276811282371d343a282d30fba039408d8369079a0c743d2411b81ca02c4403848f2dde4da429a40e585a618d40728b0b244a0c3208bc7dd087a08fc01640b185a6015c3ee855f072e0b24a90836d01621302089c34b069a006a081c71706120dd419e81dc81ef0b640b540db8bfa040a06ac759058100be0fb803b141500160d086230c5e067406b943100ea0f9413293af000a458c0179241241e244a017c1a10c4618bc8a980d701ca01d4a18885f22f606e455b40058342188c3178633033a039406b943100ea0f9413293af000a00bc92080d52046460c8ac8fd923023e448a38137081a121c10486e881ab4ebc13281a1033a035c317829503223f52033c191031e3eca017c03500ce0354256802f241e045c07b802907ee06f412740d588ea16ec37686e10545019e017920f022500be37f9160800b0684311862f0c66067407280d7018e50c403a83e50c1209949d7806701aa046c8b08455029211c4179827b0082082420680db04d21f0400281ed0896416c018802f1ea500162948455081a0524020855d1406143413783cb0896416c00293c284df052402089a126060ffc89e426988ea552c96783cb04d1036e0d0862f05e618cc22a86230c1250c425688cb273207b4134839f01b509a6206814900822684981844f030e3d7a0f6c455081a052402085292d4626849818abf089e09a206ac11b01a9019e0d086230c5e18cc07280d700ea50c492081b915d6019a0dcc9c50d8a4fb41af8aef0fda20043f881b9141e0f2c11782752bda1ae4399924880cf455c4e280c70c1209ec033873714c645048bb8fd722f20824020864480cf09ec402861103da291c0f08067052e0f3c137840b0dd10a5e7bf8fa11f4e1ce457b429583220e347e842899f76063481f427b827604dc81a426f9fc63eac7ef8fcb05ce3fa2134c51b1ea5036e06d83ca84cb01d41a74263a30a06347ec425d82d60c0404891e90202059a0bcc05902f1096640690da84af15a40a042318b7e17c4671422592de48140e342198042009c3e0821883271cd48d68339052a260a02fc05f1ba6127c0c9880102f1064e39b8dd51ba21ec40c9824d286a08320c9cdd5039e074a02fc19302f2) (q (ReplayFast.packedGroup 6 0x2c02f87f1044609f45b886cf070a1c845af89850bea114c2c7405f9002000400584b900b248445d0405d9002181400084b9002a01641c287ed001601748de929b252200dc2f68ba080bb0e149514059870a1c84333403f870a200400084b90e4200fc02c822702110166005800124222e8401f88010972277c1c280150fda181401b89ed0d12541c4be403fa4220e141a880150fe21fb40058801000212e430287d9055a01445d08037253625cc01c8099055a2e4c2b28b7122ea09145dc4039ab3217e407f81ec806f1edc3dc8bb917264de4acc85f901fd00be2f985ed00bd005640086050c22002c00084b9005e00dc32a824b0bf64f44369871507a657d400a8f8b2b1602948e98050802b1c8400a81af0b7d00de0058801000212e43028037013e015c89c803f1742342c1568039039500de01788010c0a1844005800109720b8c01b803d007e382c5d08d0b029206fca9081df11c100fe2f68c50806f0b8c0058801000212e429588c71742036c9ef9434805f200430286110016000425c802f089644e40888057013e14ac01b8e0b1742476c0a44037a272015c4418b1706b900be01788010016000425c80fb16e217d4628402f90020004005802f0c0a184425c8721070e4a941c987af114246f4948803f07e900be25c82ad23b62d2a005c801000212e4302846d0e2e027c043800b006e18442ce86550ee20e1c017803f23b6318a01fcc510ba617d41908d691a820aac8e9402f858a00bc309403786ea002c40080010972021c38b8721006e318c01d803f12e6240c117827d18ee0c94183842908a6046a01dc5f50be631dc9e88c98806f000440084b90c0a11b41c3800b013e1c84162815514fa00bc2209112805f17d40728d408017200400084b9010e1814236809f0e42002c1ba80c5005e329c1628061117a29f46e882d70bea4b9c6ae402fac4648442f6896f0386318a005c001100218142ce87790ee2184425c808708da1c5c08180c502d641f4b818005027e09ca000c02f00021814005846d23b602ea017c00b10020004085802f23b62d22017c801011a002e30280010c22042c005802f070a57cc4b9933300a21a5c3ca89df0ca206dc221833f06a2212c0ad402f80160e14af989731206200430280010c2211b438b8087045e511401b821517d200bc183865517f500de34486912a0e30ec85b8daa80171814000800b0e2e11b430891db006e073c5ea4037845e0e1ca22400b8c0a0004308810b00a2002c1c3803b02b5002e30280010c22042c02889df00ae1fd436d87b105a2271c78495f32af2224a000c10b100218143f88001091a1af40058b4911263c244b889010b9a00dc5a08463167e20d459e4037900218143f880010d7a042c246800b11262d24784896f240a1c843d881c708fd002e400808d070a57cc4b78895240a25c448089730aca1c8400086050fe21af424687ed02161ec43ec80590f2e027401b82ff0106002c3488d6b078a017441a899127e6055495282cb06b20ac43618120810724d439994cf0a260534220864680170e14af98977103225c448087b1052225d442a896f112a23243908b8f01064fcc0aa92a5106a17cc0e882ef05960d6415882af0d3a065c115811f001500de097820d284e00dc34486912a0e2e7204ec3852be625dc40c879705a225bc44a92050e421ec41cb846309fa04bc3b5835905961b0c367809d1336265c952839105620abc19f8121173a068c19191ac824357cc4b989030aca1a4440e81e50ae9016602c83852be625bc44a920512e6240c00086050fe21af4246810b0fb2044422b830703ae2d9404cc7350132093a02cc001091a042c34486912a0e2dfa000c059000202ee40081c9011a0484a1f400180b200041c387990682136c344869110ae396a000c3872be625cc4818163010e01643f88801005e00045e4822f04fa2f2c2e68306800357cc4bb881902c60e441a387210f624a9415782b1100200bc4b7889512e6240c2b280870fe21fb409981550ec20b0c16582cd06b207b411186c30d9e09f40dd854b000202ec2df8c1d0d220c1a05dc5f51206233425d808301762faa000d5f312ea21544b9856517ea2ff42f98691087e0654000857482c701641bc415b80a2277c3ca869702f60e1caf994f912d610bc221897312de0ac415783412666225459289810ca2179443088e5038206ac1aa40598fda042c400860515020e1c1a880590f6200ec02887210fe21fb495282a9071608e4a2f82a702c64a64b5482e51fa500eeaf98977103225c448089730aca4ccc3d887950de61a5ca7c896b085e0a44a0f865105520ac420685df007620745984059966650fc02c85ed173d048602c85ed1949042e085853f0f6220043ec815b070e04840ba8c750fc651fc4b8896f12ee2324902881907220cfc11f8c9703d605e4050423f88c6321c4dd8ca482f320041ef8a8c82eb14fc400808c824314fc400808d02b6042c29f87b11002048423192e7190e3294050872520250486085853f10021cd41c3815b0f6218143ec8c9702f2515c4b8896f12ea25dc464920510aa20641c8833f02ea1fc404c81eb047e065c05b824f194a0f8c630868302421162127c2ff09ae090612191e8847f054412581b283d70b4449a81a3235a13f4544417585a2015c30887f5061a32ec378950d0c82) (ReplayFast.packedGroup 6 0x68400187d907d2180c05f802321120e1c2cf402d8466190a013c2b90075009638b80030fb205ac0b4809706ea4f74045827f04ed0036006824c8047000c00081a10c0602fc874400d80461c5c1bb800d086a11b400087d9004a008411a82fb04f21d1c129804d0a39008e1bb800d0e2e10d43ec83d6801b1f641cb837708da000c00087d90efe143c286800d005a02a42e4400d8056008c0224003801a000400181b0801b00040d0800d2216003400081a114e5003602f80270bc2178c6bf805f0bc617840018027007a3012001c0011012013c23180010342009c0f384170b1a012c884846f28fe25d442a800306e602c455c4003806e00040d0870900ae009c3ec81050e5e533c1fd90fd000612fc02485a92215000e8848403008e43a4044831f065a0cbc49f8a41217a414c00185312112065c006814d016e203c07980311f51012e2c6841700c1012639781b9025a053411d8237009500de0248037009f009c00084bc809300dc00081b0806f00dc02486530702576401d8709009e1062024c0010342079c013804900b2118c2c68417070e0186109910880bf00040f340378702009c3ec805f0eee1dfc01b800103420e0402f806100d2142c00081e70b1a144c3ec85ab02ce28ac04a84c110110186285800103ce163407e85110efe1ddc01387d906e6195c1ba8363057a04d40d095df0b6a28ac0fa87f1228a130428a96a909e213e44e78077079d017e02f87f30349017e01380010fb2012402c893508c6068408281e707f6105c1c390fd070631ec05083df193900de37686e1088e1114366864f014e144c061402780fe1fcc000807f088200dc01380f30fde2024396820f0299009e02f800100fe479c01b950d034217140138115028e018457682d50efe0d2403d800103260ce446f828f03e217da030c00103420182013c00100fe068422080270042012c030c0010105017e01b8001036204642898aec806f00dc000807f0b1a1fac404872d0592018201bc03b0e5a1f642208709025a08e4000807f0342026401d87530fd6026c04e872d0fb20384a4385ab00be027c02e8037062a435204ec4410e5a1f64384812d09ca137c000807f03421714058810506862a0c04a81130cb5026e000807f0342095c17881b1049a2c3204cc00100fe06840f38ab90107095c404407f807600040d0807f08821c2439681410b7616dc289814c80ff00040d0803b088200043ec87090e5a04b40a0807f2a9608f202fc08300be023600085ee8107110402f85350882017c3968001034200f4171801300c21634889837921be436c2f1821280c31f64030405f80be00f425c40698fe616ea02fc0011ca501760248059870e0e0c5ef4049807a0e1c1c18cd2807f05ac1af84b30aa21e8201ec00103ce00040d082e3036200f43ec8341034e00fc86e83750fe220240499607157213dc09b80ac807f000417181a10682069ca539609007e06c401e80932c0e2ae4024805903ad0126000803b0b8a13cc2208534807f00040d0803d0b2e176402e8016807b14940348001007e017c0d0871705c606c401e859f043500f600082e3294e58240d0803d0f4e598c941804900b23232034c001007e0684171852503620d0486990cd0bb217842ee87f3195631ec8f58c9c80bf00fc17183790a4a000440481a10fb2017c2ec85e10bba32ac63d8c9d0e5a01863e0817c80bf06c486f405d85c606c4087819b1ffa5214884403d8a4a00f202cc10f03363fe201ec3410002068401d81a7000206840d88a750002529cb0481e7036204143ec960701260f3c0658745007a1714441843b259e117cb2e403d8e8a1c2400081a109e60d0c2208a83029a144c10c85b7036a1fccb61401f803e00f46538cab0002327c01fc5e3287d00f601e8001007e004c0d881a10716080a01fc001007a50fc2f181e6807b383c70f8341007600f45d181bf23da385c0a181e1000206c40d081a9216900f601d870905b200043ec837504660db40d081b103ba437c1db80be80770004404401f86a200040fb40158a02026a005ca9d00c90006400800110420054005800100aa181400f8b87191a11b42928c16803f000400a805501f6323200ac00b00020154400801506ea0dcc6e08c1702222e1c1a08519055a28fc1ca88a7120621cc37c80a52dee092436485ac802b000400580550c0a184400a803d003e12342a682d3070236cc05a81f9170d007e0008055002a00f43028611001636cc60b81cd003e1a5c28c8069170e1c5c11986552d9a2a5c56e81b7062500de12c90cc802b20040008820801724a4000c0151002000425c800b055a0e1c455947e802b0e1c40080010972002c1568037002a1fc43f687210c0a50d43d787b70f720e4c45091bd2522588c01f803b0ba60bdc1648513064237b41d48b02807f1ee46ae8dd125ce0b5a005c037002a1fc40058801000212e43908b4b007e2dc40f4823916be09f45d096230bda089201fc3870bea51fc4b9897512ee159442a881928be0e2c16c82a707260e440a88bb905520cfc0cb8195016e047414e833703c61f043938b92806f00543f6800b1002000425c8605070a016402f803f006e249c94d403f80be2004000800b00ba12e400a80590fe21f6411186cf04fa2dc401f843b298a04b45c9873309762ee201fc001100212e400a803f00b2)))) (q (q (ReplayFast.packedGroup 6 0x2de1d5804e816737ec95482a71bd902c6a1d8d8a81531e94036c35f2ddd00ee631803b18ce02a405b84630b7e47244b792fd00da4d4c62e406d816600ec63380a9016e118c2df91c912de4bf49c18b390be601b463080b1280d02de63380a9179202dc00385bf0be650fc63140b798b6319c2f180b72b76318a05bc03b28fa02ce01d879d016902c634486a30142319c9548971120220d405a40a998b200ec63385ed03f501b605a8c67007602a42df879d00da2d1a054c03b0f3a319c37a80a918a64b9c050862925c902a601d879d18ce17d439186f524fa25944ae8903237a4a4495792a9070216fc1f780a0814f1cdc00f40a58eaa01a204ec187210d026e04d90710da241ca04dc09b235614cc8cd409b8da24fda04cd517143d00663ed8243003102562d786588003000406840938002074a035c00100d5023e000935e811b0004059408b8002332202dc00100b50226000815e810f00044c94083800226e2040c001277901fe0008b1080fb000458a40698002201a032c00106f9018e0008aaa80c30004553405f8002354a02ec0011c8501660008d2e80a700046be404f800237e2026c00119a1012e00085ca8093000465440478002393a022c0011bf900fe0008d80807b0004670403b8002319201cc0011bcd00de0008dc2806b00046dc403180023632016c001182900a60008c8a804f00046a1402580021932010c00106f5005e93d895d237a2d1c4b28903020e4aa41c08aa91bd9005630290ac801f00040298015001e00ca00ac001001e187c31185fd00a617e42e98015002e4d5c7e385510ab2155ca86858322024374873831d097e0dfc135908721f629940ab848517ed005e3ee8e971daa3aac00b815502ae31b200ac001001e188c02985d3002a037a00bced1090a39ba00ad50d26ad0046000837e801f000401085f902d60d4430f86230c364d7402985290c1200542ac855713ae03e4a869101220e43ec0b4947121ba263456780811f8e00fc05e8edd1ff63dc43c88831105e20cc09c88ad11da23041f083e70b02161426784d5001e00441cc839b0e3e1ecc08780a508a208b41678826802b00042fc816b0c46014c2fe861b0c3e00540128070802b000401085f902d605b4311861b0bfa014c2e980570a420b4c0bb8a97002e009c28787e9002a35741368d5e802b000420d8d731a861c9400a402782d605a4a38808b00c5005e00080f3002e2012012c52929ae4daca38937b018e03cc86381312202414488394a7081a43447fd829904121ed2010c0010bf2014c311861f004a4b040b685fd100a009c02b80170042143c22d401782d605b40b49471002e2442013c16b0f820e2c00594a726d61e82012c55701f243ec880947108e5008e0ab80ee803705b401a40178e8e1d3c1fe400d80664d5a005c2d907160cda003c01f002e0e1c006800b000e16242c58463056a1f04a6285f90fca25744b491bd10324b7c31880230286006c01292831402009c00087790c9a0ce43838ad10d4607d415f8a250cc9009e3138038804b04aca7981a2804735c48eb8bfc800f00043e084630bf2142c2b08129000a001c2e0954b00f9007e0008804801b17d4006400b88c600342fa800b002f18148f5400d8bf2118c1c38605000249a48c286c522f5002e00081c51afa350c85b806b18f1000e7eb818d20c1000601d800103ce008c00b85e30046000c005816b0b3e07ba005c0250046003401e87090006002c35e8c310bb2005a005c00d004a008c01e8003002e176c046800300020094011800b002e02fc24080290fb2015c16983730162182c28385d9004d002e012800d0016000c5d181570bb2037400f40278046023400580031ac2023c11480268053008c0018001093e005a013c0031a1a1fcc8dc40258002243c006401f80162e1a006c0010026000c0d0865d0019005e000800d828229d2005c00103ce003400180011266005c00081a10362002cae880030002002c24f4017801a000c00b81030002172200bc0010342002c001816b004a07ba006c00b00060004006801706ee0dd400e81a102d6017c00f8b99004b000c062803d0ae2058200fc003004a007c5e88c1902aa177484440258bb20004ae84017802e008e00081a0802f00040f3800b0006008c0128571033614dc00b8c7d02ba084a012c00b0002163486d40238002079c0058003004e180486f400d8016000c000800d0362008c00981a1004a437c013c5dd0bb23742012c0010342008c001837502d603145cc4023801a00f400081a10362002c00181e70b1a297c24f9108801b11b41bb822f2469002e005800301ee0004006800b0ef2008c0d881a10f020094a4389f100161de400081a10f1a1f6418b82eb0f4900963ec82a4804700343f98001034206c488580010342421c0c380cc80170034000800b0a1e008401480030fb206c43e082190256116c0938093108a06f40b593ed23b5002e0068025005a008c0058001000617240d0805d21cd002e0008003004617240d0803b03ce009c3ec83bd0e5e0ae4117800103421c5c005806525ce048c0f882a1094608144b0961d1571009e30180bf2215008e012802d0002068400187d9004e021c01183e90c0602fc84481b3045e1f641f487170e5e0ef4149828703e20a14233826b05421fcc14d836b26c9008e012802d0002) (q (ReplayFast.packedGroup 6 0x12400d813f2a1a011200dc01b00d2181404f401b8092006c03482bb0a8e18bc42f404580d2181403a943107ca037a01fc03f011e0112014c0490052044c0348605009200a4128801b00ae0b440338463064601ae073801583aa024c00a809880cf015c02482510036124419780b680530124034862f0066027a00dc06b1d7a019c3ed87870ef6012403494310052253c09f814b08ea064c076801a80531f740018785275e067406b80291cd60634749406b8fba1f6c02480690b3e055c0aa806b0c0a3cf2035c7db0fba00bc2fa894f18da19fc0ce80d70961019e02480671e3e3af40c281811cf2094475340678092019c0c4818703063a741288e7280cf0124757818f03223a4c1288e6a809301240118ee0809301a402480670a720272033c04900d2189c04e40498092543403480670c4e2762033c0492a1a01a429c89d880930aec01186b48053015c175832b009100861c38aac802701bca7a40058716004cb7180212dc601ac16c823306de1cd43ee800501fe00a401783870215008603580208027019c00280130101008616c823306de52a48f287dd017a033406180d107fa0214034802102d1020604480688027029411996e3056a1f944ae92f305b20dbc0a886c112ce213c0098c051f0a3512009c0a52dc60ad43f2895d25e605944b18901054e1f740408c23002637c41a087b30f9603fc344800881031cd43ee823305b20dbc07f8028800b08cc8f2801d00ce00140664067adc601aa002c2d904660dbca38856929521f7405e800506c2008637080bd0fba0aecb71823326da036408182751dfe0202002c7dd01a1000e08881a1021e0444033825d0042001409f8623000645ea033d5230221010602080671fce062c8394119975203e42858648822f05ac0b682f121aa0be415d95b7208904460108110803f0cac00f40ab8156439a037c06f03223eba087c021021d04562c18fc6821f043c088c02321b9043e8fb8021021e548c8bd410f8222043c089c13f000904460888ead1f720aec08981452a460f1a089c1112a6e3ee2088c183000a04fc0a28fb11d360aec561410f830e063481e410d8c06003c303410b876645a200fd1cd003d04261ed801e8013002400f4107822e007a082ca29003d040ea12801e80d701ac00f40ff8ac6007a07ec3a7003d03ee275801e81ef133400f40f1a40e007a077c16f003d03ae23b801e81cf4d2400f40e5860a007a040c081003d038621e801e81bb101c00f40db9292007a06ac3b5003d034e582801e81a30ef400f40cf876e007a066d219003d032e351801e81931ab400f40c78e96007a062c743003d030e397801e817f1cb400f40bd8e1a007a059c70b003d02be383801e81430ae400f408d89c2007a042d669076101be0c794e080a3039c06a404d8f621ee402740458be20112025c5f3046100fe047803e80931b7c37582a0808726647e6897a803308dc11d80188083098c83240298f82267c28780f904320e840a74015802a106c13380290082013c1c38267287625748de943325be35749738e1280834724215896f1a3a099a014c387287625748de92df286625a440c87b104da475c03784dd0ba6178c017871d03ce00a41538d5880531f749738c291c220e5ca2f84e1015d0056020802300d20054908802921c2013200ac08d02d6012402590870c460052020c02302d60104a1d895d237a482420d8387008622ec025c5d30066055484c80b30041010e1c392df194e02841369433005e4b9c63640418836075a011c60500d1001e03480230086001c0208b7705162e0a021cb87008350ec020860900d10106042895d237a008c3ed838728664b7c8e480410096001c5b38b8f088217ec39880bf172202f427083b50086014471283d30b7e0eec302918c817f25748de91c9070e4b7c0118007171e1bd43908153054e2cfa05ec95d237a47241c3943300464b7c020804b000e2d9c5c787310bf612dcaf08441132226543ed8b910086014471285bf077608843e78207081e25a440c896311ba0e441c980d3265e03ac0868246809702f45c54041870e25a440c8967102e257442991bd12c623743ce8a130422178c0258391072615dc2b987fb01a608243b382b3084621ec020887c817b2dac4368ba68097178c3074041a22201040cc402380960e1c01181d7287625748de91c928664b7c5c48b6925ce2e72011c5ed0045012e5c3804b010b01545d5404b8c12068402590dd00ca00440428bc7070e02945c381fd287502ee03283a1002102c61688a8b016226da05bc0b71f7606247ec40b78322061c84f40b3813a027c02b8eb91f76064484f831d01920b44a2f832b065e423c24881ff02e60c8c85490a30276100c24486e91ebe02c65458086813f244c0678288813b442c04e8fc6810b0684019800d1f8e027488585210c01013e0098d511bf6013ca3f896f25fa02c200bc6050b6d004e02780b7047202ec00b85d31bf600bc2f1827d0cae004c37881511b161e7404f93d7010a2e4c3bf87e524c2259c27485be813f140c04f4085810a0e8200bcdfb009e02ec05b82390e6a005c059825b172502ee1c580b6802f013c20f93d70b7e027c55987012816257497981c71ba20d6c25c8721002d02de64c8dfb02aa1cd40278389016e00bc3ed84411b161b2c5c983ed077a1c4c07885cf0971) (ReplayFast.packedGroup 5 0xb42d3861f00062c04053801e8007000c0028065005a05ac2d8816d035a188c08b40058062517c001822f0036001405080e5018600240848e91065a043404a87db01a1002600480c3000a0394050945f000608bc00680f122fa0c6c058817e801b08bc00280bd00360d848fb8ec880130014072801929ae08bc05e801b000a09447648360800b001400182d1014e00c400d85d3003a003c30f8569001208bc013810d001a04f400c80df043e03044408087069a067a006c031003600742b48623001900c6053800502d601a406e8006805b006c00b816a8057442c0c79050804f03dc0034025821a188c00187dd06ca033c00295f50ad20e040b8920f01e651c4038401f81fa001a00cc0c301420dc40664007800e005c2fc804d0ba60e1c3fd896f25fa028c00b85d3000e17e40268025070e1fec4b9856526661854311861f00320164027803700a6007c9b3894300ba011c0659506803f1a24a83804d0ff625cc46680530e5202e4027842900fe01f44b888c9008e016c91786bb0c7e124c20682010ade0b7ca55926b2d91006600b85f9004a186c30a86230032009c898805e8033005c2e980070bf2013401283870ff625d442a8973119a4ccc30d86150c46187c39480190b7e00c4031806101724404883840d0af64a94a1c82090f8e203c9b3910d107a00e406480cb07f243ec24281992242065a00cc007002e174c30d86150c4644c400c943f0059006600b85d30c46185430d85f9009a0e1c3fd9131003225cc2b280250fb6439ca1c87c71286443401a80c5126a1efc2d882710d0e0cac0064019802e186c30a8623220d001e00b85690c4601540038033210e04540aa90e707163232003c089002e022c5568793267a259c42787db02a216cc8da80d1000d005e30280170c6a006c00b80190166498408296d30a26049400281668033009400b801b2862552c1e581a50006283c231811907e6006c268930b06020544319802900820e040d1801913e600ec05a91dd01ea00f200cc01f007e0c842f985f50e021e4c9728d4c802f006428580170032118c001801b298a00143e0850b004a112405d90dc80330064012801b26d6148c03b80730b26170200cc0190c0a5bb200fc04b0b7d00660158327063a04f4012801b2d02170429c832f0a46552c1c58003061a0c3c00c8051003d00ae012801b2d02170429c852301550096024802b042e035404887db09ae02bc01280450a16116a022c0450092135c063807b005603bc1fb81f30cfa1dfc0ac4049842e035404885fb0c0a552c120404581aa03bc04685fb0c0a54dc8f595e70c6d00a604d85e88027004c3a8401b8052))) (q (ReplayFast.packedGroup 3 0x400b8014801352a40b68005020208640d681d9228245ec810820c800f000c0118001002e0b64003836729d603e402040078c6a001409294310006008c000801705b205b4008805700822ea407c8323072e05a40358465279646144f980208003000c003810d29524b042b4800f0c3e001430d862300120004079950d28e2041c05787a106be1874012400181b652a4960816d000a4374883910101060d8c206800102621e8407d8361094a51c402190c7015e031c87d80e907a2443482889a1041614c44ad400182da513407c800100f2038405781da801302fc98c894726c5001e00185b3014e03ac003400382d6) (q (ReplayFast.packedGroup 2 0x2b486e4009800a024498c816902e203e401540078006008c000801725820014a1881250c6a18cc003825101220874574800b0d32034c3e083f7079600a404d802f13e616fa003c0030046000400380e307163c640204007a61618cc31a8005024a01d400180230002005c003835f001205a404b8b0722f6) (ReplayFast.packedGroup 1 0x3480010036188c000801b0ad2001486e945f00c900060018001002e008c003800901e654340b480910152004a004c0090016275c03680128017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39942 : (runProg 6 (evenMask 217) (s39942,get4 s39942 0) p39942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39942 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3304 128),Z7084,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z4403,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5370 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5819,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩⟩,⟨⟨Z175,Z3563,(R Z7299 u16 16),Z175⟩,⟨(R u87 Z1158 87),(R Z4581 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1977,(R Z5544 u106 106),Z1977,Z1977⟩,⟨Z2656,Z6122,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z431 65),Z3750,(R (R Z7475 u16 16) u46 46),(R u65 Z431 65)⟩,⟨Z1330,Z4703,Z1330,Z1330⟩,⟨(R u57 Z2089 57),(R Z5677 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2761 53),(R Z6478 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z717 15),Z4127,(R Z7783 u46 46),(R u15 Z717 15)⟩,⟨Z1553,(R Z5153 u106 106),Z1553,Z1553⟩,⟨Z2264,(R Z5752 u127 127),Z2264,Z2264⟩,⟨(R u121 Z2938 121),(R Z6829 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R Z7135 u30 30),(R u65 Z28 65)⟩,⟨Z1018,(R Z4502 u124 124),Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R Z5387 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2489,(R Z5837 u127 127),Z2489,Z2489⟩⟩,⟨⟨(R u14 Z242 14),Z3614,(R Z7373 u46 46),(R u14 Z242 14)⟩,⟨(R u87 Z1178 87),Z4606,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2016,Z5560,Z2016,Z2016⟩,⟨Z2692,Z6214,Z2692,Z2692⟩⟩,⟨⟨(R u15 Z506 15),Z3789,(R Z7568 u30 30),(R u15 Z506 15)⟩,⟨(R u91 Z1375 91),(R Z4731 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2159 u46 46),Z5698,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u53 Z2808 53),(R Z6614 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4167,(R Z7827 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5169 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2321,(R Z5769 u106 106),Z2321,Z2321⟩,⟨(R u57 Z2954 57),(R Z6874 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,(R Z7190 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z5407 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5859 u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u87 Z317 87),Z3651,(R Z7425 u16 16),(R u87 Z317 87)⟩,⟨(R Z1234 u96 96),(R Z4638 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2036,(R Z5576 u127 127),Z2036,Z2036⟩,⟨(R u53 Z2724 53),(R Z6298 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3837,(R (R Z7648 u30 30) u46 46),(R u68 Z580 68)⟩,⟨(R u32 Z1407 32),Z5107,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2219,(R (R Z5714 u106 106) u124 124),Z2219,Z2219⟩,⟨(R Z2885 u64 64),Z6702,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z885,Z4259,Z885,Z885⟩,⟨Z1736,(R Z5189 u127 127),Z1736,Z1736⟩,⟨Z2376,(R (R Z5785 u106 106) u127 127),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6937 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,(R (R Z7253 u30 30) u46 46),(R u4 Z158 4)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨Z1957,Z5528,Z1957,Z1957⟩,⟨Z2607,Z6002,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z373 68),Z3713,(R (R Z7451 u16 16) u30 30),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z4673,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2064,Z5661,Z2064,Z2064⟩,⟨(R u117 Z2744 117),(R (R Z6336 u16 16) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3875,Z7725,(R u15 Z615 15)⟩,⟨Z1479,Z5136,Z1479,Z1479⟩,⟨Z2238,(R Z5731 u127 127),Z2238,Z2238⟩,⟨(R u57 Z2918 57),(R Z6780 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z916,(R Z4301 u124 124),Z916,Z916⟩,⟨Z1787,(R Z5353 u106 106),Z1787,Z1787⟩,⟨(R u15 Z2410 15),Z5802,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7013,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z7107,(R u1 Z10 1)⟩,⟨(R u4 Z987 4),Z4414,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5374 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2454,Z5823,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z202 65),Z3569,(R Z7304 u16 16),(R u65 Z202 65)⟩,⟨(R u87 Z1163 87),(R (R Z4586 u106 106) u127 127),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1995,(R (R Z5548 u106 106) u124 124),Z1995,Z1995⟩,⟨Z2666,Z6146,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z446 14),Z3759,(R Z7480 u16 16),(R u14 Z446 14)⟩,⟨Z1335,(R Z4710 u124 124),Z1335,Z1335⟩,⟨(R u57 Z2100 57),Z5682,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2781 117),(R Z6538 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z721 15),Z4144,Z7800,(R u15 Z721 15)⟩,⟨(R u15 Z1569 15),Z5157,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2273,(R Z5757 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2942 121),(R Z6843 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7148 u46 46),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R Z4509 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5392,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2493,(R Z5846 u127 127),Z2493,Z2493⟩⟩,⟨⟨Z264,Z3618,(R Z7388 u46 46),Z264⟩,⟨Z1182,Z4614,Z1182,Z1182⟩,⟨Z2023,Z5564,Z2023,Z2023⟩,⟨Z2698,(R Z6234 u16 16),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z529 91),Z3801,(R (R Z7593 u30 30) u46 46),(R u91 Z529 91)⟩,⟨(R u91 Z1381 91),(R Z5078 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,(R Z5702 u124 124),Z2189,Z2189⟩,⟨(R u53 Z2820 53),Z6642,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z814 1),Z4171,(R Z7837 u46 46),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5175 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2326,(R (R Z5773 u106 106) u127 127),Z2326,Z2326⟩,⟨(R u121 Z2979 121),(R Z6886 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3452,(R Z7194 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1097 u30 30),Z4532,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,(R Z5412 u124 124),Z1919,Z1919⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5863 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3675,(R Z7431 u16 16),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),Z4643,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2046,(R Z5580 u127 127),Z2046,Z2046⟩,⟨(R u53 Z2729 53),(R (R Z6312 u16 16) u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3854,(R Z7663 u46 46),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),Z5111,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2223,Z5718,Z2223,Z2223⟩,⟨Z2895,Z6737,Z2895,Z2895⟩⟩,⟨⟨Z894,(R Z4274 u106 106),Z894,Z894⟩,⟨Z1750,Z5328,Z1750,Z1750⟩,⟨(R (R Z2396 u78 78) u106 106),Z5789,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3073 u64 64),(R Z6943 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3506,Z7269,(R u68 Z163 68)⟩,⟨Z1118,(R Z4554 u106 106),Z1118,Z1118⟩,⟨Z1964,(R Z5532 u106 106),Z1964,Z1964⟩,⟨Z2611,Z6018,Z2611,Z2611⟩⟩,⟨⟨Z387,Z3722,(R Z7458 u16 16),Z387⟩,⟨(R Z1310 u30 30),Z4685,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2070,(R Z5665 u106 106),Z2070,Z2070⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3879,(R Z7738 u30 30),(R (R Z647 u78 78) u79 79)⟩,⟨Z1496,Z5140,Z1496,Z1496⟩,⟨Z2242,(R Z5740 u124 124),Z2242,Z2242⟩,⟨(R u57 Z2922 57),(R Z6784 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z4306,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1796,Z5357,Z1796,Z1796⟩,⟨Z2415,(R Z5806 u127 127),Z2415,Z2415⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7032 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3325,Z7119,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4472,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R Z5378 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5828,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3587,(R Z7333 u30 30),(R u65 Z212 65)⟩,⟨(R u87 Z1167 87),Z4590,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2001,Z5552,Z2001,Z2001⟩,⟨Z2671,Z6162,Z2671,Z2671⟩⟩,⟨⟨Z464,Z3776,(R Z7502 u30 30),Z464⟩,⟨Z1339,(R Z4721 u124 124),Z1339,Z1339⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z725 15),Z4153,Z7806,(R u15 Z725 15)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5161,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5761 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z2946,(R Z6852 u46 46),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,(R Z7159 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4514 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R Z5396 u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u128 Z2497 128),(R (R Z5851 u124 124) u127 127),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z277,Z3632,(R (R Z7401 u16 16) u30 30),Z277⟩,⟨(R u32 Z1202 32),Z4624,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2027,Z5568,Z2027,Z2027⟩,⟨(R Z2713 u124 124),Z6266,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3826,Z7638,(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),Z5083,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2198,(R (R Z5706 u124 124) u127 127),Z2198,Z2198⟩,⟨(R u117 Z2844 117),Z6662,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4178 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,(R Z5180 u124 124),Z1718,Z1718⟩,⟨Z2334,(R Z5777 u106 106),Z2334,Z2334⟩,⟨(R u57 Z3000 57),(R Z6907 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3458,(R (R Z7198 u16 16) u46 46),(R u4 Z144 4)⟩,⟨(R Z1102 u30 30),Z4538,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,(R Z5417 u127 127),Z1940,Z1940⟩,⟨Z2582,(R (R Z5867 u124 124) u127 127),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3690,(R (R Z7440 u16 16) u46 46),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4647 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2053,(R Z5584 u124 124),Z2053,Z2053⟩,⟨(R u53 Z2736 53),(R Z6324 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z599,Z3861,Z7680,Z599⟩,⟨Z1447,(R Z5128 u106 106),Z1447,Z1447⟩,⟨Z2228,(R Z5722 u124 124),Z2228,Z2228⟩,⟨Z2901,Z6743,Z2901,Z2901⟩⟩,⟨⟨Z901,Z4283,Z901,Z901⟩,⟨(R Z1763 u106 106),Z5332,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5793 u124 124),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6978 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,(R Z7283 u46 46),(R u68 Z167 68)⟩,⟨Z1123,(R Z4564 u106 106),Z1123,Z1123⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨Z2635,Z6050,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3730,(R (R Z7464 u16 16) u46 46),(R u65 Z415 65)⟩,⟨Z1316,(R Z4692 u127 127),Z1316,Z1316⟩,⟨Z2077,(R (R Z5669 u106 106) u124 124),Z2077,Z2077⟩,⟨Z2753,(R Z6388 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z651 u79 79),Z3883,(R Z7746 u30 30),(R Z651 u79 79)⟩,⟨Z1531,(R Z5145 u124 124),Z1531,Z1531⟩,⟨Z2248,(R Z5744 u124 124),Z2248,Z2248⟩,⟨(R u121 Z2930 121),(R (R Z6789 u16 16) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z4374,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1808,(R Z5362 u127 127),Z1808,Z1808⟩,⟨(R u15 Z2419 15),(R Z5810 u127 127),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u128 Z3199 128),(R Z7053 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7128 u30 30),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z4490,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z5382,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2485,(R Z5832 u124 124),Z2485,Z2485⟩⟩,⟨⟨Z225,Z3594,(R (R Z7358 u30 30) u46 46),Z225⟩,⟨(R u87 Z1174 87),Z4600,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2010,(R Z5556 u124 124),Z2010,Z2010⟩,⟨Z2680,Z6182,Z2680,Z2680⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3783,(R Z7518 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1370 91),(R (R Z4726 u124 124) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2140,Z5694,Z2140,Z2140⟩,⟨(R u117 Z2789 117),Z6570,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),Z4158,(R Z7813 u46 46),(R (R u15 Z730 15) u16 16)⟩,⟨(R u1 Z1672 1),Z5165,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2316 u46 46),(R (R Z5765 u106 106) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z2950 57),Z6860,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,(R Z7168 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4520,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1903 117),(R Z5402 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2507,Z5855,Z2507,Z2507⟩⟩,⟨⟨(R u15 Z290 15),Z3642,(R Z7418 u16 16),(R u15 Z290 15)⟩,⟨(R u87 Z1212 87),Z4630,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2031,Z5572,Z2031,Z2031⟩,⟨(R Z2717 u124 124),(R Z6280 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3830,(R Z7644 u30 30),(R u4 Z561 4)⟩,⟨(R u91 Z1391 91),Z5103,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2213,(R Z5710 u106 106),Z2213,Z2213⟩,⟨Z2878,Z6682,Z2878,Z2878⟩⟩,⟨⟨Z871,(R Z4187 u127 127),Z871,Z871⟩,⟨Z1726,(R Z5184 u124 124),Z1726,Z1726⟩,⟨Z2344,(R Z5781 u106 106),Z2344,Z2344⟩,⟨(R u57 Z3011 57),(R Z6922 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3488,Z7224,(R u4 Z154 4)⟩,⟨Z1107,(R Z4544 u124 124),Z1107,Z1107⟩,⟨(R Z1949 u46 46),Z5524,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2601,(R Z5871 u127 127),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z366 68),Z3707,(R (R Z7447 u16 16) u30 30),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4664 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2058,Z5654,Z2058,Z2058⟩,⟨(R u117 Z2740 117),(R Z6330 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z607 14),Z3866,(R Z7701 u46 46),(R u14 Z607 14)⟩,⟨(R Z1471 u30 30),Z5132,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2234,Z5727,Z2234,Z2234⟩,⟨(R u128 Z2905 128),(R Z6754 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z911,Z4293,Z911,Z911⟩,⟨Z1771,Z5336,Z1771,Z1771⟩,⟨(R u15 Z2405 15),Z5797,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3546,(R Z7295 u16 16),(R u68 Z171 68)⟩,⟨Z1127,(R Z4571 u106 106),Z1127,Z1127⟩,⟨Z1973,Z5540,Z1973,Z1973⟩,⟨Z2646,Z6092,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3737,(R Z7469 u16 16),(R u65 Z424 65)⟩,⟨Z1326,(R Z4698 u124 124),Z1326,Z1326⟩,⟨Z2081,Z5673,Z2081,Z2081⟩,⟨(R u53 Z2757 53),Z6442,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z3955,(R (R Z7759 u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5149 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2256,Z5748,Z2256,Z2256⟩,⟨(R u121 Z2934 121),Z6798,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z970,Z4386,Z970,Z970⟩,⟨Z1816,Z5366,Z1816,Z1816⟩,⟨Z2428,(R Z5814 u124 124),Z2428,Z2428⟩,⟨(R Z3233 u64 64),(R Z7077 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7085 u30 30),(R u1 Z6 1)⟩,⟨(R u4 Z982 4),Z4406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5371,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5820 u124 124),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩⟩,⟨⟨(R u1 Z176 1),Z3564,(R Z7301 u16 16),(R u1 Z176 1)⟩,⟨(R u87 Z1160 87),(R Z4582 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1982,(R Z5545 u106 106),Z1982,Z1982⟩,⟨Z2660,Z6126,Z2660,Z2660⟩⟩,⟨⟨Z436,Z3756,(R Z7476 u16 16),Z436⟩,⟨Z1331,(R Z4705 u127 127),Z1331,Z1331⟩,⟨(R u57 Z2091 57),Z5678,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2762 53),Z6502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z718 15),Z4133,(R Z7787 u46 46),(R u15 Z718 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5154 u106 106) u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2266,(R Z5753 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2939 121),Z6831,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,(R Z7141 u46 46),(R u65 Z29 65)⟩,⟨Z1023,Z4505,Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z5389 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 Z2490 128),(R Z5840 u124 124),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u14 Z243 14),Z3615,(R Z7379 u46 46),(R u14 Z243 14)⟩,⟨(R u87 Z1179 87),Z4608,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,Z5561,Z2018,Z2018⟩,⟨Z2693,(R Z6218 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R Z517 u27 27),Z3795,(R Z7574 u46 46),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),(R Z4732 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2160,(R Z5699 u124 124),Z2160,Z2160⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4168,(R Z7833 u46 46),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R Z5171 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2322,(R Z5770 u106 106),Z2322,Z2322⟩,⟨(R u57 Z2955 57),Z6875,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,(R Z7191 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,Z4526,Z1077,Z1077⟩,⟨(R u117 Z1913 117),Z5408,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5860 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u87 Z323 87),Z3671,(R Z7428 u16 16),(R u87 Z323 87)⟩,⟨Z1235,(R Z4640 u124 124),Z1235,Z1235⟩,⟨Z2038,Z5577,Z2038,Z2038⟩,⟨(R u53 Z2725 53),(R Z6302 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3839,(R Z7649 u30 30),(R u68 Z581 68)⟩,⟨Z1409,Z5108,Z1409,Z1409⟩,⟨Z2220,(R Z5715 u106 106),Z2220,Z2220⟩,⟨(R u128 Z2890 128),(R Z6716 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z888,Z4266,Z888,Z888⟩,⟨Z1738,(R Z5190 u124 124),Z1738,Z1738⟩,⟨Z2377,(R (R Z5786 u106 106) u124 124),Z2377,Z2377⟩,⟨Z3062,(R Z6940 u16 16),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,(R Z7254 u30 30),(R u68 Z160 68)⟩,⟨Z1115,(R Z4550 u127 127),Z1115,Z1115⟩,⟨Z1959,(R Z5529 u124 124),Z1959,Z1959⟩,⟨Z2608,Z6006,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z377 68),Z3715,(R Z7453 u16 16),(R u68 Z377 68)⟩,⟨Z1288,Z4674,Z1288,Z1288⟩,⟨Z2065,(R Z5662 u127 127),Z2065,Z2065⟩,⟨(R u117 Z2745 117),(R Z6338 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z644,Z3876,(R Z7727 u46 46),Z644⟩,⟨Z1481,(R Z5137 u127 127),Z1481,Z1481⟩,⟨Z2239,(R Z5735 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2919 57),(R Z6781 u16 16),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z917,(R Z4302 u124 124),Z917,Z917⟩,⟨Z1788,Z5354,Z1788,Z1788⟩,⟨(R u15 Z2411 15),Z5803,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7027 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,(R Z7108 u30 30),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4418 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5375 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2459,(R Z5825 u124 124),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z206 65),Z3570,(R Z7305 u16 16),(R u65 Z206 65)⟩,⟨(R u87 Z1164 87),(R (R Z4587 u106 106) u127 127),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1998,(R Z5549 u106 106),Z1998,Z1998⟩,⟨Z2667,Z6150,Z2667,Z2667⟩⟩,⟨⟨(R u14 Z447 14),Z3762,(R (R Z7483 u16 16) u46 46),(R u14 Z447 14)⟩,⟨Z1336,(R Z4712 u124 124),Z1336,Z1336⟩,⟨(R u121 Z2121 121),(R Z5684 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2782 117),(R Z6549 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z722 15),Z4146,Z7803,(R u15 Z722 15)⟩,⟨(R u91 (R u87 Z1590 87) 91),Z5158,(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2275,(R (R Z5758 u106 106) u124 124),Z2275,Z2275⟩,⟨(R u121 Z2943 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,Z7150,(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z4510 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z5393,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u128 Z2494 128),(R Z5847 u124 124),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨Z270,Z3619,Z7389,Z270⟩,⟨(R u32 Z1196 32),Z4615,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2024,(R Z5565 u127 127),Z2024,Z2024⟩,⟨Z2699,(R Z6236 u16 16),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z535 91),Z3806,Z7606,(R u91 Z535 91)⟩,⟨(R u91 Z1384 91),Z5080,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2191,Z5703,Z2191,Z2191⟩,⟨(R u117 Z2833 117),Z6646,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z819 1),Z4173,(R Z7843 u46 46),(R u1 Z819 1)⟩,⟨Z1706,(R Z5177 u127 127),Z1706,Z1706⟩,⟨Z2328,(R Z5774 u106 106),Z2328,Z2328⟩,⟨(R u121 Z2981 121),(R Z6897 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3454,(R Z7195 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z4533,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,(R Z5414 u127 127),Z1924,Z1924⟩,⟨Z2560,Z5864,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z340 4),Z3677,(R Z7432 u16 16),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),Z4644,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2050,(R Z5581 u124 124),Z2050,Z2050⟩,⟨(R u53 Z2731 53),(R Z6314 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3858,Z7671,(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),(R Z5112 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R u128 Z2896 128),(R Z6738 u30 30),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z895,Z4277,Z895,Z895⟩,⟨(R Z1760 u106 106),Z5329,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5790,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3074 u64 64),(R Z6955 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3519,(R Z7274 u46 46),(R u68 Z164 68)⟩,⟨Z1119,(R Z4555 u106 106),Z1119,Z1119⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨Z2613,Z6040,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3725,(R Z7459 u16 16),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),Z4686,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2071,(R Z5666 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2750 117),Z6354,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3880,(R Z7743 u30 30),(R (R Z648 u78 78) u79 79)⟩,⟨Z1497,Z5141,Z1497,Z1497⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨(R u57 Z2927 57),(R Z6785 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4309 u127 127),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1802,Z5358,Z1802,Z1802⟩,⟨(R u15 Z2416 15),Z5807,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3196 128),(R Z7038 u16 16),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,Z7123,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4474 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R (R Z5379 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2481,(R Z5829 u124 124),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z214 65),Z3589,(R Z7339 u46 46),(R u65 Z214 65)⟩,⟨(R u87 Z1169 87),Z4592,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2003,Z5553,Z2003,Z2003⟩,⟨Z2674,Z6172,Z2674,Z2674⟩⟩,⟨⟨(R Z487 u78 78),Z3778,(R Z7508 u46 46),(R Z487 u78 78)⟩,⟨Z1340,(R Z4722 u124 124),Z1340,Z1340⟩,⟨(R u121 Z2128 121),(R Z5690 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2786 117),(R (R Z6556 u30 30) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),Z4154,(R Z7808 u46 46),(R (R u15 Z726 15) u16 16)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5162 u124 124),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5762 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2947 57),Z6853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3390,Z7160,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4515 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z5398,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 Z2499 128),(R Z5852 u127 127),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3633,(R (R Z7407 u16 16) u46 46),(R Z279 u78 78)⟩,⟨(R Z1205 u23 23),Z4626,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2028,(R Z5569 u124 124),Z2028,Z2028⟩,⟨(R Z2714 u124 124),Z6270,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3827,(R Z7639 u46 46),(R u4 Z554 4)⟩,⟨(R u91 Z1388 91),Z5084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,(R Z5707 u127 127),Z2207,Z2207⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6666,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z845 65),Z4182,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5181,Z1720,Z1720⟩,⟨Z2336,(R (R Z5778 u106 106) u127 127),Z2336,Z2336⟩,⟨(R u57 Z3001 57),(R Z6913 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3460,(R Z7199 u16 16),(R u4 Z146 4)⟩,⟨Z1103,Z4540,Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z5521,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2585,(R Z5868 u127 127),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3691,(R Z7441 u16 16),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z4648 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,(R (R Z5585 u124 124) u127 127),Z2054,Z2054⟩,⟨(R u117 Z2737 117),(R Z6326 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z3862,(R Z7682 u46 46),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1464,Z5129,Z1464,Z1464⟩,⟨Z2230,Z5723,Z2230,Z2230⟩,⟨(R u128 Z2902 128),(R Z6744 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z903,Z4286,Z903,Z903⟩,⟨(R Z1764 u106 106),Z5333,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2401,Z5794,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6980,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,(R Z7287 u46 46),(R u68 Z168 68)⟩,⟨Z1124,(R Z4566 u106 106),Z1124,Z1124⟩,⟨Z1970,Z5537,Z1970,Z1970⟩,⟨Z2636,Z6068,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z418 65),Z3732,(R Z7465 u16 16),(R u65 Z418 65)⟩,⟨Z1319,Z4693,Z1319,Z1319⟩,⟨Z2078,(R Z5670 u106 106),Z2078,Z2078⟩,⟨(R u53 Z2754 53),Z6394,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3884,(R (R Z7750 u30 30) u46 46),(R u14 Z657 14)⟩,⟨Z1533,Z5146,Z1533,Z1533⟩,⟨Z2253,Z5745,Z2253,Z2253⟩,⟨(R u121 Z2931 121),(R Z6790 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u87 Z956 87),Z4378,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1813,(R Z5363 u106 106),Z1813,Z1813⟩,⟨(R u15 Z2420 15),(R Z5811 u124 124),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 Z3200 128),(R Z7064 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7129 u30 30),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z4493,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z5383,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2486 128),(R Z5834 u127 127),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z228,Z3595,(R Z7360 u30 30),Z228⟩,⟨(R u87 Z1175 87),Z4601,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2012,Z5557,Z2012,Z2012⟩,⟨Z2681,(R Z6196 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3784,(R Z7526 u30 30),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),(R (R Z4728 u124 124) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2151,(R Z5695 u124 124),Z2151,Z2151⟩,⟨Z2805,Z6582,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z731 15),Z4159,(R Z7823 u46 46),(R u15 Z731 15)⟩,⟨(R u1 Z1674 1),Z5166,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2318 u46 46),(R Z5766 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z2951 57),Z6861,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,(R Z7173 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4521,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1905 117),Z5403,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5856 u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u15 Z296 15),Z3644,(R (R Z7419 u16 16) u46 46),(R u15 Z296 15)⟩,⟨(R u87 Z1215 87),Z4631,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2032,Z5573,Z2032,Z2032⟩,⟨(R Z2718 u124 124),Z6282,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3832,(R Z7645 u30 30),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2215,(R Z5711 u106 106),Z2215,Z2215⟩,⟨(R Z2880 u64 64),(R Z6690 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z877,(R Z4188 u127 127),Z877,Z877⟩,⟨Z1729,Z5185,Z1729,Z1729⟩,⟨Z2345,(R (R Z5782 u106 106) u127 127),Z2345,Z2345⟩,⟨(R u57 Z3013 57),(R Z6928 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3489,(R Z7228 u30 30),(R u4 Z155 4)⟩,⟨Z1108,Z4545,Z1108,Z1108⟩,⟨(R Z1950 u46 46),Z5525,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2602,(R (R Z5872 u124 124) u127 127),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z367 68),Z3708,(R (R Z7448 u16 16) u30 30),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4669 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2059,Z5658,Z2059,Z2059⟩,⟨(R u117 Z2741 117),(R Z6331 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z609 14),Z3868,(R Z7708 u46 46),(R u14 Z609 14)⟩,⟨(R Z1472 u30 30),Z5133,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2235,Z5728,Z2235,Z2235⟩,⟨Z2908,(R Z6760 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z913,Z4294,Z913,Z913⟩,⟨Z1776,(R Z5337 u124 124),Z1776,Z1776⟩,⟨Z2407,Z5798,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7009,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3547,(R Z7296 u16 16),(R u68 Z172 68)⟩,⟨Z1128,(R Z4574 u106 106),Z1128,Z1128⟩,⟨Z1974,(R Z5541 u127 127),Z1974,Z1974⟩,⟨Z2647,Z6094,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z427 65),Z3738,(R (R Z7470 u16 16) u46 46),(R u65 Z427 65)⟩,⟨Z1327,(R Z4699 u124 124),Z1327,Z1327⟩,⟨Z2082,Z5674,Z2082,Z2082⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z3971 u127 127),(R (R Z7763 u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5150 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2258,(R Z5749 u127 127),Z2258,Z2258⟩,⟨(R u121 Z2935 121),(R Z6814 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4390,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5367,Z1817,Z1817⟩,⟨Z2429,(R (R Z5815 u124 124) u127 127),Z2429,Z2429⟩,⟨(R Z3234 u64 64),(R (R Z7078 u16 16) u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),Z7086,(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R Z4410 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5372 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5821,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨(R u1 Z180 1),Z3566,(R Z7302 u16 16),(R u1 Z180 1)⟩,⟨(R u87 Z1161 87),(R Z4583 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,(R Z5546 u106 106),Z1984,Z1984⟩,⟨Z2661,Z6134,Z2661,Z2661⟩⟩,⟨⟨Z440,Z3757,(R Z7477 u16 16),Z440⟩,⟨Z1332,(R Z4706 u127 127),Z1332,Z1332⟩,⟨(R u57 Z2093 57),(R Z5679 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2763 53),(R Z6518 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z719 15),Z4134,(R Z7791 u46 46),(R u15 Z719 15)⟩,⟨(R u32 Z1557 32),(R Z5155 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2267,(R Z5754 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2940 121),(R Z6835 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7143,(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),Z4506,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),Z5390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2491,(R Z5842 u127 127),Z2491,Z2491⟩⟩,⟨⟨(R u14 Z248 14),Z3616,(R Z7384 u46 46),(R u14 Z248 14)⟩,⟨(R u87 Z1180 87),(R Z4612 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z5562,Z2021,Z2021⟩,⟨Z2695,Z6222,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z522 91),Z3797,Z7576,(R u91 Z522 91)⟩,⟨(R u91 Z1377 91),Z5074,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2161 u46 46),Z5700,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u53 Z2817 53),Z6634,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4169,Z7834,(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),Z5172,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2323,(R (R Z5771 u106 106) u124 124),Z2323,Z2323⟩,⟨(R u57 Z2956 57),(R Z6878 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,(R (R Z7192 u16 16) u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,Z4528,Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5409 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5861 u124 124) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z329 u79 79),Z3672,(R Z7429 u16 16),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),Z4641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R Z5578 u124 124),Z2042,Z2042⟩,⟨(R u53 Z2726 53),(R Z6306 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3840,(R Z7650 u30 30),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),Z5109,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2221,(R (R Z5716 u106 106) u127 127),Z2221,Z2221⟩,⟨(R u128 Z2893 128),(R Z6727 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z890,Z4270,Z890,Z890⟩,⟨Z1741,(R (R Z5191 u124 124) u127 127),Z1741,Z1741⟩,⟨Z2382,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2382,Z2382⟩,⟨Z3068,(R Z6941 u16 16),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3503,(R Z7261 u46 46),(R u68 Z161 68)⟩,⟨Z1116,(R Z4551 u127 127),Z1116,Z1116⟩,⟨Z1961,Z5530,Z1961,Z1961⟩,⟨Z2609,Z6010,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z378 68),Z3719,(R Z7456 u16 16),(R u68 Z378 68)⟩,⟨Z1290,Z4678,Z1290,Z1290⟩,⟨Z2066,(R Z5663 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2747 117),(R Z6340 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z645,Z3877,(R Z7728 u46 46),Z645⟩,⟨Z1487,(R Z5138 u106 106),Z1487,Z1487⟩,⟨Z2240,(R Z5737 u127 127),Z2240,Z2240⟩,⟨(R u57 Z2920 57),(R Z6782 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z4303 u124 124),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1789,Z5355,Z1789,Z1789⟩,⟨Z2413,(R Z5804 u124 124),Z2413,Z2413⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7028,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R Z7114 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4420 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R Z5376 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5826,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3581,(R Z7316 u46 46),(R u65 Z207 65)⟩,⟨(R u87 Z1165 87),(R (R Z4588 u106 106) u127 127),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1999,(R (R Z5550 u106 106) u127 127),Z1999,Z1999⟩,⟨Z2668,(R Z6154 u46 46),Z2668,Z2668⟩⟩,⟨⟨(R u14 Z453 14),Z3763,(R (R Z7484 u16 16) u46 46),(R u14 Z453 14)⟩,⟨Z1337,(R Z4718 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2123 121),(R Z5686 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2783 117),(R Z6550 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4150 u106 106),(R Z7804 u46 46),(R u15 Z723 15)⟩,⟨(R u32 Z1611 32),Z5159,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5759 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2944 121),(R Z6845 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7154 u46 46),(R u65 Z34 65)⟩,⟨(R Z1044 u23 23),(R Z4511 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u53 Z1879 53),(R Z5394 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2495,(R Z5849 u127 127),Z2495,Z2495⟩⟩,⟨⟨(R Z275 u78 78),Z3620,(R Z7392 u46 46),(R Z275 u78 78)⟩,⟨(R u32 Z1197 32),(R Z4618 u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2025,Z5566,Z2025,Z2025⟩,⟨Z2704,(R Z6256 u30 30),Z2704,Z2704⟩⟩,⟨⟨(R Z541 u79 79),Z3809,Z7620,(R Z541 u79 79)⟩,⟨(R u91 Z1385 91),Z5081,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2194,(R Z5704 u127 127),Z2194,Z2194⟩,⟨(R u117 Z2835 117),Z6654,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z833,Z4174,(R Z7849 u46 46),Z833⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨Z2330,(R Z5775 u106 106),Z2330,Z2330⟩,⟨(R (R Z2998 u106 106) u124 124),Z6898,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3455,(R Z7196 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),Z4534,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,(R Z5415 u124 124),Z1928,Z1928⟩,⟨Z2576,(R Z5865 u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z341 4),Z3684,(R (R Z7434 u16 16) u30 30),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R Z4645 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2051,Z5582,Z2051,Z2051⟩,⟨(R u53 Z2732 53),(R Z6318 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3859,(R Z7674 u46 46),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),(R Z5114 u127 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2225,Z5720,Z2225,Z2225⟩,⟨(R u128 Z2899 128),Z6739,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z897,Z4281,Z897,Z897⟩,⟨Z1761,(R Z5330 u106 106),Z1761,Z1761⟩,⟨(R Z2398 u78 78),Z5791,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3075 u64 64),(R Z6972 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3527,Z7275,(R u68 Z165 68)⟩,⟨Z1120,(R Z4558 u106 106),Z1120,Z1120⟩,⟨Z1966,Z5534,Z1966,Z1966⟩,⟨Z2623,(R Z6042 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3727,(R Z7462 u16 16),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),Z4687,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2073,(R Z5667 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2751 117),Z6358,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3881,(R (R Z7744 u30 30) u46 46),(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,Z5142,Z1498,Z1498⟩,⟨Z2245,(R Z5742 u127 127),Z2245,Z2245⟩,⟨(R u57 Z2928 57),(R Z6787 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R Z4310 u127 127),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1803,Z5359,Z1803,Z1803⟩,⟨(R u15 Z2417 15),(R Z5808 u124 124),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 Z3197 128),(R Z7043 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R Z7124 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4478,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R Z5380 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 Z2483 128),Z5830,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3591,(R Z7349 u46 46),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),Z4596,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2007,Z5554,Z2007,Z2007⟩,⟨Z2675,(R Z6174 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3780,Z7510,(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),(R Z4723 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2131 u106 106),(R Z5692 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2787 117),(R Z6561 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4155,Z7810,(R (R u15 Z728 15) u16 16)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5163,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5763 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2948 57),Z6858,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,(R Z7163 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4516 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z5399,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 Z2500 128),Z5853,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3637,(R Z7408 u16 16),(R Z280 u78 78)⟩,⟨(R u87 Z1209 87),Z4628,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2029,Z5570,Z2029,Z2029⟩,⟨Z2715,Z6274,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z555 4),Z3828,Z7641,(R u4 Z555 4)⟩,⟨(R u91 Z1389 91),(R Z5085 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2210,(R Z5708 u106 106),Z2210,Z2210⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6674 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z859,(R Z4185 u127 127),Z859,Z859⟩,⟨Z1723,(R Z5182 u127 127),Z1723,Z1723⟩,⟨Z2339,(R Z5779 u106 106),Z2339,Z2339⟩,⟨(R u57 Z3002 57),Z6914,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3465,(R Z7200 u16 16),(R u4 Z152 4)⟩,⟨Z1104,(R Z4542 u124 124),Z1104,Z1104⟩,⟨(R Z1946 u46 46),(R Z5522 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2599,(R Z5869 u124 124),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3692,(R (R Z7444 u16 16) u30 30),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z4653,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5586 u127 127),Z2055,Z2055⟩,⟨(R u117 Z2738 117),(R Z6328 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z3863,(R Z7683 u46 46),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1469 u30 30),Z5130,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2232,(R Z5724 u127 127),Z2232,Z2232⟩,⟨(R u128 Z2903 128),Z6745,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z905,Z4288,Z905,Z905⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨Z2403,(R Z5795 u127 127),Z2403,Z2403⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6988 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,(R Z7288 u46 46),(R u68 Z169 68)⟩,⟨Z1125,(R Z4569 u106 106),Z1125,Z1125⟩,⟨Z1971,Z5538,Z1971,Z1971⟩,⟨Z2637,(R Z6086 u46 46),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7466 u16 16),(R u65 Z421 65)⟩,⟨Z1320,Z4694,Z1320,Z1320⟩,⟨Z2079,(R (R Z5671 u106 106) u127 127),Z2079,Z2079⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z3885,(R Z7754 u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1535,(R Z5147 u127 127),Z1535,Z1535⟩,⟨Z2254,(R Z5746 u127 127),Z2254,Z2254⟩,⟨(R u121 Z2932 121),(R Z6791 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4380,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,Z5364,Z1814,Z1814⟩,⟨(R u15 Z2421 15),Z5812,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3209,(R Z7071 u16 16),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R (R Z7133 u30 30) u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z4494,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5385,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2487,(R Z5835 u124 124),Z2487,Z2487⟩⟩,⟨⟨(R u14 Z236 14),Z3596,Z7362,(R u14 Z236 14)⟩,⟨(R u87 Z1176 87),Z4602,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2013,(R Z5558 u127 127),Z2013,Z2013⟩,⟨Z2683,Z6200,Z2683,Z2683⟩⟩,⟨⟨Z493,Z3786,(R (R Z7527 u30 30) u46 46),Z493⟩,⟨(R u91 Z1373 91),(R Z4729 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2157 u46 46),Z5696,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2806,Z6590,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4165,Z7824,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1680,Z5167,Z1680,Z1680⟩,⟨(R Z2319 u46 46),(R (R Z5767 u106 106) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z2952 57),(R Z6865 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3422,(R Z7178 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4522,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5404,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5857 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z304 u23 23),Z3645,(R Z7420 u16 16),(R Z304 u23 23)⟩,⟨(R u87 Z1218 87),Z4634,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2033,(R Z5574 u124 124),Z2033,Z2033⟩,⟨(R u53 Z2721 53),Z6284,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3833,(R Z7646 u30 30),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R Z5105 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2216,(R Z5712 u106 106),Z2216,Z2216⟩,⟨(R Z2881 u64 64),(R Z6692 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z879,Z4257,Z879,Z879⟩,⟨Z1734,(R Z5186 u127 127),Z1734,Z1734⟩,⟨Z2346,(R (R Z5783 u106 106) u124 124),Z2346,Z2346⟩,⟨(R u121 Z3039 121),(R Z6934 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3491,Z7235,(R u4 Z156 4)⟩,⟨Z1110,Z4546,Z1110,Z1110⟩,⟨Z1952,Z5526,Z1952,Z1952⟩,⟨Z2604,(R Z5970 u16 16),Z2604,Z2604⟩⟩,⟨⟨(R u68 Z371 68),Z3710,(R (R (R Z7449 u16 16) u30 30) u46 46),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4670 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2061,Z5659,Z2061,Z2061⟩,⟨(R u117 Z2742 117),(R (R Z6333 u16 16) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z611 15),Z3873,Z7718,(R u15 Z611 15)⟩,⟨Z1473,Z5134,Z1473,Z1473⟩,⟨Z2236,(R Z5729 u124 124),Z2236,Z2236⟩,⟨(R u57 Z2914 57),Z6761,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z914,Z4295,Z914,Z914⟩,⟨Z1777,Z5338,Z1777,Z1777⟩,⟨(R u15 Z2408 15),(R Z5799 u124 124),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7010,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3550,(R (R Z7297 u16 16) u30 30),(R u68 Z173 68)⟩,⟨(R u87 Z1156 87),(R (R Z4578 u106 106) u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1975,(R Z5542 u106 106),Z1975,Z1975⟩,⟨Z2648,(R Z6110 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z428 65),Z3739,(R Z7471 u16 16),(R u65 Z428 65)⟩,⟨Z1328,Z4701,Z1328,Z1328⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨(R u53 Z2759 53),(R Z6454 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4125,(R (R Z7764 u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5151 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2259,(R Z5750 u124 124),Z2259,Z2259⟩,⟨(R u121 Z2936 121),(R Z6819 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨Z2432,(R Z5816 u127 127),Z2432,Z2432⟩,⟨(R Z3235 u64 64),(R Z7079 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R Z7091 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z4412 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z5373 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5822 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩⟩,⟨⟨(R u1 Z186 1),Z3568,(R (R Z7303 u16 16) u46 46),(R u1 Z186 1)⟩,⟨(R u87 Z1162 87),(R (R Z4585 u106 106) u127 127),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1986,(R Z5547 u106 106),Z1986,Z1986⟩,⟨Z2665,Z6142,Z2665,Z2665⟩⟩,⟨⟨Z444,Z3758,(R (R Z7479 u16 16) u46 46),Z444⟩,⟨Z1334,(R Z4707 u127 127),Z1334,Z1334⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),Z6526,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z720 15),Z4142,Z7797,(R u15 Z720 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5156 u106 106) u127 127),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2268,(R Z5755 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2941 121),(R Z6840 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z7147,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z4507,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5391,Z1871,Z1871⟩,⟨(R u128 Z2492 128),(R Z5844 u124 124),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z251,Z3617,Z7385,Z251⟩,⟨(R u87 Z1181 87),Z4613,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,(R Z5563 u124 124),Z2022,Z2022⟩,⟨Z2696,Z6224,Z2696,Z2696⟩⟩,⟨⟨Z523,Z3799,Z7586,Z523⟩,⟨(R u91 Z1379 91),Z5076,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2162 u46 46),(R Z5701 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6638 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4170,Z7835,(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),Z5173,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2325,(R Z5772 u106 106),Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R Z6879 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3451,(R Z7193 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4530,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R Z5411 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5862 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z334,Z3674,(R (R Z7430 u16 16) u46 46),Z334⟩,⟨(R u57 Z1244 57),Z4642,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,Z5579,Z2044,Z2044⟩,⟨(R u53 Z2728 53),(R (R Z6310 u16 16) u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3841,(R Z7656 u46 46),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),Z5110,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2222,Z5717,Z2222,Z2222⟩,⟨(R u128 Z2894 128),(R Z6733 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z891,Z4272,Z891,Z891⟩,⟨Z1744,(R Z5192 u127 127),Z1744,Z1744⟩,⟨Z2388,(R (R Z5788 u106 106) u127 127),Z2388,Z2388⟩,⟨Z3072,(R (R Z6942 u16 16) u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3505,Z7262,(R u68 Z162 68)⟩,⟨Z1117,(R Z4552 u127 127),Z1117,Z1117⟩,⟨Z1963,(R Z5531 u127 127),Z1963,Z1963⟩,⟨Z2610,(R Z6014 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z379 68),Z3721,(R (R Z7457 u16 16) u46 46),(R u68 Z379 68)⟩,⟨Z1302,(R Z4682 u124 124),Z1302,Z1302⟩,⟨Z2067,(R Z5664 u106 106),Z2067,Z2067⟩,⟨(R u117 Z2748 117),(R Z6342 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3878,(R Z7736 u30 30),(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,Z5139,Z1495,Z1495⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨(R u57 Z2921 57),(R (R Z6783 u16 16) u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4304 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1790,Z5356,Z1790,Z1790⟩,⟨(R u15 Z2414 15),Z5805,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7031 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R Z7118 u30 30),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z4470,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5377 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5827 u127 127),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3583,(R Z7328 u46 46),(R u65 Z208 65)⟩,⟨(R u87 Z1166 87),Z4589,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2000,Z5551,Z2000,Z2000⟩,⟨Z2670,Z6158,Z2670,Z2670⟩⟩,⟨⟨(R u14 Z459 14),Z3775,(R Z7486 u16 16),(R u14 Z459 14)⟩,⟨Z1338,(R Z4720 u127 127),Z1338,Z1338⟩,⟨(R u121 Z2125 121),Z5687,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4151 u106 106),Z7805,(R u15 Z724 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5160,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2290 u106 106),(R (R Z5760 u106 106) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),Z6848,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z7155,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4512 u127 127),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1881 53),Z5395,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u128 Z2496 128),(R Z5850 u124 124),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3625,(R Z7393 u46 46),(R Z276 u78 78)⟩,⟨(R u32 Z1200 32),(R Z4620 u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2026,Z5567,Z2026,Z2026⟩,⟨Z2705,Z6260,Z2705,Z2705⟩⟩,⟨⟨Z546,Z3823,(R Z7633 u30 30),Z546⟩,⟨(R u91 Z1386 91),Z5082,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2196,(R Z5705 u124 124),Z2196,Z2196⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6658 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z840 65),Z4175,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,Z5179,Z1717,Z1717⟩,⟨Z2332,(R (R Z5776 u106 106) u124 124),Z2332,Z2332⟩,⟨Z2999,(R Z6902 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3456,(R Z7197 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),Z4536,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R (R Z5416 u124 124) u127 127),Z1937,Z1937⟩,⟨Z2581,(R Z5866 u124 124),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3689,(R Z7439 u16 16),(R u4 Z346 4)⟩,⟨(R Z1256 u27 27),(R Z4646 u127 127),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2052,(R Z5583 u127 127),Z2052,Z2052⟩,⟨(R u53 Z2735 53),(R Z6322 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3860,(R Z7678 u46 46),(R u68 Z592 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5127,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2226,Z5721,Z2226,Z2226⟩,⟨(R u128 Z2900 128),Z6740,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z899,Z4282,Z899,Z899⟩,⟨(R Z1762 u106 106),Z5331,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5792,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3078 u64 64),Z6976,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3528,Z7280,(R u68 Z166 68)⟩,⟨Z1122,(R Z4562 u106 106),Z1122,Z1122⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨Z2634,(R Z6044 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z404 1),Z3729,(R Z7463 u16 16),(R u1 Z404 1)⟩,⟨(R Z1314 u30 30),(R Z4690 u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2076,(R Z5668 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2752 117),(R Z6386 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3882,(R Z7745 u30 30),(R Z650 u78 78)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨Z2246,Z5743,Z2246,Z2246⟩,⟨(R u57 Z2929 57),(R Z6788 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4311 u127 127),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,(R Z5360 u124 124),Z1805,Z1805⟩,⟨Z2418,Z5809,Z2418,Z2418⟩,⟨(R u128 Z3198 128),(R Z7049 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z7126,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4480,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R (R Z5381 u106 106) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2484,(R Z5831 u127 127),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z219 65),Z3593,(R Z7357 u30 30),(R u65 Z219 65)⟩,⟨(R u87 Z1173 87),Z4598,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2008,Z5555,Z2008,Z2008⟩,⟨Z2677,(R Z6176 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R Z490 u106 106),Z3782,(R Z7512 u30 30),(R Z490 u106 106)⟩,⟨(R u91 Z1369 91),(R Z4724 u124 124),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2138,Z5693,Z2138,Z2138⟩,⟨(R u117 Z2788 117),(R Z6562 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4157,(R Z7812 u46 46),(R (R u15 Z729 15) u16 16)⟩,⟨(R u1 Z1663 1),(R Z5164 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2295,(R Z5764 u106 106),Z2295,Z2295⟩,⟨(R u57 Z2949 57),(R Z6859 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3413,(R Z7167 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4518,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1900 117),(R Z5400 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2502,(R Z5854 u124 124),Z2502,Z2502⟩⟩,⟨⟨Z281,Z3641,(R Z7409 u16 16),Z281⟩,⟨(R u87 Z1211 87),Z4629,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2030,(R Z5571 u127 127),Z2030,Z2030⟩,⟨(R Z2716 u124 124),(R Z6278 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3829,(R Z7643 u30 30),(R u4 Z560 4)⟩,⟨(R u91 Z1390 91),(R Z5087 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2212,(R Z5709 u106 106),Z2212,Z2212⟩,⟨Z2859,Z6678,Z2859,Z2859⟩⟩,⟨⟨Z864,(R Z4186 u127 127),Z864,Z864⟩,⟨Z1724,Z5183,Z1724,Z1724⟩,⟨Z2342,(R (R Z5780 u106 106) u124 124),Z2342,Z2342⟩,⟨(R u57 Z3010 57),(R Z6917 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3477,Z7212,(R u4 Z153 4)⟩,⟨Z1105,(R Z4543 u124 124),Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z5523,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2600,(R (R Z5870 u124 124) u127 127),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z365 68),Z3696,(R (R Z7445 u16 16) u30 30),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z4662 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5653 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2739 117),(R Z6329 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z3864,(R (R Z7693 u30 30) u46 46),(R u15 (R u14 Z603 14) 15)⟩,⟨(R Z1470 u30 30),Z5131,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2233,Z5725,Z2233,Z2233⟩,⟨Z2904,(R Z6749 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z908,Z4290,Z908,Z908⟩,⟨Z1770,Z5335,Z1770,Z1770⟩,⟨Z2404,Z5796,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6997 u30 30) u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,Z7290,(R u68 Z170 68)⟩,⟨Z1126,(R Z4570 u106 106),Z1126,Z1126⟩,⟨Z1972,(R Z5539 u124 124),Z1972,Z1972⟩,⟨Z2639,(R Z6088 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z422 65),Z3735,(R Z7468 u16 16),(R u65 Z422 65)⟩,⟨Z1325,(R Z4697 u124 124),Z1325,Z1325⟩,⟨Z2080,Z5672,Z2080,Z2080⟩,⟨(R u53 Z2756 53),(R Z6436 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z3886,(R (R Z7755 u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1544,(R Z5148 u106 106),Z1544,Z1544⟩,⟨Z2255,(R Z5747 u124 124),Z2255,Z2255⟩,⟨(R u121 Z2933 121),(R Z6796 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R Z4382 u106 106),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1815,Z5365,Z1815,Z1815⟩,⟨Z2422,(R Z5813 u127 127),Z2422,Z2422⟩,⟨(R Z3232 u64 64),(R (R Z7072 u16 16) u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R Z7134 u30 30),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z4496,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5386,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 Z2488 128),(R (R Z5836 u124 124) u127 127),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z238,Z3613,(R Z7366 u46 46),Z238⟩,⟨(R u87 Z1177 87),Z4604,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2014,Z5559,Z2014,Z2014⟩,⟨Z2691,Z6206,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z500 15),Z3787,Z7567,(R u15 Z500 15)⟩,⟨(R u91 Z1374 91),(R Z4730 u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2158 u46 46),(R Z5697 u127 127),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u53 Z2807 53),Z6592,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4166,Z7825,(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5168,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2320 u46 46),(R Z5768 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z2953 57),(R Z6870 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R Z7184 u46 46),Z88⟩,⟨(R u117 Z1069 117),Z4523,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R Z5405 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5858,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u87 Z310 87),Z3647,(R (R Z7424 u16 16) u30 30),(R u87 Z310 87)⟩,⟨Z1224,Z4636,Z1224,Z1224⟩,⟨Z2034,Z5575,Z2034,Z2034⟩,⟨(R u53 Z2722 53),(R Z6294 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3835,(R Z7647 u30 30),(R u68 Z577 68)⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2217,(R Z5713 u106 106),Z2217,Z2217⟩,⟨(R Z2883 u64 64),(R Z6694 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z882,Z4258,Z882,Z882⟩,⟨Z1735,(R Z5187 u124 124),Z1735,Z1735⟩,⟨Z2347,(R Z5784 u106 106),Z2347,Z2347⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6936 u16 16) u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3493,Z7245,(R u4 Z157 4)⟩,⟨Z1113,Z4547,Z1113,Z1113⟩,⟨Z1954,Z5527,Z1954,Z1954⟩,⟨Z2606,Z5998,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z372 68),Z3712,(R (R Z7450 u16 16) u30 30),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z4672 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,(R Z5660 u124 124),Z2062,Z2062⟩,⟨(R u117 Z2743 117),(R (R Z6334 u16 16) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z613 15),Z3874,(R Z7723 u46 46),(R u15 Z613 15)⟩,⟨Z1476,(R Z5135 u124 124),Z1476,Z1476⟩,⟨Z2237,Z5730,Z2237,Z2237⟩,⟨(R u57 Z2917 57),(R Z6775 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z915,Z4298,Z915,Z915⟩,⟨Z1782,(R Z5339 u127 127),Z1782,Z1782⟩,⟨Z2409,(R Z5801 u127 127),Z2409,Z2409⟩,⟨Z3158,(R Z7012 u46 46),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3557,(R Z7298 u16 16),(R u68 Z174 68)⟩,⟨(R u87 Z1157 87),(R (R Z4579 u106 106) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1976,(R Z5543 u106 106),Z1976,Z1976⟩,⟨Z2649,Z6118,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3741,(R Z7474 u16 16),(R u65 Z430 65)⟩,⟨Z1329,Z4702,Z1329,Z1329⟩,⟨(R u57 Z2086 57),Z5676,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),(R Z6456 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z716 15),Z4126,(R Z7772 u46 46),(R u15 Z716 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5152 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2261,(R (R Z5751 u124 124) u127 127),Z2261,Z2261⟩,⟨(R u121 Z2937 121),(R Z6825 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z978 4),Z4401,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5369,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2438,Z5818,Z2438,Z2438⟩,⟨Z3237,(R Z7080 u16 16),Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39942 ok39942)
