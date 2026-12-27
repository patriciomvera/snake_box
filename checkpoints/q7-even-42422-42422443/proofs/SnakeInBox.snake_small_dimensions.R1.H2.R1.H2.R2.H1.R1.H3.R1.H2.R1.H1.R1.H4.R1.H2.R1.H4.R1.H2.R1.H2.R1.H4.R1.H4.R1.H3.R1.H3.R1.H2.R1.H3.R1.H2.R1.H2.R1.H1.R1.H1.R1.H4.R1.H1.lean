import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144026463994478599) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 16912449636) (lf 15637815465) (lf 15637815465)) (node (lf 14564237461) (lf 8191327223218675843084) (lf 14564237461) (lf 14564237461)) (node (lf 16577650871) (lf 936856486981173304) (lf 16577650871) (lf 16577650871))) (node (node (lf 1646761) (lf 837769590141796396) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 1022439171136667668) (lf 12550824083) (lf 12550824083)) (node (lf 16980353229) (lf 7969822183543728963604) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 10256777027746147745798) (lf 9371927869829187059758) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823216672815) (lf 1022413883576811558) (lf 69823216672815) (lf 69823216672815)) (node (lf 131957033582792) (lf 936838892781600794) (lf 131957033582792) (lf 131957033582792)) (lf 3342663)) (node (node (lf 14966546583) (lf 117661435084876) (lf 14966546583) (lf 14966546583)) (node (lf 6107553867) (lf 1022438074846249028) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171752) (lf 936849888569131044) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3441023))) (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 124803965255692) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 114358739009550) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224522429) (lf 990906279848017980) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9887797105876965343236) (lf 126450682937388) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638307581975) (lf 1022439171270885398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070935) (lf 140751448211476) (lf 14967070935) (lf 14967070935)) (lf 3277089)) (node (node (lf 3825410069) (lf 112162400469046) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 1022424879364341808) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 999889283538255904) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755)) (node (node (lf 12013887651) (lf 117654455763022) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323589) (lf 17181925584) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 1153043561404153892) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 8926298156))) (node (node (node (lf 1613957) (lf 1089636) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 140752723214348) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571270) (lf 1153030365788028942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061709118619870) (lf 990910671452045374) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 2214731791) (lf 1144040757645852716) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 140754333941786) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 6936723451720333836310) (lf 1892579) (lf 1892579)) (lf 3211569)) (node (node (lf 1270064574753816586) (lf 139650191573046) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 98530627489893313900199942) (lf 1044959920468590648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 999900278654697504) (lf 7584194661) (lf 7584194661)) (lf 3228009)) (node (node (lf 100616656707747) (lf 16912449614) (lf 100616656707747) (lf 100616656707747)) (node (lf 12322848423038629232654) (lf 936826797213990924) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 111830139851395718072385586) (lf 1153042462026727462) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981880385204600878))) (node (node (node (lf 598041) (lf 16912449541) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 140747018625038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350171) (lf 738671705165398036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 990910679236706392) (lf 3227913) (lf 3227913))) (node (node (lf 5570224147) (lf 918829986730311726) (lf 5570224147) (lf 5570224147)) (node (lf 1126003273486450858) (lf 17181925408) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9076870068535266394310) (lf 999881586957074454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162431)) (node (node (lf 12684845205) (lf 119859250413626) (lf 12684845205) (lf 12684845205)) (node (lf 7047028805) (lf 1044938474623098940) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 118761215164448) (lf 8523751535) (lf 8523751535)) (lf 3424627)) (node (node (lf 3825541159) (lf 1035947767908565082) (lf 3825541159) (lf 3825541159)) (node (lf 1761491) (lf 7231862344203410636812) (lf 1761491) (lf 1761491)) (node (lf 2007157) (lf 999913478297468976) (lf 2007157) (lf 2007157)) (lf 1144014369970962486)))) (node (node (node (node (lf 155659) (lf 126450682937351) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 138553901154406) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 666610812324053006) (lf 16443285653) (lf 16443285653)) (node (lf 1007675) (lf 1044949475108126776) (lf 1007675) (lf 1007675))) (node (node (lf 1812045835) (lf 918836583665713196) (lf 1812045835) (lf 1812045835)) (node (lf 4094107669) (lf 1022401787874983958) (lf 4094107669) (lf 4094107669)) (node (lf 1826911) (lf 1153024868632461332) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 12282175639) (lf 1144009971320258606) (lf 12282175639) (lf 12282175639)) (node (lf 12685090993) (lf 124805710331942) (lf 12685090993) (lf 12685090993)) (node (lf 1080992019110232232) (lf 1153018271965249562) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359055)) (node (node (lf 122056126677134) (lf 9371927886321861476428) (lf 122056126677134) (lf 122056126677134)) (node (lf 14698504387) (lf 140752723673156) (lf 14698504387) (lf 14698504387)) (node (lf 132507192074417) (lf 8117414159328276348964) (lf 132507192074417) (lf 132507192074417)) (lf 95666437472263))) (node (node (node (lf 1335443) (lf 1144031962157006934) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1022418279878557708) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748167) (lf 7305658328797149446158) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513899808129212) (lf 8117540273311982485564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13758505101) (lf 981902372551442476) (lf 13758505101) (lf 13758505101)) (node (lf 101717107957927) (lf 124804904779802) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376104025) (lf 1153049057888632852) (lf 6376104025) (lf 6376104025)) (lf 3227941)) (node (node (lf 5973155865) (lf 12214452278) (lf 5973155865) (lf 5973155865)) (node (lf 55530505183301) (lf 1022439173015715888) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941707) (lf 114360349671456) (lf 1941707) (lf 1941707)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 1035947767908483150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 140751984681048) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 1153018272770555942) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 360455))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (node (lf 96218744414351) (lf 124804099473422) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 140751448162318) (lf 1777753) (lf 1777753)) (node (lf 17249067249) (lf 140753058463806) (lf 17249067249) (lf 17249067249))) (node (node (lf 3288604689) (lf 16912449580) (lf 3288604689) (lf 3288604689)) (node (lf 12416639145) (lf 124806918242336) (lf 12416639145) (lf 12416639145)) (node (lf 107598678076773038304280644) (lf 1153012774138593302) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 1269899) (lf 9298077849736501100602) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 882808887701962812) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 990895278289027104) (lf 8389501029) (lf 8389501029)) (lf 3391851)) (node (node (lf 100617059360931) (lf 119861129461846) (lf 100617059360931) (lf 100617059360931)) (node (lf 132505178579089) (lf 7231790286609372577804) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251)) (lf 11678031918))) (node (node (node (lf 1253511) (lf 17046683653) (lf 1253511) (lf 1253511)) (node (lf 16174686383) (lf 124804502126612) (lf 16174686383) (lf 16174686383)) (node (lf 9224362949183415074970) (lf 114359141662740) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 999920077514719324) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 95664223141934) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 846766896543399972) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 936857584211116054) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 14832607387) (lf 1135009369001066554) (lf 14832607387) (lf 14832607387)) (node (lf 14564270279) (lf 140754334220348) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 17181573152) (lf 7449927759) (lf 7449927759)) (lf 3187075)) (node (node (lf 7046766629) (lf 126458467762266) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 936845488911941644) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 8191327243009885143088) (lf 2072821) (lf 2072821)) (lf 102263507681338)))) (node (node (node (node (lf 548883) (lf 1105998) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 139654083887216) (lf 11745452195) (lf 11745452195)) (node (lf 1098997070428668052) (lf 6936651389728249266190) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056379) (lf 1153043562746331192) (lf 2056379) (lf 2056379))) (node (node (lf 10403029131) (lf 12482723884) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950966112292) (lf 1022413882503069718) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 6376054863) (lf 936856484565254164) (lf 6376054863) (lf 6376054863)) (lf 3326231)) (node (node (lf 14429905047) (lf 131953073193006) (lf 14429905047) (lf 14429905047)) (node (lf 12617973936) (lf 1022435873809694758) (lf 12617973936) (lf 12617973936)) (node (lf 893003) (lf 999913476821073946) (lf 893003) (lf 893003)) (lf 3490127)) (node (node (lf 158331889188880) (lf 1144026463994675276) (lf 158331889188880) (lf 158331889188880)) (node (lf 42336231399437) (lf 1022439174492110918) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856721) (lf 990882084149510180) (lf 132507057856721) (lf 132507057856721)) (lf 1089543))) (node (node (node (lf 1089541) (lf 14630469639) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 1022424876948422668) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110881943) (lf 936849887092736014) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529086) (lf 8560280145480326545468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9961593089371192508422) (lf 1035947767908483116) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 100617327796375) (lf 1022418280818081818) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520355475544) (lf 972859988789952534) (lf 193520355475544) (lf 193520355475544)) (lf 3260711)) (node (node (lf 12416393365) (lf 119858981978166) (lf 12416393365) (lf 12416393365)) (node (lf 11953940561512800755716) (lf 846777891659677752) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958059) (lf 990888681219162144) (lf 1958059) (lf 1958059)) (lf 3375461)) (node (node (lf 1368103) (lf 126450683117646) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 140752723869788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 1153024869840420902) (lf 958547) (lf 958547)) (lf 139646432804871))) (node (node (node (lf 1368199) (lf 1144040757645852679) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1022418280012775438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311374549144) (lf 1153043559927758862) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 8191345268403510935620) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 8486322024702932336686) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 124807723647008) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731273252903) (lf 6936804516513626652694) (lf 57731273252903) (lf 57731273252903)) (lf 3473719)) (node (node (lf 14698111123) (lf 12482887738) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 124808529936444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 108856349278240) (lf 8389500973) (lf 8389500973)) (lf 3285391)) (node (node (lf 6715398561535624495238) (lf 14362116182) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131955422757008) (lf 8191029985643268849676) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023635) (lf 114361020956720) (lf 2023635) (lf 2023635)) (lf 1144009971790233646))) (node (node (node (lf 1253509) (lf 1144052852273938437) (lf 1253509) (lf 1253509)) (node (lf 1466419) (lf 1022418280415428628) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 7231862348601457147924) (lf 8389369947) (lf 8389369947)) (node (lf 3293453) (lf 140752388227166) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 1144009971320078382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 1022425978070679588) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243913) (lf 1044949472826425366) (lf 62129454243913) (lf 62129454243913)) (lf 3227973)) (node (node (lf 14832607373) (lf 9372026955618059157562) (lf 14832607373) (lf 14832607373)) (node (lf 15638012101) (lf 16846028862) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 140752387293216) (lf 7449731119) (lf 7449731119)) (lf 3416479)) (node (node (lf 11342766245) (lf 139652607492186) (lf 11342766245) (lf 11342766245)) (node (lf 14832836819) (lf 1153024868095590412) (lf 14832836819) (lf 14832836819)) (node (lf 7986798679) (lf 1153043562209460272) (lf 7986798679) (lf 7986798679)) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 981902375571374166) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 1022395190134030348) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 1153006176531857422) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347516) (lf 140750105329724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476787339) (lf 1080976068271767596) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930791) (lf 1022425977131155478) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 8560181044298291658772) (lf 69825364451415) (lf 69825364451415)) (lf 3277083)) (node (node (lf 2214797335) (lf 837769591484006454) (lf 2214797335) (lf 2214797335)) (node (lf 140750106329264) (lf 1022418282294476848) (lf 140750106329264) (lf 140750106329264)) (node (lf 909387) (lf 828752495148040224) (lf 909387) (lf 909387)) (lf 3277145)) (node (node (lf 11476967587) (lf 138552156323916) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301387) (lf 124809335406684) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419314385) (lf 999913477492162596) (lf 141303419314385) (lf 141303419314385)) (lf 100064484048940))) (node (node (node (lf 565253) (lf 1144034160575987719) (lf 565253) (lf 565253)) (node (lf 34637770743823) (lf 1022438071088152588) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609976631447) (lf 114358739255310) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358953199) (lf 114362363183166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745222795) (lf 1144034160575987756) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685277846) (lf 1022435873004388378) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 827491) (lf 6936714444521079078934) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 124808529903672) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056363) (lf 846777889042399264) (lf 2056363) (lf 2056363)) (lf 3408231)) (node (node (lf 88859811084653856798556166) (lf 1135033558256894030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 140754334498910) (lf 43435743043599) (lf 43435743043599)) (node (lf 974899) (lf 936856485773213734) (lf 974899) (lf 974899)) (lf 95666437734446))) (node (node (node (lf 204817) (lf 16107044871) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 124808529559566) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 936831195797438484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 1153040265150922822) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 837765193437495342) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 124809334456352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131407277777095) (lf 936852086652895254) (lf 131407277777095) (lf 131407277777095)) (lf 3440955)) (node (node (lf 12550627475) (lf 117660227125306) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 1130524465366270012) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 122052099424288) (lf 16980484301) (lf 16980484301)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 828739301008474124) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 936856486444302384) (lf 1859795) (lf 1859795)) (lf 1080963973643681799))) (node (node (node (lf 1384593) (lf 981880382318559276) (lf 1384593) (lf 1384593)) (node (lf 12550856883) (lf 1022424877485293588) (lf 12550856883) (lf 12550856883)) (node (lf 16980353243) (lf 936845489448812564) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 1153043564893814872) (lf 3244303) (lf 3244303))) (node (node (lf 1220755) (lf 9371909855430677545006) (lf 1220755) (lf 1220755)) (node (lf 2072765) (lf 1022439172210409508) (lf 2072765) (lf 2072765)) (node (lf 108807456308923179341512744) (lf 1153042460952985622) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 120958896783500) (lf 981896874993238092) (lf 120958896783500) (lf 120958896783500)) (node (lf 8560262142083443769540) (lf 17181728830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 936845490522554404) (lf 17114718439) (lf 17114718439)) (lf 3539325)) (node (node (lf 11879653541) (lf 1135033558256894052) (lf 11879653541) (lf 11879653541)) (node (lf 14832836805) (lf 999913475881549836) (lf 14832836805) (lf 14832836805)) (node (lf 17114783959) (lf 1153024871048380472) (lf 17114783959) (lf 17114783959)) (lf 13690830853))))) (node (node (node (node (node (lf 90119) (lf 117656804573262) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 17046683748) (lf 15637881001) (lf 15637881001)) (node (lf 16443449493) (lf 8191345237617185357836) (lf 16443449493) (lf 16443449493)) (node (lf 1024123) (lf 972891881070067768) (lf 1024123) (lf 1024123))) (node (node (lf 7379454317793767374980) (lf 981884780365135916) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 837769598262853778) (lf 1044959918052671508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810637) (lf 8560117993903508357140) (lf 1810637) (lf 1810637)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 1035923578652753966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1432179320012849198) (lf 1022418281623388198) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 131957033582760) (lf 6936723453919357091866) (lf 131957033582760) (lf 131957033582760)) (lf 3375437)) (node (node (lf 14966546575) (lf 9371909871923351961676) (lf 14966546575) (lf 14966546575)) (node (lf 13758980291) (lf 1022439174357893188) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 8117396144929766834212) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473791))) (node (node (node (lf 1204363) (lf 14362001415) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1022407284762116108) (lf 33538393350157) (lf 33538393350157)) (node (lf 65426780905495) (lf 140747018076174) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 999913479102775356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9887797121270128132100) (lf 639020) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 1130525562327777302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17114587355) (lf 8191345242015231868948) (lf 17114587355) (lf 17114587355)) (lf 3326241)) (node (node (lf 5972893717) (lf 9371864823832450269238) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 124808529838128) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 1044925280483049504) (lf 1958125) (lf 1958125)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 14362001486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1022438076188426328) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014896) (lf 1153049058962374692) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 6711246855))) (node (node (node (lf 1105927) (lf 819207) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 140754333827084) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061571222) (lf 990906276761010190) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061709118554334) (lf 999917870841004094) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3288473615) (lf 16107044908) (lf 3288473615) (lf 3288473615)) (node (lf 3825655849) (lf 124805575901216) (lf 3825655849) (lf 3825655849)) (node (lf 1859779) (lf 7305658333195195957270) (lf 1859779) (lf 1859779)) (lf 3244337)) (node (node (lf 1270064576834265106) (lf 9372080996614564446262) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 98531217785703672605851654) (lf 140752723574840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 1044936275599491104) (lf 8389533805) (lf 8389533805)) (lf 3309929)) (node (node (lf 100617059377319) (lf 17046683726) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339945998) (lf 1152999579327774732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023669) (lf 1153043561538371622) (lf 2023669) (lf 2023669)) (lf 981880385338818606))) (node (node (node (lf 598057) (lf 16912523388) (lf 598057) (lf 598057)) (node (lf 11216124826914660876304) (lf 140747018821646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956933029675210) (lf 828743699054985236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 999917878491463768) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450842) (lf 1022408385884373028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076870068535266394278) (lf 140747555192854) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211583)) (node (node (lf 14832328853) (lf 9298140900131284402234) (lf 14832328853) (lf 14832328853)) (node (lf 7047159881) (lf 1044959920737026108) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 120960238452768) (lf 7584211023) (lf 7584211023)) (lf 3506547)) (node (node (lf 7046766631) (lf 14630551642) (lf 7046766631) (lf 7046766631)) (node (lf 1794259) (lf 936838891842076684) (lf 1794259) (lf 1794259)) (node (lf 8389566565) (lf 1044949474571255856) (lf 8389566565) (lf 8389566565)) (lf 102259816349703)))) (node (node (node (node (lf 286731) (lf 131948912164871) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 139653412798566) (lf 3959791659) (lf 3959791659)) (node (lf 1098999269854691524) (lf 7231790287708884205582) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072827) (lf 140751448506424) (lf 2072827) (lf 2072827))) (node (node (lf 1812062219) (lf 102259816349740) (lf 1812062219) (lf 1812062219)) (node (lf 3825508373) (lf 124804636344342) (lf 3825508373) (lf 3825508373)) (node (lf 6376087639) (lf 114359141908500) (lf 6376087639) (lf 6376087639)) (lf 3227927)) (node (node (lf 14429659287) (lf 126455514972206) (lf 14429659287) (lf 14429659287)) (node (lf 17248526521) (lf 1022424878693253158) (lf 17248526521) (lf 17248526521)) (node (lf 131957033337000) (lf 936849887898042394) (lf 131957033337000) (lf 131957033337000)) (lf 3408207)) (node (node (lf 14899429526) (lf 1080976068271964236) (lf 14899429526) (lf 14899429526)) (node (lf 14698504331) (lf 124808530018374) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363537) (lf 8191201135623248773156) (lf 141303419363537) (lf 141303419363537)) (lf 8926117895))) (node (node (node (lf 1597587) (lf 1035947770123173978) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 846753702403866636) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 1153012773601722382) (lf 119311441748119) (lf 119311441748119)) (node (lf 9335178535360133824700) (lf 8191327249606954909756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 918813498284261508) (lf 14362001452) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957911) (lf 1022407285701640218) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376103969) (lf 936833394954944534) (lf 6376103969) (lf 6376103969)) (lf 3162407)) (node (node (lf 10268893333) (lf 117659958689846) (lf 10268893333) (lf 10268893333)) (node (lf 11953832472922519257092) (lf 1044959919931719728) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941675) (lf 1044926379994693664) (lf 1941675) (lf 1941675)) (lf 3440993)) (node (node (lf 92370051022980) (lf 14630469710) (lf 92370051022980) (lf 92370051022980)) (node (lf 130305886822541) (lf 140752723837016) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 936849888703348774) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1105964))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (node (lf 131403384938639) (lf 1022407284896333838) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549287205854838808) (lf 1153040261392826382) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249050865) (lf 990906280384888900) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956877) (lf 17046683692) (lf 9731956877) (lf 9731956877)) (node (lf 12416639129) (lf 103360737280032) (lf 12416639129) (lf 12416639129)) (node (lf 107598678076773038304280612) (lf 936845489583030294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 1532059) (lf 9371864826031473524794) (lf 1532059) (lf 1532059)) (node (lf 127008023044291) (lf 1022424880169648188) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 999902477677985824) (lf 7315693645) (lf 7315693645)) (lf 3441003)) (node (node (lf 127005338427555) (lf 9298140915524447191126) (lf 127005338427555) (lf 127005338427555)) (node (lf 131955422757064) (lf 936830095748923404) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007219) (lf 1153022671488221232) (lf 2007219) (lf 2007219)) (lf 11677319175))) (node (node (node (lf 1384583) (lf 17046741118) (lf 1384583) (lf 1384583)) (node (lf 16174686377) (lf 1022407285298987028) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956382669815962) (lf 972858889278324756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 1044956073788506204) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1035923578652573742) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1022420480512458788) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 8191246163922941165590) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 12684796045) (lf 1144016568390025274) (lf 12684796045) (lf 12684796045)) (node (lf 15638012103) (lf 124807723647038) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 140751984590880) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 3825606697) (lf 9371981937213971415130) (lf 3825606697) (lf 3825606697)) (node (lf 14430134467) (lf 1153018271025725452) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1153040263674527792) (lf 8523800679) (lf 8523800679)) (lf 1035930177937129530)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9372081028500401651824) (lf 12550791339) (lf 12550791339)) (node (lf 1098999269451923604) (lf 936831195394785294) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072701) (lf 1153049060304551992) (lf 2072701) (lf 2072701))) (node (node (lf 11476770955) (lf 1135009369000722476) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966112276) (lf 1022418280549646358) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8523604055) (lf 8560172037099036901396) (lf 8523604055) (lf 8523604055)) (lf 3162395)) (node (node (lf 7896026202252887867526) (lf 138550143057966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181409464) (lf 1022438072832983078) (lf 17181409464) (lf 17181409464)) (node (lf 892971) (lf 1044949473094860826) (lf 892971) (lf 892971)) (lf 3490135)) (node (node (lf 1335331) (lf 8855473095452583051340) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 1044959921408114758) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 936856485638996004) (lf 132507057856689) (lf 132507057856689)) (lf 139646903238663))) (node (node (node (lf 106501) (lf 14630838362) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1022425976460066828) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415303) (lf 1153022669206519822) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902398014) (lf 1153042463503122492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 81605370723237347941498886) (lf 1080983764853276716) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135801968320663) (lf 846761398985261082) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520355475488) (lf 1044917583901622294) (lf 193520355475488) (lf 193520355475488)) (lf 3309863)) (node (node (lf 14563877013) (lf 9298140897932261146678) (lf 14563877013) (lf 14563877013)) (node (lf 13490495683) (lf 1022420481854636088) (lf 13490495683) (lf 13490495683)) (node (lf 1859787) (lf 999895880608120864) (lf 1859787) (lf 1859787)) (lf 3391845)) (node (node (lf 30239724216359) (lf 819278) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132620) (lf 1044959923018727518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 114360349868070) (lf 958515) (lf 958515)) (lf 819750798618968110))) (node (node (node (lf 1630343) (lf 1144040758250029158) (lf 1630343) (lf 1630343)) (node (lf 1071953480082866318) (lf 846754801915494414) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 52233044189211) (lf 1153049057485979662) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260675) (lf 972891882009591878) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 100067235512366) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 124807857881120) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 936849887629606934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277113)) (node (node (lf 12550627467) (lf 1135009369000886330) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575462789254) (lf 972880880249536572) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 13959151648) (lf 7315497005) (lf 7315497005)) (lf 3375473)) (node (node (lf 8486285992611741450374) (lf 1144031961552814166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131955422724240) (lf 1153003977374351372) (lf 131955422724240) (lf 131955422724240)) (node (lf 2023603) (lf 990888681219276848) (lf 2023603) (lf 2023603)) (lf 1144009971924451374))) (node (node (node (lf 1384581) (lf 1144052852743716988) (lf 1384581) (lf 1384581)) (node (lf 450611) (lf 846758100450377748) (lf 450611) (lf 450611)) (node (lf 68725718605901) (lf 936838892378947604) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326221) (lf 140753059315816) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 8043744282121173909550) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 124808529739812) (lf 8389107757) (lf 8389107757)) (node (lf 62129454243881) (lf 140751448227862) (lf 62129454243881) (lf 62129454243881)) (lf 3260741)) (node (node (lf 103364428988556) (lf 138550948364346) (lf 103364428988556) (lf 103364428988556)) (node (lf 14564335817) (lf 124809065988158) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 6936723459416915230756) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 11879653543) (lf 9372081016405773746266) (lf 11879653543) (lf 11879653543)) (node (lf 14564352197) (lf 114358605037580) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 1153049059767681072) (lf 7986798647) (lf 7986798647)) (lf 1135009369739460666)))) (node (node (node (node (lf 1138823) (lf 117656804687958) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 1022398488668962828) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232775720983) (lf 738668406630514702) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675216444) (lf 1153029269363392572) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13624270987) (lf 13690830892) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930775) (lf 124808529625110) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364451407) (lf 990906277163663380) (lf 69825364451407) (lf 69825364451407)) (lf 3178785)) (node (node (lf 3825410071) (lf 102266795671606) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 846773493613166640) (lf 1597507) (lf 1597507)) (node (lf 909355) (lf 846766893925957664) (lf 909355) (lf 909355)) (lf 3359067)) (node (node (lf 12013838499) (lf 139651667968076) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 124809469624414) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419314353) (lf 1044949473765949476) (lf 141303419314353) (lf 141303419314353)) (lf 102263507337260))) (node (node (node (lf 1155205) (lf 126452763508836) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 1022439170599796748) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653068487) (lf 140747018321934) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953183) (lf 140750776483902) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 783705509597364358) (lf 819244) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 1022438072027676698) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843875) (lf 936838892513165334) (lf 843875) (lf 843875)) (lf 3522861)) (node (node (lf 50031738707987) (lf 9298194941127789690934) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 1022435875017654328) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 891813885987192864) (lf 1663147) (lf 1663147)) (lf 3424615)) (node (node (lf 88859811120682653817520134) (lf 1144040757645852750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232104501263) (lf 140753059471464) (lf 52232104501263) (lf 52232104501263)) (node (lf 811091) (lf 1153030367398641702) (lf 811091) (lf 811091)) (lf 95662746484743))) (node (node (node (lf 335889) (lf 16107233392) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 1022435872199081998) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357895706) (lf 7969669061156398088212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 8191345269503022563398) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 124809468690464) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805324288167) (lf 8560136009401529499670) (lf 135805324288167) (lf 135805324288167)) (lf 3473723)) (node (node (lf 12550627467) (lf 9298122885732774887482) (lf 12550627467) (lf 12550627467)) (node (lf 5973286983) (lf 999902478013808700) (lf 5973286983) (lf 5973286983)) (node (lf 138554573168844) (lf 127550328651808) (lf 138554573168844) (lf 138554573168844)) (lf 3482023)) (node (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (node (lf 5839151123) (lf 114358604791820) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 1153029268558086192) (lf 1859763) (lf 1859763)) (lf 12214902838))) (node (node (node (lf 1646737) (lf 11677319212) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 1022425976996937748) (lf 12282388643) (lf 12282388643)) (node (lf 1810651) (lf 8560081965106489327636) (lf 1810651) (lf 1810651)) (node (lf 3293455) (lf 8560289170271767347292) (lf 3293455) (lf 3293455))) (node (node (lf 1253525) (lf 981880382990008366) (lf 1253525) (lf 1253525)) (node (lf 34638576148527) (lf 1130525563267301412) (lf 34638576148527) (lf 34638576148527)) (node (lf 13282128667113555558440) (lf 8560289131788860375062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211591)) (node (node (lf 990895282450497676) (lf 1035940071326990412) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1663051) (lf 1022425980218163268) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560081973902582349860) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 12416524453) (lf 1144040757645852772) (lf 12416524453) (lf 12416524453)) (node (lf 16443482329) (lf 1044949472155336716) (lf 16443482329) (lf 16443482329)) (node (lf 17114783927) (lf 114361557827640) (lf 17114783927) (lf 17114783927)) (lf 13691297868))))) (node (node (node (node (node (lf 155655) (lf 119855827861582) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 1144052852273938532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832672917) (lf 1153042460281896972) (lf 14832672917) (lf 14832672917)) (node (lf 1040507) (lf 990906279579582520) (lf 1040507) (lf 1040507))) (node (node (lf 1138699) (lf 12214255660) (lf 1138699) (lf 1138699)) (node (lf 3825623077) (lf 140752723279892) (lf 3825623077) (lf 3825623077)) (node (lf 2072797) (lf 936852086518677524) (lf 2072797) (lf 2072797)) (lf 3326229)) (node (node (lf 10256777044238889312262) (lf 11677761582) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1432213954964701230) (lf 846767996055027750) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1080992019110232232) (lf 936839992293244954) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457357)) (node (node (lf 14966513807) (lf 981896875664425036) (lf 14966513807) (lf 14966513807)) (node (lf 14698520779) (lf 1130525565414785092) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662171696) (lf 8560118002699601379364) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3506559))) (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1022408384273760268) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038389123694614) (lf 936838891976294414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131196) (lf 1044949475376562236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9887797121270329483268) (lf 138546787237932) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855638) (lf 1044959918186889238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587351) (lf 1153042460818767892) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 3825475609) (lf 963870381587415094) (lf 3825475609) (lf 3825475609)) (node (lf 8338874188302428700867) (lf 1022435874480783408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 828753594659684384) (lf 1941731) (lf 1941731)) (lf 3318163)) (node (node (lf 6778331173) (lf 1135024762163740750) (lf 6778331173) (lf 6778331173)) (node (lf 130306960662733) (lf 1022439175700070488) (lf 130306960662733) (lf 130306960662733)) (node (lf 8892402629997261095088) (lf 6789194543922755797030) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 126450682658823))) (node (node (node (lf 122887) (lf 139646903238756) (lf 122887) (lf 122887)) (node (lf 97318524477583) (lf 1022398488803180558) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076770979996205891734) (lf 999913476015767566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678942) (lf 999920069864292414) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2214731789) (lf 1135039055815114796) (lf 2214731789) (lf 2214731789)) (node (lf 3825655833) (lf 124805710135328) (lf 3825655833) (lf 3825655833)) (node (lf 1859747) (lf 936839992024809494) (lf 1859747) (lf 1859747)) (lf 3260721)) (node (node (lf 1270064576834265098) (lf 8043699252721969889338) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 98531217821732469624815622) (lf 103360737296444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 114361826246688) (lf 7584194637) (lf 7584194637)) (lf 3342697)) (node (node (lf 127005338443943) (lf 1144052852273938510) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644899552838074382) (lf 666609712812425228) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056437) (lf 1153049059096592422) (lf 2056437) (lf 2056437)) (lf 95666437914670))) (node (node (node (lf 79791760605869320014184452) (lf 16912449543) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 1022399588717477908) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029675162) (lf 846758097832902676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 1044953874765250648) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 963865983540903982) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486385306) (lf 1022413883442593828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8781695141208057757862) (lf 936856484699471894) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244351)) (node (node (lf 12684845197) (lf 9371927876426256826426) (lf 12684845197) (lf 12684845197)) (node (lf 13490512069) (lf 140750105632828) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 122059750096928) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 3288670245) (lf 1135026961187111002) (lf 3288670245) (lf 3288670245)) (node (lf 1728707) (lf 1153011673955860492) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 140751448440880) (lf 1024117) (lf 1024117)) (lf 102263641718842)))) (node (node (node (node (lf 548875) (lf 1089614) (lf 548875) (lf 548875)) (node (lf 3154468899) (lf 9372081023002843512934) (lf 3154468899) (lf 3154468899)) (node (lf 990910679371776148) (lf 936830095883141134) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2089211) (lf 8191345261806441168952) (lf 2089211) (lf 2089211))) (node (node (lf 2885902347) (lf 963872580610506796) (lf 2885902347) (lf 2885902347)) (node (lf 7852204069) (lf 1022407285433204758) (lf 7852204069) (lf 7852204069)) (node (lf 6376087631) (lf 990873288056487956) (lf 6376087631) (lf 6376087631)) (lf 3277079)) (node (node (lf 12282159251) (lf 9298194936729743179822) (lf 12282159251) (lf 12282159251)) (node (lf 17248526513) (lf 1022425978204897318) (lf 17248526513) (lf 17248526513)) (node (lf 909421) (lf 1153024869035114522) (lf 909421) (lf 909421)) (lf 3440975)) (node (node (lf 14899429518) (lf 13691027532) (lf 14899429518) (lf 14899429518)) (node (lf 981896882577490058) (lf 1022435875957178438) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303419363505) (lf 1153024869706203172) (lf 141303419363505) (lf 141303419363505)) (lf 126452897726469))) (node (node (node (lf 1597603) (lf 14630469637) (lf 1597603) (lf 1597603)) (node (lf 34637904994347) (lf 1022420478901846028) (lf 34637904994347) (lf 34637904994347)) (node (lf 122610110881991) (lf 936845489046159374) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 1153040264479834172) (lf 2089087) (lf 2089087))) (node (node (lf 1171471) (lf 1135024762163740716) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1022408385213284378) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376071201) (lf 828744798566613014) (lf 6376071201) (lf 6376071201)) (lf 3211559)) (node (node (lf 12416393367) (lf 9298122883533751631926) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 140752723509296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 828759092217905184) (lf 1958115) (lf 1958115)) (lf 3490145)) (node (node (lf 11074289796) (lf 1135026961187029070) (lf 11074289796) (lf 11074289796)) (node (lf 8707854109071898132676) (lf 1022439175968505948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 8560118003799113007142) (lf 974965) (lf 974965)) (lf 139646432804869))) (node (node (node (lf 1171591) (lf 1135033558995271782) (lf 1171591) (lf 1171591)) (node (lf 792729753094504590) (lf 1022408384407977998) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384969) (lf 8191345238716696985614) (lf 14564384969) (lf 14564384969)) (node (lf 141304291885296) (lf 1044949475913433156) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11879456911) (lf 1144052852273938476) (lf 11879456911) (lf 11879456911)) (node (lf 101717040758936) (lf 124807186710560) (lf 101717040758936) (lf 101717040758936)) (node (lf 107598678076771388835266596) (lf 8191147084731138834454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408183)) (node (node (lf 1794203) (lf 963872580610670650) (lf 1794203) (lf 1794203)) (node (lf 963880284776317062) (lf 891816086956720188) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693613) (lf 140750105313312) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 127005875298467) (lf 9371927891819419615318) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912656949392) (lf 1153002877862707212) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056439) (lf 8117414165925346115632) (lf 2056439) (lf 2056439)) (lf 11678048302))) (node (node (node (lf 1646727) (lf 17046683655) (lf 1646727) (lf 1646727)) (node (lf 16174686353) (lf 1022408384810631188) (lf 16174686353) (lf 16174686353)) (node (lf 1810525) (lf 999880487445200916) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 140752254009436) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 11677581358) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 124805576114212) (lf 4094124077) (lf 4094124077)) (node (lf 57731273498697) (lf 1153030366324899862) (lf 57731273498697) (lf 57731273498697)) (lf 3178821)) (node (node (lf 14832279693) (lf 126456320278586) (lf 14832279693) (lf 14832279693)) (node (lf 14027399365) (lf 124807857881150) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 999920069864292384) (lf 8523735119) (lf 8523735119)) (lf 3375485)) (node (node (lf 7046832169) (lf 131956025983066) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 936849886958518284) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 8191345257408394657840) (lf 8523800663) (lf 8523800663)) (lf 1080966172666970119)))) (node (node (node (node (lf 1138821) (lf 139646903238734) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 139654889193596) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269854576788) (lf 8191029986742780477454) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 68727329366109) (lf 114361826263100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13624254603) (lf 1144016568389681196) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950563344404) (lf 846759199962005526) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8523604047) (lf 1153029266679037972) (lf 8523604047) (lf 8523604047)) (lf 3195163)) (node (node (lf 1253401) (lf 139649654702126) (lf 1253401) (lf 1253401)) (node (lf 17181409456) (lf 1044959919260631078) (lf 17181409456) (lf 17181409456)) (node (lf 909411) (lf 140751448260634) (lf 909411) (lf 909411)) (lf 3211609)) (node (node (lf 2617548835) (lf 126457528238156) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601153092) (lf 140752723689542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419347121) (lf 8117450188125295378468) (lf 141303419347121) (lf 141303419347121)) (lf 95666437472300))) (node (node (node (lf 172037) (lf 1135026961925505114) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 124808529543180) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441649815) (lf 936852086116024334) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 1153043563014766652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731956875) (lf 14630469676) (lf 9731956875) (lf 9731956875)) (node (lf 828762948696850582) (lf 1022424877887946778) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 193520355442720) (lf 140747554947094) (lf 193520355442720) (lf 193520355442720)) (lf 3326247)) (node (node (lf 14564139161) (lf 1035927976699265078) (lf 14564139161) (lf 14564139161)) (node (lf 13758931139) (lf 124806918291512) (lf 13758931139) (lf 13758931139)) (node (lf 1859755) (lf 1044931877552914464) (lf 1859755) (lf 1859755)) (lf 3424613)) (node (node (lf 56628540203047) (lf 139646433263694) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 1130531064717836382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 990883183661137958) (lf 974947) (lf 974947)) (lf 819750798753185838))) (node (node (node (lf 139271) (lf 16107044869) (lf 139271) (lf 139271)) (node (lf 1071953480082833550) (lf 1022424877082640398) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 50033349713947) (lf 675621310113693716) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326211) (lf 1044949476047650886) (lf 3326211) (lf 3326211))) (node (node (lf 14027202705) (lf 9297978763947629002798) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 15235416096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798886) (lf 7969822184643240591382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 14698111115) (lf 1144016568389845050) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 990895278759051324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 118753161887776) (lf 16980517101) (lf 16980517101)) (lf 3408241)) (node (node (lf 8486322021408760414342) (lf 126458199326806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1080978823225868432) (lf 738667307118886924) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 999895880608235568) (lf 2056419) (lf 2056419)) (lf 100060793061383))) (node (node (node (lf 1646725) (lf 1144052852273938439) (lf 1646725) (lf 1646725)) (node (lf 483379) (lf 1022420479438716948) (lf 483379) (lf 483379)) (node (lf 8389369933) (lf 8560027921910960783380) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 8191345279398627213400) (lf 3162383) (lf 3162383))) (node (node (lf 1243006692703223812) (lf 117659421818926) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548475) (lf 1022435873675477028) (lf 1548475) (lf 1548475)) (node (lf 62129454227529) (lf 1153040261929697302) (lf 62129454227529) (lf 62129454227529)) (lf 3293509)) (node (node (lf 120956615032972) (lf 139650460008506) (lf 120956615032972) (lf 120956615032972)) (node (lf 15638077641) (lf 124809334456382) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 936839992964333604) (lf 17114734831) (lf 17114734831)) (lf 3473789)) (node (node (lf 12416524455) (lf 1080990361923141732) (lf 12416524455) (lf 12416524455)) (node (lf 14564352149) (lf 990868890009976844) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 936852088934596664) (lf 7986667575) (lf 7986667575)) (lf 1144016568860000314)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1022399588180606988) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 792711602964267022) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050138345532) (lf 1153030368875036732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7453250302387237781643) (lf 1135019264605519916) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65425170178103) (lf 1022435872735952918) (lf 65425170178103) (lf 65425170178103)) (node (lf 69825364418639) (lf 999913476418420756) (lf 69825364418639) (lf 69825364418639)) (lf 3211553)) (node (node (lf 5972893719) (lf 9297996782744185028662) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1022420481317765168) (lf 4765294659) (lf 4765294659)) (node (lf 811083) (lf 90164114522144) (lf 811083) (lf 811083)) (lf 3391835)) (node (node (lf 11476983971) (lf 9372081008709192351820) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 127558584238184) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 140751448342564) (lf 132506789224625) (lf 132506789224625)) (lf 8926117932))) (node (node (node (lf 1220741) (lf 126452897726564) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 1130525561656688652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976533143) (lf 1153029266276384782) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887647) (lf 127557308317758) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1187857) (lf 139646433263660) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 1044959918455324698) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 811075) (lf 8191093041535610290198) (lf 811075) (lf 811075)) (lf 3457327)) (node (node (lf 50031738707979) (lf 131953610063926) (lf 50031738707979) (lf 50031738707979)) (node (lf 47834058006599) (lf 1022438074040942648) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023323630321834) (lf 114361557778464) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 16107044942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 639588115048153100) (lf 61028197523471) (lf 61028197523471)) (node (lf 811059) (lf 1044949473900167206) (lf 811059) (lf 811059)) (lf 95666571952174))) (node (node (node (lf 598033) (lf 1135039056553410672) (lf 598033) (lf 598033)) (node (lf 62125695672337) (lf 1022438071222370318) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584816600607743361050) (lf 8559964871516177481748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 1153042464174211142) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 9297996778346138517550) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 127558583386144) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108608413863) (lf 1153024868766679062) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 14698373275) (lf 9371909862027747311674) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 1022439173821022268) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 114362363183136) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 2751782949) (lf 139652339056726) (lf 2751782949) (lf 2751782949)) (node (lf 6107586627) (lf 990868890009731084) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1153030368069730352) (lf 1728691) (lf 1728691)) (lf 12214255623))) (node (node (node (lf 1384601) (lf 1135002771930857516) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 124808529608724) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1153018271562596372) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 1153043565162250332) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 119858445107246) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1044959919126413348) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789404873) (lf 1153049058022850582) (lf 132506789404873) (lf 132506789404873)) (lf 3227975)) (node (node (lf 120958896734348) (lf 13690847308) (lf 120958896734348) (lf 120958896734348)) (node (lf 5302231115) (lf 124808530001988) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 1153018272636338212) (lf 17114718383) (lf 17114718383)) (lf 3383707)) (node (node (lf 15637749925) (lf 16107044964) (lf 15637749925) (lf 15637749925)) (node (lf 14832836757) (lf 140751448145932) (lf 14832836757) (lf 14832836757)) (node (lf 16577781975) (lf 990893079265787960) (lf 16577781975) (lf 16577781975)) (lf 13690830855))))) (node (node (node (node (node (lf 548871) (lf 9060515918) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (node (lf 16443482261) (lf 1153043559793541132) (lf 16443482261) (lf 16443482261)) (node (lf 1007707) (lf 999913478834339896) (lf 1007707) (lf 1007707))) (node (node (lf 1006739467) (lf 1135007169977434156) (lf 1006739467) (lf 1006739467)) (node (lf 4094107685) (lf 140754333892628) (lf 4094107685) (lf 4094107685)) (node (lf 16980353229) (lf 8191201126827155750932) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 1135002771931299886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432213954964668462) (lf 1022420480646676518) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 128108541313192) (lf 7231916395095520575514) (lf 128108541313192) (lf 128108541313192)) (lf 3490125)) (node (node (lf 10335993998) (lf 119860458373196) (lf 10335993998) (lf 10335993998)) (node (lf 13758980235) (lf 1044959921273897028) (lf 13758980235) (lf 13758980235)) (node (lf 141303419363561) (lf 936852087592419364) (lf 141303419363561) (lf 141303419363561)) (lf 3539327))) (node (node (node (lf 1597579) (lf 1135024762902249558) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1022413881831981068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110882003) (lf 1153011674090078222) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513900345000124) (lf 140751448539196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13758472331) (lf 139646433083436) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 140752723296278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139652943790294) (lf 1153043560330412052) (lf 139652943790294) (lf 139652943790294)) (lf 3195173)) (node (node (lf 5972959257) (lf 981884780365332534) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 1022438073504071728) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 91263626166304) (lf 2056429) (lf 2056429)) (lf 3375457)) (node (node (lf 6778363941) (lf 1144031961552699470) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301325) (lf 1044959922616074328) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107209818288) (lf 8560081975002093977638) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1089580))) (node (node (node (lf 188423) (lf 1080990361923141639) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 1022399588314824718) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 1044949472289554446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067261) (lf 140752253059134) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288473613) (lf 1144046255204073516) (lf 3288473613) (lf 3288473613)) (node (lf 1405154423445192728) (lf 124806381305888) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 57731139018789) (lf 8191102048734865047574) (lf 57731139018789) (lf 57731139018789)) (lf 3309873)) (node (node (lf 1269907) (lf 112162668904506) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768226848774) (lf 124807186726972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194605) (lf 972880879511109664) (lf 7584194605) (lf 7584194605)) (lf 3359083)) (node (node (lf 127005875314855) (lf 981902373222563926) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178579145) (lf 6051198665889813790732) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 936849889374437424) (lf 2007267) (lf 2007267)) (lf 1035923580867362862))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (node (lf 11879702673) (lf 1022401787740766228) (lf 11879702673) (lf 11879702673)) (node (lf 9224371956933029609626) (lf 891794094777696276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 140751985573976) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 981880382318821422) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 1022418281489170468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 8191237156723686408214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309887)) (node (node (lf 14832328845) (lf 12483067962) (lf 14832328845) (lf 14832328845)) (node (lf 14027399367) (lf 140752723607612) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 127557308317728) (lf 8523735143) (lf 8523735143)) (lf 3449251)) (node (node (lf 3825541157) (lf 1144034160576069722) (lf 3825541157) (lf 3825541157)) (node (lf 1728659) (lf 7231916387398939181068) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 8117540266714912718896) (lf 958565) (lf 958565)) (lf 981886982408585274)))) (node (node (node (node (lf 286739) (lf 638983) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 138554572243056) (lf 3959808043) (lf 3959808043)) (node (lf 1098999269854691476) (lf 1153002877996924942) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056411) (lf 8560280143281303289912) (lf 2056411) (lf 2056411))) (node (node (lf 9597722763) (lf 981886979388424236) (lf 9597722763) (lf 9597722763)) (node (lf 4093943829) (lf 1022408384944848918) (lf 4093943829) (lf 4093943829)) (node (lf 8523604059) (lf 999880487445446676) (lf 8523604059) (lf 8523604059)) (lf 3293463)) (node (node (lf 14429642899) (lf 9371981913024715604014) (lf 14429642899) (lf 14429642899)) (node (lf 17248493745) (lf 124808529756198) (lf 17248493745) (lf 17248493745)) (node (lf 893027) (lf 999883785980330010) (lf 893027) (lf 893027)) (lf 3457359)) (node (node (lf 14899396750) (lf 1135019264605716556) (lf 14899396750) (lf 14899396750)) (node (lf 1679437) (lf 1022438074980466758) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 114360215650340) (lf 132507191877809) (lf 132507191877809)) (lf 131950321729543))) (node (node (node (lf 7158066364012550996100) (lf 14630821978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 124803965501452) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804653084887) (lf 1153018271159943182) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529118) (lf 8191345264005464424508) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9961448974183116652550) (lf 1144031961552699436) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 1022413882771505178) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241853473) (lf 114359275880470) (lf 6241853473) (lf 6241853473)) (lf 3227943)) (node (node (lf 14563877015) (lf 9371909859828724056118) (lf 14563877015) (lf 14563877015)) (node (lf 11953940559313576148996) (lf 140754334122032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958091) (lf 114361020842016) (lf 1958091) (lf 1958091)) (lf 3514795)) (node (node (lf 11275640964) (lf 1144034160575987790) (lf 11275640964) (lf 11275640964)) (node (lf 8117504253868195217548) (lf 1044959922884509788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 1153022670817132582) (lf 958563) (lf 958563)) (lf 139646903238700))) (node (node (node (lf 1237127) (lf 1144040758115811430) (lf 1237127) (lf 1237127)) (node (lf 1071953480082866342) (lf 1022413881966198798) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564384921) (lf 1153042460416114702) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 140751448604740) (lf 3162371) (lf 3162371))) (node (node (lf 14026940559) (lf 7896026214343152943150) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 15234220064) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 1153018271696814102) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 12550627475) (lf 981886979388588090) (lf 12550627475) (lf 12550627475)) (node (lf 1035937878814244998) (lf 114361826566204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 107756703432736) (lf 8389501005) (lf 8389501005)) (lf 3506539)) (node (node (lf 127005875364007) (lf 1035945568885309526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080978823225868432) (lf 936831195260567564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 1153024870511509552) (lf 2023651) (lf 2023651)) (lf 1135002772669693998))) (node (node (node (lf 1187973) (lf 17046757502) (lf 1187973) (lf 1187973)) (node (lf 1080961229026295952) (lf 1022413882368851988) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6241869901) (lf 6789140490831622602772) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 1044957173300133982) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 1135002771931119662) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1022424878559035428) (lf 8389107771) (lf 8389107771)) (node (lf 57731273498665) (lf 999913476552638486) (lf 57731273498665) (lf 57731273498665)) (lf 3195205)) (node (node (lf 14832607381) (lf 131953878499386) (lf 14832607381) (lf 14832607381)) (node (lf 14564270277) (lf 15235416126) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 140752253059104) (lf 8523735087) (lf 8523735087)) (lf 3391869)) (node (node (lf 7046897705) (lf 138553095848026) (lf 7046897705) (lf 7046897705)) (node (lf 14698569875) (lf 936852085981806604) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1153042462697816112) (lf 8523800631) (lf 8523800631)) (lf 12483338298)))) (node (node (node (node (lf 1204357) (lf 139647037456462) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 138001326563388) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 1153003977508569102) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 990895278289043516) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403045515) (lf 981896874993221676) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 1022424877619511318) (lf 1499191) (lf 1499191)) (node (lf 52232909938767) (lf 936857584076898324) (lf 52232909938767) (lf 52232909938767)) (lf 3244315)) (node (node (lf 1677910037) (lf 9372080992216517935150) (lf 1677910037) (lf 1677910037)) (node (lf 17181376688) (lf 140752723427366) (lf 17181376688) (lf 17181376688)) (node (lf 1007727) (lf 747687700647411744) (lf 1007727) (lf 1007727)) (lf 3227993)) (node (node (lf 11208532131) (lf 131955086458956) (lf 11208532131) (lf 11208532131)) (node (lf 12249124504285601153036) (lf 124809066971224) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057660081) (lf 990906278237405220) (lf 132507057660081) (lf 132507057660081)) (lf 95666571690028))) (node (node (node (lf 303109) (lf 1144034161046044762) (lf 303109) (lf 303109)) (node (lf 25841409253391) (lf 1022435872064864268) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 1153024868229808142) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 1153049060572987452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745239183) (lf 1135026961187029036) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277862) (lf 124808529657882) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 193520221224992) (lf 6789140491931134230550) (lf 193520221224992) (lf 193520221224992)) (lf 3375405)) (node (node (lf 972878684850667668) (lf 12214632502) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 13758963909) (lf 1022424879901212728) (lf 13758963909) (lf 13758963909)) (node (lf 2056395) (lf 140749299908640) (lf 2056395) (lf 2056395)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 15435874382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898083468) (lf 140752723886174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 140748628934694) (lf 974931) (lf 974931)) (lf 837765197128482862))) (node (node (node (lf 335879) (lf 16107217008) (lf 335879) (lf 335879)) (node (lf 1071952929991475342) (lf 1022425976594284558) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 104576584825608357357961290) (lf 6789077440436839301140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 140751448621126) (lf 3416479) (lf 3416479))) (node (node (lf 936845489248256140) (lf 9371765740242601426990) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 94905178124558541550665754) (lf 124809065988128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563297027211302) (lf 1153022669743390742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 14698373275) (lf 8043744288718243676218) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 1022438074309378108) (lf 1646665) (lf 1646665)) (node (lf 16175177933) (lf 120952453578784) (lf 16175177933) (lf 16175177933)) (lf 3441009)) (node (node (lf 8486322024707362447494) (lf 9298194958719975735382) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1728595) (lf 792710503452639244) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 140749300023344) (lf 2056371) (lf 2056371)) (lf 981884783385329718))) (node (node (node (lf 1253521) (lf 95662746484780) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 124804502372372) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 936839991890591764) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1153042465382170712) (lf 3211535) (lf 3211535))) (node (node (lf 10268876947) (lf 9298122879135705120814) (lf 10268876947) (lf 10268876947)) (node (lf 16980091067) (lf 1022438072698765348) (lf 16980091067) (lf 16980091067)) (node (lf 62129454227497) (lf 8191345243114743496726) (lf 62129454227497) (lf 62129454227497)) (lf 3342661)) (node (node (lf 120958896783508) (lf 9372080998813587701818) (lf 120958896783508) (lf 120958896783508)) (node (lf 15638143177) (lf 127558583386174) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 6936768495413189017636) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 15637749927) (lf 15435874404) (lf 15637749927) (lf 15637749927)) (node (lf 14161584277) (lf 990906276626792460) (lf 14161584277) (lf 14161584277)) (node (lf 17114783975) (lf 8191201146618365050936) (lf 17114783975) (lf 17114783975)) (lf 1080976069815566412)))) (node (node (node (node (lf 1335431) (lf 14362001413) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 1022401787203895308) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834326425623) (lf 828740400520101902) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 972891881338503228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9887652990688889487364) (lf 1144026463994478636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772698647) (lf 1022438071759241238) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 1044949472692207636) (lf 140202699612375) (lf 140202699612375)) (lf 3244321)) (node (node (lf 2214797333) (lf 9371783759039157452854) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 124806381420592) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 114360215437344) (lf 614443) (lf 614443)) (lf 3440987)) (node (node (lf 12013854883) (lf 981902372551442510) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 17181728976) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419117745) (lf 8560280132286187012132) (lf 141303419117745) (lf 141303419117745)) (lf 117656670355500))) (node (node (node (lf 1351813) (lf 131950455947364) (lf 1351813) (lf 1351813)) (node (lf 91277957943849737030778894) (lf 1044959917515800588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 8117459183229922230286) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061709118619886) (lf 17181573182) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1140973581) (lf 15435874348) (lf 1140973581) (lf 1140973581)) (node (lf 1107986125593821334) (lf 140752723329050) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 811043) (lf 8560027923010472411158) (lf 811043) (lf 811043)) (lf 3178801)) (node (node (lf 1270046982567772170) (lf 138550679928886) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 56630687948871) (lf 1130524465097834552) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 972878680487821344) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 96218610196643) (lf 1144046255204073550) (lf 96218610196643) (lf 96218610196643)) (node (lf 12322920488879339946054) (lf 6493893502061884063756) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 679987) (lf 140751448358950) (lf 679987) (lf 679987)) (lf 963865986829303854))) (node (node (node (lf 335897) (lf 1144046255204073479) (lf 335897) (lf 335897)) (node (lf 11215841098488869093392) (lf 1044959917650018318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 936833394820726804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 1153043563685855302) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 9371783754641110941742) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 17181728800) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143297191) (lf 114359276126230) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 10403094669) (lf 981886980059775034) (lf 10403094669) (lf 10403094669)) (node (lf 5973286981) (lf 1130525564877914172) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 114362497417248) (lf 7584211047) (lf 7584211047)) (lf 3359091)) (node (node (lf 3288670247) (lf 9372081014206750490710) (lf 3288670247) (lf 3288670247)) (node (lf 6107586579) (lf 999876089398689804) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 990906279042711600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1135007170716205110))) (node (node (node (lf 1646745) (lf 1144009971319816236) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 1022438071625023508) (lf 12550824099) (lf 12550824099)) (node (lf 16980353243) (lf 936849887495389204) (lf 16980353243) (lf 16980353243)) (node (lf 3195157) (lf 1153049062720471132) (lf 3195157) (lf 3195157))) (node (node (lf 10256632912558071889926) (lf 9298140893534214635566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705583) (lf 140752723410980) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404841) (lf 114359544315930) (lf 132506789404841) (lf 132506789404841)) (lf 3293511)) (node (node (lf 10403111055) (lf 1144026463994495052) (lf 10403111055) (lf 10403111055)) (node (lf 6107537483) (lf 1022435875822960708) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 6936804524210208047140) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 12416589993) (lf 1144046255204073572) (lf 12416589993) (lf 12416589993)) (node (lf 16443449541) (lf 8117540246923703418892) (lf 16443449541) (lf 16443449541)) (node (lf 16577781943) (lf 140749836894264) (lf 16577781943) (lf 16577781943)) (lf 13691314252))))))
set_option maxRecDepth 524288 in
private def p26095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d431f4fa98aee09a42d1473b8e761d9c38647378eb61cda7d3c471091e3cb2330c7650cc201927d2c7350ece1dca7d1c12d01053e862168435031d1a1e3b486868fd70bbc3f546638cc601927cbcf970d1519fe3b5867e9f3f0bbc44a4f9d9f0a197a7cdc0db02012ee65dc860d1f36269e245848d091e269a7cdc60f0c1a267e4cf89af939a12444d7499f892612544cf4ee3832219ae771866a91bb0c0446e4f91923a3e444a146cf8ece1b3a7ccc5e70ec31d9c3b085c08e2f1d9438b46758ed219d27cbc7650d3d272e4e589f3138a125c4ef4f9585f6250a7c2c76b0cd5272e4e584991f09272e4e5849d13593e4e17e8f9185fe23527c7c33f100d271e24789c69343126424d89a08d9b3a8c36646638cc603d43a886829f1b013412b46a98eca1aa27c5c0cf01053e2609a80829f0f09a418b4f85893626927c1c26d04d6020a7c0c57704a53dbe30584851d1d10561f483230699103620685c90829119e307846708ca14bc7b74f7f8c1a17dc2bc863e9efb182417e872c9d3b182c2f48e9c8e93158c2908749077d3dee39787109ef303540414f778dd61b7a39ec75b0e793dd60a6818a8a3f182417e851e8ef71dec36a86318c0a18c42dc82d49ee73ad43b64f718b0609641274f6f8ba219127b6c5270a463a027b5c3d90916115a7b4c7710e513d9e3b687098efa1c2277ac4bb1de93d9617a8f4a9ec717ac2b3862e9ec314cc2ec84689ebf0cfc2694f0f8e3a3c3a7aec5550c961892788c6111e213c761b880829d170e141f1847708d13a263088e8905ce3a2c13f82811e391a4e3b486929eb71a84776ceed00c93a26308853b042e08647444f5985ea3d0a7abc1fd0a111d263a487710e153d5626e85069ea70424041471b8ac21c6a7a8c5610c5d3d3e2bb85a68e9b1d342904f4d8aee093a78dc6110bba09fc1408f1b08d5195e32b876e9e03181c1bf854f1e01196e32d876d0c313d2e308821305c93d26109853c9e8f0e0c29e4f458c22084c2be86450ba60ba238dc6070e3a1c6c7874f4382963cda170c611042615f417085d30c891c6e38d862f0cb616b43b686169e831df438d4f0f8c0e116c22c85191e1d18d630286349e7f1ca425946278bd212143134f3d8ada18d2756c6111d593cee2ba86428e5b17bc319471d8c061dec3bf865b0cae1db438e8f3a8cb319643964f3b88b6116428885b10c2d3ce62b085ef0c5d3c0e3088f029e6f184413c82e29e5b1544796862e87cf0f941f3802e9e6b18443224f338c220ba2798c60102220afa797c56f0c0a17bc180863089af12ec26b4f2d9df21872795c4c1098a074a381c3971de21c0c2dd87478cb61d1c2904f298a421db43be87468e4719643914f2788e23c82792c61105c13c8e2a784731e43126c30283d10c2e1db432d871b0ef63a9a1e8c49b070215b430285ad0b6218bc1e884569e3f1dc438e4f1d87163c6e1c4802e87070e1c1c1802e87a30f4438e4f198ea6161278bc76f0cae1d542c24f1589d61352789cef70f013c4613c82e89e1f16dc3174f0d898613140174f0b87d212842354f098bda127431747058eb61c12783c5831e0b1dbc3b887549e0709e41704f018efe195c38e877b0cb61db423986170b62115a77fc6050c613bf610982529df7180408882b89df31b4c3bd4ef78ece1cea74ace950a413bd619f84d68a3f09dc16a422f8a26147c2c2822f07853bce1f4860109420444223462f8c0a18ba778c457072e1c6c3be87029ddf1c6c369c77d0ed91af63ad86bc858f0b1c03286d31ddb1d443314eeb84fa177c07682b89dd30c7c1a74ee7807e07c40cb81aa9dcb19fc771c76b0d3905161f484648287051400481429dc303140c84e858bfe3a1276fc367079d3b762e985dd0881109e213842f0bbd34d676e8d2d03de34d276ec1eb03da350a76dc03d0262020a764c4dd06d63b2226fc4c109be14f276bc0531dad0b5e17882d69da73b4c6b34ed99abe0d646ae4ed786420d3276ac19d04353b4e1b08d5c9da33a0c1a9836506ce0eb2767c00d00020caa68bcd171a5607746914d1783c607a468b4ec980a23b22766c05103ea020a632c15f02ca3192765c3850a793b260ea802d06a13b1e1b383d29d8b014c1b580829d870dd42cc85088d4f1dac3534ec183e201440cb81d49d7f01440f981d68df31da437c4ebd8c061b5436e865b0cb21db4391845908b616c4288861e9d7715f431f4eb986ea020a75bc3e90c1e11ac1c4834e9d6b1df436a41c184f60b240e082b69d67181413b85ef05ba3a943184eb19d4212c21e8c6570efd0f2e1e5807b07a13abe1be83969d0f3a1c2354e9b8972179c2a68e9a9d5b0b8c17285cb0a5618aa755c68b0eca19e2754c11103153a9e302856d070218bc2db84569d433a4439346d78bca1544179861885b3181416c42d78c0a3a8432d876d05ae1b5c32b877f05b318cc31a85ad0a1a186216bc2d70b660b62752c77f1d471dc436b4ea18c0a1b543bd82d70b7218ca74fc27505a93a7624286229d37069c26642d985b2144c30c4e998c0a1c6c38e865b0cae1db43bf86170a1a18ba74bc5210efe3a563b887489d2709dc16d4e918efa1dea747c5e90c553a3632c87849d1711a42ee82e69d1311a4743c3ed07de00ba742c4c10af6073c2734e8386420d52740c5fb0c89140e107820b10f5140628080810a05) (q (ReplayFast.packedGroup 6 0xd943b849d395060a3c57e49c7938e274a821c483081d3a8631a8ea1096541062a8861ca07f15bc31b4bd985162f6281ec1e91dd940ee3378682a073084c79947199dda1c642255037839e0afa81ac54f0c3940ce2db851908ad406e109901b1fb140c62fd863ea05f14c4799502d84f2177a815c3770a1540a60d385e70995409e2dc8636a04b0bbc3a650238bf63aea810c27b03a5407e06280a4a03b069c148501b82d23cca28ec51d08ad40662f29012a02f023c01750158afa1912809c5510c2d3a6674c8f0ea02317f4271500f897617cc3b0471d8e3a18ca3bec5710ef9403610c82e4a01713a427150098bca186a333c6670ed93d6e7ad8190a00f116c1c089bca00b3bbc22d5003866a102a800c1571d113ffe105827505b53ff61c2847d08d13fee2a485e30c2d121e243862a9d5b0bdc7564ff9842e08641f34ff79d32115c28885190c2e3be43174ff59df218627f9c19b03553fc60ab82f51d113fbe06782529fdb0c7c1a64feb88ea3e9c796cf2d0eed3fa62bc85f706d20ddc2704fe78af217dc27384e103ee142a7f2c3e108153f8e0fb81d09fc33c7c22b4fdf86561ba403245c18e4617027eec2030a113f6e1298255042207527ecc2131e493f567ea845a9faf197c36382609fab3bbc30f462785f2189a7e9c6510ced3f4634386549f9f099c13280829f5f11bc1bf87409da311bc76846438afa190a7d3c4751f37153c30b4ef18a9e11cc7788f6b9dde185a7afc42d08a13cb632c84b08c47156424386229de30f642398ed186fe115a75bc1f9035d3ace1c084569d4f197c36382629d3f0be43124e938a92187a16ec20f05b93a1e10085088efb08243a24771863e0d42381c6070e051dae0198fae8e930df43a4422f8ae208ba3b4c6071de11d9e3018f2c8ecb180c7d347638c1e3a1a3afc5f11ebd1d6e0298ed08eb3014c75b475189363a9a3a7c2fd1d650ba630882e88e9b182474f474b808e3e6a3a0c6071ed51cb6302872c899312e426444d38976134a0d4c03703510cb601c832c865700e4195432f80720cba051c0330145027e019809e814300cc05040a580660292081c047020504060238100820f011c0834105808e041207fc04701fd02be02280ae8167011405940b1808a02c20dcc049037106ee02481ba836f01240db41bd809206f2198c039066103d601a80f48e671824749434380960d0a1a2c04b06890d060258340868f012c1a346338c0a18ca397c7710e65199e3be86668ca71d4432946f38ea21bca358c7510d6119be3a8866e8d8b1d4436246fd8eca1d02378c7650de11abe3b286ae8d171d9434546818eca1a02375c7650df91aee37586ba8e271cbc38947078e5e1c1a3a2c75b0e991cd63ad87588d931d9c36446f78ece1cd2374c6e90ded1d0e37487448e031ba438047258e4a1d0a373c7250dcd1b1e39286c68d671c9435946518ed61942377c76b0ddd1a563b586948c9f1da432746e18ed21b82355c7690d5517063b185c08ccf1d7c2e045218e9e1482332c74b0a41019633380648cbf1994032465d8cbe019232ac65d00c9004e32a80128ca7194c00946518ca2004a36fc6df0dd63f1e3c386369e2b157c25d8f149e7b181479e42d58c120b5216ec60905b90b6e30482da8c2f180c30b461f8c06187a30ec6030c3918de302863688b7181c22d445f8c0e117a22bc60708ad1166303845888bb181c22e44cb8972132a266c4b909993eb60298fc69f5718347d54f5d89823eb220ac05308293cee3068f3a8c17182c7ae4e8f8c163a3a313c60b0c4d3ba60298ee89e1315b47844f0b8c1e3c2a0a2c60f02893b260fb8ec89d87080c7614ebb8c1a3aea0e8c05103a1074e02881d283ab01440ea41d980a207621a8c05306a10d560298354869f014c1a7434d80a60d321a9c05306a53a0e0298e828c831834320463f8c1a18fa321c60d0c85191630686449d03183474041d780a2075a232c60f08c911ae307846a88c7183c23144698c1e11a20d1c4c503450c9626183248177013405d44e78982139a089c04f022502ae01d80aa89cb130427244e38982138a270c4c109c106be01f81ae835700fc0d541ad807e06b219cc04106710b8e30882e285cb184417242e78c220b9a36bc6030dad18ae305862a8c53182c31446258c161892311c60b0c453f163018fc49a83180c6a04e8b8c1e3a2a7e0c03f1f813d863078f609e5701447954be58446087c5f2464f8c9e004a7e6c09b0a793f2e2ef80f11f9314d4299809d1e190e36015802307193a360be8177012202aa388c6050ada0f0c31b8e8d0e213f1e190834e9f8b181c30489629f8715340d382269a83181c30289f29a430df41e149d78bd617b44eb49a5892a124c4d249ad892a123c4d64c6d9a4231b41458d409f8301ac00f81aa9f7f013c02882be8cb7180c32d4fbd9d221cc226ac4bb0ad617cc26a4f69841e0bfc7de476f9ed21dba26ac1b509a93ef62b786d38c061b4a7ddc121058d35fe2f185490c33180c30c4d739afe32e414f8d728d971b2c35cc75b0d71186e301861a9d3f083c74f477b8ae6168a369c6190da61dea387c75b0e1d1b5624c862e8cb7196c36a44298852177a7dcc2830bbd3ede304820f05f60b527dac6bd0db53ece0d38aea9f63077458a4f9d9f3a0192174c24305d13ebe0328f9d01493eb62b984e29f57) (ReplayFast.packedGroup 6 0xb528e3c5f91f55053e0a9814f1e19471626184c10bb2173c22091c386ce0d3a847c00901fd095603d908e849b0954298824ca3831e1c31a44c98a8213228dfc3e9093e118a8dec5cb05711d3e107874ea28f036c8a351bb822e41c28dcc6491f5546de7c2919aa36b0e8c05551b3810e02fc05051b1832a06da00ec01d002e04cc1b98082a35f0da40415181823246028d6c70100c946ae1b08f5aa35315fc1e55077805610d41a641038206419634883448de70c7483b86f3065d1c5622590650e29469e09a82cc848f0d14123832ea34b13740ea51a389ba0dac1a751a186ce0d328cfc36b069944968928190a33b0e8c1e6519b811202828ccc47b232f0f8c2345147822e419c8a3519581b6464e07a91918cfe1a740c8518f86e643fa8c6c1351d99462e2fd864088cb0f8c232518986e611428c3d06d022541ee025907aa30b005400d80828ce7004400483930ce602828c1c393014146060238f5aa2ff0dcc216834ca2fb012c18e8fdea2f7080c283506b823e41aa04ac093012a14f28bcc23b015d45de34f8190a2eb01f404084508cc700d43315173863a13441a1517187c2111a829c3a920a545be1b983d4a2db0d6418e83410656091e37786fa8487090c123853ca14f0374853430385a20c0a8b5c41d020145a6069839b012a02aa8b3c4dd0a1145961b584dd1f59458e35981baa2c300dc08e804706c640f28afc0270175418608b9060a2bb0f4c1e6915b8aae0ed28acc099048602ea7f6c3651fd93ae606a8eb8a2af09140e9802501751ce604580ae8e5f132c3978738a2ab2e9c2568bb2a2a7025c78642bb809e014415d5151809e03a48a7c1491e1929d653a8ae716660a3c538514d818229628a5c59f0795452608b914781b603fa89dc4eb132944e689c8b9c9f6344ec7d88afca28b166c2805143818a4506044809ea27f131482a513d8186296253ad13d14ea0a1c535513d85120a2c575513b83d2078c571513986c22df289bc0c5146944d601a803914f144ce04780ba96032c0459581df16292c060f681e3160144461b49110a2632b54897cb97095a2e6a896c59d1fb944ae887869ca2531d1436d82daa24f19d40575125a13e1a6a891c4c521f52ac65588aab0516299a890c4c715a1447e08c81008de71bcc346511d8096011c54c511b81923a9a88cc5cf0bb21304261834f0889445e5cc84af172d4456262911383fa06aa888c4c1098610b41a8510f9f0a027a886c39f06da0ce2885c29f151543d601e90f4a213173c2ed82b8a20f2bf4541828b16814416252910386e6440684783d2a11b034c84650ff81a60f3287ec6ab0ca943ee0fd81aaa1f3047c0f1909aa1ef2b24561828b14d12e965c88ba5083a2a8287ac0e501223c32879c3750b3a055606a83d282a305540a8802e92af124c4ab4f5586d63d52878c5230a56094a421c04918563b9c6138843034e1ea2877c12f086a044a7aac1f71ea943b60fa81d48c4717a431150eb84fe085c7924fe389ce3f8c27050e78626167c1884e8982ae11f47444f1b82ba3c6c87350e98c923cea873c15d21ce3cca78dc5dd1e35439e29d821704321d8a872c5ef1dfd438e1c28462a1c307ec0d750df8bda0f642d550dd88be1c8c3c28f08a1b73fd431750d987b243622d5c4711fed16a62d585230b511d7e25d875ea1b311c4777c6171dde3aca86bc49f0c8943563ba87350b013c6e235838b1e351b562f686d4a1a70df41df50d189023a3a816c6112059433e7bb87871dfd43361c28f0aa197031c12f809f1f0a1b02864ceff0a360b52863c5fd09c143160fe81aea1870dc419c449d867e3c2424e87830e1e0efa152c0fd054943062388eb30e461ddc30e50bf9dde116285ec20b05a942ee0cb81d0a1731cbc3aa50b787c21142264c4eb099142d639a8582a16717941778618a163055c7454e7f89a239fa857c23b036d42b6060819081db044c075c0ed01d6177a855c21103960ede2bd824e875f0edc29483aea15309fc10b82e6a14f0d6418e80f520fe0caa852c4d10371428e00180a0a14304b40fa82ad05990d1e26881b9068e1c0435a509f8d0e03fa84ec3a10671136626c834ea1370314019804701b6198a84cc52b0a760eca84bc3770a0d0696377867f00c6017c07a8011034a0cba348c7010d2133ae025804719d542562bc86448ce70cac3748672a127142403e8450a12303541ea508f80ee1142846c3a707a9422e06983d2a11303fc00781b6a10f41fc07a508587c611ec0a68464a107170c2e8840ea103148c29783b2a0ff1ba434248e591ca122c24888e691cb23cc24688e4a0fb020403c83d2a0f70d7433050798bfe15ec0e784e2857b0e6c1d4853c856b0af42e982b4a057080c81550778246036c20e8102a0eb0fcc1ff85dea0e7032c829507181b603d2837c4351fd941b615782ab0bbd41ae06e80f4a0d310f41a650678d12419633f80f4a0c70024050506181b603d433e86870e95416e043905aa0bf3e1433b505b8162416c33b505d81be0504080868b0d2d416e7c280a08c633a4475a86308577176c2e782baa0b33bfc82bcea505a941560fc81aa8e3b11c4247871c9e3b010478e5053811e02aa828c48f11e5413e303860513e141367d284c8a09716e416a504981be03fa823c0c3018234ba638c035007200dc6385045971a2c442688ba68ee3))) (q (q (ReplayFast.packedGroup 6 0x198a96bc8f7121a0cfc47752d5a49a03340c742a384ee0a8c7db4f3b8226008c05d474189463cea2e0c5c10e8149162fb9244a5a70bb446652d18e5212c2967c5630b0148c62fc92309f6f09dc7db52cd841e0b52965c5bb1da14b262a28584a58f15842c052c5818a3d6a90fc56d243d4b0e3268314912f11c423a88968d8b1b140c852c1892a25e2232c47b08c90a9e0248047054d4afe12d8906a57b155c1e383370b4a0ddc20652bb832e444a22ac74508aa1d8295cd2910db14ade2dd8455256b182410585470e894ace0a68468a563125479e52af81923d6a956c36f08254aae07d82cca5530c9c209414588f60512950c3630cc14a562478ed0a19f082c86750598ade4a827fac27705fa416430c92951fe9433e2b090cea54f14a429785a2a54b17f42bd84e2a54701e403b82cca54315b4477529f89fa17f42b984e1869213823a7c56f0e9d4a760a3810f03154a6e053814902f14a0603b9280a53304ac0895297a43e1e0a7fad0591fe94a563b6851b1d6a147a863c57b218d4a4e16a8f730c3d4a46364829088ff11fc7f843ef85ca14c41f7528f8a86185a946c1ff1db5121e2ac8486a51701dc137528986ea45ea943c29b1c194a16027804d030d4a0e10590ce854706d436c86cf05454a06085924ca4df0be4937451d8ee61db43b08f410a3949fe12681f71fb549f61ba83cc854b0b04152520d85ee483290fc37d243d49ee2518f1aa4f315b431752518c0e18bc3c092510efd49de2608501177549d613a8294a4e70b0418b4f4f84d23d3a938c7610e3e115a937c5550c9618a2398ceb50e6146fe86b852f237d49b610a8256a4d71dfc75190bca4d315c41be874687db15dc307855707d948d61c09234a4cf09a41264f979f2e0412932c47d21c5498e899818ca45712ec9154fe185ea3f8226bc56709ad3cde17a8f368ccf09d433390b2a4c315043a2515783e6455a92fc1f304dd49762fd91b8888718041f481110942110a13ec27b04f905160a68144a4b717e42ef41458942051224fc3e9093e11aa92cc57d21af17e486b52578ade3fd292ac7771f35494e0da84d6a4a31d8478f851c9ebb17fc7ae524f87923b32926c18f0316492e04b80ba8efb0e043be524989760e049154f498c1a15f47a45231894a190290dc5fb1f553cd6251815d24350fbe2fc84a51e690fb61c2847d1ffa3d841f683ef246214f2923cfd102013f8e9098fe2a48b15e427052438bf215f42528644a48317e422043958e0a0e5291fc4bb0ad20e043a2523d8bfe0ada91dd07302e548e629985de9e2b17c478a52378d5e06ea91ac5710e8948ce028805309cd1ac60db86b10d1940be04081d28a4309e48178e80884b17c425d8381092e0cfc2128520a44f12ec91341c984f607227dcc02b005a3ee2918c215042200ba917c109026d48b605b80d69ea706340c580b71ea548ae2b48746a45304e40c5427d84fa00ba905d07924163a1285cd0b90b01489e2f88760a0171af439a823d0b0606c480552258af217dc27152238afa3a024c7c5450a82263a765c5571d95488606880aaa43f154c3a2521d8ac6161290dcf330a6214ec32285d108d548661ce83ab0a79485e291852f075948560be80d11d19484e029834b005d4846297846a876f073c1db50378bfe40da907c04f009a063a906c14b05c93f860a582e28e270ebc1d980410705109638984248dab1b541ec84991fc21dfa905c20306d6142a368c20f04ee06d4151823d0d7a1b420e4c2110392068a20ad0791d0a0dac20a8ed708d1132e2a485e3099548260e681a2a00b0dfc23990051ff544a63049128a40308247e14f718af641e40e784e91ee1467e742919f20f13f561bf84731fa91cbe2a084eb0e5e4802903c2f30412096c36b8fc3240b1aec3bc4ff59fea3bfa901d0b31ee64092900c4eb09a942f613a82ed2179102610084088e070dfc381471582461c528bec35922f9430624690c0868f0d741a347498a8a1d223b4c37f0ed1433e2f790cea3af02fc8eb46f386b61bca4abc48f12ad426e08c909aa3ff0494856449d8ada12728fec203212d424e1bb9092a3f309dc8fc51f78af247da872c56121c900861b68020a2e70d848b9516b823a45aa8abc0cd22ad47be08f80f4a0b702fc82d50a583c642928f5c5f723dd469609791eaa13b0dd484e50538196414a893c203234d42ee0fb91a489b30dac26c475f8ad21d7a834c36720d11d2e08b874a8d7f030c13091270d7d07c60f890baa2b303348ac4843808a210a899c0cb226542562fb9094a1a3156486851fb86ce3eb2774c3651dd1433e17e90cf0a3d47e610582fd05a947de2fb8fe2a3eb0be430550598a1a144c82c51f382963d2a8f8c5ff09cd47be25290949f1307fc7c451ed8672009c05551eb886e044a39fc6ef0e7d47a61b3835288133e0c28443f787ee10242ef51e7810201fc0e8802902254796023811d0cc1478e0f184c723c306540d44fcd819a02ec8ac8fcc8167003405951df842a092c7e6400780721bc43308007065547763358ee0a3b715fc13151d99f0a46ca8ebc39320b547561d383cc9fcf3f9c28040218082034c1d1808300420ce2362c6c50d41474e06780baa36b034c8da4eb984023ae28e8c0d50402167413751cf87460ce28e6c31f0671472e06783cca393153c1bf847307291b3613b82a70d9a) (ReplayFast.packedGroup 6 0x2af412c830f06123a2436588bd05e62d9a365c8cb12ea0bcc3655019a2422b0a7b0c46f13e52af61098f61157a13147898b41203206b457e828705f22d8a80ccabd1e2640642e785db056e3b9c8c38afca35f461c46682ed15d52af61098f610982140455e830b17752af6260850104263d848918afd203214d429285c71e062d8c4e991870c4a18ac187816316ee2cac55e821f05a222528c3ca05034e23328a9cee7056d438e236847102a2279a778c48b1de1406630990772031435e23884751311415e299852520ad27ae23889eaa0ef3d841094151898a130c0a850198c9a49da148c27505de0a42596caff165a08845204b4395fe2d0c1458a849f4b130403d80790a093d862608fa482a305447b050078916279a7e9c16101f205ac7e44fa5940613ac505442587b21092365c2750bce082c0d38fc30d960a427c5caf7098e2e027bec36f081d3cd600491ee9e43069c4634f1b81d2454a789c4c10a013b461b983d289c313f42704e97919640a45014e898592149429a852d1e060c242d185a71a230dd43694a11818a283e08f8190940f08640ad8f1093fb0dcc7c549ed8a863c8226bcf631e26135a00ac14b002927662578e66802b09e4088903900de005405d8186937b31241dd8e5687d30fa48714997891a11c4968896f9e3e195c76885b11f3524f615a8282922301a40368450918715e42fb923290b7082c2a88fa5202521661b4907721dd215e0278053088d02c67e980b082bb057479a85d30bba484242ac13301c610c41fa8403230d127e14f81ba88ff014c8d74467864a3b1c1d643e3a5460c42109c467132e0f8c4b7821313da216c42b82f51d11119e23383e312de084c4f6885b10ae4cdc93d8a1088cf230c1f1896f042627b442d885708ce122423f8a0f08ea0bcc93d934288cf0f8c4b7821313da216c42b8f1a87c70f8c109814513d90f8e23389fd07c6284442c88550a3e230a233c3e31422276478489bc87c70f8c09c821313da128c10989ed08f6119a1f1c21313da0534488849f042627b41f183ca893f084c4f68d11137a12444ec849f0a5e435a1f1c385042627b41f1846a9223084c25189ec85c311d4736421385c212144fe88c305c20be417085e905c2401c508848f042625bc48881a705da121c31589970a4611bc7be8f631b1224f450385ff26152446109896f200e284442c88550a3f1dfc75187810d921e0c35c87370a9a082c13a82ed0bce069c814851f044e0a4498c8295099a0d840f68fba8427401c50882e1266e0bdc4fe854d042624442b782090bd20b844fe84b9200e28442478607090e265c1bf8e972669084e10989fd034e0b8417b900714224cdc8758f25035a172c6c8848708de265a803d32b05c3230c50784710aa24c4c23890190eda1544170896f04164c3a170d3451222179423890190ee6489c3b68f4105ea3d2c170863b200d4d1623890190eea0bcc2a88209137a4d0630390c10b7648d2987cf412681489e3038911261e408c2fc85f7127a2764503827307b2489a9a0d341212a281c92489bca687284499a8ef920114d0625289d925c226f2989d31314210d0e241817c8167019433087010cf202cc1a1423d8ad608f299fc2f104160bfc99ec56f0b654cee0ff826ea67307fc951826e9f3711cc7cd5337a3e624441808f59127947ce17a91f2a66b3cf44de5007827215f4322848902ae27b42389006a6670d9c1a8533184ea1794949532f8be23bd291cc60f247211aa996c1cd23e10a8e2f982a2a4c312e49305057814e0ed2794c4b90a923ca46bf465b8cb60b6a369c4c10a0d16ce369932d0b66415a996ceff0b5a1b4a872c2fd21c94cae3238626a573150c30c50c98bde43227dac5b305b508f617d8fb7036a3ed411e502584ea409417785e525714ca610182cc84ff09fc10b8f32a64f069c576445988b6116428c85b70c6d3bd62b48ef4a64b024401746df8b7e16dc17f86df05b90f1626b873b07893aa62508ea8935f269c4d7530b9dce139c98584e2a6473dcc16d5321891612444935211a422191298fc5a10b4603541e6531d8a760eb2779cddb098e35f2404c80920f21f523acc4431de60da43ac531b9e5e246298cc229018e089a46cc56d0ade2362496c8f720f224b298bcef90c693fd61788ff4a62b234c17e88daa09718d4319851b20953ff60a68ffca04f18142b6837d0e8a1b6c3c1902705a94c4e79089bca623158431a530f9d762442986c5ef1fe94c2e1b581fd0a15164e2c9853ca61315dc13485a4a60f0dcc0aa53058ada126c31753038ac61594478530189d6280297fc36906a14bf62948f6e9ed7153c23785b70b5a3dac76847278e521c9c78f8e91252a16dc31952fb8746103297cc49325ef17b47a852f58c8e188a745c14d1d154bce0928f5aa5e3042416582b8a5df13a481452ed85f24342932c3e90942499274ec5550c963a72975c1a105054ba62d88616a1131a2c3579088a5cf021c05752e586de010402680cd1f114b8e3298699027d4a4680c82f3034e4a443b952558e464952970c3d9092e3aca7d2d2490ed9132e2658fa51ff547261af91c8a5bf036c33152dd86fe1d12924c60724913b2e3078ecaa1bf123c86f47418c921d0226bc5eb09ad263e2a1898ea41309ec90450298a9a40a27eec3771fb943ee0cd90faa5b7155c2d152d9823e)) (q (ReplayFast.packedGroup 6 0x2a5a429c67525cd213e100859b0a0921160f0829f036d1f4e26084c5045608ec0ec8b0a8d8b049406486c504bd189606080c9149d13b601e8fd2857713ac109414f8982131415d8625255606b40a7822b09da0c14370869b109e21143e981d5159e01cc429896b112a3e3416281a715ca2b0c42dc0c9032121160a7822b108a0bac7ec484f89da053c9558625141614b429a85db03620a8414c82571f1a2a4c0bf8f3289db053c42292ab0c4a282c15d852d0a6a0b3c7cf84ed03620a641278b33061a2d1c9a58b7889db21141678a0b0c4a4aac7cf82bb0fa62b3c296814f0a6a094c26084c503aa0204261834f20ee01cc05c802f03b606b42768ae7157a2b945788ac305360b14025835d01922a347ad80e3006a29aa276c845230e053c83b84c3098a130415d82cf1f3e1f4c0ea80730a5a14d45678253017200bc95585cf0bb2176c2e38147109e03c40c2810f2472216c4f585f309da35fc0d38775114e22bc39e8ef490b7053c83b84c3098a130415d8845059e3e7c3e981d500e614b429a8acf04a602e401781470bb6171c2e785d9230e4aac42780f1030a48e408785e50c361dd439e885b034e230445388af0be63bd242dc4c113f622f44da885b13cd213e0a790770986131426082bb03aa01cc2968535159e094c05c80f9005d1f4e0a782bb0a5a14d41278b07061a2d1c9a58b14829f13140d692ab0c4a0aec26081d9029e2b8c46f82fb268d053e26281ad25561894505829915ce4d1c26082bb0fa64aac31285350bb647d40da8f33109e053a46fc8df0982131415d81d9035a4aac3128ae305ea24240d3889491bf130426282bb03b2211495585350bb63c947cf88df160d24264b582fb121141de2968535009a014412b4e9f8442432a422c5c70a4a211474f4b478a5a14d42608b47049e09a42804f8d912a25ac50584c5035a4c9a5bccb4105322c5255ecae715fa0a645a38ae2908b13140d68a0b0982192c280907705f22112312c2bb1282189455e830d16f12b3e26084c503e60752429c85300a22b3a58fd10b15912b3e29685351f1a214e2ed8852957b2af450582bb098213142619337166a2c7c9a681d51d82438c0408aed069e00dc5b68acf00960d7409292ae812f00f426284c3012e0394017534d8a5a14d41278b4716ed4d2e29284e91f5241da949c20b25252af69a48abd268e2bb29a4c4c503594d1e48481a710fd2d1e26084c503ee0752312c625168d4d1606092d3a5a602ba99ac0c10e724b4e33a91af8d360642312cabd0c4a3f6629a85db1f3e3f648d782e69f3f3e7c96989768c4b149426085c7266a18929a1ca8f154a134454c53378a5a14d4127510ba2162b12993c1a715cd2af626084c5057608ac0ec8abd098227ec26288c1035a4c9a99ac64b20ee14045bb4abd836a2c22505c2bb21da4aac99a8abd05f6282c5844abd8a5a2af41878535057643b41278914a66b176c55e830b0a6a3c944ba52ab857625028fac2fb11bd282e2968abd061e14d415d90ed049e130450548df92da06d446f4abd957a47d45dd46d18be615ac17d86d0a3eb4aac0ff91f5026a0aec16652ab8a4a2af429685a320ed47d655e91f52669282e5058941036a24528facabd0a4a14b42d1826b0b8e0aec2ec91f5255610428facabd0a4a14b42d085a301aa09ac7d482bb21da176426084c30b8e0db4886840f1db60d3c8fa5335a0ee2eea989cadb150228ec84d8aa0a6174c2c5c552f1a5e22b4a987cb9d06c62e5a5d3c35d06b62e9a886c4c322194c2e5ce84d1161d4bc656284d115b948ce9198bbaa1db130426290eca4f7088c1128ae4a4672c5c2688b9490a7053c81c47e187261daa3e9c7e110a606d43e95227898e2bd2908cbbb1712131c57f4f21a0322b724ffcf2113fd47d615d84c1009e1f8442987d3223206d44148b11151e1074586512d89820dd48964abd89820aec101850700fe0b3215dcabd0576171c8fa4731a0521cc485e487186ee21c2781c2031a2121c610086d2858f2b1c10f8acc85770b1c15d8203157a14d468892111e0621c47cf8b50a42314b429283090616169a438c2c7224614d4781887085770b1c15d8abd244e48cc9088b62a44f0b1c55e9227246714b429283090616168a913c2c7057614d42ed8b6322462bf4913815f05ce461c7cfc2f31f3d489e15d82c722462bf45b18535147e08944668f031f3d484689189d2a35f1f443e9814ea2a72884563822115853ece0fb81d2955f2aac5578221143d3a5e1bb86d290eb01ec03c86d290e346bc4bb42c78576232c16386d70eea1cdc74b42c7957a0b1c7d982bb0b9e176c260887110ea461c57e8ae715ca2b0c871812501920adc7ad81f706ae141a890cb2715ee088451c50e383ce07ac5724e8982de102a422cb4115fa0a1c5b146cb83d6032413144ef8982130c21a835089db211487142bb94061b2c15d8abd058f173c2ed826b04d23cac15b42bb8d9628542748abd0a5a14942d282bb06e6173c2ed8efb25e2114215dcabd09d2149429685a505760a5c2618e8900820db419c839f07461304505886910da13bc27682c708e205444f842c7967a28e45d18b270252031c1634e899d123ece2e785db22a53a262e385d908161044465816f1d111b2e50a86cb140613a42928abd0a5a168c26282c9061606ac4658e8985e63eca365c2c1142a) (ReplayFast.packedGroup 6 0x88457f4ba5a3b63c4a5d1c78d00822aa41b884c3067217642e3840f01f6445429285330766141456d80a3166e3efc1c784c122322a743b88ba315ea08848ee80a48a0b2cdc26081db21c607940ef850515ce493c5714ba3974608842578af6974744743b5835b21ed2b6e76180a29553028c3c680410b9e17642ed85c717460db452a840f01f603e4554804f1efa417c56d80bd019203140418a19144e27ac0ff82b695b71e340208ba314aa17642e3836d081e03ec07c8aa920be0a5c26184c5009e00bc0428339071e028c2608adb00be049c5a38a3722460ab477480a115ea2c44822866d032a48da56dc78d00822e8c52a85d90b8e103c07d80f91552417c7be80a3174a130c262878d0082013c017808506da0ce41c78a55014613047e480cf1dd2020c5d381db030a43b47738adb20ee012c5c690f7895e2e3a876c5cf0bb60adc8918adb170241de32e8f85014228dc2568a3aa0bf013c8a881131f9206148e24f7d8f1a2e8c2ec85c7081e03e40208aa9009e295405691511f912aa65d184c51efa06b405184c10f1a0db488c8771174e2a7488e8a551d861e3452a8adb01460304261836d06720e3c04391b30cda19a43308675155208ac0574f7d974617642e3840f01f203ec7be4ba5812e2e927bec0a30f1a29541b684c122321dc45d38ec3174a028c062803309821e341b691190ee244742618339071e295402084c5009a033c0178083010a076c7be4fbf819203145134f7d953a19747c280a11d8728dc2578a38974f2e9c5c6836317252a76093811915392e9652d84af14b92e8e88b80a29703012c0248b0c95a32b445c74b7d898a06aa5a3c1271677049459d4adb806e00cc5114aa983b63cac7d848b183b20812427c29b228d112e2cc83d281472b7c5a3878d0bb2171c52480a308962b548868b81081d1c5e260884e88972b5426180a308022b5c1b88339071e130452a85991dd23b0c59b8a210a0a2b4c5648ac716fa076c025835b0252112a051cad50146167c337c36d019e0f4a051c36d14aa44349a48ac30bb2171c8a980a30cde103a051ca5514422b1c063934922a62b742608ee915a60d7402584c306da0ce41c7910d15b2033c56181e9008214cc2ec8401012e2b5c0518aa908d22b24098876b1d9a04749788a8b1162114c0c28ada8897031c3b540a389860db419c838f14aa28848868ad90bb213042e38ad7081e0d8c094809715520224051866d0e2e112c254841715b61dc4569841d030a2a2a337c40114d2130c19c838f144201045d186830cde02940638ac705164b945644ba394d201348dd8a8b1e3605d25c3c2031db52e062008f03222a43da5bec4c52226454a5a3c78d16fa2d1a5bfc2fd029d2df62608ee915a60eec56a8adb09860db419c838f14aa28848d9866d0d0244345be8a6902ea46ec0c08a8a96fb295451080bf00660db402084c508022b5c1ad8b7d151647940ed81ab15861b4c0f48adc96fb03e4056804f1e1a05247e44b7b828e453a5b5cee917152d1e5a3878c9697045c96f467b8d6619ea59bc4c1166d2d1e2618ad506da295419c8a21071e416a59bc59d1d0d2c8615690ec9617130c1b88aef89060ce2568cba3083a2a7a55ac5d90986171c7be8338952f15fc2824a7989823ba252ac4c306da473a527c2ff029d281e5d28a070832106c54c4a07971a108454e4909809e03a4527485ba0be027a277c36909dd1f4e8ec869c8f1b216c53c803d168e1f4c3c687b51212038c503816302da06147e44a078f1a281a484c78d15dd1ed62e785d9009e014c222478d8fa6105c5a384c1222210c45bd911d152e2424026805114aa2c2c568811901822c845c3835d09a2078c3c686550f6a1a1c55a80df02012c864848a3180d601b4369490992122b4244ec8971139242642d8a79007a03e478680850fa62d1c2188a9712122e0420b811902922ad406f905d02021a247c28b211462031423780a096431f4c5a38431152e242442d8a79007a03e47869057089a43fc5be4aef952e2424503c5d90b8e102a484c85b14f2058c55a8b2115a11f4e5a3885b14f200f429985d90a6a130426285c70fa6013c09580e30302044c0c28f0d156a281c5b5809d02da05ac5a582d112da102c0d6911115de2dec48482ad050e2cda484c5cf0bb6130458582b709a224223e9ca970f6a2dfc55a47b590b629e401e85cf0bb6039404b81491e1a29545b580511f7e41dc58587d305421ed280bc04d202d3f6608c80df22493f4e34391ae96ff2b445908b8110b629e42578b7d1dea2dfa590c11910b629e40b7816d169628c40628b211dc6450a7c6c59f21211afe11a86be9deb04cc8c44b8981c63c325c1c18508892de62cc8500968f2d1c5c08b8309562b425a3c85b14f20ff45c18b7f095a2b4204bc04d012d2cce26084c326652c86112822315de44fc5904a4f898a130c01d932493d707cc1228f2a917b0224063809e90b7216c59b84c5051606b4577485b89822df45278b2115a2047c42d869f117a2e1c7618b88917b293c59081ed15a2032408f88bd006a27ac3304a4fa2462bbc1478a4e917b012445e90ed16152af6299852502e20eb48394a4f86122d2a4f5c4c109860d5c4f58f03170e0d741a78b7a93d713044f54a0b817e4b9a4f5d17b227124268fe8b8691bf01240f1865c917b01240238b0b055a)))) (q (q (q (ReplayFast.packedGroup 6 0x2782312c011098e013401d808f1e1a036402c805d017a02ac1c79087066200421a0c0a3011e007401d8303154a2aa454184c520aa2bf4147910706122d8a09ec011007213040ca84c70ca204f44f0430386ea2cda00ec08f017a007405d4143863a0d0200ec4c501464154047804d00763c3406c85d90bb603f4078816d0c4a27ac02d822b003a1a3c0a186b3155a2aac35891b0803b036405189eb009a016405e911f01fe105c599801d05420a7c5b68b3522d607fc09889fd16e5007606c8b09161a0a6c8b58b03162207fc00e4143814608ac047816b009a00ec78680d913d6131482a805d00b6004434786890d661a5437783030d622c2458382d1028604fc2378ece8d63131482a803b00b602f4150829f15da2cd40ca81ff225a04c40dc808316ee0d9c2688b6c86071b9c35986b106062bb48d88b088d632c1c8d88aea8c4b028c4f5805900b602f457b8b13032a02ec1158b750542141635880fe8147032405e85d90bb618947df8b23009a023c01d8f0d014603f42828b2702ce05b407845059f7e1894026846d0076023c7868011064e17642e380f90825028e5488185165212b42558b25164e0dcc8ea40118f1a028c28280111f7e29543e3401181461c5c08f80110321237e0f681ef03d22d1c58c485389822de2008c69d0f1a004438b80a30cfe41ac1fc8401156a0e3c42991bb11be295455b89091535237e3c6801107f2028c51c8a1f143a12ac0c08a3a90a73e1433f8f3501411f1e28280a301922c8a38bc78d09823ba43c68011080229ec53e878d0022100438b8a830f1a004420083f9156a2e9c1b7844b15091c5e3c680110802295450d80a307f2141453780c9156a0e3c1b780410f8e29c409a8b890e2e29b40678a45236608cc42986688f8f14143c68011080229bc0f68a55143600cc05183f9019229fc55a838f024a41ec33684ab2366466c5408a450306299a38bc35d0a0a1e34008840114de07b452a8a1b01460fe402580c9156a0e3c02081350e2e291402689fd03f629ac110876b02ea046478d8a648e2f1e34008840106de04d40208ecd14da134450d83f90a0a29bc55a838f0a5a14d426080ad236608cc128866d0f8e1abc04190a503f6065453545058a0a1e3400883f908022ad41c780a315de1c5c51c80c514f22e3c46f903b157529e653c878c91bf028c3c6801107f2141438b8a39018a0dbc2928401156a14cc1d98b37175e2bbc08f8035071e0d745858a5d236619b47c2868120f6237c8dd81ef16262a7c5908b3c96171e3400883f906de14942008ab50a6614141d98b370e2e2ebc51c8aef0146010402689eb1e362c4c87c8a9e8e2f1e34008836f0a4a0fe42008ab50a6614141d98b370146010426084ab1e3a013477489eb227e3ec438b81831e362ecc5c8835d26251c5e3c6801106de14941fc8401156a14cc28283b3166e3c744f5913f1f6213047748b8115de035438b80a3023e1e34008836f0a4a0fe42008ab50a6614141d98b371776290455f8b95018a2c2a78ecfef1e3a417a83bc0c5207741ac81d919aa0bf1e3400883f9080214140ba4fef814612ac292878d00220fe42008ab50a6614141d980d506de1c5c5db4f1d95de1e34008836f0a4a0fe42008ab50a6614141d98b3701aa028c020911103023c7450c8a5f14ae291c1ae909b03de078c528918d14993c76577878d00220dbc29283f908022ad4299850507662cdc06a838f0146030478e91b30cda1a041e991bb0b3e2a9a78ed11d147e28cc50e835d228e2d2c14b81e3159e2892577c5250f1a00441fc8401156a14cc28283b301aa0dbc54287178b3e0f4a282c78d0022100452a8a7d01461e3452a8aef229a047c2828165098a415400883f906de2e645798a59156e12ac0228b9b173e444438b8b8b173a07a4585c35d1d852bbe3c6801125ca131482a8a5515e60a2c59c4505898a41543c68a550a0a2bcc1478b508a0b1e34008840114aa29f2008c5050f1a2c2c008878d0a0a44342628aef03da07a4579905516453c4e2628b0120aa3ec25a3d12315c92bbe3c68505221a2e72008c78d0a0a44345cb8b470f1a141488680a3173e0044064830f164500460518b470f1a1414886930f15de3df40938f13006a1974032867f0e023c747618ab70022059c51a4011971647bc84d801115360d14850930a9e271e34282910d1e253e968db865c9efb2e04590911c9e3b028c093878d221a2e2c0258419083a2e6c54d8181156e3b0c789c40514f92bbe3c68aef0a092d1e3c68505221a2ce4282878d080a2d1c8868a7d146a05c41448b509d8703743314b6b809629ea577c4c306ca2bba5a3c0a30f1a14148868b9d1d8629f489780c500662d1c9878b3903de2dac7898b8b0096197433f91bb03022a6a789c0a30f1a13043b8843d21362a6a5b5c0a30f1a141488680c509822adc5b580dd0096198a761c78d080a14125d3c3c91f492e960f681e503d62bf48918b409747080c78e4b898a5a14d426084c503ea074c76680d51fdd2b6e0f781e91672448c5794aa9809e2e22282c0a30f1a141452a91168a0b2aa4261878d06e20ce405185330a4a0ecc59b8505164a12bc593450595b6028c554878d06e2149426183390a660ecc59b8fbf0bb244542e3840f01f20e3c07d8041098a14145d1804f005e021405086710d8e44547898ba50b32) (ReplayFast.packedGroup 6 0x49464043c58aa24a4a1d0c087017e216c9734349a1e23d3a174c4b90e8e1adc7e142e780a2013429d852f04ad06a6024804519d6331c60a81a905ce0d245e883c50aae3b9c1748cbd19f611a466682210f46131c67783a119cd11a6066925e878b33bc0248cc703520f147738cbd06922f4467583670b2e16448e68ccd19f6339c11084c70f450f160228c1519d633bc0678ede85d307dc1b5916685cf0b9c1a48bd085cf0ba40228c150092331c12282e719990d260228c15069206a2174c049198e0ba40e7922300961ec426b87a485d3012466382e91d8232f40228c15048a33340d487a904422f441a4d05319dd0ba60248cc7008a30541228ccd035233ac26e8cfb05d2155c7739073197a2f4411087a3098e339c1b291cc85d333ac0248cc7008a30541228ccd045606a429585230006015c5518aa119de033c1b383cf057a2f447738e9f197906a60228c150352033c67742e79dce088465e41a9808a30540248cc719d62a8c0d480bb004e009404c809b09be40bc1a741a9808a30540248cc719d62a8c5508249048a092c8ef8ce10a7a0dec8b2832103520b9c2d2836723f60d340e59079212a0ba43c9929d24250ba667582e90faa1e2c17e921306821f8a174c04500960f042b6870f0f0618bc2f787dc85cf33ac190837b00861e3c40582e705d23a0c8cf81cb212a1f64017885f05fa1fb41a0c159050240e2174c0450092012c1a49243108e217c2b483c485cf1e3c19091651f5a0d340e59079212a484c3ec885f05fa062c0ac87ec835333ac2bf8ec719dd040e067836722be0d3a07bc3f50806177a04bd13d1645003e0098ad50026003c04b80f702be061c262905500220c9c1818f210bb6057c29a816b05ce2b3429285c702da18ac26089eb0c4a4bc44b682ef13f103de007809700262b1c0618a4901f2007204bc00f00220c9c2ec85c7012e059c2094097801e004c2ec85db098a03c400e8a691492030c5639055158601640b8828f1599016600883270bb2171c209405580220c9c2ec85c70821007601d84c50986405a007c013003a031c56380a3012e0154599801300220c9c260830301ee003c14b8acf15162b5c56e92f115a610744e791232031003e00e80bf0026003c4f58a48801f028c181809700aa2ccc009805900ba016c00881a915ae2b149788ad3063a10741a281030dfe003c8b141a980262a2a07bc0a30606025c02a8b330026442456780f709824bc449c40f7a2122b3c58f40558b9e176402a8444812f025c051c01315a9025e1b9801d018e004c05e8ac707a6167c56f405586ce446200eca210027017405e8011018a0304051801d226e286418189eb147e28943128a33063a13440098a1d012e287c06f805501ee0d14348911e81ef18945198011064e14cc20e8a3706e60ff48ae4055803a03140098a1d00ba44dc0608a19014627ac5128303147e189451984d100aa004418e804d017a286c07b841d146e0dcc7c4913f145204f61458a22812f00443128a33063a025c0c18a1b1476108407bd0650e95004e062801d014644dc1818a3f018228644f58a250c4a28cc2688055009a3c6c00940558022130401f883b098e288a009c013007a2aa400e80c50146030450c89eb144a44dc1818a3f0c4a28cc2688011227e288c26385cf0a5a14d42ed84c1145e3ccc4b681850172191452789028027031400e8a1f0146030450c89eb144a44dc1818a3f0c4a28cc268804d0022173c29685350bb6130489f8a23098e004c41d8f0d145e3ccc4b68185021a19145bf89348027007406280a3018228644f58a25144606540089137060628fc50d80dd0c4a28cc268831d00aa017401c80850026194c3808699030a45cc1a28141092e28ea00ec0a300220c9c2629055003a453455e8af3009a023c5a8813d035203da09ec4c520aa2bcc87a82e881ef00740518011098a4154579813d098e2e74100914d009a00ec0478f0d017a17642ed80f101ee05b40418377222d06a65a8803b068104f626280a320aa0074579914d13d62c3c026803b011e3c3406c8011064e2af45a885350bb62dbc792813d0d4a06a454d834195520ba61478a7c83530164150909e827b065402d80bd0b8e06a417982ed0156121c4b4401d898a028c82a80c100220c0c00e8a5f1496131c3128a57027a0d040288acf052e11a417489b3067e04444e8446994b6295c0088a470de6291487a81868683030400e862514ae0044051830314be131482a8a4b098e293426882e9898227da09ec0c1003a189452b801101460c0c52f84c520aa292c263803b017a13041b982e9148e04f452684d1107a3e248848a51053e24d2174c3730022030400e862514ae0c74051830314be131482a8a4b098e00ec02e80bd009e04bc04181f3149a13440a786f5065d053e02e805b0e4a13ea09ec051159e3e24884401d803a013401d808f028e3c3200ec04d0076023c78680a313d60c0c262905500aa02f42ed84c1003a02ec11582e90682189409e814f15c62aac5788aed09a225b457f82d1061a2baa09ec0d9002214cc2ec85db09822a240788a8d151e2a649a1816d032a0c74852896d08d204f435646258982130c8e1414f80220d04263808f017a02ec051804d00763c344f585cf0bb2176c26085c7155206140879239202a2ccc0a78625150229b453d89a109a2)) (q (ReplayFast.packedGroup 6 0xba44bf87c914be151c45347c985de1f2252fcf5912aa09d416d8f770ef242cc3e4d2ed13890ba611587c91eb22554107860706fe1514453825b05da0ba44da4a5b9e0a42ca04ac0950155071e0e384ff1eb9295e246848f1376123424789a7102e23c452ac1111d0a073c2bd9037069609f405c926c94a31ce433d81b6949f181c96e4a478bca291a526c5e51f350f3e1b683ce949703441374a47806e00d417792748f1700dc02490fd0f1528e606f813e946703247ec48bd818e077c7ce88bc802b00545bd4a2f802a2aa24fec01513f9054600a815088ff005423f4a25802a400250fc0151fc509f600a827c87db00541f64a1d802a484a50cc015242927e600a8f5293d700547c44409802a10224f0c0151fe1273e00a8eb8934300547fc4935802a3f3a484c0151d19240e00a8fca90e700547e4486b802a3e0a1c1c01507050f9e00a83e690c700547864763802a1d8a42fc0151d99216e00a8ec4805f00540174083802a020a423cbe91bbe0e4c6ec48418446087c5f1483b97e208846c64837a62a0c0417f891a905f176495480109043178c74948158c1a496a1f7c14b07dd203612a916e90174c5c95c47fb8afa15e40e947f5802a0dcc7bc47ef891643623f6c0cd07c510962b484248f5f15443d747a785421e9a3f4c6031e511c9e24787268fb71794948432980960ca23ecc04f09d9099e133922c8dbf15bc36f475989421d62151c2fb0545050e1ac814280570da40154469848a11a23e8c1dd23611ce6060873889c315cc27047c98ac24c0a0d4c04703511476303851c8f8b181490f47c18c0e48d23dcc3751ebd1ede01c917c868f078c1a345ab891e16aa3d9c6571d4609d4859851305a91ebe10582f11f6a18623d3c23103be42223d0c01504fa3cc23cdc0151dd63d1a337c3b50cde0eca3bdc4ff0ef51e6611188bc86530d74194479586de41ba3c8c0331f491e2e0f2823123611e2618e8359065d1cee0fa819f05063d940e84731806602fc32a46f3818a2ff2352c60102221112269c4d30e760efa2f0c2b520420ae2266c5eb13d112061b98f8c88ef03148cd4391846a08cc6da43518a8e082412d822685230bb41058275034e179c2a687750ee61db439b86b90d923ad474d822726320a4414a82db06c207ac0908ec2865300dc81e42c3823a0402114cc1f1a4a08cc696407382c2061a038c015009e3e8a015c43521de00ac1a8406f8536452201fc033018a460200ac0150426120423b88630f92210490387a68033174c7f0401785f6480a00ac01705ea21041948019007e005c17580150fea1ebc03786f3106d01be1078481002a21cc2a48481002a21cc40a86d726821dd201fc01508ee1f4492e87b2803311dc3e482730bce005c17584810f22218c3f78549041e3edc17d93310f4e1b6c36c806f034e1cdc35c86c9099a0a54812822926320d8409082c30ce6198a00bc03f0902005423b8071002e0064039886b0f4e218c324925d05e6074416687db1082069c6b9923102250ca635291b8847b373c5f582251af905ee107823c82af179c80e406f90821fbc39887a6808306d4997403b8a9a0ba200ac7a70fda010400a825b042500563d38041108201bc23b807304de00fc0d380151aee0bb401d87ee802b0be400a40419d3a005600a8862807b0bbc018403b807a00ec0a5817280630bfc3ec40158bca010423b8031002a055c3e08f230f71055e01e803b08f6055c17a817a802b1794018804106521e8400a877f0cae1e2a00ac5e11e5e00543cc432990820bcc104856f008218146bf8f290eea1cdc19483911d350ca66bf87750d720104104854f034e08a2018c0410a9e00c43c4879b06521fa23c4c2ef1ed10ca625c856f0a9e181410486d70eea1cdc35c874505e6069c74d8391045100c6020854f08ee00c43c487950f8a1edc17986d7034e082c3c782750eea1dcc39b86b90d923a6c814931905220a5419481ef1f751fb623b87c88fc717b424990da8fb3083c99e45b385e216ca020c0410ff51f562f684930c5d1f1e13986b08f4b3d443d1cef9251d1e7e1dd905a8f3b044415a47938f061cd4963478f8bde3fd22c1c5610b051e360238b4a8f17178c7d345e18f3e3c243ce44cb834e132a23bc5e108ee210424088630ff61e2c417878d092a20323c6c4751ff61ddc32c878e8f173c8c40644d78b6e3d42240c5e90f1511de02085e080eb12542b690da8083120443188410a9201bc01d804100ea2034793882f08ee135a2f0c5e110d51206038803d008201d42f48481081a42dc209478b80e200f402080750f1a0f843c5478d807a01043c646f380e200f4020807508f60514379478f807a010425884490f251ac625c8f988d4b01c401e804100ea170c35245e180e200f402080750d62218c3c785e107c21144206846d1042203441792e10e461ddc7fd88408bc31784038803d008201d4208924308a117863c786b110c6170c2f09243202a1224410880d108220bc2a490d88f1f00f4020878f0f2711ec206478f80e201d492c84508f1b1214209478b88a21214206471787b24302379c45108191b9e2a1861c8d6301c401e804100ea17a43238ebb0d4b17442fc845108211a662a78fd48d2334641478d388d1f177420946538b861744209459183d20d8484d44df9a3e359c2638d5c89af0e148ae83ae892f) (ReplayFast.packedGroup 6 0x307405f8bd697832f045ed80bf18412f0606280c1178130e61f3841301e216c2618d1471b8e0a6c6e84c139862304c0378c3898af049408c8c56999b377c2558de0998f01340658082997b40548994c9b81823122616d04718591ebe2a185850eaa3a8c32b8d7f11761ebc4b34bbf818a03045df4c9986ee1142649c5270a6e0eca643cd7f0bc64132640c04d016e020a091c11f024531760618c2095031e346578cab023e2a02284c5091186020a62dc3a3218530d62ad8094982b014c1b2808297df2f3c1118cd8864710b41914b7b98b23244023811916f52f965e58c59192200cc023811923552f8673584ab1cdd0ca61948c9697a3047c8c84bbd825a0ab40894ba7917613ac45f40a5844202923d3c1190f4d2e460648c5d18ea324c64c811903ca1eda4d0c22113412e2606180c717792dfe1ae878c86473fb41a6832308252dee01c91aa8247048c08b8cb096f304640938c5a96ef32a45a38cfc96eb0d843c64b7381d2044a04fc4830795000e7c28003013d2dbe64d84ab19392db611a92d29697036c8334b4788a2105c8304b3786d210d459ac12f08a12cce01c8fde9653107440e4b25891e12544d543b18a4a14cc1d84b2196422c940f681df1b592c965908da503c63722590c1e103de07ac6d34b1f83c607bc6924b119a5607846a14b0d857a02aa585d07f0f112c260c08440960f09140e8c1f303a12bf6806802e95e317f4222450584661412577c1210cc520ee7278bfd072639b211ec23d17ca20ea2d8c335005d15c62a882090c060e042b88aef0e8a1c843ba8eb30b62404a577c5bb0b5e3bba576c10b026d2b8e2b1838108e20efc7b3928e95a71d5c9674acf818230d23e2c4950ada153c178820b0ece18742da87c50ee92b160269073011e0e0c192802e8b67082c2d94abd9d6a3a4413b82fd21910a463ba8737052240a255ac15320192ab62a8933e95570f8422684109553181c1bf85850eaa3c7c9658e9493fb01344fe4aa3833206aa550c123024e04a46314a9b81a60db48ce444b86ea112a54cc38f20ed2a461228fcc8ccf180c3334a8d80fa4a2a4f9c02513e52a260cf81d49507308469482331a5d2a066658ce919ca3164064804b06b23b0a53fcd990516381a53dce3d1b1e131c71c48a994f6123c24988a894f722e424588ae94f337ec6c7828b191529b6253818a94d3096c0bd4a6792ba122c4b24a65819a020a52fcbcb018a31a252bc0cd062d29360278051056927ce011828293bf01440fb8082939b04442f04989833606b2420c841131126fe2b285630abe23aa4d3c2251343131c45d499f80f6020413749899b0e08845f74983895a399a4a5c039006e00cc5f0492f9dce06bc132824e9247269c4cf491f9ab6131c6a7427384e6247a30ac5110b62185422b48298bca0bbc9864785a266061a3b7c14d232d1c7e25190848d6312cc3b7861c8817177c205832700211706275902882b30a040ac82e28a2b15ac929450f990e0a2c6c5445d890a1172264c3e3015511760a58eac87af0aec85c84c885d324bc3c2851508f612146a083d7090611b438f82e9131225942a785e505de09d430f87730d62279a174c9230e3e24bc22e87850a2a11ec2428d4107ae120c23685e51052252c17482750a1e14442e049238e3e24bc22e87850a2a0f5c241847b08da260c4c489231296122c13b85e505de147430d49838e3e24bc22e851508f617944c18ef112c9260e23d851508ba1c7c2f2854f0f0a12146a083d708da09d4177861f0ee61db43588f411f5e279a38fc45d090a145423d89f3090626747d7871f125e25dc3c28d4107ae09d43588a04925f17747f048299f5e1c8c3bb8a4c88bb1e1428a847b090a35041f083d7090611b44c189cd13be20a42a789bf125e1794174895d1342117439187771f3511761bf845d02723c42174c5e504ea0bbc30f87730a3a1d8425d82e8937f11ec28a83e1139a120c4c1848513be1e1423689be938b0d7c19749bf87c20f5c4d382730bca14747cd47858a2a0f84241848508f61e144c189cd13be3dac3c283e10a2a11ec4d389cc8f0b1454241848508f627c44cd8a1509163daa28ac78508f612146a083e10bba0f5c241846d0bca27144df89c9130e124c7d387730eda3a4431785150ade1d8447e8275203625823d1c7a325f127162d685ed139226fe2478ff721be3dac4c04785890a120c3c28998937709d4358478588f612141eb87850e464a544f7478587c212143c289db090a3c244e0497f82320642410d2ad081d097e0628fd8801708c406281df2196097c00586c30d5e06da3d3c7a722ed1d2625d833f0e911ece17787b28a33146428a92708c6b123c17b86330c6a1c8c819450583be422433c80af0012002c28247c985fe40fa05ac0b5030d0bde247878526220bdc109462986ce472a2ffc42d094d0bde17b848f0f0a17fc31a856d138117fe24787850eee11c42ff42f78c96123c3c286dd0f92155431482eb20963cf417b89508f931214247878508da1ddc2ffcf3d0c6618d42d6850d0c2e2702270c96720522242174c48905d2425424689b685d3123424789bb14ae12342478489134e3d644aa820f0222205c2ff822b250209d491482e9137e15cc27081c710d6020c0c780cf136a1f244e2847105de4c8c41047c98aaa192c2d342e982223d644aa9229041e))) (q (q (ReplayFast.packedGroup 6 0x32ca3f0d14719b60a3c65f469189e62dec279878d09cf1f841478cd8885b15fc6d2805b061e18f4995860d085a07d42ad84e7094a0952273d07301560254049846784a63caa216c05b0616369431d80ef1a82057c0b389090d1e0afc95141b7826a3f7464c842d09cd016e6d2805b030606dc08a807d00fe3694077805b0c7a119a284c67f127a327a233c165062203442bf83d308cd13c627a84f113ed119e0b2815f02ce15fc18880d104de28646c582571dce142c23385091849172664181e703de367a003c1910d3e3d6c0038045181514267738ace88cf3b9c34841b79b4a016c0c181b6837f315c23341b79b4a016c0b28311036e06fa233cf5b032231946b9869c837f15fc2528c5c836f15fc6d28bd900b6059418880d101de057c0b3863d2656099450c85091b1624bc691816502be31ba02dc7851b4a016c188817102d618f4077860d0afe06dc06581bf00fe01f408a83d3062241cc0b581710c7a15fc6c5824f1dce142c6618c3103221a7433f8989181906fe6d2805b062215fc30680ef0c7a05ac0b881b720e6032c347932b17b2362c12784670b9203c40df847f198e0d5c284831120e60e3c0b58a7b19d6032442281eb150106fe04081bf08a210b4562446780b6369431e80ef062205c42bf860d02d606dc8398bd91b16093c1c780cb011e0134347882f1872109c0df81cb08a2326423f835708ce13cc53d8ceb01922a065408b7a99d731a46ae8cff1abe2c7c8534a7b9a5e30c467044679bc6395464f8d131ace032468c804b163e3b0a0dbc68f049a43c412980510a6a14ec049821107ce03c40178325085a0954233809480b715fc0688ed11b4a4cac0778da708060fd409980f9030e44cc306863b003a177c068862d0afe08ac132824508fe14247f98ac5032636ac6698a7b09be0c1c6c286e50dc21abc34d819100b606dc6ba8ceb1b7936ae15a893719a7334c6fd8cdf053e36ca669cdab19a60a646624dab85360a846d54da7861a05dc2418d409b4b03bc0c5815f02ce194c80a9133031d1a3e2e5868e9957317c8a38caa9917322c8a38cde9b270fc41fd8d929b330fd42018d93a12a04d430682cd010211442fc8d9297372e642558b9a9b2745c465c834e9b1714ac98e4d85823204946694d838bf617826bbc1e71b3535ce33f893c9a8703c44314d2398ae2b3c612c1910d3a19fc49e8c0d98ca2dea567c0c1159e30941478c0c9973130c7dc4c6f9a7a31bc6344c5d933e2a342284bd986e6422a5bac5fb19791a460b2815f0d21262683591bb195524f68dd8bd884830904634484596ea31fa120cd3519a106860238cb881df1834193840107f20fcc1b783ff0022348c05480a71a8618ec31e85df2432068416f821b01de04d442f830f061609340c1817681df348c0538327002218346a1863d24320ffc1f9863b0bbe068420083f905be086c115898918ba0cd41d5839d074603bc1888165030e0134124802f01b2315c61881910d361a74355867f01ea31646398c7f108a31da077c60d0bbe0c34120893d01de05da194c32918e530c60648c791862332a616c0c91859350e1b783f31a8604d422384509a87348c1d5839d064e00441b783f30c1a15fc223845100fa063c054818b02ca0c44121826e98bb0dbc62e8d43026a353e25284509a87348c306832700220ffc1f98c5d0c76177c4c483a30802330a16fc2f505be05da630cc1316fd31761f984471a460dbc2008451026a01f40d783a31985304e62e8c2c8d231a44630467da37619f433f86870d3a06440608c129a470fcc6918255094a111a6a0d073030d111e2fc9095088d34e67e9911e98af047c62b4d2d82323e5c0c844479dd2111a695ccaf228e31a25bfcd5f195e31a45bf8d669a4b148c3224d2386de47b2198cee3236502961b084c70662029268ec0071a3a003268cc1ed03ca07ac68c8d849a0f021c77092d30d3a096c8874bd197a246ea5f4cd350afe2fa408d83cb1a792fa63c680470afe00341e58be798d20ff46b1400d807219843368393230600347ef4847808e332a3c8c125108e1e4401c80071fbe19b400680a117d11e465f387911a0d347633690a299f7346467d4d1b931206b426285de9a333b9c5904cfb83ce07bc6bd4cef843e22ea65dc8630bbd2dee5bd8c9e97db00e47ad4b759c02334c704836103da1e323f0ccbb1b362dd46c941e999a637d47048e011b022fb47028047023208941b081e9018a1f825f1ccd31c1238046c08bed1c0a342c023811906c207a406283930f2116466698c7f1c1238046c0859117d9198e0928cbb18e62f8c6c98d9b008e036c062836103de198a675c4c71b713346769878d195d24f630685df1e9214f40d0893c998731a469e828b1a3d32e60258049198532de63a8d4303d23462641cd8303d2383a63ac1e703de348a48fc91f1a392f6665c8cb7051e33425eacbd917a91a463488c6f85120a2c68d4c6598ca320c0f48c6e98cb079c0f78c7498c33194631828718c132e6144828b19710cc6198866c9307260c7384b0996121112198c6f10661125e55084968a130ddc284864c963f048408f811719592c4658f8b1099c331e46f18dd91b8e338466544f389ee13cc4fb4a65809a2992673d185015533966f183611bb133860f78b74908b06544224c1d9ce60d7472b4bd79a5e03145f44bbf977e) (ReplayFast.packedGroup 6 0x148c3478c71212a04bc228825506e60eb448482f5036205d416dccbd031906c612a890905d615fc62e898f025e11441b9813902fe2dcc0b282b701de06c416d858119860d3c4228b6f1422011408f869e85b71d5c3aa8ef71d46195c233859104ea0b6c107891284534cac2bf90950a02001c84a836f07f210040978229029605d40bb818d0a4209fc7a2830d1162331a114c57f000e4254193801107fe0dbc1f983f9080204bc027860d089228cc21a8437022220548df810f2486191465c828304e23494297819f067208a41888155046308c450c44479aca30841dd8d5e846308c4144828718e50f5e17782f3111508a61c7857f137e0bac18682051642020c05e80a902ea19bc09c884707ae015c3b884f10f22119c2f287730eee1b2432c82291eb6047c09282928453015c3b88c6d096e11c4114844718122f143cf8c66888f111c5ea4229845234ec60f83bb11cd111e090828b088e306c33691b29467001c513c36f166928666fa8c850516361a1ebca19144e15042f383d71411289e95f88ba9433150c86a8466908f1ebc50c8791a6022822331c483076a0eb405483d28cc3342c62f828b1a0116464b6895b1e2a25a2284c11f1d85119e2f292b88463360463f828f1be9015e0258049008a30a2003c0070462129402b434f97ee12ac5fc4323962234f46698d53195e34a4183811b21121b92118d095000e015c22685f922e20d3c01681ac80af015c04081ae83d3334c69541bf86ee3d5a02dc035007200cc5e4405788a201f40d7400b846231da003c57f00b6441402b805b000e06fc1fe830b02e6060c0df83f900b6015c09a89890c7618f4003830b07e20fec0f4830f01de002c6a741bf83d2001c02b830f01de016c31e863b037e0c8c0be8179094a0fd42018135131211440c1800b826a0204166857f20564914306800b0552177c29a8466801704d404082cd052e15fc8158329129606845bd84f31eb604646658bef179e337c0058cc486470c2c02b41e980ae04d4187805b131218ec003860d0afe07a41fe83fb07e20fe48158ad5248a2c742ef81f505522a220f4c057061e001c0df83af0afe40ac05241bf88022b3a077ca270cc1015e2bf80ef00ae3b4406a831080af03bc02d800700ae10041fe813302f20c8c0df89890afe139c92281e9065313c472a83591c9907a64a5832909e635dc0f443298f220ca20dfc00700b6015c20083fd01de05e4191813313123b646ae8d6317b634f46578a7b1a7a079c68f405781de016c003857f09ce05cc0be83f9064616443b8818300ae315c0df8be50a1106fe8c8893c80af015c03181be8b2315fc2738c691a7a31d4668432383062f02077c57f00b6441402d857f09ce03ba120cb1f18aa046c63140ef861a001c077824109060ff4191424181de001c4a5830d00b60ebc1208a271b0a16440998161131249145628663108e2f8c6898e3d19e20a6c519484789e23d6c3c8c04b008e33a2331ca27108e33943c88dc68b230c3400380ef075e0c8e1208a2706462a040f6859117ca0a2c3314323944e3382077c4011502016c003840106460c34077432387fe0dbc1fc840106452a0664f8a811c1103be6618d85144e03bc572cc791af20a2c6e344e786ee142c7f3807d1311016e003805b15ca0c2c1878b7f09060ff40b9814b07e20fec1fe857f212a3f743068d93052e17ec740852d0796177c1548b1d144e2dec27984e717c92c7668b8b1c96ff05f40bc814b07ea100c2bf90951fba18346cc82970bf63a04291852f0a5a0ed42ef83cb055202945bd8ccd10822e9a5bdce3d1bc62fec6de8841001502962bf83cb0cc234bc6b18d6717b6347c6ae839301492c763308cd118d12b9620083f9159f0c2c0be4ac58afe140468c84f31b92346467d469f888e1a7a53dc11b07263472513c0c917ad198653d8bd6888f13cc278866080b7001c2bf90950a02062c02d846d09060ff41fc8169062212042238a270b22327c540c28b1b35142662b8bc10322142434e4a27862242542bf818f08d2289a223cd531a7a32bc4278be680b715fc003805b260e062c1888161088e194c32285230a5e0ed41e544478afe016c1b983f3088e440250ccdc91af60a2c63d4771806a00dc0198bc684833b4c6978d5d17b632bc0638be880b7062c2bf90950a02001c50c831102c2016c3478653057240549268079017a075c1208b210b22198c5f0828b17c9016e2bf90950a020fcc1b784470ee2114408a8a81186206445f0805b19992a062bf85011a6a34bc5bf8a7b818e2f6a50cc57f212a1404003830d02fa10040c7846914322f84513c2b51b56334c2758938943342540c7857f0a0211a426f8daa908b310c2558c44905f3c848a988ba885b00445138b1d1656269c57243299b0a3d6a077c19100b71a840f683290d3a19fc34f8035237641ec67440079b4a18ec02d8135000e07ec16690fb1dce0afa003cda500b604d44c4857f17b20c2c187863b01de1834216838f090602a4053902b108a01440fa885f059a0d5c154800708060fd407c8cba800f0a5c003882f0fc22e4463d400782ee0a5c0c1924509e631c46308c2d09ce316408c800689cf451c27348458afe016c2168da501de120c5ec8d8b061e18f431d824f226621140af818693130da47af4845826a1a3c15f82cd0102353a417cc69228e)) (q (ReplayFast.packedGroup 6 0x408c6c140d980ae001c2bf880d173e183418b809390aa061a02bc25701260fe42bf880d000e18b40b880d900ae06147bf9157061209040f48c5d0456334c6458cab060e1b9437086810d3641ac52f819081b33dfc8494057978245d4003857f06123dfc0c3819b18ba081475d90230652469401480d903aa015c6b48a8109e64b646504257812615fc406817101de001c68a84df1ad1024e2bf800709e245d40ba922120e631740128093204615f412b8f7f03a91416329863e89e313c42e185d11042001c2288135062d13c6003857f1d760f2c0ba91331a2a35a461684df8b02328225bc1eb1eb5118e7798df2888f33cc6508c1d0f190ec62f18fea83b307641fd83f107f20ec42ef41d980b2076219cc11b0671024604880aa870f0e1c04e40eb81d640b408943b58a4a14cc1d643918a4a14cc1da438d870616c402d4369a1d6056457e434f8bb617646a1434781c64a6219cc29f0a090b6e0978b72832f065c3fd425184022992120cc57048108161b4835283b341d41d741b784f61e6a0d8c20b2251066625c84bb13f503a6102824f016706640d640a5857209f419a868e812f15f4128400b91920bbc44840078afe001c005830f2142029431d863d036e0c2c097843108a2020416682ab052e0dbc1b9835703022cdc850860d030a015c04b885522462b547d88af316462adc58781b114b1025e0bb83fb07e2177c891913515aa3ec404b8f5b023e29f2052c00b0afe029484a8fdc814b002c003812f061e18340ec830b014a063405992a3059a0204228843724860fbc3228cbd017614b40b989f301ed02ce30682ab0bf63a045ba852d01ee05ca052d32b029a05fc0a490e1025e03a48509225166e013c2bf82db25460b345b991a50102076c83e84170c8a0ca4291852f0cc6016c055819301660ff405283391c9a311c7378e551cd62fec1dd91d686731e444228ccd069e21041d08897072102ce0598d9b1c4a0a3c64f40b381de252c02b80b31eb6047c6398c851922269c5e542db809e0aac74085310a5e068c02d41d98016001c8509225166e04bc187860d0afe0c9c20083f907e60dbc1ff801108a241b440a8417021e0c2c166907d02ee0fbc0ed817f0506064c0ec805709e202cc6168b6f04a700d4114c11f1eb502ce6948a831abe111c1a3405b805e0f9c192400b800e016c218819b00b6001c0978431193202cc188845106e60d5c4c49245265618ec513860d030a128c005840307ea0ff407c816b0fb22b142ef929912962f041d782970562015c0528f5b024a0e3470281bf833e1e42005c05b0946001c0c2812f08623264059831105d611441b98989248a4cac0c0863b0c7a289c244860d0892002c2418d8b04a64914540879108ce1ddc32c84b108e222d44f1920711f9002e188812f08a20dcc0408255193215fc0df83fb07e205c400582291fb6479a114c04f021a0ac443985de837f016461a81748167001c097805b08620c3422883732656060431d863d144e18342bf818501660ff407c8179253206fc6c5929b133e28bc12b82b101ed06fe218812f08a20dcc12a81bf056203dc59c8af3050e2d420dfc57f056e176c61a419f88e211d44c340b380b6001c0978431061a11441b9823080b7001c0cf819b07c210dc02d84030c1a346a02dc229000e067c0cd8437202a113459b857f212a19140df8ee70a4614bc33181ad035e0f2c012807903b607e419480ab01762f0402d805701663d6c08f812518fd02ce2bf83cb016508a6003819f033610dc1f0860d07fe346a0cdc12f08a2020477381ab0052066c08985fb056d02ce02b8c691ace2a0c69e8d5f1842111c6098d29006a04841ae84d1016506c60ca823314a1067e2bf90950a0208a4003857f0362100c1fa83fd166e118c22684370c8a148c297866307964cac0cf81d99cde39ac2558d66833f4254322857d0c1a14b42ef819f04e2157407981d902be0b6a0ecd0950f2213cc2bf83cb065246fc0888339069e076418683ef096d07660ec8310896f03144a58259061a05e409c817f0f5e015c7ad81251b02269c70043399a5234f46a984df053224da0ecc2eb0671067e158819f03b1118e0038b37036203e41fe83f5080603cc1149095025e013c306845102263bd41ab82970bf63a047b6852f0a5a0eb419284630bbe09f413882b1029206345ba817905d64cac1868ac501de029419c838d9c1238f46cd8dbd1bc604943c543398f2233341a785e508ce1dcc3648295044222ec44b84c71c9506c62bf81b109060f2c19c400b998608c45408171061a13cc0778ae5096e198453c858100150ce60d8857f090a001c241847b212a04bc30683390b9e18e42fc85fb234a09545b98023071a063405d822b0ab602541218ac5096f03bc6618ae50cc216046398c7f17960884362433983620fec30680070c8a14b407583f10bbe08a459b852f064a121480a847b212a04bc2248339046212dc1948171061a0bd40778cc315ca31c40888283033e19842c08c7318fe325c63b8bcb0442049402588bc8b03283c290cee520d512de0b4823086734254027811304fa05240c6808f02e60bac1868a8108da1e4457284670eee196425888e504b62e9a0d8c2290ca619142978523000e15fc0d8844d0cc615fc1e58cc316de29fc2558d97051638120d8d32b0ca619142be855d0a5e) (ReplayFast.packedGroup 6 0x169a15ac9171f2a25da0cdcf7f03360ad40f983168f93162c90b479b80220e4c51a479181a62c323c6c94508ea258a3b3c5510ecd1e2e1bb83730b491d9e105865a8e370dcc8e546e786ee0dcc2d4419786de065a358c01106c20d645c946398222070e0e182b48c370b2418b46159eee4702282ce5d1cfe3702213c54f08ea1ac21e8c61d0c2a186a1d9c47105050e9684085a485070f4430d876d1e823a443a84241892a1d9a0dfcea50f9106862a488ba82eb15b42a9820b217a409c7bb85b51f8d04f6514813d1435035e919883c80e7035c039830d0afe0c2489f85330a4a130417c9277168605840b7816b232e2ec498383b3037d01ce06b878b06120c3417a81a10afe11a452b804d00e610c415a844d089e24d453280bb020227cc2018ba1084d01ce06b878b06120c3403982f5034241cc52b804d253a11341f0844f126a02ec96a8025029210dc088828302ea05bc3d7417582ea0e9431c41a18f16035c18683090f3e05a40b087af08621982039c44d01ae1e2c184830d00e601342278483126a29948998505020307e43c64073834210c41c780d7061a0c243c5841700e6061c1208165178204040c88d688cd7150c78386e68c83150c38d41a18342063a1cec5f90c8106863c580d7061a10d40c6816502d20e3c1ce8d690cd612ac0d0478b8afe4c1c06b46918c8a1932331ceab14150e965218ac115c22a1c062858082031a6c34e86871f0a0e948d98101182d0e965e6874b17a50e6637c8344857f15fc83e40d781ae0afc1b9857f07960e941cc839f0cc50afe06b81710d22035c1fe8ca102d20afa080c69b0d3a1a1c7c2906302011cee08c873181be34e2340cf8508ed19f606f911e8ca7158440544258c0e109224bc11f092d17f6303923e8abb1524643427384ea09ca073c0e70e75156e2a192ce89a7011439840998132194a217c11f16f10fa60ee91e082bb128c0ae4307949a1e6a0f4c565201507562b484d281df17f450f40d78f16035c0b0816b06160be420081d510760ebc0778d691a2a39b45fe8e4f0ab607a404480610cd219cc349814108e226620eac3070f3d035e3c580d706160c1c22681351cda35a40ea867c860f15fc34f41d589121fea0e6c60122e1035e226878b026a0c2c0e683070f3e3e84421816501ae217c6f281d51ad2328460e8dbf006a047c0ef8f5a83ab15fc81541cd8d0215fc3c5830b05d605d40a58149028e48c4815857f101a07542178fa1039a45c408892a31da107362bf83e9089a04d421883d307962ddc03392a3071a139c870802d03921e840e6879108e2157427589e887d312841f4480d8c460f2a340c1650f3d07560ea8e47180a32946b78def189e047c34043e987d20f2a3fdcca11ce22d1c2188cf28fc3012c0228c3e8fb344cc3cf47af9cda39c42558d688f3f061c218818c849f48b44ef824e8f1b32846ce828b1c1519be653866f1c211e2e34883168d3f033c76846918afe001c348442f885e10dc0c7469185f21932347c69b141d1a060438b6c8cfb12ac738466f85163682335cc5120b6301a0d0c1a1189d19866508e3f1c16213c679465384923b5231fc8370c7e25d417d89408c7f20dc48a463d938e124c803463b8a4614ac12745b19dce3fcc15b427d84fa48f22aec8fb13ca257c01889e689e700d47dd44e78a82151c45d4447a27626321cec9bd1ce10ca60648580857f35a407785811a29015e00380572316190c15f82db249a063c03c863a857f001c02b918b0c86062c0c6812f0226008c12a80ba84af0e7c0be41d5873a2efa0cbc373075d015e02b81d5000e065c2fd813322ea0b341894057832e015c0b0857f000e09548ba8ebb04de0c520eac05702c2065e02b8183032e15fc273419780ae07540b3800700ae3dfc10291750afe44140ea818102ca095c329868f065218fc2ae91a7052e0afc0cb8d6919361a443f08ca884af24441b7825683ab015c0c1857f09ce16c4241857f220616c41d7836f08a204d419a800700ae06047bf92ff088d074e0ea902303a5111e5e0863d09e6111a31ece4919fa32a44278e128c77469c52b463987f6177a2d8c57f000e015c8ba82550b6205a41898315234e408c13745b18afe015c4068183030205f40038bc11ad22ff46508cf31892047c683867d061237922c8c0c1188515f606080c5178515760b283128ab703bc6b48d1517fa0644335847689bf137c6f9450588020eba278c2ef08e2223a1cec0c91711015e02b84830afe44148ba8007073a100490b83af206205ac1d5d1a706250e76241860d00b213c41b7845102ea04bc09a839d0756061c8998243062d13c690b850489bf36a42688ddc864710040b583ae860f30b4609425f85420a7c6ff409399c6332414c8cd680af015c003809307fa0fec1f891750c1a05cc1898135059a408c81891330a5a41b40c34257862a0c4c06889ea812745d402b8177026605e4003860d06260b348119031226614b404941a1a0b6301206cc46f116d015e02b80d9026615fc40680070c5a09548ba8451193226241ab8fe9061205ac07c826f04563aec81191a5030e455c0d0832319a636145fe8033018a095c7ad8d0503c6344a12bc033018a097c7ad8cf103c633120f4cbfd107611da06cc0070afe203402b81331a2a45d40b58d6901de03640c28317059a0a5c7ec8cf28337))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc7c58cee9493004401c8a48951f087c1118a2294e300441ac8b8a89db0dcc00883270a66457438d806709d928860098a43144129267ad811f024a29c2516c011064e2922284cadf150a142455f4a2197da00424bbc013156e2bcc044822512ed0b1e5618f21058e22ea4c1c983002126860088a2d15d626845b140c780262b1c0638a209517450455b43a387460042543ca8721c60794573411d953a0472094c12916762b5a544c01106be2e5a4c1cac3159a28844d38adc91bb3e444c188dc825304a40938ac8950f438c58c411d95ae04745454a838092011c5474a8180da019c1ea4a7b89a22072524d211165a22ea2d1c52d0a4a29ea2c4c52d0a4a16242d14a4394862b2408d8a8a948704640928a928b271afc52445899e06169a14dc5890b25024e049829b148529fe21f834694f710c453d440f87ce103a53dc78b1669097e6db825f19c529e603f8081059929a61d390fe928b141c2d443a386b20d7c5c6433587460cd44a28d3e94cf45d48d345798b8615e20adc36902b600ba52fc1e703de368a52bc03500723252521c2a11b5d11061f0836706da11042e18aaa946722d412d88fc94532214448887b02f622fa513cd911ba608845fa4a1f93e212344e14a1ba19a3c2c3fd927d254d286601c80371b2927d626e8fb2826f113c09b44978bde125a222c3e10889272e30085e0912f04c4994442f9c3e272c7114123885e048a24bc5eb127110ce5c18440885310cc21441238246225c08e8c548243125c550812093e7011c66043a3824e0e8a090cd3f0242049463549e5808e011460849d9891a2b8a4e5c4ad1a89247e6ad891f1aa2349c26889f4929b0a0c4a645119dee144456949198416182491548d992da246446c49c7815a348230ac2ff0c2a4b324dec9731192084c489893f14d228224ddc3d9091614723e3c5f50f8d263e8209035113526262f28a14923341e448c49839f260ad24afc18f16e606322bcc5d108210e2e09680ec871317b44ac41e98db615e40f442e787160e24173802e83ab0cfc0ea494b84d23d3c74281cf0c520932205c5cf0815252632b88ad9afe18642a888ba8ccf179433343ad88f20eb2452c133131122761ec90be8e9b428412641bf85fe06fc3a6450f8a1e37da19cc0c3067111e6294852f0b410e1623c8384912f10bc0918c6a8817171c2ed85d9081501de03f8076879f167c1e7488d8bc2075a444c9831ad121ce044808b17850e1e10a8386906f42a4172821907190e962ab83a4902b38f46c78e1517e6269c71c417d8b1e05f2068c0d101291f4e253818c8f1b0f9c801802e8cb722f4188463d951a0c422ebc3110b2a0c4a2aac5e504ea196a03bc07707a501ee4c788150aaa01ea278c63d034e22a21d1c11d025232b219ac1250232335203dc98f1016205444b898f1016205419a807b02ee05e41a3812b031a0c44164864d079241ca19ac07b131e062a15cc5cd0bae0ae20bec597106d054e3c680d881cb167c0aa407b80f622341c7898f1016203440a80e502a60cd46b68e75024e05f40af894902fe3b843e98c4c82fb05f4054894b0c990cd64e588a902960bc40d4c95714cd054e40a880b0352057c4a48153101a0e3c4e38223124635b473a8127137906a640a880b02fa02a41d188731246112c6518e51035239d467b835f1376451c187928681cb22740be898f102a2034405888d00f6248c44480e50446257c0a9c59f0c99039649180e50272054c7cf84f1116e22b445283d9070243720a9c15321d60e0c017833522b619324afcde9095e34ca4a5d0e7078e04b445e8b72913b263c446881502be4bea446c14b131e20544a5889d12922034405807b12be05fc3148873111a088c8a589c79bda379c2568d30911b22a46b68e7519ee396c062841d115e223417e8d2c92bf263c40a894b113a2524406880b00f6271c111895f112f0c3c44b495f92be37b24e3c8a91ada39d462680c5024e021c4bbd12b032125266018bff095a2f7244ec98f101a01ec06c814b0f1922265ef84af18011e3644482ed0f1a11bc4a44897a1ce25da06cc89701b222724ded1dd203d26ee6f68d6d1cf6328c67b80c903da036c96c498f80f6129a4afc9cb12be0bbc53349778c9a0c4a4afc95705de272a439c95f10e51e4e3c9931080f7053403d8385a5fa465a03dc385108e01ec326476f86ba394a1c2c977070a1dba4bbc07b0795257e4af84ad0952355a4afce41095635524a5c0d30121251608d8cb091f7267c84848eb86da0d9c19241a18aa2068218cc5990b3a0c62472c62f1ec615b42b788ea917b0b2c164808280f73a2c03d826d029a465c0bc838b015501ee0a6919702ee05e4294852f07160e2407c80ab22d21694017807b1dae0c4403d92a3265a45ea444c47510430bbc1798888902b205441045559d1e155486883ca916306040bc484f8c1226ea422c84f1c412036406884490e7356472184af1c89211e41d8e6c9017202c42348459c5235242568e2e9043358c73484ad1cc120564228820901b205440643c987920f1c041484f9a8a12bc70f45918b223d6a423cd6f1cee12b473e483b93b235a2410c83b1ac9202e4058820908b12a42558d60907712bc731483781a60252410cd71095e39e222fc2f70e46117a40ac4a90956351a406cd4b095e38aa405c4a9095635aa3fdc5290a5e) (ReplayFast.packedGroup 6 0x19b437880e509562eec5d98481222210c459586b1223a2e9400640e58022018408c832b154a0c742778b9281af031c43a927c818f001c0518ad5173a004c001805902660044260887110ea0ddc74b89df22f6076c0fe80d717362c3c59c8a352222012409280c681af000c0a885250b8e05ac31580d916462bcc10f8b50818f29c400640a3800e000c0088039064e2b6400980590266028c5d78361018e0e3c1da839106e63bd406990f5082e020c55d81db01ae2a7c02381191fa219f206bc4170006004421884ef145e2eb45c7808f22da0eec52e40c78006001c02c81330146131406380e501ae05ac0d68a9281cb000c2408bb081af000c00380590266028c5d784c5035a000c00883271f162afa063c0031731028e0018ad90026004401c84c110e2140443a83771d2e2c9c2bf917b13be076c0fe8b3d1626049402480a31d4e3f5c890822b22662ada051c00300220d645c786251731027e3da8a3100a60144027800309822ebc5898b8f15a229ea04eca3117390156260844713160aec4c940078baa102c001c4850006019c0368483079a1494296800314620154244809d09060ff404f80070b4a0c3c18685da800f11243268007107e21741d887f6813b000c036809d018e03940518003009e047451880530d62003c028804300d6004401c84c51602035c0b681ab1eb6260a06bc003018e027406b86490253019c03683d281af028c0018055013a1ed406b8461094d035e001806900ce01ac0368173074e339a063c0030f6a28c40298051009e13045d58aa724662ca45ca40a3800601ac0b88b7d01460c340288a311f62013c08e80530d62003c021801100720c9c7ad882e8147000c04fc051146201ac5be805301ad02760018b9f1462014c35880510086013c04e830f1556288204ec04f023a28c402986b1001e0144021801100722c047ad8ad480ab014c02785cf0bb2215c4888a071049000e242809d0b9e000c02a852d02520ff404f859f0d21015602a8003013a13140b783fd018e06b4163842d1476268454780a31175031e0948853018d04a604e800307fa44c2063c00302de1622051c01122aa12b4913405582da000e05180030bb6000c02a80a3061e0d3c28440a3800644fc1d183090005027e5db8adf095a2eaa02ac00302e2131482a859314e9000e008803900aa028c04f80c726920b1c21689a1151e22ec4e9836111be0764263857f144629ac131811f0d82000c88d409f813a059c02a852d0a4a027c2d283a720e6063204fc09f013a173c2968645090a1932051c055013e027400883270a5a149431080a30b4a05c40b480c7025208a44178a870c4a240a114c5250a5a015404e809f0c42028c2d28b7d010201e409ec483079904a6185809e8147173c296869080ab028c18884c123fa0152051c09f10a6028c26085010afe05c40b4911500aa47f40949153155e160453e4129814604f433886c715aa2c8c3658b38813f027c9a48a9c813f027c0b880c7002200e456f8bbb150a28b41b088df1dce2c5c0248228813f2e7c7818d1103fa2d0a04ec09d02520c640b6816f0606167c04f43038606142689f8a4086330c6404e913f0a120c3453a45098632027489f8b4286330274094830306120c3c550809d061e0c2429a4129813a44fc04e83190b46176c0b1816d0a120ff44c18b51025225dc51a45dba27e29d22d1c319013a14242c9816d1581164e1878535a27e2a72284c4c1228a2e7a18cc09d227e05bc18c83a3861a2d0a1a7c87100a90c66184809c84ab03541b989ea83b3130445d82bb117d02760ec83fd04aa0c440ec825502da058c04e83190c4a0e8c06380110072448c7be82c7085a2e944d08a8f013e15fc1318ea70d82049c7c28ab90f3228da18cc31122460b1c2168b51174a2a3c3d4834f024e2e5a04ec4c10a0202747818318813b0c44260853502da131488981630a6645ec1b58f7d0a120d3c08e8a2f030a0272284c4c522262bcc0f28b22869f2a240638011007219747c28b51146a49ec54542c780220c9c163425582de0766242805503b2149429685a30b4a1e2c2848a69002a05ca0ecc5090622448c02a8a430a12027c2d1825502e610b45a88a8f1176118409c864d0912173c2ed85d503b2001c4628899200a22ca12ac0550da6142402a911114860c447be864d0b461ac40088039064e1304051834f08624284241800704aa2c0483980ab010a1afc1148ac70b26247a35fca6f14ee1afc522434f82ce0d3c6a04a438a120c52369c3732119168e284805509820ddc369917b03fa29d2284c4c5035a168c02a8509061605c4063911100220c9c543882f02d2240e3588ab1149216045b5450982e2031c0b491110d6228b47738b01170214222d1c0552222004401c85cf0bb2176c2ea84c10b8e0ddc28086d322f6168c0ed81fd03ee003c5218a8302e205a424189030e3629c432e8f85027a3d6c8a94589898214042c4852d0a4a0c642d34ac1a2460c3c520413d951604f21e2c2f1078928ee51d8b5c92af22a41768956947700445d98a3b134e2be255fd12111752ade5938b1304662972510ca2115a92aae55581ef03c62c0a555cb4103c22c521a7c0a702ce0d3a06bc011064e130490880d69543448c0b68a4180222d9c5dd8a41134e2bfa54ecb67150a0a3c57f4a9380220c9c5ab8b27175e)) (q (ReplayFast.packedGroup 6 0x10041fe8c3d189e0d647e08c27050a0a341438761186e1cac0b58bc3001a15f425a405f851601667e08c26805734dc02c8c2f005637ac02f81951a11017e02c8c2f1bca34dc0a08beb018a01bc7c2802b1bd6017c667811901be11dc1c786291bba06b67e9916a828301646179073005637ac0a08d36832b060c231406f80be333c69b868900de06b43a5867d032a31f20d6c6891bae017c667823d054236a4037802b1bd601646178b2f083a37748998249049637940d68628847b00ac6f58d3700be333c08c8059185e137c20d810480df34dc5f580c50d3a017c280402b9bca34dc02f8ccf02320164617802b13fa04cc09a8c7d1b96375c5a5806e80bf0164617802b00be31f4095823d13fa379211ec059185e06141d18df080bf016461781851be234dc11e805f1a6e00ac09784ec847b08f45078d36847b34dc02c8c2f02fe1484684405980b234241d38ccf030237c469b831502d208f21d3cd3700b2342406083a7062910e606d91ee8747017c69b4193882e1cc202cc059027202b46eb8187047636a4850831680b334dc39c8059199e046433a869b2159017e2568dea80b3142402f8d370e7219d434d8139018202b40c681930746038c09c8d37165e01645de8431087237ac0a884af080e37ba284cd370e7219d434d80c10a3104c614f84de80bf34dc39c86750d36142469b80c10e72017c2928297026200ac16645258cea1a6c69b8519941e31f2284d1ff1b9514064bf8cce8327372c092819080bf36a469b87390cea1a6c06081911a6e1ce433c86af0fa235f4015805f14a2064c0d544df82324122231c4ad1be10e9e0b0850082830504284432d818a00cc979402ba4e600aa11ec4ab1bdd05061d38de4805737946e582030056050469b81fb1afa00dc03c808100fa217c6d4804903b62a6c6ed846321fe422c534838f075215fc96d8def0ef615dc8998c2f018208f48e1875b06360cb425786ef1bd6197421a8119199d08f66f98ddd09be0c7427c873f065906560af8d08828337cc1b08de51536376a015cdcb1a6e2fac06281fb1afa00dc03c808100fa217c6d48195040637cc0ed8dd7005630bc2928ccf030a05fc6f88d09011212b46f585330a5a047c63e84011bb6146433686690d521a4c8f1823d02de37bc33981408a670d841ae8ddb0f2a3772296c0c51b5201247ad452583b601e4040807d10be080c0fd8d7d1b52065401b8d3717d6375c0158c2f018a37cc08c82a10a4a37ac8b0868d020a118420dc41b1a12060c6f845258232375c5f580c5040637cc03c808100fa217c6d481fb03b614948ca8c7c8a4b35f401b80490802376c1b08eed0cba1a34353846123c634240b0823c8a332fac04480c52286460c11e816f1bdd00ae0628da9009237cc043823b22f219e435790af03720a5c15084cf09be333c0158deb08a7049c95041419a1237c422981408a2f0aac15780f686eb0dd44ef4509895e37ba280cbd118f913be33f91ba89db03046f289fd185d13460169112898f080c42d44c5895a380a261c337075d130623d89e08903082421242d185a228e2230c0df054203fa223c2352689110604a8178885b10b417982ef111d10b64b182ed116d089e2a8838b240a089a0bac2ed05fe05d2214c0c10785102e28f894687ef0c042f79256879f11c478743b5838e3d3c4a583c905963e1a1d8c5430fdd0e8e1598a7e872319ec505438b8aa218621a7c5630e8d0c662a7854913090c1e17f88e68607152c2a988ba85370f8492041d58be20752001c00305350b1e0018428857b000c1c540d1800603420bec00302f90aee001879081db000c07640eb800603aa0dbc003036d0aa60018a90812b000c04a427d80060c1a131c00320d903de00180f68487000c42a422980063b2a10fc00307ed07f60018fcc83b3000c12141ad80060af20adc0030a79054600185de823b15442a7889e81cf439449440e58ac219aa06bd0eb02b5031e085813681670bbc2aa40a38ade1852050c3730881027e06a83ce813b03243d340598552039a02ac4731e023d442d6837f0b6e495422b40438a8a2aa200ac01524a10076059892e802b145c28c401383d61b12008ca4d04f9003e23a87c4800f15442d9400380220c9c26084c5000e01ac02880531462000c9788add107a06ac80c4003800e0134035800300220c9c262800f002612bc00a839103560074488805902be1e7a00eca3100a6014400884c115ea4114263883c802b004c003806700da000c00883270a661ffc00a915d0f350056003806900ce01ac0368ce68027001c04f8013082e2442007c0071462014c027800f00ce01440368011154a2e4c04e8119079a0e3c78987b6802728c402986b1009e003c02880430006004401c8a9f16262e3c5d7811903c60c7426883990ca9001e0018011064e001c82b886301f2000c02c4007803a004c001800700aa00540bc4055800613b402c401d800e463c009c0a3014213a42968525003a1e6c02a85a10b4a0c3c89f8013061a260a009c79b00220d840098adb146a2ce40928d1c803b000c05180a100b203e40a885250b8e05ac00e862b01b22b5426281ad00220d8401c8013173e2b6c5a88a5915e6011410f8b231eb60c3c0928b388143028c0038003002213142618059018e0dcc77a80d715ba004c07c802f010a43fc51f83930142) (ReplayFast.packedGroup 6 0xa5c50b84bf09762b2c00283ff07f20fcc1318b5516620f941458ae9001206ec23b8b0525762d82004c6ad0cfe41ac559818109562d6a002cb490012038c5398b31000a170c2e582b709533b9c231c28b15d100165a4800507ca0a5c50b84bf0976118c09784bd09721ab43778789065e2d341b0843519322d821f2c1e103ce2c147738ae8800b04bc0048b31000a076c0f58b1b05ae2d3a002c42b07ca2b2c0718a73006a018425e84b909520cbc37786e90d0a41ac8f78ab3000a05fc32e80c114a512a61ac8b4f23422d32004cacb01c629cc14b84bf097a12ec25c82ad168a2c1425481bb0d5a1abc33f86ef0cf241ac8f7832f1566002402e817f22f2294a254c1df090f2c6c1878b6488ef0a5c50b84bf09760ffc1f98263166207bc231c1bb160a0ac4159815081ef12f425d8417086a2d341ae834481c7038c2318aca81c7038c5988a1703c203dc5824463852e018450b84bf097a12ec25c8401169203dc58281bb0d5a1aac377869b065e01740c840f785620acc07b40e3942e145a030ca171596047c0938125023229cc5a98b31152a145c5658119152a047c53980e3024e2d4c03084bd097612e41a390ef082e10045a682471691117e2b684950785014e24a847500a616b47f544599fca3ba422240d782b2035a1e2d21d0ea60d3e3038381069d0a762a0861f0ee61b243ba86b904ea069c10584cb0fb60f1498c829509ea13dc14e84f28847043c1c144218c923e1a1e8c47107a1106e2fc91b8881f170c8de4409840601c200dc01b1a790836046820f041a4b8a1f6c14d0eb1089e178820b044d0f9e2b984ff038a40421eac3631ca90f4e09782d6837f0bb40df42d584ee0b521e7c1270e31003600684c08793003452a43b5801a0ed206bc00d01ad09560068254877b003420743b9801a20da1d3c00d25190e8e006878c80f7003403d43a1801a0f221c6c00d11790e1e006865a870b00343894369801a0da2052c00d014906de00681b680b7003402d4383801a0e3219fc00d17450b7600687a085af00343fa42a1801a2e1a147c00d14490a3600683ec850f00344fc4237801a27aa094c00d0811025e00689e0810700344e7406d801a24d2035c00d10d501a6006838280cf00341f34051801a1d8a027c00d1db500be006802e809b0034041401b898a381a006c04f104a01ac00d8867001a17b4027804d106617942d5404f809e483a00dc01b00ce01b404b404f8036019c03683d300d24a1409c8489001a18b4094814d046e0a340a588050fca0144238804e846f00349428069025204e4244828f029608dc3f882ff0f9908de0068f3d0efe3c7c7518051079e1f9a028c28f001a0b5c02882dd0f2d014602882710b723cc438e8384825304e4244800d102605340a58835051e1fcc1c087cf07461b7c22f40698c9601a204bc5e905f2182c24383d480d3006c31185e905f2182c54040539d6218ba027cf770f0e1b743918458801b21bc00686490251013641983d91049003600d806700da21bc09e800d0036019c03683d3009a204c461884d00a60144027921b238e1f7c413833f1b7633b41508e3a809b006c033806d25ea0f32006c01b00ce01b400691c707a50036034801b001a11c4143400d90361524461881d100615a425d8603009a003402980511b8239742828387077243cc3ba8745040e08dc04b87be80d301a40278cf900a63974210841d09621ca432b841711860e1a034c417003601a48c4804f074233d42578cb4874311c4461804d001a006c033806d0742107c211841d17520f4c1e68575074e42c4114820708360cfc1dc83bd0fd61fa441e441b8fca201c2a48666874f20ac19f88048743014c72c84a91cbe128c41941298252006e00d83a7074201340068d69193604640c8869b0cea1a1c71f82a1211e45e2146c817051a0a3c3de428d85fe0a343f243a385fe0e8a1d3c04f19e50e8e14687f2874301446df438780a63fec72e881b1f1e20f200dc01b241e0e1c10983a1094620cc40885430bca1fbc25288248743006c1c386130c990e1e00d864910de20441c3806b10650e1e79385510f550e163f387d70e9e1f0a147c051009a499a035c14d2509006e14788670036084a00fc2750145006e323806700a6014400d801f00d601b4437856105f220441c285230a5614fc2ac850b241a1ffc3d580ab035613943f8837d1082212c48c875325910e1617c8f6e851f192c433428d82964a12143c71f10310a162b991f0847b3cb430e4239891a3aca112c5f30a2907762fa819588e226ea0a0c54f0ada180c23a84951f4e1dd43b687050e1e3a447578d211e7a18bc1d082390b6a49a208dc55f24923c6207ac48f0e421e0c26b8456813b0be41c2406f8e421e0c3a84059814e0e1a006c059001a30da02cc0591845017e58580f480b3016402f8c3d051e303c2028401189e12bc625405f80a230ac0ee8037009e305c08c80531882210c1ac805f178615f4112876b0cba0a3c1c98f85181e313c8a181631831017e1478c0f02be4a12006cc23001a30cc0288c2b009e305c1848c3b013a00aa006c01f00d600340d58c26801b00340278c1702360a2c1438c0f186e05ac0b0816f18462f0c60c8c4f10e619f482e868908de1a02006c051009e30ac0f08c170236014c6208a6114c6210c20e84210846107c625805f181e))) (q (q (ReplayFast.packedGroup 6 0x34340978b69030a386461b82430013022c6a68df9024a4d14223823b1b9e389c0048db0806b00d464484311c5a10f470e835b082e060468680dd0e2900d60418d4d008a10c47168063006a049c0c081850222343470c8c371c4e21cc2238dcf01aa29e41d340839a9a10c4716806182da0182031c0391c361014030c4af1c6501160608185186d00d60958df9086238b421e8e1d06b6012c6a68127096e389c6e780831eb607bc71b4005818230dc83980c1186e023c0648dcf1c4e02f45b4839b07520012010c31d06b20caa002c1d9017500060008a95004229cc06d800516a60114161868900022a5401084ef14e500160108b4f006a294c04f80051692095c38d4035897a12fc0008a95004229cc06d8035008e027c51580870ca21a2433b864f015e2d345a7806100c61d2c8a48a0b067a0a5c11584d303662c140f88ae90112079c58d82551661018e0008a95004229cc06d8035008e027c5158087017e018a057c00516920c7c5a7917f16b60fe45aa84ab1595027e0028b4915362d3a010c00500422d2201ac005169200d45398021959610045a984050041018e25f84bd016101160028b4900022a5420b841d029d00160228b53097212f400289c4808b01145398b4f06e6000454a8063166204d45a34063808a29cc0028001152a12f425c832f0f12451c8308361169a0a5c14f841716c23b245824045800a12f425c804516c20d841974045800a12f425c832f00c60d645a78b4d008a294c067844b16c90116099808316360ddc0008a95008a0a844ef8b3106722c12022c4bf0976034c5158045160a08cc1c881b8808b034c5158001152a018426e91a3040a00b420b90bb13ea0a5c11586630209001637a86ed0dde1acc33a869d159600141ab806300ba0d7c1b0835916a62d3c5b08b4d008a2c6c5078a73013e033c0698a531456282c1158233160a468c01689f4813f000454a84bf097604cc15089df1662127c5824045800a0d845b08b4f06be2d4c374868500022a540308083026641c4539400595961bb43438001152a00145a9809f14e604cc05780c901c6011458d8b4f160a2acc12a8131166102be56586ef0d3a00044bf8a94813f1ba43428001152a0184838408983d607b4598912716c1001656586e90d0a000454a8005087229ca022c0c502be28aa002c0390dda1ba4565800515662b2c0b18021895e2d52002c68700022a540238061097e12f433e80df082e107407f864f169a0a5c042808b0112294c51580cb01762d142308b05048a3b2458d8b61019207b4032400180022d2401c84bf097a2b2c0108a73000a2d6c0c2818114a62acc02280c101160374327868e800b001456584ad169e2d4c02fc3731669001656580011692001425e84bb0972105c087805f16b612b45a990ef169a0d64123405f804229cc0008b4900c212e40c0843d15662d3406e805e804300045a48005097a12ec25c8347082e00845ad8431087a2d4c5a6835f048d008656584ad09562d4c1fe8b5480032d3c565800116a60db459a800116a610c45ad84ab07f22d52000c36d015e000401a803314e628ac09580d3009900060008b6106c6008458d81ed159606ec04f40019596008458d8005142e03dc0008b0502b62d340ce81bb03ca4aec574419d806e06742688ae88377012c064800500c212f425d8eed0caa1a8437c8345082e0d1c5078a72833b00cc62d8a2a82b70c7c26c909d02b500060ef800081ef03dc565415ba17613740ce91fb02b502be0108b1b159601e403e81db015e2d841ba8b05000203de1ad809f969a0c7c834809e815f076c064806106c6000458281f516620fcc37e917680030324030800114a6061404fc4ad16b5000602484bf097608cc0dc86ab0d5e195433c8001015d00865658b4f00422cc400280f7068e29cc04f8b5307a607e4231409f813e2d3a07bcb4f01ee2d4c04fc4af16aa2d941cf809e81ef04bc1e9808303b607e45b080f715d100860ff8020829f3fb45a640f7806e12ec25c80f703e6053c37f400585622c14145812d000a078c0ef8b611636020c5a7402186da03540384005851600140fd8297097e12ec1588b0503761aac34d821f14e606f45a48b4f06da01c456580d3142228aa002c297097e12ec1588b0503761ab435381bd16920a2c096800516a612e457483e905560d8c5a78b610106080c58d8021044228aa155c297097e12ec1588b0503761ab435384b915d20fa4145821f0d6a1d0c3598a73006a06f45a4812d0092018432f80bd067e2d8427c825d090d087e0de8b4905160abc1558a17043d06f61458b45025a0ac4582800516a60a5c25f84bd097612e41af83e503c6077c5b08b1b065e1bd437686b30df206f411d8a5304a20dac5a68345083206145ad428b96620ac458281e1052e12fc25d81bb056629cc1458ae9000a2d4c35a874307e643145b042b3800a2d4c59882b1160a07841f28b49080a0acc5aa43e5852e12fc25d82b1160a06ec35686ef000a2d4c25e84b913890ace2578aca856300145a982ad166212e425e82b10566285c1f2821f16920d7c19786f50e4a0fcc5b086ef0d3a04ac0308acb07fe02f40c843ff86ea2d3a1f2c2ad07c90fce25d84b903de0d8c27d43e594e612a459841f3886a2d34025806101ee0d748d640e381922d3c58d800983e60b5a002c0e314e6) (ReplayFast.packedGroup 6 0x26e20dec03911dd06ee01c8916837300e450641b38072284a0d6c0391199069601c887c833b00e444941978072241a0c9c03912d105861b1876e82bf11c494787750e6a1c3c2a1848d1dde08bc2dd87c0829f053c4d5848b1345056e10583c482a712640954151a05224da0a7c491091a2722070c12f01d9014e2b680528187030c17582f124360382061d1c72436030c49589290e824c8449884710ae22212061c60305f63edc36d86d91eee1af439e86c90ef23dfc2f28a470dae030c45f40e19efe0c4c18a82c1117e221412c86d081871b3c13a856b041e06d42f982a302f6403c26a82250d9a08fc15381eb058a0384061841f06ba491a0a1c14d233105061e484a6826317ac2e08fbd1ea104ae17e91f91d4a1cb208fc1110792116208cd2a5218e072c50e4059829202e402c40dd89360372062c7830a8e42d204ec5a906d613740fb8944811f3ba42064043811e092c12482ba802b16ec2de801480730274313864b0426191c01c8043018a0464418882d05fa0bfc45a893111fa082c9768987023e272497c851f13c5047e2b0904f079213344f4810513563d4425d929681bb17f43c18f62818b010c313848f0c96084c2b080390c8e413c22e82f91ede4bb4295853f023e03144c6894712fa082c06e84b905fa0bfc7b1834f1242238c4ca87531ee1047e2b0837f08de03d43828735072e4b2408f812b043a49844b3412b85da000495a411f8e6a158445d92610ac2144c2c2822d258e081c4488ba710f60bf47b8888480871174313864b0c8e25d417c92ed1196082c4f8899b08de084c46585470796270c08285630e06010c11184851c4100e6313864708ba192c109803913e20be4976899b06fe25d4465803f217a000436d92b50ac6270a01cc45d0c4e192c10986470072047c313864b0426123c98880c505f20376868898d0ff21ff420540c5a5da226a01cc6270c96084c2b085450256123c17b80dd06fe1c9c23787930e461c1c01c83610daa03d41cb845709623a8439a85bb018a049c9648a4f03da08743d487188257189c32582130c8e047e08c88b5020a49ac988411988ba258208bc2e502b214c410c80ef022504165928a1e81ff0bcc002409d829a027207bc2ef076503ae0078140817f02fc249905080b714ec10c821700b5038e2a183810ac612342ad921d25c20f0c1df84b1096607b4061835d079d03761bf846f072a03d206ac57f00ed034e8188a78812b052c0bc40878aae0dbc1bb83ac80c70ff4069830d0c92032c06a8f4304da09a4135813308fe0b5c035835706de0ddc069830d061e1634324859501963adc0318087032e362c114815f0fa5021e043860f029a1102043d26f01ba021c0a984a71246388a043c7e1143217247108087012a358c0928590812b2cfc7068095116103767cf80db1c41018e031818681b7435c7b0899c81ab04cc1a3895f00c301840c340d3826609ac16b806b06ee11e406983f52565034e065826b02660b5c06984a70f5d034e099806b24ba48c41a3818702c229e418940cb889e113403540bf9202122c47c40bd8c9a0012045c08b024e4d12058c2ef0009012e02580491b7502be46e82b4813f120c19140838ada020a049c0c9005502261ad83d4810f18b44ab40838ace2362032c61101d5018e96a8061829a129a022c04505e60bbc440404785e6220a022c88705da247201fc97505da232a01ac09304bd008648b82f310fd0026984864c800b00d40048cdd000a322406d811723263532002c04500c238b409984011c36389c002836106b238dc3dc8e1c800b01847168133007e353471380d306e601340ed84011c3600e402280050012337408c804700ca1ba4031838f00420cac70e831b22fd018e0308e2d1c4e0dcc87f803e80c300fc0308d4c807f002466e8d4d02322fc4062808307fa10147168e1b06be389c0438d0d01be0224031803f035a387201fc02b23d200fc0f681df1c6e13746d8403f801200fc66e40638112020c1fe8e271c5a101470d835f1a9a2fc4062800919ba046402380d500c6107470e836721e60d341d383cd1c6e0c6c6fc838f03de2cca031cbf1010e34340318d4c81132fc40438d0d1a9a002466e80c50232064a043c163010735347198083095e38b2041c0450802386c7198bf1072605e46a680c50012337408c8183066230da031c0c500121cec66e4045808a353201ac0051a9900260318d4d006a38b400484ad1c6900d67138d4d010e020c01a40879a9a002471a811f19120ff40434035811210d470e804b085610dc20b80351a9a002471a8b69095638cc1fe83f907f6322470d8a5702a2050c37d86f90caa076c0d28ff31b19022621a8e1d1a9a002471a83591c360fe4043c4ab1c650016062800517e100d601a80639a9a002471a84ad1c4e017c71640358222018c6448d4d001238d425584ad1c4e38cc716837314d200d45f88c3702fe1c6c54c8d0c81072da406480c50182373c5f88c3720e644cc1cd83a903b1018e6a68009008b38d425584ad1c660ff47164035801238d41dd88591c3900266a68035001238b471383130302343470c8185024e30dc04584471b9e07fc06a8071268a08ac11d80631b6100260c281811a1a353461b808b008a322408f80091c32111c6e782551c4d00260c08d0d186e04bc0048e1880c70ab48f340458302)) (q (ReplayFast.packedGroup 6 0x634050830d06120094040835704de05c40348dc300920142012c0cd061a0c2404d4011831a040406680a1061a0c24018802d004a09ec2348011056e01b42e8846b0096026e0b080ba809706340508469061a0c24040835704de05c41aa892300960142036c53b04f60094016818d08d200440d18e8303f2012c532826f06ae05c4028806988ca248a028ce111ae2370c603812503c20b5a018c10d031a0404050830d061200c429485370a5e01a404d82a903fa0f2c017826500da0b9c444832120e60d5c4918c991c2235c460381ab14be012c196403181420c340288451006101460c680a1061a0c240408357133e091405c8051124638446b88dc304de049402481e102e2301c16bc0332589040623280a11d6e09ac1868309020209bc0b784f10cdd09be40582d70f5d04064918da081430c34176816902de062c085810100d60284065888882030bb40b4818b021606340b7830d0612120c080806d07960b62080c0cd11f6040413742ed861a202c06593070f5d0b66226888885ab05fc23242b1a46243a48c58a8d12bd067e0cf81f108de081214dc5fb0b610a56178876684b70f6c98c800e818b158406292f88477005c4484239a5360e8a107c3bf06760a6a0fdc4711e3e195c974823883d321fc43b81a5076621e2091cd6919e6048c5e091951941002e0f4800a81ff03ec91740178f661dfc177904b1ee60b62007c1a70dee1b248148e9b02ae0a540f7836115dd001e003800f04b6077c07f8017008315fc11d400f802e15fc11d800f000e083c2bf93390055001e007801705d60bd431f81fb0ac20a8c003804111b50a8e0f1928303ed083e2bf801704760c4a013c0d7004e43ac0ac814b1fc202540bb82e50b9648846c58401074507ee00b800f0c7e151c0ec8915240625d208cc14b24c60252018c1551111003e08c800f0412096c7ac81e903f63f0c018820e84ef17943f180008063151c018821c841f096c2b285471eb209dc0fb41fb83d21adc35c820f0eea07ea0f4c2f305da07da08cc00f002e07649038a028083159412d854704ed003e476800f1eb2236a007c017122a077c2a38f27001e23f474588e2802f005c0208f5911b609d408c4041802e07a417682f3008107a60f481a70aca096c2a3821d1e2e119a0f4c25b0a8e0d4435c86bb0eea1d7436b815da43a07fa020cf5903ed005e0ae804105460ac40f48547002e1f742f292b9052224da158c2ed00810a8e02082ed0bee0104167815d0412151c2bf82a3002e17e400085f70ba224e4494860909221c5c3a489311ffa24820f4c041059e0574104825b0a8e15fc0f182a305f607a416a4041808205742b2825b0a8e07fc13bcf170dad01060ae856504b6151c90e87570eaa1d4c77b86570e1207ec17a81c521d6000424886d703c601040f291f706760efc1c0800d03e107ee36b81f6838b0bd41f7415d82ba236c17a88ed038a0fbc00041c583be151c00685e50fde23f20aec8d304ee0466476856303be0bc42a385e50e3e0e2c3b388fd0eea4adc86040e781ce15842b191eb1385039e3b68eb51d22151c2bf873523d608ec01c807302320b3c10580e7016642f409c863f0222110c0c38105015a05744e1820f11d9057639a870f243a0f0c1c08a3281cf3a442a383c901ce4b3c27490c7254a0cec0e2815d2439039e07389c282bb09641058eb502ba250439982b1054e04e408589d9031612844f8415d84163a442a390e502ba003c93289208233151c0fd921d259e096412d84e906360f2408c89751236125479c41198af60d0477e80b902310c6e17a88da83f725444e1814b1eb224a47978f6511d9057674890e512620d3c2da9304800307ec455815d13ba00044ac8aad11ea154418d89d10bc635fc986877512561cdc18e89d50bd601d44d1431da5de41e218dc00112b20bbc0fd415d800225640fd8823103e1c7c4e4847102ba1924109854321661dd43b687770e1e1cd47a0865901c6268a0aec1fb139211c4000895913463dfc1c089d51156154417889190eda4102000c8ab03f60c6c4ee80192372084c2a182f50c060bcc36b80010eea47cc0ae89a311ea1df44e4431b85ea3d0c49588ab03f617942a882f307ee47cc47a42f9803246e2107c20f05fe15bc318416180da0c5a044c16101123992162c99f151a11440aa8846800714ac294852720f2000c1db42c38bca186215dc58d03f90ad63bf82b39e3e195c1e84279891e11c43d240ef84fe3d2c17282e30a620864140827901dd016e02d82e483130d2c57840e18c22052c0708188826b0ddc09a804c85630b3418b42af8c1e128415e40bd8b1a16540684039807202f2004c0390011008601c8020808b00e402242ab807210b2153c03913110a8e01c89bc815f00e405740d980720362150c0392585036e01c80da801700e4005429f807224b2145c03925ad097e01c905884af00e44eb424b80723f12124c0391359091e01c89a4848700e4430423f8072219211dc0390c9908ce01c8a04845f00e449d422d80722472114c0391265089601c88fe844700e44864221807223da10fc03912a5087601c8a00842f00e44644205807226620ffc039138107ee01c89da83ef00e44b941f38072256a0f8c03913dd07ae01c88d483cf00e44a141e5807228220f1c039127d077e01c891283b300e450a41cb8072) (ReplayFast.packedGroup 6 0x106c0658269030e06340858111087a01ac53c831321ce166c1bc83370666035c022840502e602f431f8b70808b002c422402584d209b4925826d04d6006c0658025008a0c3c0308051087a211c0b18167024501862ce85970b1e0d9c98f804f09064bec1a140519112202c2ce85970b1e0d9c241931e808b439c012801b019609a4135826d00c210ec21e814b00a2211403180fb00d64a7c44685e10089018e206813718290146189859b21ce006c065826d02c6120c09b806b06ae3adc0284061a1ce006c065814b0135009600d802521ce167c2c785970b3a032c135826d07c22c2435285c314f24c7c0279042804b006c06583e104d209ac012806100c60c3c0a580fb02c601ac422929f0d4a06040eb804599a60112031c163108d018600d80cb07c22c24012801b019610fc84181670686052c136816704d6048c187859b035e0224028c00b0121009600d80cb1dba3f8404d401b84d609b400d80710102021c0128b37166a0dbc75b805b00a205340bf806300c22424036830f00ed01860c08923166a0dbc16d83f107f6059c05082630016143a028c01b04d601c4030817708f601443e94061803609a41fe80c300c5016e0a5815900b5009600d826900c20ff403180250306030e899817880c3006c043826904da0184061830f046e01b4484924b00a1030e061806104d20c4c2eb82b90575030e00d826b234e01de75b8076810f0954873408184d609b409a859b0625018600d826b00e201840c740718c9249741d5401b84d609b40408483003619247d590e9010e0c4c2e185d1009e01c420891ed02e6060c1e681228037020400d806b0186031401840c38036020423d848304da0f3406140c5859603fa061c4a70137002c217401b8102026c2cf830f08f6030c253818d02c6248c217801b05123272061c0c304da09a405d40c38102026c2c685950186166c75b847b04d205240b98405094e063449180a103f9030e23d848302ce41cc3e94091866a058c04881830ee232145e089e5127a1a0c33f8eed0d3a283c65b409b8136030c04082e909060db420885c502fa05cc0a5800b0009030e1898a7904da3adc04082e908f609a4202816d080e026c2ce8923094e0284131924c81432ed45c28afb16be269c51e409b9112020423d84a68103020407d806b00f6021e324857501a60c4a040d083237201ea03bd0e7046101b6241808680d315fc525405f8626004418b405783aa14443af4051890648ea01ac0d1099100c60a582f505ca086429d83691fc217742e985cb05f247cc014818d030e00c421e810b064a120c202833302e647b403583e28063129c157834708fa0c44910817280531fb405d40238342185a00fc233034e06b2008c03505ea008c0188269002212241758029003e077a014c269091200a443d82ff047500a61348259155a00a4482403585ea008c018801105d600d425081f700a2154444783b3111501464b08f2712a100d613488db0ade12241c4862f0f061ae401a826911b615bc24483890c5e1dfc32b85e5115900d613488db04b206741048fc30325008e17a802311960bac12c8023006209a401a82a7115a1dd435c80510052280a028c89512d6480446d403580460762019c601139900c6011803503b2008c01a80330062008c12c89c305ea487452d8974806b00d4109404b8aa201d201ac01109120c3412c82eb05ea012c01a84a100a2158410b81f703fe07c42a380070546082c08d83c903c901462b085430bca119c86d87750bd61cd490e88a301ce26da01ac56100a2085c2b08489006a18bc3c1873504b2151c0ae404b84b20bac274804b00ae085c062800080af1584028c54304ed012e274848904b20bac03984a121e6012c41d80e48097085c2b085470b061d4c748862f03ee07fc0f885b502b500d62dc85ef0bda095c0f980a3053d00a62f180288067008c12c81b30bca0bd4463897113fe089a018c5430a8e06b2014c1a7044d008e1868f7f00220c2412c82eb2462128c011842124ba0be475f8001145200a401a80fd006207dc0f2817b03bd00c62a8803111b625b44b0848112a100c628180c311fa242c21288ec8053246c0f180c311a5008e1869231004600c47bf8309009608ac75d8265006601fc028802906da00b2014c2971efe211c7058e3f02d205bc14c81871a2a04840898d69266a00a40e98c2a80a3015c1094033861a3dfc91880310046012c115830902aa05847438353022a30740198b3502661982019c843108e382c0b481711a2a2ff46b4933500664b140f78c5280970a5c186884306122a344cf8ebf058a04a4228815506a605bc0b880891c1638fc0908bfd053235a401992c503de3712011c30d0062210c00884a324623dfc18482eb0046066c8118109133e04a4228815506a602241628e0b02de05c46b48ca10de6094c0ed829b14bd00c600884a3061a48c418482eb030a11a40cd80350047008c442402d8ba2170c74485788047084c2a3800103c624c438b892880230c34008839d21d2190c8c592d505622a340668f3a80230044011802584d24b52011c0230022062c0c7830d02d21a7c3d740238022062c1868024802302841868011004600960b4880a8047017c0b487ae80230284186818d002204bc444807704d2163c2cb8bb903f900460c680a10022044c0148023160e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a04131800e2572092c00712a9047e00389148237001c5014119800e270a08bc00712e9045600389f0820f001c25340ff800e259207bc00703b103c600388ca81db001c45340e5800e22e206dc007115d036600388c0819b001c3d840c3800e26d205dc00713cd026600389fa812f026413e4031834e082c2a682750eea1dcc35c825b109d001e00380ff0061024607c80f08063001c066801b0186041c2fb8317254629e401883cd22f60422018c0070186006c0184069817e130a032c11f0b963bea01ac3a301f20ef2011d2f70001001e38f8006804308140108023020e006c06180ff0bee0c5c9518a79079a00c60ac82030141008e010871f000e00860108031128d008601a802323e6008444f9207132100d60118031128e0bd400e80db113e01441798e168063008c08e889f05de200416182911321008e01180650c22052c7ac82f5156a0b942958531006200d40bc402380d2025c10285e500ca007432993110efe195c01182f301b101a6006806580ca251c048806907920fb410280bb01ee25f205dc2050bca13344bc82ef063201d204bc48f258101a64a3806905fe238a048c20510421794048809392921dfa048c981092608140328069128e179486f82ff003e1f547b1851b0a1a02cc09c88e112f211ec20a897a80d308144a38017092a25f2032c947040a20a4490405b8a9224da024c04913e5015e4ba8951112217bc2b6824080773a4455e8f2f11b5009e00d80ba803f009493c401d9eb20bd400e814b05ca0864298852b05c60a042e590eb23e60244308805102f2025c01a8239077217fc08c401da3e602440108027003a221418081ac803b00ec01390eb012247cc0a582e3001a008417285310ba600740e884e300ae079c0dc8233003e179c3974057860208bc1148937091e04c201dc09123e6052c09290eb023604541008251030e045c54b4027a1d602448f9814b05c6003401082e50a62081c2e982710b96184400e81d10236045401d805723a209441008027030e063403480ed02e610f4202805a80af138c02b8301240e24da02bc5430aca481c0cc904f13ce24dc4fd85e505e61b5c0da85f31a061dd422a87728077221418088b90bca057a00ec0910249006600e8a26801f0c5402f8d6f05d60b0404985810525001e00c800f13d226ac00380010922015c27589e2800f003c92180071169003e00c800f0076490c00388a300ca11242a1847103f6123496840658702490c4df84a50a8607ec246870b041d0066007801900ca258445a883105e21794456829113c501968f5803b829e0004007854300320f6423885e5001605bc7778951101e228c13a819500ca26ca007c01903e2092c00c81f7042e082c0ff85630702151c11f800b04ea087425c803b0bce19940d8825d0276003a026c0e501c201320b8c74d030d05be2f2861681b711b414780da82db277c0708fb282d3001c10b415f82be229a0a8c1511109059e5518ee702b502062bf8080803315fc00c405180a2084a018c0310425006e00d82128007000c1094163850a084a04ec09d042500e62bf803882c30f9c109415d876a084a0adcf4d042505664a2821282ab286c10941378692084a09ac3a5042504ce3fd8212825f3e0410941298742084a092c57f0541048e3e4821282431b9c109411b8afe2a3208ac57f133d044e0e3821282174a7c1094109a5b6084a083d1b90425040e95e821282033d3c10940ffa4ba084a07ec28d042503be2bf920a81cf3ea410940e589fe084a070c4fd0425037e2cc821281af162c10940d38b0e084a068c577042503362ba8212819715cc10940c58aae084a061c649042502fe1e38212817b169c10940bb8b4a084a050c5a90425024617c801881133a44472408788e218d2042c5e5034222b486d87750ada1cdc43b902911d100860a580210c223f8417a8f3700a209fc2e585d305022ad41728177012a14ac2988035015208e41dc80bb0fb2229407040219eb23f8417a8271001a052c17282070032084c04380ef010a06ec0108901121e150c2f292b90eea17f4478408582960b9410380ef042602140d282250446151c06e81bc810b17941098543010a09e443c82f300ea239a042c5ef0bd60212043d04f017e139c0438901044a21e447985610bca0bcc3f140878112021c0f58221032e3ce41ec87c70f01021e2f284710f4a1e8c04340898376235c01088f908ce17940ee40878bde233a042cf59029603bc468408182960bd41898f3725464cec18a4077800e21ea038c48d03f63cfa00cc1c5003100562da8014808f011c114406d87d60622035c203026901962d6829c80c7172c0db402985ea046200cc0190c1a3d640a591f31fc20bd417285cb0bba0864014818700ca0af431e4061822212847ba40519eb200c2027c25f0c6d01163c28178804b17b4000401b8022009400d80cb04d20114028806b2266013c07d8aec809f09ac136804f02e501460128269003609b402280cb07c2105c94f805101760214030830f14f20a5c35281031a2a389c71f8cf305a2037c34b868b020d01860128045003601448ac82e504d244cc75b929f0836032c135831321ce175c4e5858d0b3607f42e6844506ca18fc40a4051808a006c1348111030a29e418985d70b1a014430881fc80a329e4873801b0196026a022c0250036) (ReplayFast.packedGroup 6 0x157449b860100c63bea01bc00f0006034c00481a105d60b0c3b68e910616015c2f28483003605ac0548103009a277c3ce8017964a125c7b18075136d002600781a10906004400e800300360c448708017015200bc00480df224e01144224009801e1794062801d164a0114047800f0006179430c876d1d223d0400d8311003a11c41418f0f1c5e35245ac8e311b9a362401c8139019207b401b88ed02e2098400481850d86010c0248453047901161558f2707ad00be0078483018a000c00d83870596113419b80bf005e048c2638026802f003c00d831121c2120c062834300d203e407d801702520b3409a8385213248248bd4017801e120c0bc834301f2006c00883112536007416481f5003e09340ad81830a72084497580170706100c163401f803a065a00bc00b1019004600b91f300220aac23880870efe195c0154017802e1dfc32b801f08e200ae0d0816e803f003c00b87810d9e0044175801b05563d640288fe10296011c1888271008a17bc1524017810e005a008c02b002217bc00f8b250c661dfc32b8d7f13c500ae00f8f590bca02bc1e484cd00ee024c77f401f891e0ad40434017a56226aa008c0110eda3a4404392b1124d004602d82c2801b003c10a80b9025d00162388e988007004400680b1001a0bac2f280930022013c0068005002e0bfc7b18003028a007c02c88ec80070044027800d000a005c17f85e505d60b3c01580590766023c00189e880b30044006804f05d617949868929000626da015c8ed076623f2008c04f001a00444a8802b05d60ecc2f2889112c2154403a85ef004a018448d402b801e00aa027c011022e0034007801b0bca0bbc13a80f107161dcc36483170582055c08d400589120034027800505ea179402c8067091a01ac04e811103160534036827501fd0276244908502f901ae006804f00b2019c24680050bca0bd4244819300da01ac0c5818d05aa05f2036c139029a039414a80fe80d7003c00d83172546055408a4067801e001417a801b01da049436b82750ee61b2418b82c102ae030a02cc489092a123c84289aa809f003c00d82eb062900ae00d83148007003c001400d801e006c18a82eb01ee00341248011005600f2017c60102221112015c00f009e00ac00d83170c3600340b381c900b214a406290f10c7602e405b82ad00ce0e34090802f013a22243528106805f02e431488eb0d4a00bc0a3818880b3003c07392890201013e007801b00560c5417580f7001a0924008803d0007000c0ae403d83ee077c13a80a301ed00ae07b800d0492004401581df018e085a015c00f0036034418b92a314f200f4084917b001e006c18b92a314f2034401e8109081201ac27480590056004407b81ff07020034855804f08be02b40b8818f028e041c036802e809f03dc3868f7b0dee0bdc0a882fd03ed00f6007801b062e034400683cd017a028409b863b00d6080c283809d09b62224423810702fe10ca015c00d03e10046007801b05ea0c52006c00f0036085c07b814d001a013c18b803d1d520044123802b1d160082015c00f01aa03dc12f802b003e1e0c3878d2121a602b411a833b030e0a2c0b1810d1779035607b81bd05fe087a008c00f029a3aa400d831701ee03f40b88011004202b40ff80f70ada34843878783003d00f6007801b062e053453c92a3007a03f41e681330285013e007814d003603dc02780fd062e00840b880ad016e0554012824703fe0df4388404f801a053407b80d51d5200942328489009e1dfc75190bd03ed035607b81df018e12540ff40c781ee07dc0f185ef037d02ee07b800102a6078a057c961116a2ab447e408f92c222d43c789308047008c4a8878f125102064d5856d12c222d4941893080ef15b42b389a880e70a4405d405f807e036c7ff813080af03ec0634055860e253a020c3c9039500f600e80ae802305347548246801f0104008803d001e07dc02a8e8b03e205a410b800b0a8e433c105805f03c607fc06e80ef03c9015601085450082004400781f7007a15843028169042e002c867820b03c601540f8819f091e0dfc07a8745002b16bc00a4055829a051423d8143000210541bd81ff093a079201ec00f01ed00e617f931a802347cc040400f801e00e40008011022a17941d8811880230104745847b0022008201cc5e5028a003c08a815f02e6150c23886170eea1db43bb870f0e6a3d0432c80e30231008e45a8f23114500468d482e0801f00440108475001e179407587a300020514592805513550046020800f0ac2150c2f284831d1600f413a90b305de1dcc01c87e30d92000403b83e100e6202c423805f01aa0afc16082cd0526050435280f3011d003e02080230042015c44885610bca120c745800b12c24ae401c848f0eca11c43b980110c8216e4364800e8047008c02bd1f300820202011c5e500164ae43b68e9100ae258484281450912008a02bc47313da2542003c00700ad00e600380388083001c020419d800e07a20a0c0070281066e00381a8820b001c0824009800e002208ec0070239066600382a6815f001c057407b800e01ea0cbc0070c7d065600381988327001c1394189800e29b20c0c007115105fe00382e8807f001c01f417d800e26ba0bdc007209d05de003885082e7001c434415f800e21b20acc0071071053e00387ac8277)) (q (ReplayFast.packedGroup 5 0xfc00f85e5003240240d081950ad23bbc3ba876d07be1d147a0845b00260b4c046813e803f47cc01f84710032402404c80d902ee00ca00ec381091a11c4010811d132e25bc038870b024e0644770805d018210a43b483c10ad20f741a240178012005c00cc00f003642ac0b0810b099e0e042468471001a47cc11584170bca00fc80481a10eea1db477787051e820f7422d81390032008400e844f19021e7a00ec48307c200d42e5801d143a043c048401d87c2108c5784019891a0acc385838108e2265c2138eaf2392049c0458ee107820e6434d40178702123423891f30456002420b8017004204744cb896f00e21c2c09385e5007e05bc77786990eea0f7404587051a420f0475791c90ad20d1477087010d45005e1c0848d08e247cc00b845b0e461ddc01f9008802f11c48f9822b007e4024009830505a61db40d0924901b205dc14880988027003c24180d10456006c0018dd31aae385c194830b191a37f40b580190025004607f815901ca01cc36b4009801e0044004802108ea153c00b807900fa05bc3b68e91003a0a5c3008111059218e408981c1249a1e740b68489005a239479184cc803b003c2a7801d003e05840228b2501023c047918f63136d005e00b80090042004400e85e5004600dc79180eb12c100de14b80090042153c23a816f0eda3a44008801d005a0f2401b81051ec500de40489b1114200ce148896c805b00742a7804508ea05bc2f28055091e3dac86d856f010623a43dd82910339008e00480210022007401985e3011e3c8c0114017805a005a019c93705fa259a016c03309d200240108011003a00b408883c9006e3d541a582dd029202d201bc01d0a9e01142f283e115e20734224848900a601547b590db0ade0212016c54f08ea00b2019c00f02160024010854f08ea004400e804d00ae0e34016c5e5008a02041418022802f003c00180d300120f8400d8507212e01fc1b8836b0d4a0b341888017005a10cc93f4017804211d400182eb0616263c019876d164a125c0444009801e120c00880030036068400482eb06160b0c2f280570eda3a4401b8039026a035c094803b0c72058400b403b801e031400e801f0c02044401d81c10572103c0a4821b04f900ee00780c50c0204443ce81c1030e0ae420780968073003c01b800300120c2c241801107c205ac0b2803901a2032c0918ee9226600ec3cf86a48077003c068801e8073003c053801b00ae120c06283e1004e46d4094840d08261e7c2e29133008603a201bc0090006068417582c30eda0c2c008801d006e003c00180df01a613a402b8483018a006c0348c9321320ebc12783270076) (ReplayFast.packedGroup 4 0x4e4175814d002617940478009004a123c00240138012085c0f880bb03ed004600682eb031611940828009068e00440098193027603dc0cc8009022a11c401581dd0001004e004802500260bf40fb85e5002a253c025888e802b002423890df1299004e0f18009004a179402d80751356437c4924011801e006c6ac8d0f1baa0ca4647400d801e006c188800914ce026c004800d019e002403d8a79027900364af812d031d00260a280090022003c07b848f0006006c0098f590c02044400f80150042120c00e803d001a008c1858057038602940328129013d008e007801b06220b2c164802f025202a4133401d9eb2002a00ac0f7091e11bc00a801c803f03dc2b685670082097a00ec46f003a03dc03781fe803b3d6410b8303149e082c0fb401381ee123c00981ff002e006607b823f0486085c10e851f03ed005e07b856d0c5e17bc0f14013801e006c17a91f300a23f840a5809521522ad418882e50b960b7c951852b0a62225c0558027006a474c3cf401183e200260088009023100460048011002611c401585e5023e11c4246876d1e823acc2df85b70ae2053c06683810eea1db428e8f410b760f7c1ee845b041a06843e0401380120452008c00923e600448f9800902f6105c238848d0702005c37286e30dc21bac34a869b003a))) (q (q (ReplayFast.packedGroup 3 0xc2c0048a6700f6001423d8106800f003c00d831105ea0bac0028489001200347458143004214ec0038025002222142a980130bca01d44944013801e0014244801b03fe08b400b81750ada1e0c0ef870f138e04ba008c2f505d6004410b812b03ed0046004802505ea0bac2f2854f105201d44a84007801e0034745802100360c4417582f5001203dc0cc84751f4e04ec00080f7033217d4003815f01e200c408d400d800a00240834005800a003c8f98051005100160088139000a03dc0cc8193001a0534004819b052a0602006c00d000a064c07b8199002204e4175800900da11c475e9009113a017a002c00d0022) (ReplayFast.packedGroup 2 0x44c83c81cf09d203840ad84e10a7602cc09c8143020e0a1a006c0050012000424980030bca06840128f590016436c2b782c310f6236c3e582911209001e00280090002124c00185e5034200947ac800b21b6159c161896d117e212414889f6800b000c07b8f59022e03c40af86d70522046a001c003000e)) (q (ReplayFast.packedGroup 1 0x40028493004a002c00c862e8017001c002856d03fd001e007800900020014249802500063d6400d85e50342002c86d82c30a361dd4003800d0e6e) (ReplayFast.packedGroup 0 0x1c0018f590012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26095 : (runProg 6 (evenMask 217) (s26095,get4 s26095 0) p26095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h60 h64 h78 h79 h86 h90 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4511,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2177 106),Z6875,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3041 121),(R Z7706 u40 40),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z5088 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z6158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2391 106),Z7123,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3415⟩,⟨⟨(R Z515 u15 15),Z5291,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1571,Z6402,Z1571,Z1571⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7314 u40 40),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3651⟩,⟨⟨(R u79 Z744 79),(R (R Z5677 u60 60) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 Z1885 53),Z6614,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7516 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4610 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5970 u80 80),Z1088,Z1088⟩,⟨Z2207,(R (R Z6940 u40 40) u80 80),Z2207,Z2207⟩,⟨Z3200,(R Z7755 u40 40),Z3200,Z3200⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z5143 u86 86) u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1358,Z6222,Z1358,Z1358⟩,⟨(R u79 Z2440 79),(R (R Z7162 u40 40) u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3472⟩,⟨⟨(R u4 Z560 4),(R (R Z5451 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),Z6462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),(R Z7408 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩,⟨⟨(R u65 Z854 65),(R (R Z5719 u103 103) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1962,(R (R Z6672 u40 40) u64 64),Z1962,Z1962⟩,⟨Z2906,(R Z7565 u64 64),Z2906,Z2906⟩,(R (R Z4166 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4682 u60 60) u114 114) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1156,(R Z6026 u64 64),Z1156,Z1156⟩,⟨Z2236,(R Z7021 u64 64),Z2236,Z2236⟩,⟨(R Z3260 u95 95),(R Z7787 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5186 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,(R Z6292 u64 64),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7217,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5507 u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1787,Z6526,Z1787,Z1787⟩,⟨(R u53 Z2754 53),(R Z7441 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3795⟩,⟨⟨Z945,(R (R (R Z5750 u60 60) u103 103) u124 124),Z945,Z945⟩,⟨(R Z1999 u40 40),(R Z6725 u40 40),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u57 Z2929 57),(R Z7629 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4222⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4721 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),(R Z6097 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2325,(R Z7068 u80 80),Z2325,Z2325⟩,⟨Z3353,(R Z7833 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z402 1),(R Z5247 u103 103),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1495 u95 95),(R (R Z6348 u64 64) u80 80),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2660,(R Z7262 u95 95),Z2660,Z2660⟩,Z3606⟩,⟨⟨(R u78 Z684 78),(R (R Z5563 u60 60) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u4 Z1834 4),Z6561,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R (R Z7474 u40 40) u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3837⟩,⟨⟨(R u4 Z978 4),(R Z5823 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6798,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2946,(R Z7675 u40 40),Z2946,Z2946⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4535 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R (R Z5866 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),(R Z6886 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7721 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z5103 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u26 Z1300 26),Z6170,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2401,(R Z7136 u64 64),Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u79 Z525 79),(R Z5302 u114 114),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 Z1643 96),(R Z6414 u95 95),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2717 u124 124),(R Z7342 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3680⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5686,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u117 Z1914 117),(R Z6626 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2892,Z7527,Z2892,Z2892⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z5986,Z1101,Z1101⟩,⟨Z2217,Z6964,Z2217,Z2217⟩,⟨Z3208,Z7759,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z269 78),(R Z5157 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1369,(R Z6234 u80 80),Z1369,Z1369⟩,⟨(R u48 Z2455 48),(R Z7172 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3491⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5461 u60 60) u103 103) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1724,Z6482,Z1724,Z1724⟩,⟨(R u117 Z2740 117),(R (R Z7417 u40 40) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3759⟩,⟨⟨Z887,(R Z5727 u103 103),Z887,Z887⟩,⟨Z1966,(R Z6685 u64 64),Z1966,Z1966⟩,⟨Z2910,(R Z7577 u64 64),Z2910,Z2910⟩,(R (R (R Z4179 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4699 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1167,(R Z6042 u80 80),Z1167,Z1167⟩,⟨Z2242,(R (R Z7026 u40 40) u64 64),Z2242,Z2242⟩,⟨(R u96 Z3299 96),(R (R Z7796 u64 64) u95 95),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1425 96),(R Z6306 u80 80),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2581,(R Z7226 u64 64),Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5530,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1799,Z6537,Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z7449 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩,⟨⟨Z954,(R (R Z5793 u60 60) u124 124),Z954,Z954⟩,⟨Z2072,Z6740,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4725 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1217 96),(R Z6110 u80 80),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2346,(R (R Z7076 u40 40) u80 80),Z2346,Z2346⟩,⟨Z3372,(R Z7837 u40 40),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5262 u103 103) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u95 95),Z6361,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2666,(R Z7272 u40 40),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u78 Z688 78),(R Z5575 u114 114),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u68 Z1853 68),(R Z6568 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R (R (R Z7478 u40 40) u64 64) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3866⟩,⟨⟨(R u4 Z986 4),(R (R Z5829 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2121 121),(R Z6823 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7679,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4398 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R (R Z5870 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2186 106),Z6907,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7731 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u26 Z1310 26),Z6186,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u48 Z2406 48),(R Z7146 u40 40),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3430⟩,⟨⟨(R u79 Z538 79),(R (R Z5307 u60 60) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z6430,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u53 Z2724 53),(R Z7385 u40 40),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5697 u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1931,Z6642,Z1931,Z1931⟩,⟨Z2897,(R Z7535 u95 95),Z2897,Z2897⟩,(R (R Z3963 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4639 u60 60) u124 124),Z35,Z35⟩,⟨Z1134,Z5998,Z1134,Z1134⟩,⟨Z2222,(R Z6986 u40 40),Z2222,Z2222⟩,⟨(R Z3233 u64 64),Z7764,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z5167 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1381,Z6250,Z1381,Z1381⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),(R Z7197 u80 80),(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,Z3503⟩,⟨⟨(R u68 Z586 68),(R (R Z5485 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1738 u42 42),Z6493,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2745 117),(R Z7430 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩,⟨⟨Z917,(R (R Z5738 u103 103) u114 114),Z917,Z917⟩,⟨Z1973,(R Z6698 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7596 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4187 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4707,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z6058,Z1178,Z1178⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7035 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z372 68),Z5217,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1450,(R Z6318 u80 80),Z1450,Z1450⟩,⟨Z2623,Z7238,Z2623,Z2623⟩,Z3577⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1815,(R Z6546 u40 40),Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R (R Z7454 u80 80) u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3823⟩,⟨⟨Z964,(R (R (R Z5804 u60 60) u114 114) u124 124),Z964,Z964⟩,⟨(R (R Z2080 u103 103) u112 112),Z6761,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R (R Z7654 u40 40) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4729,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨(R u48 Z2351 48),Z7087,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3378,(R (R Z7841 u40 40) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z436,(R Z5267 u103 103),Z436,Z436⟩,⟨Z1509,Z6374,Z1509,Z1509⟩,⟨Z2672,(R Z7281 u40 40),Z2672,Z2672⟩,Z3635⟩,⟨⟨(R u78 Z698 78),Z5583,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1860 68),(R (R Z6580 u40 40) u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R Z7487 u64 64) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3875⟩,⟨⟨(R u68 Z999 68),(R (R Z5836 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2163 106),(R Z6847 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3013 57),(R Z7686 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4412 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4592,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z5954,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z6931 u64 64),Z2194,Z2194⟩,⟨(R Z3180 u64 64),(R (R Z7740 u64 64) u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z5134 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1346,Z6206,Z1346,Z1346⟩,⟨Z2413,Z7156,Z2413,Z2413⟩,Z3446⟩,⟨⟨(R u4 Z551 4),(R Z5420 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6450,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u53 Z2728 53),(R Z7400 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩,⟨⟨(R u65 Z843 65),(R (R Z5705 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1952,(R Z6658 u40 40),Z1952,Z1952⟩,⟨Z2902,(R Z7554 u40 40),Z2902,Z2902⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4647,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1143,Z6014,Z1143,Z1143⟩,⟨Z2228,(R (R Z7003 u40 40) u95 95),Z2228,Z2228⟩,⟨Z3242,(R (R Z7770 u40 40) u95 95),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z321 79),(R Z5171 u86 86),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1390 u95 95),Z6274,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7205,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨Z599,(R (R Z5500 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1761 u114 114),(R Z6510 u40 40),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2750 117),(R Z7434 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩,⟨⟨Z940,(R Z5745 u103 103),Z940,Z940⟩,⟨Z1990,(R Z6708 u64 64),Z1990,Z1990⟩,⟨(R u57 Z2922 57),(R Z7606 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4711 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R Z6078 u40 40),Z1182,Z1182⟩,⟨Z2318,(R Z7047 u40 40),Z2318,Z2318⟩,⟨Z3337,(R Z7826 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z5224 u103 103),Z387,Z387⟩,⟨Z1471,(R Z6334 u80 80),Z1471,Z1471⟩,⟨Z2645,(R Z7251 u40 40),Z2645,Z2645⟩,Z3593⟩,⟨⟨(R u79 Z637 79),(R (R Z5556 u60 60) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1822 4),Z6556,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R (R Z7458 u80 80) u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3829⟩,⟨⟨Z969,(R (R Z5811 u60 60) u124 124),Z969,Z969⟩,⟨(R u57 Z2095 57),(R Z6782 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z7661 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4355⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5065 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),Z6138,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2380 106),(R Z7112 u40 40),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3385,(R Z7847 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5284,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6390,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2689,(R Z7289 u64 64),Z2689,Z2689⟩,Z3642⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5655 u103 103),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1865,(R (R Z6598 u64 64) u95 95),Z1865,Z1865⟩,⟨(R u117 Z2843 117),(R Z7506 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3879⟩,⟨⟨(R u68 Z1008 68),(R Z5855 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2173 106),(R Z6871 u40 40),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3037 121),(R Z7696 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4501 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4520 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5861 u60 60) u114 114) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2178 106),Z6878,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7718 u40 40),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z5094 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1282 u90 90),Z6162,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7126,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3417⟩,⟨⟨Z517,(R Z5298 u114 114),Z517,Z517⟩,⟨(R (R Z1574 u15 15) u32 32),Z6406,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7322,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3671⟩,⟨⟨(R u79 Z746 79),Z5679,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 Z1903 117),Z6618,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),Z7518,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4611 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,Z5974,Z1090,Z1090⟩,⟨Z2209,(R (R Z6945 u64 64) u80 80),Z2209,Z2209⟩,⟨Z3205,(R Z7756 u40 40),Z3205,Z3205⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R (R Z5145 u60 60) u86 86) u103 103) u124 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1363,Z6224,Z1363,Z1363⟩,⟨(R u79 Z2443 79),Z7167,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3475⟩,⟨⟨(R u4 Z561 4),Z5453,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R Z6470 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R Z7409 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩,⟨⟨Z859,(R (R (R Z5722 u60 60) u103 103) u124 124),Z859,Z859⟩,⟨Z1963,Z6674,Z1963,Z1963⟩,⟨Z2907,(R Z7566 u64 64),Z2907,Z2907⟩,(R (R Z4167 u86 86) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4683 u60 60) u114 114) u124 124),Z88,Z88⟩,⟨Z1158,(R Z6028 u64 64),Z1158,Z1158⟩,⟨Z2238,(R Z7023 u40 40),Z2238,Z2238⟩,⟨(R Z3261 u95 95),(R Z7788 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5187 u60 60) u86 86) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1396 26),(R Z6294 u80 80),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7220,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5508,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1788,(R Z6530 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2755 53),(R Z7442 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3799⟩,⟨⟨Z948,(R (R (R Z5751 u60 60) u103 103) u124 124),Z948,Z948⟩,⟨(R Z2001 u40 40),(R Z6730 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2930 121),(R Z7631 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4722 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),(R Z6099 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2342,(R Z7071 u80 80),Z2342,Z2342⟩,⟨Z3355,(R Z7834 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5255 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u95 95),Z6350,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2661,(R (R Z7264 u64 64) u95 95),Z2661,Z2661⟩,Z3608⟩,⟨⟨(R u78 Z685 78),Z5564,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1838 4),Z6562,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),(R (R Z7475 u40 40) u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3840⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5825 u60 60) u114 114) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6800 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2951 57),(R Z7676 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4379 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4539 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z5867 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2183 106),Z6893,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7722 u40 40) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z5104 u86 86) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u26 Z1302 26),(R Z6174 u80 80),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u48 Z2402 48),(R (R Z7139 u40 40) u95 95),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3425⟩,⟨⟨(R u79 Z526 79),(R (R Z5304 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1645 96),Z6418,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7347 u40 40),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3682⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),(R Z5694 u114 114),(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u117 Z1917 117),(R Z6630 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2893,Z7528,Z2893,Z2893⟩,(R Z3931 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z5989,Z1129,Z1129⟩,⟨Z2219,(R Z6970 u64 64),Z2219,Z2219⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5162 u60 60) u86 86) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1370,Z6238,Z1370,Z1370⟩,⟨(R u48 Z2458 48),(R Z7182 u40 40),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3498⟩,⟨⟨(R u68 Z574 68),(R (R Z5478 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1734 u42 42),Z6486,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7421 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3760⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R (R Z5729 u60 60) u103 103) u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1969,(R Z6686 u64 64),Z1969,Z1969⟩,⟨Z2911,(R Z7582 u40 40),Z2911,Z2911⟩,(R (R (R Z4180 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4700 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1174,Z6046,Z1174,Z1174⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7030 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u96 Z3305 96),(R Z7804 u40 40),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1426 96),(R Z6309 u80 80),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2582,(R Z7232 u40 40),Z2582,Z2582⟩,Z3568⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5531,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1805,Z6538,Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z7450 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3805⟩,⟨⟨Z956,Z5794,Z956,Z956⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6742 u40 40),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2934 121),(R Z7642 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4726 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1226 96),Z6114,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2347,(R Z7077 u80 80),Z2347,Z2347⟩,⟨Z3373,(R Z7838 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z5263 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,⟨Z2667,Z7275,Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u78 Z695 78),(R Z5576 u114 114),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1854 68),(R Z6570 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R (R Z7482 u64 64) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3868⟩,⟨⟨(R u4 Z987 4),Z5831,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2123 121),(R Z6828 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7681 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4548 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5871,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2187 106),(R Z6911 u40 40),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3158,(R Z7732 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z207 65),(R Z5113 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u26 Z1311 26),Z6190,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u48 Z2407 48),Z7150,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3441⟩,⟨⟨Z543,(R (R Z5310 u60 60) u124 124),Z543,Z543⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6434,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u53 Z2725 53),(R Z7386 u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩,⟨⟨Z811,Z5698,Z811,Z811⟩,⟨Z1942,Z6646,Z1942,Z1942⟩,⟨Z2898,(R Z7540 u40 40),Z2898,Z2898⟩,Z3971⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4640 u60 60) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z6002,Z1135,Z1135⟩,⟨Z2223,(R Z6991 u64 64),Z2223,Z2223⟩,⟨(R Z3234 u64 64),(R Z7765 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z304,(R Z5168 u86 86),Z304,Z304⟩,⟨Z1387,Z6253,Z1387,Z1387⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),(R Z7200 u80 80),(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,Z3505⟩,⟨⟨(R u68 Z587 68),Z5486,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 Z1740 106),Z6494,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2747 117),(R Z7431 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩,⟨⟨Z922,(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),Z922,Z922⟩,⟨Z1974,Z6702,Z1974,Z1974⟩,⟨(R u57 Z2918 57),(R (R Z7599 u40 40) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4194⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4708,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1179 u95 95),Z6061,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2299,(R Z7036 u64 64),Z2299,Z2299⟩,⟨Z3323,(R Z7818 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5219 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1461,(R Z6322 u80 80),Z1461,Z1461⟩,⟨Z2634,(R Z7242 u40 40),Z2634,Z2634⟩,Z3585⟩,⟨⟨(R u78 Z633 78),(R Z5540 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1816 u103 103),Z6549,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2763 53),(R (R (R Z7455 u40 40) u80 80) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3826⟩,⟨⟨Z966,(R Z5806 u114 114),Z966,Z966⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6763 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),(R Z7656 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4730,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6129,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2356,(R Z7089 u40 40),Z2356,Z2356⟩,⟨Z3380,(R (R Z7842 u40 40) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z440,Z5277,Z440,Z440⟩,⟨(R u26 Z1518 26),(R Z6378 u40 40),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2673,(R (R Z7282 u40 40) u64 64),Z2673,Z2673⟩,Z3637⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5584 u60 60) u124 124),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u68 Z1862 68),(R Z6582 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),Z7491,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3876⟩,⟨⟨(R u68 Z1002 68),Z5837,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2164 106),(R (R Z6850 u40 40) u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),(R Z7687 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4600 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),Z5958,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2196,(R Z6932 u80 80),Z2196,Z2196⟩,⟨(R Z3181 u64 64),(R Z7747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1347,(R Z6210 u40 40),Z1347,Z1347⟩,⟨Z2415,(R Z7159 u40 40),Z2415,Z2415⟩,Z3469⟩,⟨⟨(R u4 Z554 4),(R (R Z5428 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,Z6453,Z1659,Z1659⟩,⟨(R u53 Z2729 53),(R Z7401 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩,⟨⟨(R u65 Z845 65),(R (R Z5706 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z6662 u40 40),Z1954,Z1954⟩,⟨Z2903,(R Z7555 u40 40),Z2903,Z2903⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4674 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,Z6018,Z1146,Z1146⟩,⟨Z2232,(R (R Z7008 u64 64) u95 95),Z2232,Z2232⟩,⟨Z3243,(R (R Z7781 u64 64) u95 95),Z3243,Z3243⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R (R Z5180 u60 60) u86 86) u114 114) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1391,Z6278,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7209 u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩,⟨⟨Z618,Z5501,Z618,Z618⟩,⟨Z1765,Z6514,Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z7437 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩,⟨⟨Z941,(R Z5746 u103 103),Z941,Z941⟩,⟨Z1995,(R Z6710 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2926 57),(R Z7617 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4211 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4712 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,Z6082,Z1186,Z1186⟩,⟨Z2319,Z7048,Z2319,Z2319⟩,⟨Z3341,Z7827,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5232 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,(R Z6338 u80 80),Z1472,Z1472⟩,⟨Z2648,Z7255,Z2648,Z2648⟩,Z3594⟩,⟨⟨(R u79 Z639 79),Z5557,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1827 4),Z6557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2805 u86 86) u114 114),(R (R Z7459 u80 80) u95 95),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,Z3830⟩,⟨⟨Z970,(R (R Z5814 u60 60) u124 124),Z970,Z970⟩,⟨(R u57 Z2099 57),(R (R Z6787 u40 40) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2943 121),(R Z7666 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),Z6142,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7116,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3388,Z7849,Z3388,Z3388⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5286 u114 114),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1564,Z6392,Z1564,Z1564⟩,⟨(R Z2690 u60 60),Z7290,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3644⟩,⟨⟨(R u78 Z703 78),(R Z5658 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,⟨(R u117 Z2845 117),Z7510,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3880⟩,⟨⟨(R u68 Z1010 68),(R Z5856 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2174 106),(R Z6872 u40 40),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3038 121),(R (R Z7699 u40 40) u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩,(R (R Z4502 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4524 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R Z5862 u114 114),Z1018,Z1018⟩,⟨(R u106 Z2180 106),(R Z6880 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7719 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z175,(R (R (R Z5099 u60 60) u86 86) u124 124),Z175,Z175⟩,⟨(R u26 Z1290 26),(R Z6166 u64 64),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7131 u40 40),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3420⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5300 u60 60) u114 114) u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6409,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2715 u114 114),(R Z7326 u40 40),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3675⟩,⟨⟨(R u79 Z749 79),(R Z5681 u114 114),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1905 117),Z6620,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7520,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4612 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,Z5978,Z1093,Z1093⟩,⟨Z2215,(R Z6953 u40 40),Z2215,Z2215⟩,⟨Z3206,(R Z7757 u40 40),Z3206,Z3206⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z5146 u86 86) u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1364,Z6226,Z1364,Z1364⟩,⟨(R u79 Z2446 79),(R Z7169 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3488⟩,⟨⟨(R u4 Z563 4),(R Z5455 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1706,Z6474,Z1706,Z1706⟩,⟨(R u117 Z2738 117),(R Z7412 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩,⟨⟨(R u26 Z879 26),(R Z5723 u103 103),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1964,Z6678,Z1964,Z1964⟩,⟨Z2908,Z7567,Z2908,Z2908⟩,(R Z4171 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4690 u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,Z6030,Z1161,Z1161⟩,⟨Z2239,(R Z7024 u40 40),Z2239,Z2239⟩,⟨(R Z3263 u95 95),(R Z7791 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5188 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1397 26),(R Z6298 u80 80),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7221 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3548⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5524,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1789,(R Z6533 u95 95),Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R (R Z7447 u40 40) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3800⟩,⟨⟨Z950,(R Z5752 u103 103),Z950,Z950⟩,⟨Z2003,(R Z6733 u80 80),Z2003,Z2003⟩,⟨(R u121 Z2931 121),(R Z7632 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4723 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),Z6102,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2344,(R Z7072 u80 80),Z2344,Z2344⟩,⟨Z3357,(R Z7835 u40 40),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z5259 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u95 95),Z6354,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2662,(R Z7266 u40 40),Z2662,Z2662⟩,Z3609⟩,⟨⟨(R u78 Z686 78),Z5565,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1848 68),(R Z6565 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R (R Z7476 u40 40) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3854⟩,⟨⟨(R u4 Z982 4),(R Z5826 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6805 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z7677 u40 40) u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,(R Z4380 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),Z5868,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u106 Z2184 106),(R Z6895 u40 40),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7727,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),(R Z5106 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u26 Z1303 26),Z6178,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u48 Z2403 48),(R Z7141 u95 95),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3427⟩,⟨⟨(R u79 Z531 79),Z5305,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 Z1647 96),Z6422,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2721 53),(R Z7361 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R Z5695 u60 60) u114 114) u124 124),(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R Z1919 u103 103),Z6634,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2894,(R Z7530 u64 64),Z2894,Z2894⟩,Z3954⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4637 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1131,Z5990,Z1131,Z1131⟩,⟨Z2220,(R Z6976 u40 40),Z2220,Z2220⟩,⟨Z3211,(R Z7762 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z281,(R Z5163 u86 86),Z281,Z281⟩,⟨Z1375,Z6242,Z1375,Z1375⟩,⟨(R u48 Z2461 48),(R Z7191 u80 80),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3500⟩,⟨⟨(R u68 Z580 68),Z5479,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R Z6490 u64 64),Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R Z7423 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5730 u103 103),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1971,Z6690,Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z7586,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4704,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1176 u95 95),Z6050,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2270 106),Z7031,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7806 u40 40),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5192 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z6310 u80 80),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2585,Z7235,Z2585,Z2585⟩,Z3574⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5533 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1813 u103 103),Z6541,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2760 53),(R (R Z7452 u64 64) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩,⟨⟨Z958,Z5795,Z958,Z958⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6747 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2935 121),Z7648,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4727 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1228 96),Z6118,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2348,(R Z7079 u80 80),Z2348,Z2348⟩,⟨Z3375,(R (R Z7839 u40 40) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u26 Z1505 26),(R Z6366 u95 95),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2669,(R Z7277 u64 64),Z2669,Z2669⟩,Z3632⟩,⟨⟨(R u78 Z696 78),(R (R Z5578 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1857 68),(R Z6574 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R Z7483 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3873⟩,⟨⟨(R u4 Z989 4),(R (R Z5832 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2126 121),(R Z6833 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z7682,(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4550 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R (R Z5872 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2188 106),Z6914,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3175,(R (R Z7735 u40 40) u95 95),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z208 65),(R Z5114 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1313 26),Z6193,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u48 Z2409 48),(R Z7151 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3443⟩,⟨⟨Z546,(R (R Z5311 u60 60) u124 124),Z546,Z546⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z6442,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u53 Z2726 53),(R (R Z7387 u40 40) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩,⟨⟨(R u1 Z814 1),(R (R Z5699 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u40 40),(R Z6650 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2900,Z7542,Z2900,Z2900⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4644,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R Z6006 u40 40),Z1137,Z1137⟩,⟨Z2224,(R Z6995 u40 40),Z2224,Z2224⟩,⟨(R Z3235 u64 64),(R Z7767 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z309 79),(R (R (R Z5169 u60 60) u86 86) u124 124),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R Z1388 u95 95),Z6262,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R Z7201 u64 64) u80 80),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,Z3506⟩,⟨⟨(R u68 Z592 68),(R Z5494 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1743 106),(R Z6498 u95 95),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2748 117),(R Z7432 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩,⟨⟨Z935,(R (R Z5742 u103 103) u114 114),Z935,Z935⟩,⟨Z1975,Z6704,Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z7601 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4709 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1180 u95 95),Z6070,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2313,(R Z7038 u80 80),Z2313,Z2313⟩,⟨Z3327,(R Z7821 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z379 68),Z5220,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,(R (R Z6326 u40 40) u80 80),Z1469,Z1469⟩,⟨Z2635,Z7243,Z2635,Z2635⟩,Z3589⟩,⟨⟨(R u78 Z634 78),(R Z5541 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1817 u103 103),Z6553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2781 117),(R (R Z7456 u80 80) u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3827⟩,⟨⟨Z967,(R (R Z5808 u60 60) u124 124),Z967,Z967⟩,⟨(R Z2082 u112 112),(R Z6779 u80 80),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2939 121),(R Z7657 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4327 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4731,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6130,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2362 48),Z7093,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3382,Z7843,Z3382,Z3382⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5282 u60 60) u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6382,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2678,(R Z7286 u64 64),Z2678,Z2678⟩,Z3639⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5585 u60 60) u124 124),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u68 Z1863 68),(R Z6586 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R Z7495 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3877⟩,⟨⟨(R u68 Z1004 68),(R Z5853 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2166 106),(R Z6852 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3015 57),(R Z7691 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5962,Z1079,Z1079⟩,⟨Z2198,(R Z6934 u80 80),Z2198,Z2198⟩,⟨(R Z3182 u64 64),(R Z7753 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z225,(R Z5136 u86 86),Z225,Z225⟩,⟨Z1348,Z6214,Z1348,Z1348⟩,⟨Z2418,(R Z7160 u40 40),Z2418,Z2418⟩,Z3470⟩,⟨⟨(R u4 Z555 4),Z5429,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z6454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2731 53),(R (R Z7402 u80 80) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩,⟨⟨(R u65 Z849 65),Z5707,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z6666 u40 40),Z1957,Z1957⟩,⟨Z2904,(R (R Z7556 u40 40) u64 64),Z2904,Z2904⟩,(R (R Z4146 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4676 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,Z6020,Z1151,Z1151⟩,⟨Z2233,(R Z7015 u64 64),Z2233,Z2233⟩,⟨Z3245,(R (R Z7785 u40 40) u95 95),Z3245,Z3245⟩⟩,⟨⟨Z334,(R (R Z5182 u86 86) u114 114),Z334,Z334⟩,⟨(R Z1392 u95 95),Z6286,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7212,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3540⟩,⟨⟨Z619,(R (R Z5503 u60 60) u124 124),Z619,Z619⟩,⟨Z1770,Z6518,Z1770,Z1770⟩,⟨(R u117 Z2752 117),(R (R Z7438 u40 40) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩,⟨⟨Z943,(R (R (R Z5747 u60 60) u103 103) u124 124),Z943,Z943⟩,⟨Z1996,(R Z6716 u80 80),Z1996,Z1996⟩,⟨(R u57 Z2927 57),(R Z7621 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4716,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1198,Z6086,Z1198,Z1198⟩,⟨Z2320,Z7051,Z2320,Z2320⟩,⟨Z3351,(R Z7829 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),Z5233,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1473,(R Z6342 u80 80),Z1473,Z1473⟩,⟨Z2649,(R Z7256 u64 64),Z2649,Z2649⟩,Z3595⟩,⟨⟨(R u79 Z641 79),Z5558,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1828 4),Z6558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R (R Z7462 u40 40) u80 80),Z2806,Z2806⟩,Z3832⟩,⟨⟨(R u4 Z973 4),(R (R Z5815 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2100 57),(R Z6789 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),(R Z7672 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4359 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5071 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),(R Z6146 u40 40),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u78 Z2383 78),(R Z7117 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3412,(R Z7850 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R Z5289 u60 60) u124 124),Z493,Z493⟩,⟨Z1566,Z6394,Z1566,Z1566⟩,⟨Z2698,(R Z7292 u64 64),Z2698,Z2698⟩,Z3645⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R (R Z5660 u60 60) u103 103) u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u53 Z1874 53),(R Z6606 u40 40),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R Z7511 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3881⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5857 u60 60) u114 114) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2175 106),(R (R Z6873 u40 40) u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3039 121),(R Z7701 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4503 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4532 u103 103) u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,(R (R Z5863 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u106 Z2181 106),(R Z6882 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7720 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z5100 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u26 Z1299 26),(R Z6168 u64 64),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u78 Z2394 78),Z7134,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3422⟩,⟨⟨(R Z519 u15 15),(R Z5301 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),Z6410,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2716 u114 114) u124 124),Z7335,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3677⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R (R Z5684 u60 60) u124 124),(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u117 Z1907 117),Z6622,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2890,(R Z7525 u40 40),Z2890,Z2890⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z5982,Z1098,Z1098⟩,⟨Z2216,(R Z6958 u64 64),Z2216,Z2216⟩,⟨Z3207,(R (R Z7758 u40 40) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z5147 u86 86) u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1367,(R Z6230 u64 64),Z1367,Z1367⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7171 u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3489⟩,⟨⟨(R u4 Z564 4),(R Z5456 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R (R Z7414 u80 80) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3758⟩,⟨⟨(R u26 Z882 26),(R Z5724 u103 103),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1965,Z6682,Z1965,Z1965⟩,⟨Z2909,Z7576,Z2909,Z2909⟩,(R (R (R Z4178 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4695,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,Z6034,Z1165,Z1165⟩,⟨Z2241,(R Z7025 u40 40),Z2241,Z2241⟩,⟨(R u96 Z3294 96),(R (R Z7793 u64 64) u95 95),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z346 4),(R Z5189 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6302 u80 80),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2576,Z7224,Z2576,Z2576⟩,Z3550⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5529 u60 60) u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1790,(R Z6534 u95 95),Z1790,Z1790⟩,⟨(R u53 Z2757 53),(R Z7448 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩,⟨⟨Z952,(R Z5790 u114 114),Z952,Z952⟩,⟨Z2068,Z6734,Z2068,Z2068⟩,⟨(R u121 Z2932 121),(R Z7637 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4724 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1216 96),Z6106,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2345,(R Z7075 u80 80),Z2345,Z2345⟩,⟨Z3359,(R (R Z7836 u40 40) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R Z5260 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1498,Z6358,Z1498,Z1498⟩,⟨Z2665,Z7269,Z2665,Z2665⟩,Z3611⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5574 u60 60) u114 114) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1851 68),(R Z6566 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R (R Z7477 u40 40) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3861⟩,⟨⟨(R u4 Z984 4),(R Z5827 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6821,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7678,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4543 u60 60) u103 103) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z5869 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2185 106),(R Z6900 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7728,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z5107 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u26 Z1305 26),Z6182,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u48 Z2404 48),(R Z7142 u95 95),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3428⟩,⟨⟨(R u79 Z532 79),Z5306,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1650 96),(R Z6426 u40 40),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2722 53),(R Z7367 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z5696 u114 114),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1924,Z6638,Z1924,Z1924⟩,⟨Z2895,(R (R Z7533 u40 40) u95 95),Z2895,Z2895⟩,Z3959⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4638 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,(R Z5994 u95 95),Z1132,Z1132⟩,⟨Z2221,(R Z6981 u64 64),Z2221,Z2221⟩,⟨(R Z3232 u64 64),Z7763,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z5164 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1377,Z6246,Z1377,Z1377⟩,⟨(R u48 Z2467 48),(R (R Z7196 u40 40) u80 80),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3501⟩,⟨⟨(R u68 Z581 68),Z5480,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1736 u42 42),(R Z6492 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2744 117),(R (R Z7428 u40 40) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z5731 u103 103),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1972,Z6694,Z1972,Z1972⟩,⟨(R u57 Z2916 57),(R Z7587 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4706,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1177 u95 95),Z6054,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2272 106),(R Z7033 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3317,(R (R Z7807 u40 40) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z367 68),Z5213,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R (R Z6314 u80 80) u95 95),Z1447,Z1447⟩,⟨Z2613,(R Z7237 u64 64),Z2613,Z2613⟩,Z3575⟩,⟨⟨(R u78 Z631 78),(R Z5534 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1814 u103 103),(R Z6545 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2761 53),(R (R Z7453 u80 80) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3808⟩,⟨⟨Z961,(R Z5802 u114 114),Z961,Z961⟩,⟨(R Z2079 u103 103),(R Z6758 u40 40),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2936 121),(R Z7651 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4728 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1231 u86 86),Z6122,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u48 Z2350 48),Z7084,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3376,(R Z7840 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z5266 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u26 Z1507 26),Z6370,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2670,(R Z7280 u40 40),Z2670,Z2670⟩,Z3633⟩,⟨⟨(R u78 Z697 78),(R (R Z5581 u60 60) u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1859 68),(R (R Z6578 u40 40) u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R (R Z7485 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3874⟩,⟨⟨(R u4 Z990 4),(R (R Z5835 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2128 121),(R Z6842 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),(R Z7684 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4410 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4552 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5914,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,(R Z6916 u64 64),Z2189,Z2189⟩,⟨(R Z3179 u64 64),(R Z7737 u95 95),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z5130 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,⟨Z2412,(R Z7152 u40 40),Z2412,Z2412⟩,Z3445⟩,⟨⟨(R u4 Z548 4),Z5312,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z6446 u64 64),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u53 Z2727 53),(R Z7398 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R (R Z5702 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u40 40),(R Z6654 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2901,(R Z7553 u40 40),Z2901,Z2901⟩,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4646,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1141,Z6010,Z1141,Z1141⟩,⟨Z2225,(R Z7000 u64 64),Z2225,Z2225⟩,⟨Z3237,(R Z7768 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z315 79),(R Z5170 u86 86),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1389 u95 95),(R Z6270 u40 40),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z7204,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,Z3527⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5496 u60 60) u114 114) u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u106 Z1749 106),Z6502,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2749 117),(R (R Z7433 u64 64) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩,⟨⟨Z938,(R (R (R Z5744 u60 60) u103 103) u124 124),Z938,Z938⟩,⟨Z1976,(R Z6706 u64 64),Z1976,Z1976⟩,⟨(R u57 Z2921 57),(R (R Z7604 u64 64) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4710 u60 60) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1181 u95 95),Z6074,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2316,Z7042,Z2316,Z2316⟩,⟨Z3331,(R (R Z7822 u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z384 u80 80),Z5221,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1470,(R Z6330 u80 80),Z1470,Z1470⟩,⟨Z2639,(R Z7247 u64 64),Z2639,Z2639⟩,Z3591⟩,⟨⟨(R u78 Z635 78),Z5551,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1818,Z6554,Z1818,Z1818⟩,⟨(R u117 Z2782 117),(R (R Z7457 u80 80) u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3828⟩,⟨⟨Z968,Z5809,Z968,Z968⟩,⟨Z2083,(R Z6781 u80 80),Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R (R Z7659 u64 64) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5062 u86 86) u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R Z6134 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2379 106),(R Z7101 u40 40),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3384,(R Z7845 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z467 78),Z5283,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u78 Z1536 78),Z6386,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2679,Z7287,Z2679,Z2679⟩,Z3641⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5586,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u68 Z1864 68),(R Z6594 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2836 117),Z7502,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3878⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5854 u60 60) u114 114) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2171 106),(R Z6870 u40 40),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3036 121),Z7694,(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4609 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,Z5966,Z1087,Z1087⟩,⟨Z2204,(R Z6935 u80 80),Z2204,Z2204⟩,⟨Z3183,(R Z7754 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R Z249 u14 14),(R Z5137 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1349,Z6218,Z1349,Z1349⟩,⟨Z2439,(R Z7161 u40 40),Z2439,Z2439⟩,Z3471⟩,⟨⟨(R u4 Z557 4),Z5430,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R Z6458 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),(R (R Z7405 u40 40) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩,⟨⟨(R u65 Z851 65),(R Z5717 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,(R (R Z6670 u40 40) u64 64),Z1961,Z1961⟩,⟨Z2905,Z7562,Z2905,Z2905⟩,(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4680 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1155,Z6022,Z1155,Z1155⟩,⟨Z2234,Z7018,Z2234,Z2234⟩,⟨(R Z3259 u95 95),(R (R (R Z7786 u40 40) u64 64) u95 95),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5184 u60 60) u86 86) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1393 u95 95),(R Z6290 u64 64),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7213,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3545⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5506 u60 60) u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1782,Z6520,Z1782,Z1782⟩,⟨Z2753,(R Z7439 u80 80),Z2753,Z2753⟩,Z3794⟩,⟨⟨Z944,(R Z5749 u103 103),Z944,Z944⟩,⟨(R Z1998 u40 40),Z6719,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2928 57),(R (R Z7622 u40 40) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1203 u32 32),Z6094,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2321,(R Z7062 u40 40),Z2321,Z2321⟩,⟨Z3352,(R Z7831 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),Z5234,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R (R Z6346 u64 64) u80 80),Z1490,Z1490⟩,⟨Z2658,(R (R Z7259 u40 40) u95 95),Z2658,Z2658⟩,Z3596⟩,⟨⟨(R u78 Z683 78),(R Z5560 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1833 4),Z6560,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R (R Z7468 u40 40) u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3833⟩,⟨⟨(R u4 Z976 4),Z5816,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2102 57),(R Z6790 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z7674 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5072 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z6154,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u78 Z2384 78),(R Z7122 u40 40),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3413,(R Z7851 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z514 u15 15),Z5290,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1568,(R Z6398 u64 64),Z1568,Z1568⟩,⟨Z2699,(R (R Z7301 u40 40) u80 80),Z2699,Z2699⟩,Z3649⟩,⟨⟨(R u79 Z742 79),(R Z5662 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1879 53),Z6610,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,Z7512,Z2859,Z2859⟩,Z3882⟩,⟨⟨(R u68 Z1013 68),(R Z5859 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2176 106),Z6874,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3040 121),(R (R Z7704 u64 64) u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R (R Z4504 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26095 ok26095)
