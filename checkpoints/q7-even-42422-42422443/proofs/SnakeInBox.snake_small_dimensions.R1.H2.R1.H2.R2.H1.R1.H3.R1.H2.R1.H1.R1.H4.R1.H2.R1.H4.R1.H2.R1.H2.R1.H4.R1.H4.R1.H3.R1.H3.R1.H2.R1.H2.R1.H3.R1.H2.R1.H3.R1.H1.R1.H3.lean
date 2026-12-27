import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s32749 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359083) (lf 8560226089090658467876) (lf 90119)) (node (lf 1318945) (lf 927837185984806956) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 124803965747212) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 6789194530728616263694) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 117656670355500) (lf 1153025970560024632) (lf 1138699)) (node (lf 15637749927) (lf 810743594062610478) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1130507970812559392) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056403) (lf 828743701471100948) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 138547391594550) (lf 122060286951512) (lf 1543675923)) (node (lf 1466419) (lf 918833287546896436) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 1022431477776384068) (lf 14564237461) (lf 14564237461)) (node (lf 9445881521099733975230) (lf 855766398747000854) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738707987) (lf 1135032459483644004) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 8486484160886587736122) (lf 4228341791) (lf 4228341791)) (node (lf 122609976598687) (lf 7231916387398939181068) (lf 122609976598687) (lf 122609976598687)) (node (lf 3457327) (lf 7674593220167616217120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3375485) (lf 7674701309857208188966) (lf 1204363)) (node (lf 8338730055520019054755) (lf 98963563118636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 124804099964942) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 1153025967741452302) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 140752388030520) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 8043618181331607306286) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 124805576359972) (lf 114912858300559) (lf 114912858300559)) (node (lf 2089207) (lf 5903651740395191353366) (lf 2089207) (lf 2089207))) (node (node (lf 10182836929063844724740) (lf 1135009369739460666) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 9298194940028278063156) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 1044959922079203408) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227913) (lf 1153040261929697302) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 927828389891768350) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216607263) (lf 8412697194487219961932) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 936825694481678348) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 7674674284960909033504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 86870478651422) (lf 7231952435987167510576) (lf 122887)) (node (lf 56628003282983) (lf 1135009369000722476) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 124809469132820) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 5903633724897170210836) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938927759) (lf 1135002772669693998) (lf 1153049060707205182) (lf 96217938927759)) (node (lf 34637770743823) (lf 9298122879135705120814) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 855780692867924016) (lf 1712209) (lf 1712209)) (node (lf 140753998905528) (lf 720658409925640214) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 84023517546404981246148614) (lf 1026933973798649934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 112157702848566) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7010402336126691033100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 1153012774407028762) (lf 3178773) (lf 3178773))) (node (node (lf 18144022421519) (lf 9297969747952281223198) (lf 18144022421519) (lf 18144022421519)) (node (lf 466993) (lf 9298185951520720978006) (lf 466993) (lf 466993)) (node (lf 1044961022799544484) (lf 5903633721598635327502) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178833) (lf 999906880153747488) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869320014184452) (lf 1134993976442454046) (lf 999907980739133488) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 117655261069356) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 1044959918186889238) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 7674584206371291693076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 8560262136579375169606) (lf 5435957261)) (node (lf 1450033) (lf 98963563135028) (lf 1450033) (lf 1450033)) (node (lf 114912656949392) (lf 1022435875017654328) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980590828) (lf 7010555464011580047382) (lf 16980590828) (lf 16980590828))) (node (node (lf 5972959257) (lf 1144031962022789206) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 7600977394952135344186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331868874) (lf 7231844329804901122060) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408159) (lf 1153049058291286042) (lf 3408159) (lf 3408159))) (node (node (lf 105014166282383) (lf 9298077834343338311710) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 9372081023002843512934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 6125039686479826386958) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 140748226527264) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 1044925280483508260) (lf 548875)) (node (lf 270353) (lf 1035923578652311596) (lf 270353) (lf 270353)) (node (lf 98531217821735768226848774) (lf 1022398488803180558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 792711605917188110) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 125353251864620) (lf 7674737348549831868472) (lf 9597722763)) (node (lf 12416589993) (lf 810743597954924590) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697804) (lf 1022435873407041568) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1728691) (lf 1153029266679037972) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 918836587625283642) (lf 17181687900) (lf 10403094675)) (node (lf 12550840499) (lf 927840486801653812) (lf 12550840499) (lf 12550840499)) (node (lf 14094467220) (lf 1044959921273897028) (lf 14094467220) (lf 14094467220)) (node (lf 17249059068) (lf 8560172038198548529174) (lf 17249059068) (lf 17249059068))) (node (node (lf 10671579283) (lf 1135033558995271782) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 9371972912422530613306) (lf 8523341879) (lf 8523341879)) (node (lf 1004422578034032798) (lf 8560081960708442816524) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424567) (lf 6789194540624220913696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 936839988132839462) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 112155286749228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 140754333843470) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 7674737325460087685134) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 918829990421299246) (lf 1153030369009254462) (lf 13758505101)) (node (lf 3288703013) (lf 9297996778346138517550) (lf 3288703013) (lf 3288703013)) (node (lf 131406606508239) (lf 1022413883576811558) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114783959) (lf 693636812161368086) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 963882479369502796) (lf 12147925139) (lf 12147925139)) (node (lf 101167217918116) (lf 918836583665713206) (lf 101167217918116) (lf 101167217918116)) (node (lf 122609976631495) (lf 124809469689944) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 1044957169407819798) (lf 3178765) (lf 3178765))) (node (node (lf 10805797005) (lf 1035914782559272990) (lf 10805797005) (lf 10805797005)) (node (lf 140200551768223) (lf 9298185946023162839116) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 999917873928011788) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 1153022670414479392) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1171591) (lf 86870478733342) (lf 8560118009296671146032) (lf 1171591)) (node (lf 56628540203047) (lf 981896874993221676) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1022407285433204758) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 7674539170375017906196) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 837768495663366196) (lf 8560226106682844512324) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 9371972905825460846638) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465169) (lf 936845487771353136) (lf 5436465169) (lf 5436465169)) (node (lf 1040507) (lf 6493992586751244533782) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 1135020364721520718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 117655261069366) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854838808) (lf 6493920523659648335884) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3293461) (lf 999895884634652698) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870935) (lf 86868935229470) (lf 34636696870935) (lf 34636696870935)) (node (lf 1441185969377509408) (lf 8486529214475047567450) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 7231799294908138962958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 999907979665391648) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646727) (lf 95666437472300) (lf 999913478297354288) (lf 1646727)) (node (lf 3288670247) (lf 119854284357676) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 6789194534027151147028) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956877) (lf 102263507337270) (lf 140752388145222) (lf 9731956877)) (node (lf 7583703087) (lf 7896044232040197341236) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 1130531062167699512) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884832141374) (lf 792716003963699222) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416393367) (lf 1035947769988956250) (lf 12416393367) (lf 12416393367)) (node (lf 483373) (lf 9298077849736501100602) (lf 483373) (lf 483373)) (node (lf 9224371956382669815962) (lf 999887087601975308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195173) (lf 7010501426313609642016) (lf 3195173) (lf 3195173))) (node (node (lf 105014032031887) (lf 981871587702292510) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490495683) (lf 1022399588180606988) (lf 13490495683) (lf 13490495683)) (node (lf 62129454227529) (lf 7231844330904412749838) (lf 62129454227529) (lf 62129454227529)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7010555472807673069606) (lf 1138821)) (node (lf 1335331) (lf 98959670804524) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1022407284896333838) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 7231952417295469838350) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 7516553221) (lf 999913478834225208) (lf 10403045515)) (node (lf 1400875) (lf 927837185984872494) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 140752723378208) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564533) (lf 999913476418306068) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 981886982408585274) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 9371909858729212428340) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 124807858061382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 1153030366324899862) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 139647037456496) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 1135009369001164858) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241853521) (lf 7674674273965792755724) (lf 6241853521) (lf 6241853521)) (node (lf 3211577) (lf 7674638256163890004000) (lf 3211577) (lf 3211577)))) (node (node (node (lf 172037) (lf 3441023) (lf 8560262118987189125158) (lf 172037)) (node (lf 125906229469349) (lf 138546787041324) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1022407285298987028) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 8560226076996030562318) (lf 8389501005) (lf 8389501005))) (node (node (lf 25840603750411) (lf 981880385204600878) (lf 8560226103384309628990) (lf 25840603750411)) (node (lf 90673421184014633310388236) (lf 918829989012013102) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439694991) (lf 1022425978204897318) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577798329) (lf 6125039690877872898070) (lf 16577798329) (lf 16577798329))) (node (node (lf 12147957909) (lf 1035940073541779532) (lf 12147957909) (lf 12147957909)) (node (lf 101167217803412) (lf 1035930175722176566) (lf 101167217803412) (lf 101167217803412)) (node (lf 122609976533143) (lf 127558583386204) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 6125039693076896153626) (lf 3293453) (lf 3293453))) (node (node (lf 10738679956) (lf 6862972508620426952734) (lf 10738679956) (lf 10738679956)) (node (lf 1144019321196232862) (lf 1144026463994773580) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 140752387670028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969849211738563002400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 139271) (lf 918821194462494750) (lf 7969849220534656024624) (lf 139271)) (node (lf 88859811120685952419553286) (lf 1144026463994478636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 1022421579084578838) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 6789122476433113088020) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574514024582) (lf 927840488210939956) (lf 140752388128836) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 1144009971320356910) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 1044959919931719728) (lf 7583965201) (lf 7583965201)) (node (lf 2089211) (lf 8560027923010472411158) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 981902375437156438) (lf 1677910037) (lf 1677910037)) (node (lf 4228341787) (lf 1135026961187029046) (lf 4228341787) (lf 4228341787)) (node (lf 1777817) (lf 6789077436038792790028) (lf 1777817) (lf 1777817)) (node (lf 3227927) (lf 8560117997202043240474) (lf 3227927) (lf 3227927))) (node (node (lf 10551816850933027127310) (lf 8412553054010376405022) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13624713411) (lf 1144034160576168026) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 999881590177972238) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342681) (lf 999913477223612448) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 98965106622508) (lf 1153040263674527792) (lf 1646725)) (node (lf 3825541157) (lf 125351842578476) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 124809469181978) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 7969786154746709934100) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 117656670355510) (lf 8560262142076933308496) (lf 10805715085)) (node (lf 7583703057) (lf 837768494254080052) (lf 7583703057) (lf 7583703057)) (node (lf 1728659) (lf 1022431477373730878) (lf 1728659) (lf 1728659)) (node (lf 141304358953151) (lf 7010591492808599076886) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 1135026961925505114) (lf 14563877013) (lf 14563877013)) (node (lf 8389091373) (lf 927843785336537146) (lf 8389091373) (lf 8389091373)) (node (lf 8389369933) (lf 7674584201973245181964) (lf 8389369933) (lf 8389369933)) (node (lf 3162407) (lf 738678305993293856) (lf 3162407) (lf 3162407))) (node (node (lf 122606218043535) (lf 9371972897029367824414) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369576645) (lf 1022408384273760268) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960214593576) (lf 720654011879129102) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424613) (lf 999895885305741348) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1153018272770555942) (lf 1138823)) (node (lf 12013838499) (lf 963869282075574316) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022424877082640398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 8560117990604973473806) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 138547391594540) (lf 122058139467832) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1144009971319881774) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758518798) (lf 1022421580024102948) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523800631) (lf 1044916484390486036) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1035930177937129530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639445) (lf 8486529193584326639668) (lf 3825639445) (lf 3825639445)) (node (lf 122610110882003) (lf 1022435876628267088) (lf 122610110882003) (lf 122610110882003)) (node (lf 3547567) (lf 8560226081394077073430) (lf 3547567) (lf 3547567))) (node (node (lf 14698373275) (lf 810734797835304990) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705567) (lf 9298086866831360507980) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520221225040) (lf 999906878811570188) (lf 193520221225040) (lf 193520221225040)) (node (lf 3506491) (lf 1153018272367902752) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 86870478536709) (lf 140748629180454) (lf 1220741)) (node (lf 1026919682161262724) (lf 981886979388424236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 1022424877485293588) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 122055320895502) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723237347941498886) (lf 1035923580867362862) (lf 1153040264614051902) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 8486430111093989425198) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 124809469280294) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248755897) (lf 7231844335302459260950) (lf 17248755897) (lf 17248755897))) (node (node (lf 47830836371475) (lf 1144026464464650316) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 927853678659469366) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 140753059471464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 7674566195271317061658) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 516129) (lf 1135020364117442638) (lf 516129) (lf 516129)) (node (lf 128108474179749) (lf 7674512145478718750734) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 1153025968949411872) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 981871589245796382) (lf 7674728336952530599984) (lf 335889)) (node (lf 127005338427555) (lf 113257214492716) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698537163) (lf 1022435872735952918) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 7674566191972782178324) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 1026919680147488820) (lf 999913479773749318) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 963869282075590708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 140754334122032) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14020088513050675347548) (lf 747680007689912342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 1144039658134208566) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191309338) (lf 6125039685380314759180) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162395) (lf 8560226083593100328986) (lf 3162395) (lf 3162395))) (node (node (lf 122606352326811) (lf 9371783745845017919518) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 1144039658134306916) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7010456380421731205134) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 8560262115688654241824) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 102263641554988) (lf 140752387964976) (lf 1384601)) (node (lf 7046897705) (lf 1135033558256893996) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1022408385615937568) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 1153018271562596372) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 125353251864630) (lf 140751447752784) (lf 14027071633)) (node (lf 97318457376912) (lf 7896125296833490157620) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569923) (lf 1044959920871243838) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 999900282412793878) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1269787) (lf 1269787)) (node (lf 8389042221) (lf 8486466146488078221370) (lf 8389042221) (lf 8389042221)) (node (lf 140202699612367) (lf 6494001588452941152268) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 6789149504627947126816) (lf 3309863) (lf 3309863))) (node (node (lf 8191075032088930599054) (lf 810743593928343596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 1022424876948422668) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241449) (lf 999889286759481358) (lf 15638241449) (lf 15638241449)) (node (lf 3457383) (lf 828752497564123172) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548871) (lf 3391851) (lf 1153035864822644772) (lf 548871)) (node (lf 2214846489) (lf 963865983540641836) (lf 2214846489) (lf 2214846489)) (node (lf 98530627489893313900199942) (lf 124809469067276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 7010555459613533536270) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 119855693643820) (lf 7674728341350577111096) (lf 1006739467)) (node (lf 11879653541) (lf 6862999539014284247086) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 1022424878290599968) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 8560117993903508357140) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 138547525812278) (lf 140751984623704) (lf 1812111379)) (node (lf 3691421747) (lf 9298077846437966217268) (lf 3691421747) (lf 3691421747)) (node (lf 14497235140) (lf 1022435875822960708) (lf 14497235140) (lf 14497235140)) (node (lf 9445881521099197104318) (lf 1153025968278323222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50031738707979) (lf 1144039658604183652) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 981886980865081402) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 7674638245168773726220) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522863) (lf 747685505248051232) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1153025969352065062) (lf 1335435)) (node (lf 1351717) (lf 1135006070465789996) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 124809469083662) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 882783598464761870) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 95666571755566) (lf 1153049060304551992) (lf 9887797121270128132100)) (node (lf 837765199679471754) (lf 8412553062806469427246) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609573945543) (lf 124809469263908) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655))) (node (node (lf 1243022085866012676) (lf 1144016568860000314) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740181) (lf 1135006070466281524) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1130531063778312272) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 122055857766422) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868939) (lf 963857187447603230) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911243935) (lf 8486484170782192386124) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 999913475881435148) (lf 843875) (lf 843875)) (node (lf 3195205) (lf 828750298540867616) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 783713205641134110) (lf 7674674293757002055728) (lf 188423)) (node (lf 30239724199971) (lf 1144016568389681196) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564335817) (lf 1044959918052671508) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 6493929535256949604372) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 1144009971790233646) (lf 999907982081310788) (lf 113810124955787)) (node (lf 34637770711055) (lf 8486484154289517969454) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 1022424879364341808) (lf 5436465229) (lf 5436465229)) (node (lf 135255501242552) (lf 999887088273063958) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 84023517546408279848181766) (lf 1035941173053407310) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655861) (lf 1135019264605519926) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7010555466210603302938) (lf 3195157) (lf 3195157))) (node (node (lf 34636831121431) (lf 837756396002263070) (lf 34636831121431) (lf 34636831121431)) (node (lf 466977) (lf 9298194958719975735382) (lf 466977) (lf 466977)) (node (lf 1062975421309026468) (lf 6493929531958414721038) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 8560172043696106668064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 1134993976576671774) (lf 1153030368069730352) (lf 1187975)) (node (lf 1035923583015338118) (lf 1135024762163740716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 140752723296278) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 999889287162134548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288604689) (lf 1135006071204577332) (lf 1153040265150922822) (lf 3288604689)) (node (lf 3288719405) (lf 1135006070465806388) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 124806918537272) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7231916392896497319958) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 1144031962157006934) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 8043699252721969889338) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331868826) (lf 7305631306099873546252) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490079) (lf 6125057710773940551712) (lf 3490079) (lf 3490079))) (node (node (lf 122606352326799) (lf 927828392173748254) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940559313576148996) (lf 1144052852273938544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 6493974567954688507918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408225) (lf 1044957170078908448) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 140752387866660) (lf 286739)) (node (lf 10805829785) (lf 95665028186156) (lf 10805829785) (lf 10805829785)) (node (lf 127008023060679) (lf 1022399588314824718) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 999895883829346318) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 125351036813319) (lf 999907981276004408) (lf 10403029131)) (node (lf 15637815465) (lf 9297969756748374245422) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 124805307924512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1126035161941164210) (lf 7674737328758622568468) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013707411) (lf 927843786880041018) (lf 140753058463836) (lf 12013707411)) (node (lf 12148170915) (lf 9298086853637220974644) (lf 12148170915) (lf 12148170915)) (node (lf 14497120404) (lf 140752723673156) (lf 14497120404) (lf 14497120404)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 10671579275) (lf 1144040758250029158) (lf 10671579275) (lf 10671579275)) (node (lf 4228243487) (lf 1035930176393625658) (lf 4228243487) (lf 4228243487)) (node (lf 1144036915530088606) (lf 1153018271025725452) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3473719) (lf 7010555469509138186272) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3359103) (lf 999913477626265638) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 119852807667756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1022399588717477908) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 1153030365788028942) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 918829990555516974) (lf 7969930293024530235454) (lf 918813498284261508)) (node (lf 26941055082509) (lf 9371783754641110941742) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 1022418281623388198) (lf 122609573945487) (lf 122609573945487)) (node (lf 16577781975) (lf 8559982887014198624278) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220755) (lf 981896877879017548) (lf 1220755) (lf 1220755)) (node (lf 101167217918100) (lf 927843783054671926) (lf 101167217918100) (lf 101167217918100)) (node (lf 122609976631447) (lf 1044959922616074328) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195149) (lf 140752387751958) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 86868935147550) (lf 10403094669) (lf 10403094669)) (node (lf 105015844126878) (lf 1035940071998275660) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 8560262104693537964044) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 7231979448788838760480) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 837756401035460638) (lf 1153022671488221232) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1026932871938015276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1022408384944848918) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 6051252713483388846100) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 837768495797583924) (lf 1153035866970128452) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 1035923579323858990) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 1022435874480783408) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007707) (lf 6789140491931134230550) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 1135020364855738446) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 1135024762163740726) (lf 12416622745) (lf 12416622745)) (node (lf 1777879) (lf 7674512144379207122956) (lf 1777879) (lf 1777879)) (node (lf 3326229) (lf 1153018271965249562) (lf 3326229) (lf 3326229))) (node (node (lf 34636696870927) (lf 1134993975837900830) (lf 34636696870927) (lf 34636696870927)) (node (lf 1597507) (lf 1035947768579670106) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7674521152677973508110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 8560181050895361425440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187973) (lf 95666571690028) (lf 8560226095687728234544) (lf 1187973)) (node (lf 3825541159) (lf 1135026961187029036) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 1022425977399590938) (lf 51132727140365) (lf 51132727140365)) (node (lf 974965) (lf 7010555462912068419604) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 102263641554998) (lf 1153049061244076102) (lf 10805715087)) (node (lf 62125695672361) (lf 8043618184630142189620) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 140752723574840) (lf 1761491) (lf 1761491)) (node (lf 1720444884832075838) (lf 999895884366217238) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563877015) (lf 1035947770123173978) (lf 14563877015) (lf 14563877015)) (node (lf 1024059) (lf 8043708259921224646714) (lf 1024059) (lf 1024059)) (node (lf 6241869901) (lf 8560009903114404757516) (lf 6241869901) (lf 6241869901)) (node (lf 3227941) (lf 7231862355198526914592) (lf 3227941) (lf 3227941))) (node (node (lf 122606218076303) (lf 9298140884738121613342) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758931139) (lf 1022401787203895308) (lf 13758931139) (lf 13758931139)) (node (lf 62129454227497) (lf 7305631307199385174030) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539297) (lf 7010555471708161441828) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 7674638259462424887334) (lf 1204357)) (node (lf 2617548835) (lf 837768490630152236) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1022408384407977998) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 7674674275065304383502) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 8926396460) (lf 8560226100085774745656) (lf 11476787339)) (node (lf 3154485291) (lf 1026916379263418414) (lf 3154485291) (lf 3154485291)) (node (lf 43435743043599) (lf 1022408385884373028) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 8560226080294565445652) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1026922978548154426) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 981883682330198068) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419557713788998) (lf 124809469542470) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 7969930271034297679894) (lf 3416479) (lf 3416479))) (node (node (lf 14698111123) (lf 1144052852743716988) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148511) (lf 1144016568390123578) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241853473) (lf 828739303424589836) (lf 6241853473) (lf 6241853473)) (node (lf 3277113) (lf 792721501521838112) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3473791) (lf 1153040263003439142) (lf 303109)) (node (lf 810740302977712260) (lf 139646432886828) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 1022408384810631188) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 1153035863346249742) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 981880385338818606) (lf 1153035866567475262) (lf 43433863667727)) (node (lf 1433647) (lf 9298077843139431333934) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 1022431475763118118) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577667257) (lf 6493974572352735019030) (lf 16577667257) (lf 16577667257))) (node (node (lf 1482901) (lf 112159246647372) (lf 1482901) (lf 1482901)) (node (lf 34638441930791) (lf 102262098051126) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 17181728860) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 6493974574551758274586) (lf 3326221) (lf 3326221))) (node (node (lf 10738679948) (lf 783713204097630238) (lf 10738679948) (lf 10738679948)) (node (lf 139650795946142) (lf 9298185947122674466894) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280644) (lf 1153049057351761932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 855771896305139744) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598023) (lf 927828393717252126) (lf 855780692398161968) (lf 598023)) (node (lf 96218610196643) (lf 981897974504865836) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698520779) (lf 1022424877619511318) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 7010483405318030360596) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 927840488345157684) (lf 1153049061109858372) (lf 1187857)) (node (lf 105015105872015) (lf 837768490630168628) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 140749300326448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056411) (lf 6494001593950499291158) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 981902375571374166) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 1035953265466703926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 7674521151578461880332) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 855768597770256410) (lf 3277079) (lf 3277079))) (node (node (lf 88521357615255) (lf 8486340030305348829214) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 1035953266137808996) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1153003977508569102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 8560226086891635212320) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 8925921324) (lf 122057602596912) (lf 1253521)) (node (lf 7046766629) (lf 1135032458745249836) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1044959918455324698) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 792714904452071444) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 117656804573238) (lf 1153040265822011472) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 9297996781644673400884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 1022435875420307518) (lf 14698602707) (lf 14698602707)) (node (lf 141304358887647) (lf 7231952421693516349462) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416458905) (lf 1144034161046044762) (lf 12416458905) (lf 12416458905)) (node (lf 434221) (lf 9298086856935755857978) (lf 434221) (lf 434221)) (node (lf 122610245099727) (lf 738667310877016076) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 999889287967440928) (lf 3211559) (lf 3211559))) (node (node (lf 122608365592727) (lf 1035914783230836766) (lf 122608365592727) (lf 122608365592727)) (node (lf 15369609413) (lf 1022413881831981068) (lf 15369609413) (lf 15369609413)) (node (lf 15638257893) (lf 999887087736193038) (lf 15638257893) (lf 15638257893)) (node (lf 3457381) (lf 8560081973902582349860) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 7674674288259443916838) (lf 1204359)) (node (lf 11476983971) (lf 981883680853491756) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1022425976594284558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 1153022669206519822) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 138547525812268) (lf 1044936275599786040) (lf 1155085)) (node (lf 12550791339) (lf 7527109347266800336942) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 1022424878559035428) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798679) (lf 140747421220884) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 102263507779642) (lf 1220629) (lf 1220629)) (node (lf 7852204085) (lf 1026919678603984948) (lf 7852204085) (lf 7852204085)) (node (lf 119311441748167) (lf 114355853819984) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 1153035863883120662) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 86865042833438) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307647519) (lf 9371873843126332932172) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520221224992) (lf 1153029266142167052) (lf 193520221224992) (lf 193520221224992)) (node (lf 3522875) (lf 7010591498306157215776) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 9060614149) (lf 140752387883046) (lf 1351813)) (node (lf 1026919682362613892) (lf 1026922976333217836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 140747018567694) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723245044590043142) (lf 95666438012974) (lf 122058542121022) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 927837188266770478) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1044959919260631078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638143161) (lf 7305631311597431685142) (lf 15638143161) (lf 15638143161))) (node (node (lf 47832447049751) (lf 1144026464598868044) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 981896874993221686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 5903597691702104670220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 720660608948895770) (lf 3260687) (lf 3260687))) (node (node (lf 18144022454295) (lf 7527082316872943042590) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228325425) (lf 1144027563506401358) (lf 4228325425) (lf 4228325425)) (node (lf 130307497435301) (lf 999880490666328078) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440975) (lf 7305793446681575456800) (lf 3440975) (lf 3440975)))) (node (node (node (lf 598033) (lf 1026907585519583262) (lf 882802290162434096) (lf 598033)) (node (lf 783718705347707014) (lf 1135020364117164076) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 124804636835862) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 8560009907512451268628) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 1035926879402246196) (lf 8560226107782356140102) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 981883680853508148) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 1022421581366280248) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754468946156) (lf 999890386807996438) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3825410069) (lf 117656804786262) (lf 3825410069) (lf 3825410069)) (node (lf 102816351084699) (lf 126451354222646) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 6493974566855176880140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 1153035864151556122) (lf 3195163) (lf 3195163))) (node (node (lf 88521357582479) (lf 7600977379558972555294) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530236715075) (lf 9372081021903331885156) (lf 55530236715075) (lf 55530236715075)) (node (lf 8781695141208057757862) (lf 693632414114856974) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490139) (lf 1153040262600785952) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 112159112134700) (lf 1153049059767681072) (lf 1646745)) (node (lf 11342766245) (lf 138546787516460) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1022413883174158368) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7010591491709087449108) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 126452897726518) (lf 1044957173300133968) (lf 14027202705)) (node (lf 11879694480) (lf 8043699249423435006004) (lf 11879694480) (lf 11879694480)) (node (lf 14698569875) (lf 140752723623998) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 8560117995003019984918) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32437673615379) (lf 125353251962980) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564735) (lf 963872582355566650) (lf 1564735) (lf 1564735)) (node (lf 122610245034143) (lf 7674593209172499939340) (lf 122610245034143) (lf 122610245034143)) (node (lf 3457325) (lf 7010510433512864399392) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627843104910) (lf 95661135872044) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 56630687899719) (lf 1022425976460066828) (lf 56630687899719) (lf 56630687899719)) (node (lf 1049465172316979368) (lf 1153011674090078222) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506535) (lf 8560118002699601379364) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 999917875538624548) (lf 155659)) (node (lf 2214846489) (lf 981880382318559276) (lf 2214846489) (lf 2214846489)) (node (lf 98531217785703672605851654) (lf 1044959917515800588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 7674638246268285353998) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 119855827861548) (lf 882806688208945208) (lf 1812045835)) (node (lf 12416524453) (lf 7527082325669036064814) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697860) (lf 1022425977802244128) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 139646903238710) (lf 140752388292696) (lf 1812127763)) (node (lf 3959857203) (lf 9371864822732938641460) (lf 3959857203) (lf 3959857203)) (node (lf 14497235092) (lf 124807723843652) (lf 14497235092) (lf 14497235092)) (node (lf 9408965512754617893054) (lf 7674728322658879438870) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10404224882845061103626) (lf 1144039658738401380) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 140202699514015) (lf 7969786150348663422988) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211569) (lf 8560036935707285307424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3416479) (lf 8560181054193896308774) (lf 1597579)) (node (lf 55528894341157) (lf 1144013269854748716) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1044959917650018318) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 999906878945787918) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797121270329483268) (lf 837765197128482862) (lf 7674737351848366751806) (lf 9887797121270329483268)) (node (lf 26941055131661) (lf 8486340039101441851438) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967751) (lf 1044959919126413348) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023639) (lf 7010456384819777716246) (lf 2023639) (lf 2023639))) (node (node (lf 1243022086067363844) (lf 1144016568994218042) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 99517816152213) (lf 1144013269855240244) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 140752723771472) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 1044917583902113814) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 981871586225520670) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 981896876469731404) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 8560226075896518934540) (lf 1876195) (lf 1876195)) (node (lf 3227973) (lf 999900283083882528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 810734803271188510) (lf 828759094633889840) (lf 319495)) (node (lf 56628003266595) (lf 927853678659469356) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 6789077440436839301140) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198697611) (lf 1144009971924451374) (lf 8560181070686570725444) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 981880383795314734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 936845486160740400) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753059381432) (lf 8560009908611962896406) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 118208171532435) (lf 113258624057422) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 113257214492726) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 999877191997177868) (lf 5973401673) (lf 5973401673)) (node (lf 3227925) (lf 7674638252865355120666) (lf 3227925) (lf 3227925))) (node (node (lf 34636831121423) (lf 918821190502891550) (lf 34636831121423) (lf 34636831121423)) (node (lf 401441) (lf 1135024762163953750) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 6789077437138304417806) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 1144001175697211422) (lf 7969930285327948841008) (lf 1253511)) (node (lf 1384489) (lf 1144031961552699436) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 1022405086678351898) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992432) (lf 8560027921910960783380) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 122059078991942) (lf 5436088337)) (node (lf 62125695688749) (lf 7527109350565335220276) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 124809469427768) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141422) (lf 7674638250666331865110) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10268893333) (lf 1026940570734198874) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 8486421110491804434490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 7674566187574735667212) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522847) (lf 6493992592248802672672) (lf 3522847) (lf 3522847))) (node (node (lf 122608365609119) (lf 9298086841542593069086) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940561512599404548) (lf 1022395190134030348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273498697) (lf 6789122473134578204686) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473761) (lf 140752387833888) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 1153049058962374692) (lf 548899)) (node (lf 10805829777) (lf 1135002771930857516) (lf 10805829777) (lf 10805829777)) (node (lf 118211393151171) (lf 1022401787338113038) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 8560081961807954444302) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 125353386082348) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 15637881001) (lf 837765192095285294) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027648652) (lf 124809469231136) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389566565) (lf 999907978860085268) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 963872583899070522) (lf 140753059430504) (lf 14161191059)) (node (lf 12148170899) (lf 963869283820683316) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022431477910601798) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 999907978994302998) (lf 3195139) (lf 3195139))) (node (node (lf 12550660251) (lf 138547391594608) (lf 12550660251) (lf 12550660251)) (node (lf 8523341871) (lf 9298194943326812946490) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530023070) (lf 7231952416195958210572) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506487) (lf 7231916398394055458848) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 125351036895276) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 1022401787740766228) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 936826793993306126) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 927837189810274350) (lf 936853182272372798) (lf 1171471)) (node (lf 3288702989) (lf 7600977388355065577518) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967695) (lf 1022421580158320678) (lf 131405666967695) (lf 131405666967695)) (node (lf 17249001689) (lf 1153006177068728342) (lf 17249001689) (lf 17249001689))) (node (node (lf 12147925139) (lf 981896878013235276) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 981886979388424246) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118211661586583) (lf 140752723837016) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 1153049058022850582) (lf 3244301) (lf 3244301))) (node (node (lf 10805747853) (lf 1134993975837818910) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044462) (lf 9298194953222417596492) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 122055186677772) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7305766425083811184672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 837756401169678366) (lf 7231979457584931782704) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 112157702848556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1022413882503069718) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 6125039689778361270292) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 918833288956182580) (lf 122058944774212) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 9298194936729743179822) (lf 105015240155279) (lf 105015240155279)) (node (lf 7583965261) (lf 124806381666352) (lf 7583965261) (lf 7583965261)) (node (lf 1007675) (lf 7010501420816051503126) (lf 1007675) (lf 1007675))) (node (node (lf 963857191877664902) (lf 1144027563976278094) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 1035947767908483126) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 5903633720499123699724) (lf 14564384969) (lf 14564384969)) (node (lf 3162391) (lf 7674674281662374150170) (lf 3162391) (lf 3162391))) (node (node (lf 34636696838159) (lf 1144001175226859550) (lf 34636696838159) (lf 34636696838159)) (node (lf 4765294659) (lf 9371981937213971415130) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7969669057857863204878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211609) (lf 1153030366995988512) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253509) (lf 98964972404780) (lf 1153035865627951152) (lf 1253509)) (node (lf 7046766631) (lf 1144034160575987756) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1022431474957811738) (lf 51132458639373) (lf 51132458639373)) (node (lf 958547) (lf 7231916391796985692180) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 112159112134710) (lf 972891874896052304) (lf 11879456911)) (node (lf 7583703085) (lf 8412553066105004310580) (lf 7583703085) (lf 7583703085)) (node (lf 1794259) (lf 1022424880303865918) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529086) (lf 8560081966206000955414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 119855828041818) (lf 10805780629) (lf 10805780629)) (node (lf 3959857197) (lf 8412643141396086767674) (lf 3959857197) (lf 3959857197)) (node (lf 8389369947) (lf 6789140486433576091660) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 7305649331493499338784) (lf 3260709) (lf 3260709))) (node (node (lf 122608365592731) (lf 8486529181489698734110) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369543875) (lf 1022405085738827788) (lf 15369543875) (lf 15369543875)) (node (lf 13282128667113555558440) (lf 7674566188674247294990) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375461) (lf 7674638258362913259556) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 792724800056721446) (lf 1335429)) (node (lf 11208532131) (lf 918833285130780716) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022413881966198798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 828740402936217614) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 7516553223) (lf 1153035866164822072) (lf 11476885643)) (node (lf 3959808043) (lf 95665028251694) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 1022413883442593828) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800679) (lf 1153035863748902932) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1026922978682372154) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 9298140896832749518900) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1044959921408114758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3482023) (lf 936831192039817238) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 1144052852877934716) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 9372080998813587701818) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241787937) (lf 8560117989505461846028) (lf 6241787937) (lf 6241787937)) (node (lf 3309881) (lf 999895885037305888) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3506559) (lf 122056931508262) (lf 565253)) (node (lf 1026913085091496068) (lf 918836583665713196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 1022413882368851988) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 999917874062229518) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 1026916381478387758) (lf 972881979291402302) (lf 81604190059559036492267526)) (node (lf 26941189349415) (lf 8043708253324154880046) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 1022435873809694758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248887001) (lf 6789122477532624715798) (lf 17248887001) (lf 17248887001))) (node (node (lf 1237015) (lf 1135019265209892940) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 1135009369000722486) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 127558584352872) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383))) (node (node (lf 10335977612) (lf 9297942726354516951070) (lf 10335977612) (lf 10335977612)) (node (lf 516153) (lf 1035941171509903438) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280612) (lf 5903624714399380570126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 999903581618815008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598021) (lf 963857190736281630) (lf 8560145030894435418160) (lf 598021)) (node (lf 127004935774371) (lf 1026933971449659436) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980235) (lf 1022425977131155478) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 7231844334202947633172) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 981883683739484212) (lf 7969930297422576746566) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 918833285130797108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858316945) (lf 140752723509296) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056379) (lf 7010510428015306260502) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 1026938371710943318) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 125351842578486) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388745191374922) (lf 8559964867118130970636) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293463) (lf 1153025968546758682) (lf 3293463) (lf 3293463))) (node (node (lf 88521357615247) (lf 837756399626174494) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 9298194966416557129828) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 5903651735997144842254) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 1153035864554209312) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 9060139052) (lf 1044931877553274928) (lf 1384593)) (node (lf 3825606697) (lf 1144039658134208556) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 140752723329050) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 999895884231999508) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 119855693643830) (lf 122059750080592) (lf 14026940557)) (node (lf 97318457376912) (lf 9371783757939645825076) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 124809469476926) (lf 14430134467) (lf 14430134467)) (node (lf 141304358887615) (lf 7674674279463350894614) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14563942553) (lf 1144034161180262490) (lf 14563942553) (lf 14563942553)) (node (lf 1024053) (lf 8043744288718243676218) (lf 1024053) (lf 1024053)) (node (lf 140202699612375) (lf 999889286625263628) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227943) (lf 8560027928508030550048) (lf 3227943) (lf 3227943))) (node (node (lf 122608365592719) (lf 1134993975838375966) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412634141899923931268) (lf 1022418279878557708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 8560009904213916385294) (lf 15638257865) (lf 15638257865)) (node (lf 3408231) (lf 1153018272636338212) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 828753597075750950) (lf 1335431)) (node (lf 12013854883) (lf 1026919677798285356) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1022431474152505358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 7674701296663068655630) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 139646903238700) (lf 140749837140024) (lf 9887652990688889487364)) (node (lf 11745452171) (lf 7600896323561772761134) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1022425978070679588) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798647) (lf 140752387735572) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836929063844724740) (lf 102263641997370) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9298185932829023305780) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 124808529150032) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 999917874599100438) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776331) (lf 837756396002181150) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216672815) (lf 963882477960216652) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520221159456) (lf 1153030365653811212) (lf 193520221159456) (lf 193520221159456)) (node (lf 3350935) (lf 7231952427191074488352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 139647037456389) (lf 1153049059096592422) (lf 1613957)) (node (lf 1368103) (lf 1035930175722176556) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 138554371768524) (lf 140752387686414) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 81605370723245044522893318) (lf 95666572230702) (lf 140750239793214) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 9298086850338686091310) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 140752723427366) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753999036632) (lf 7674566193072293806102) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 84022336846697872777953286) (lf 963883579015348302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 1026932871938015286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 6493893502061884063756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 999887088541499418) (lf 3293455) (lf 3293455))) (node (node (lf 18144022454287) (lf 7896017198347805163550) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228325409) (lf 981902374027870294) (lf 4228325409) (lf 4228325409)) (node (lf 1062977070778040516) (lf 1153002877996924942) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457359) (lf 7674728328156437577760) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598041) (lf 1035914784774340638) (lf 1153029268558086192) (lf 598041)) (node (lf 8486285992611741450374) (lf 981902372551442476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 122055857823766) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 98964972896308) (lf 1153035867104346182) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1026919677798301748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912791199888) (lf 1022424879901212728) (lf 114912791199888) (lf 114912791199888)) (node (lf 140754468946156) (lf 1153012774138593302) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5972893717) (lf 1135024762768031830) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 138546787516470) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066907) (lf 6789122472035066576908) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 140747823874074) (lf 3244315) (lf 3244315))) (node (node (lf 105014166282391) (lf 8043699237328807100446) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505183301) (lf 1135033558256975974) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1153006176531857422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 122056528855072) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 112159246352428) (lf 7674701319752812838968) (lf 1646761)) (node (lf 11879653543) (lf 139646433361964) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022418281220735008) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 7231952420594004721684) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 8926396470) (lf 140752388227152) (lf 7674638256168252850316)) (node (lf 97318457376912) (lf 8412634130898297126964) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564352197) (lf 140754334236734) (lf 14564352197) (lf 14564352197)) (node (lf 9445881521099734106334) (lf 1153022669743390742) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50029859659795) (lf 125353386180708) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228341815) (lf 9298122885732774887482) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612319) (lf 6789194529629104635916) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408175) (lf 7231871362397781671968) (lf 3408175) (lf 3408175))) (node (node (lf 8191210140627843072142) (lf 837765192095219756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 56630151012419) (lf 1022431474018287628) (lf 56630151012419) (lf 56630151012419)) (node (lf 909421) (lf 6494001589552452780046) (lf 909421) (lf 909421)) (node (lf 3539303) (lf 1153025969217847332) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 122056797290532) (lf 286731)) (node (lf 270367) (lf 1026916379263352876) (lf 270367) (lf 270367)) (node (lf 98531217821732469624815622) (lf 140752723214348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 7969786151448175050766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812062219) (lf 125351036813317) (lf 8560172056890246201400) (lf 1812062219)) (node (lf 15637749925) (lf 7600869301964008489006) (lf 15637749925) (lf 15637749925)) (node (lf 936861435992506508) (lf 1022431475360464928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 1153025968144105492) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 918836587491065914) (lf 1153049062452035672) (lf 10134659219)) (node (lf 3959873587) (lf 8486430114392524308532) (lf 3959873587) (lf 3959873587)) (node (lf 118761350267028) (lf 124809469526084) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249067261) (lf 882787996511272982) (lf 17249067261) (lf 17249067261))) (node (node (lf 10404368998033136959498) (lf 126452897808486) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228309023) (lf 8486529196882861523002) (lf 4228309023) (lf 4228309023)) (node (lf 1144036915530088654) (lf 792710506405560332) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3408183) (lf 1153012774809681952) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1153030367398641702) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 102258474139692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 140752723230734) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 1153029266276384782) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758472331) (lf 837765197262700590) (lf 891817185998585918) (lf 13758472331)) (node (lf 3020251149) (lf 837765195719196718) (lf 3020251149) (lf 3020251149)) (node (lf 114912858267791) (lf 140752723410980) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114783975) (lf 7674539171474529533974) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876947) (lf 927853682484691020) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 124809066020952) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 140747555438614) (lf 3326217) (lf 3326217))) (node (node (lf 10805797013) (lf 1026907583170314270) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866527) (lf 1026932872743518284) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 1153035863212032012) (lf 1892579) (lf 1892579)) (node (lf 3260741) (lf 8560118000500578123808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 581639) (lf 810734803405406238) (lf 999900284157624368) (lf 581639)) (node (lf 56628540137507) (lf 963882476215304236) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638143177) (lf 1022405086409916438) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 7674521155976508391444) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198828687) (lf 98965106638900) (lf 999913479639531588) (lf 113811198828687)) (node (lf 97318524510351) (lf 9298140893534214635566) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965263) (lf 1022431476434206768) (lf 7583965263) (lf 7583965263)) (node (lf 1024123) (lf 1153009475603660822) (lf 1024123) (lf 1024123))) (node (node (lf 711652314142883974) (lf 113258758275150) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 1135020364117164086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973401625) (lf 1152999579327774732) (lf 5973401625) (lf 5973401625)) (node (lf 3277077) (lf 792718202986954778) (lf 3277077) (lf 3277077))) (node (node (lf 17044242358287) (lf 1026907583170396190) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825606689) (lf 1144031961552912470) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 7010438366023221690382) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 891800693324169248) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384583) (lf 1144001175831429150) (lf 936845485690978352) (lf 1384583)) (node (lf 2751782949) (lf 1026940568519524396) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 1022407285701640218) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510795824) (lf 7674593213570546450452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 140750776664134) (lf 5436219409)) (node (lf 3288719401) (lf 7600896326860307644468) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 1044959920468590648) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529086) (lf 7969786155846221561878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1026940570868416602) (lf 10805780631) (lf 10805780631)) (node (lf 483381) (lf 918836586081779770) (lf 483381) (lf 483381)) (node (lf 1126020317460381850) (lf 720652912367501324) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178789) (lf 6789140497428692369440) (lf 3178789) (lf 3178789))) (node (node (lf 122606218076311) (lf 963857189192777758) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940561512800755716) (lf 1022398488668962828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 7010483402019495477262) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490145) (lf 1153049058693939232) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 6789194543922755797030) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 1144009971319816236) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 1022405085873045518) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 1153018271159943182) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 126452897726508) (lf 936849883737489464) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 918829986595913774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1044959918857977888) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 7969930269934786052116) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 981886982274367546) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022435875957178438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675))) (node (node (lf 14698143899) (lf 138547525812336) (lf 14698143899) (lf 14698143899)) (node (lf 8523341855) (lf 9371981919621785370682) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915261587614) (lf 7305739392490930634764) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3522871) (lf 7305703374689027883040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106501) (lf 3408255) (lf 1153035864956862502) (lf 106501)) (node (lf 125906229436579) (lf 7516635180) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1022405086275698708) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 999913476015652878) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603766799) (lf 963865986829303854) (lf 999913479236878398) (lf 25840603766799)) (node (lf 3020201997) (lf 8043699246124900122670) (lf 3020201997) (lf 3020201997)) (node (lf 122609439695047) (lf 1022424878693253158) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577798361) (lf 6051252714582900473878) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253525) (lf 1026932874152804428) (lf 1253525) (lf 1253525)) (node (lf 99517749035156) (lf 1026922976333217846) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804653068487) (lf 15235530844) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 87971266199692) (lf 1144001175226777630) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044446) (lf 1135019264605814860) (lf 139650796044446) (lf 139650796044446)) (node (lf 64328477483045) (lf 140746884349964) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211591) (lf 7674701306558673305632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 918821194328277022) (lf 7674701315354766327856) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 1135019264605519916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 1022418280549646358) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 6493974571253223391252) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574581174406) (lf 918833289090400308) (lf 140750642446404) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 1135002771931398190) (lf 131404458762415) (lf 131404458762415)) (node (lf 7583965257) (lf 124809469362224) (lf 7583965257) (lf 7583965257)) (node (lf 2072827) (lf 999889287296352278) (lf 2072827) (lf 2072827))) (node (node (lf 963857191810515078) (lf 1144027564110495822) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 119854284357686) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 6493929530858903093260) (lf 1777865) (lf 1777865)) (node (lf 3211543) (lf 828747000005984282) (lf 3211543) (lf 3211543))) (node (node (lf 10551816850933027127318) (lf 7896044219945569435678) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 13356277955) (lf 1135026961187209306) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 675618015605342222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227993) (lf 936836689597956128) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384581) (lf 98959536521223) (lf 999917876343930928) (lf 1384581)) (node (lf 3288670245) (lf 1035953265466703916) (lf 3288670245) (lf 3288670245)) (node (lf 59929625468941) (lf 124804905271322) (lf 59929625468941) (lf 59929625468941)) (node (lf 958515) (lf 7674638249566820237332) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 113258757996598) (lf 999917878491414608) (lf 14026940559)) (node (lf 7583703081) (lf 8486340042399976734772) (lf 7583703081) (lf 7583703081)) (node (lf 1728707) (lf 1022425979815510078) (lf 1728707) (lf 1728707)) (node (lf 141304358953183) (lf 1153018271696814102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416393365) (lf 1135026961791287386) (lf 12416393365) (lf 12416393365)) (node (lf 8389091381) (lf 8486430117691059191866) (lf 8389091381) (lf 8389091381)) (node (lf 68725718605901) (lf 7231862344203410636812) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309861) (lf 7674584212968361459744) (lf 3309861) (lf 3309861))) (node (node (lf 105014031999119) (lf 9298185920734395400222) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758963909) (lf 1022407284762116108) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960348811304) (lf 7969714093854136991758) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391845) (lf 792723700545093668) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 8560081975002093977638) (lf 1597573)) (node (lf 11476967587) (lf 927840484519739436) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022418280012775438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 999900281875922958) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 9060614188) (lf 999917876880801848) (lf 13624369291)) (node (lf 3154468875) (lf 1135002771930923054) (lf 3154468875) (lf 3154468875)) (node (lf 12322920481182758551566) (lf 1022418281489170468) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800663) (lf 8560262109091584475156) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1035930177802911802) (lf 14161240211) (lf 14161240211)) (node (lf 3825639461) (lf 9371927873127721943092) (lf 3825639461) (lf 3825639461)) (node (lf 12618104419007622332438) (lf 140752723689542) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 999913476552523798) (lf 3514795) (lf 3514795))) (node (node (lf 14698111115) (lf 783713199668428830) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 8412643151291691417676) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973352481) (lf 1153025967607234572) (lf 5973352481) (lf 5973352481)) (node (lf 3391803) (lf 8560081971703559094304) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3539327) (lf 1044926379995136038) (lf 1155205)) (node (lf 8412526037914533249156) (lf 963872580610506796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 1022418280415428628) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 1153040261392826382) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370651179753903570950) (lf 1026916381612605486) (lf 999917877283455038) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 8412643134799017001006) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 124805710577702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248886969) (lf 7010483406417541988374) (lf 17248886969) (lf 17248886969))) (node (node (lf 47830836387863) (lf 1135019265344110668) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 1144016568389681206) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 17181728990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 7010483408616565243930) (lf 3211535) (lf 3211535))) (node (node (lf 10738630796) (lf 9371729702649489375262) (lf 10738630796) (lf 10738630796)) (node (lf 516145) (lf 9298194954321929224270) (lf 516145) (lf 516145)) (node (lf 107598678076771388835266596) (lf 6493920524759159963662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 8560145022098342395936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 981871589111578654) (lf 1153025970023153712) (lf 204817)) (node (lf 127005338443943) (lf 1035941170838618156) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 1022431474689376278) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 7305631310497920057364) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 981883683873701940) (lf 936857580318883910) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 927840484519755828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 140749300523056) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072701) (lf 7674593214670058078230) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1035945570965700694) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 1135032458745249846) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191374874) (lf 6051252709085342334988) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326231) (lf 999913476820959258) (lf 3326231) (lf 3326231))) (node (node (lf 105014166282395) (lf 9297996769550045495326) (lf 105014166282395) (lf 105014166282395)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 6493947546356924235790) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440987) (lf 999917875270189088) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 102263507337260) (lf 140749300269104) (lf 1646737)) (node (lf 7046832169) (lf 126451354222636) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1022407286104293408) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 8560081965106489327636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 119855827861558) (lf 1044949469739319376) (lf 11879587985)) (node (lf 11879694504) (lf 7600977391653600460852) (lf 11879694504) (lf 11879694504)) (node (lf 14430134419) (lf 138003609010238) (lf 14430134419) (lf 14430134419)) (node (lf 141304358756543) (lf 828744800982728726) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 1024045) (lf 8412679170193105797178) (lf 1024045) (lf 1024045)) (node (lf 122610245099679) (lf 1153011673955860492) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260711) (lf 6494001599448057430048) (lf 3260711) (lf 3260711))) (node (node (lf 7010483411371519295630) (lf 1144001175227334686) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 1022421578413490188) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1153009475066789902) (lf 15638257833) (lf 15638257833)) (node (lf 3424615) (lf 7674674287159932289060) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 8560118003799113007142) (lf 1597575)) (node (lf 12013887651) (lf 1035926877187244076) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1022435872199081998) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 855762000700489742) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 139647037456428) (lf 1044957171689521208) (lf 9887797105876965343236)) (node (lf 12550758563) (lf 7896044228741662457902) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 1022431475628900388) (lf 122609573945547) (lf 122609573945547)) (node (lf 7986667575) (lf 1153049057888632852) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243006692703223812) (lf 1135009369605242938) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3557072917) (lf 1035926877858742324) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 124809469624400) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 8560262110191096102934) (lf 3211529) (lf 3211529))) (node (node (lf 120409073901723) (lf 918821190502809630) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672799) (lf 9371909871923351961676) (lf 69823216672799) (lf 69823216672799)) (node (lf 193519952724000) (lf 7969930265536739541004) (lf 193519952724000) (lf 193519952724000)) (node (lf 3522881) (lf 7305739403486046912544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 86870344433694) (lf 7010591507102250238000) (lf 1105927)) (node (lf 30239724216359) (lf 102262098051116) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 124804502618132) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 1153049057485979662) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 1135002772535476270) (lf 140752388079678) (lf 96216999387275)) (node (lf 25841409253391) (lf 963865985285799982) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1022418282294476848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753999036600) (lf 7969714098252183502870) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84023517438318590189256710) (lf 981897977524863054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 1035940071326974006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 6789041407241773760524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 1153009475872096282) (lf 3326223) (lf 3326223))) (node (node (lf 34636831121435) (lf 8412526032412612132894) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228259873) (lf 9371927891819419615318) (lf 4228259873) (lf 4228259873)) (node (lf 1062977070778040484) (lf 5682272792713718054926) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490127) (lf 882793494069411872) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598057) (lf 86870479208478) (lf 7674737344151785357360) (lf 598057)) (node (lf 1035920284480454790) (lf 1026938369496236076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 124809469149206) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 6789140490831622602772) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 98965107114036) (lf 999917877820325958) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1035926877187260468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791167120) (lf 1022431476971077688) (lf 114912791167120) (lf 114912791167120)) (node (lf 17181942010) (lf 6789194535126662774806) (lf 17181942010) (lf 17181942010))) (node (node (lf 3825475609) (lf 1135024762902249558) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 139646433361974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245001371) (lf 7010483400919983849484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 140752387784730) (lf 3277083) (lf 3277083))) (node (node (lf 122606352326807) (lf 918821192918990878) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953832472922519257092) (lf 1144040757645934694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 6051252710184853962766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 1044923081460252704) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 113258757996588) (lf 8560145035292481929272) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 1144052852273938476) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1022421579755667488) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 7674674278363839266836) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 9060614198) (lf 1153049061915164752) (lf 1204243)) (node (lf 11879645328) (lf 8486421107193269551156) (lf 11879645328) (lf 11879645328)) (node (lf 14564352149) (lf 1022425980218163268) (lf 14564352149) (lf 14564352149)) (node (lf 9445881521099734106302) (lf 7674701301061115166742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738740763) (lf 1135032459349426276) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 9371909862027747311674) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579599) (lf 7010555458514021908492) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440943) (lf 7305658338692754096160) (lf 3440943) (lf 3440943))) (node (node (lf 8191210140077751713934) (lf 918829986595848236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687883331) (lf 1022435872064864268) (lf 56630687883331) (lf 56630687883331)) (node (lf 893003) (lf 1153012773601722382) (lf 893003) (lf 893003)) (node (lf 3309929) (lf 999906880422182948) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p32749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24641b788da8e471c8c03052318576143c4574743903e1d0a917c061013a48b6395871ea457040409f522982d6051a3c4c81b0f11489e34888179036205c33b47cf90321f3a39ac81d0e6948961c183891669488e5ca836914fd1cae40f872aa44305d490fc0f700fd48761b58918a4370ddc1b58878a433248490bc3691135485622186bca42703e403f4aed86ea0dac57652118aa21b024b3c96712ca01fa391c723023e201c3a347c38e4220643e1476b90321daa907c983130a01fa906c0ef00fd482e0bb807ea41309bc113520781f2083c03d84dea38f1b4432e91c6a40b1b4435386550dfd44f62ce913d0fa547b634f91ec8db71b4c36d52038d9e1b6a900c0f7041d1f1e40d87c6a3ff13b42b051fd8fd21efa8fdc0fb00fd1e6e3d0879aa3f3110c29c47f990221fe28fbc4e50aa947d6366817f0ab146e636a83a50cba18842af845f08ba46e41b251878b46461a8f9c6950c921b928f8c0ed019546e618791b8a3df18643428566a3db04ec19f51eb880217228d7c71b235d47a61f5802ca3cf110403f51bd8daa44541b1911b061e0c448de4bdd8daa2f723acc81d0eb145ee8bd8060a22b1b5430f829f054244523cac7df0f2947962728514900b190c3724607900a181a8f1c6a90df946ee36a8689061e0c448dd856890471b542b1868906c91c4e3898822a3c31314333519f8d96112c318919ea3bf0a6c31051dd818e12ea8edc3f3090947663448504a3af1b5414d83a50cba0d7433e8704a3ab20b43e951af8d9615642ab8601235d1bae36486eaa26f193c375482b8daa44da3f3c6990dd11c6e363882b105e1c6c38988210faa475238bc7170fcd47562ac85570bfe19b436c51d3821e053a8e8c6430d321b928e7c4ef09e200b217dc6d5074e1c1217bc2fb00ea0bda76ac13b0736092476a453f8fa61c6c404866684a7094c16f45398a7e19ec29c46e78ca21b2434c839d0dcd473622d84570059472e36486950c921b9a2e6c5a30b9947262d3865708261aac2ef51c7874a1bfa8e2c28104f616fa401c5a70b560972400c71b1002181a3bec607058a200c412877c8fb71c5c3ed46e18daa1b828e1c6c923821b64410871b0fa620ac89351c1889a193c364866b0cda1b9426e8554a37f20943ea51bd88be46ee22e802c88a31154228802c89bb13743ea51b9862200b28dbc62b236b20ac38d880923670bb433251b1a31a20c28d7c6710dc946b62d485ab005946ae26390b2a3531a5c37247b790221eda8d3c19b033a00b28d2c823104a202a8d1cb1f10114686275853ca33f20bc38987d510561c6c410856f0db219b42aa51998b4e46628cec64323371b2437351998c1a16fa8cbc2ed0ccd46562d286370b7d464e10e8262a323031c14d83a305b5460614d82da8f07460441547198e321e0a8c7c3c106751dfe3bf918d90361fda8c5c2950589462614982e505892d6e5ad8606a30f10042e6518581e60bf2372c6c90dc9460e3e99181905a20823c0c8110f0145fe12d865904bd45f6026825b0cb2452a8bdc8070e4545e61e78416a2ef00ec13d8215046d45d6026827d0592096a086c4f30ac5042e086810b0d151486184835c8a331464290868aa2e745cc7c482791f2d45ce13a82771f4d45c601c816f00fd45be10a823487a7013c1e9844f082945b62d285a907e945ae7d684271f6d45968b28fc308523f4a8b4c6390bf5459e8b38fcb08423f0a8b3c427085a3eea257c4af07a610528b2c431085a3ef28b1c26904ee3e12297c04d0a5d4586026827f00fd14be12f802b083114a629785290d15457e21b84a309bd4576027843b00fd456e2f982369fcf3f9c3308fd4a2b33f8c37b8fe6a2af3e5437b8f98a2ab169c36886a70d15454e197834ca2a3069c197514f835a0cba3b4c81f0ed100560268014a29709ec8a5514d82e6083a8a5c04d042a097a8a4c0f301ea3e428a3c0f101ee35f200ac25f002a01fa3d6c81d0f591b7636786370db945163648699073e1bb28a1c44500fd450632f84bea27f2eac2cc513d905a1f8226ec713105d135e26b807709b9444e8898568a2431684348862f224144ee184832ea2731b3c37045bd8b4a16f289bc3610c1e1b8289ac75110321ce288bc6cf031e445c899c6cf0c1a1b82898c4ed225f1b4c2298566a25704cc0d851278d92193c22686e50ce2155288ec6cf17bb18ec370479f8e321e7a5e5d1270e2b2f7438a912b17152eae58f87e08e2b1b3c37086df0c1a183c31d8bab14ee1c5488e8bcaa25b04ec0e7512b86d229da88cc6d32231448e3699122a25316941f985c2a24f0ddc53b5125905e1e5e4128796a23313cc22c9118a24713cc22c8566a24308942db4bdf898616625e9c6d503320d825dac6c90fa61f5438d8713104220bc36c85fd0dc92d6e4128802963f20b441549f382660caa38ac635089615ac365836906e60ddc5c58b1f17ba1b5418486e10c121834307863706ba0d8c5e9837b02f206345ad85a113e62b2c10382930ab21f4c3ea87d90e361c4c38a87e10ec220142ce81d10c0e130426180ad0ca22ed45ef86f709752d6e14d8179089615ac36a86cb06e62c7c184835d06f60e945ad8bdf0ab21a643ed86e9223f1c5c41a511d8332446e2b3868906c544662b98560a22f13b42b351158ace444e27c84fb0059444622484010929443e039807905fd) (ReplayFast.packedGroup 6 0x1552968c3df0f3a0182967c43908761af2966cfdb1f9a143c76352cb85360b7a964c09101914b1e0838146a58b043c961c169028d4b0614685fa8ff7443c3e5c2890699126e22684e50fea1fec8df91fd0f96156c24d81c70a2d4afe16d82dd0532097a289c5130f8e1f5a95ec29b06b94aee57092b986e628ba95bc5fb0d794ad604880d0a5673c0c28790b8a5631d6c1ef52af8e1a1cda8edc63923b54ab604880caa5571974954c6a10df94a9e2a186c4a54b114c2b051e38cba478a951c4e5251b15ac94652a18ae24a7e31886d8a45b18e4916529d8c72114c8ed481d89862072947c6310ade4a3c8c186d8a53703bc06752998f7a1f6294bc65b23c54a5638b8598a527135c948c63b24054a3e272856f251b112c2aa528b9bee070c6e95289840e166a943c283047549c614585faa47f11342aa5239821e051a916c3f30b7948ae14a8352a4131a848c4c65b0df91eee3dd87c70a2502be0579188896f185425b51f7a066171c87151eb879e10628dcc6df25054626385870ea2b71824901511b805e48b2889c29b23714446142915a9d231b4c88948258d3647aa40fc6d522352076325911090331b2493848158da63a42408c6d5247d203e021922a8c93168c3244807809a48e23ffc28910291fbe36591f68fd300cc90447e78c8e4622129c29904a51f7e36487e68fa303cc17f45b38b4216ca2e4c5a30b9108a60198228845700cc11542278066089a1f2c03507c90f8601a83e087bf00d41ef43e3806a0f8a050c02f0141028e01780a2813b00bc04e409f805e027a052c02f014905060218140827f010c09f41438086050a09ec043027904860188120816b010405a40b9808202e205bc041016d02f602080bc8177010405d424d808a0932127c045049d092e022824a824b00c409243e7806a0f9a116c033045909460228250824700c4091411f8062047a202c0470809101e02384068807011c2014409808e1022374c6c90dd11ece41287ee801f201c00747a7900e1e9a3bbc8070eed1db6403876c8e5f201c397473b900e1cea3d8c8070f651e9640c87a48eeb20643ba475190321d423a2c8190e891e8640c87b08f1f1e843c747658f421d923e5c7e90f951ee63f487b88ec71fa43b146079022181a3d5c811101d1e763ce87aa8f8b1e743e847b58f3a1f123d1c79d0f691de63ef87fe8ee31f7c3bc476f8fbe1dba386c81f0e191d6e40f87a28e4f207c3ad470b903a1c2a392c81d0ee1018639380608e3f1c94030471d8e3e0182387c71d00c1003e387800e8e231c44007470d8e1a003a3eac82f104a1f542ad51378d9244da1a9c6cd06a51b6636386d88ab31b2c2ac455b8d96156a2aac6cb0aa9155e36585568b6b16842da45b78b4216da914c04b245147c602491f0a3c71b448f15193809a464a8bec27b22f945fe026917ea38b16948e25179809e45e28c8c65f2321474e02591d2a50b193c8d4410d8da60432290c6d50a4112be02784aea2df09ec8b7514981e2452212dc04d04b50976026825c84bf013412f4263809a098a20cc04f08311076027841c882f013c20b4415809e105220dc04f08351c0636887008dff1b4437f47038da21c0a37ec6d10df91c16368870484c301341304235807608d22b2c6d30ac9158e369856286cb1b541b245698da615a22b0c6d30ac1159e3698566a3ff1b4c8ff46df8d9e1b7a110c5ab04410f5e2d483d6819b012406640d1809203422efc5a70bbd052602581488297012c0a5414f8096053a0a6c04b0299033e02480ce8193012406440cb8092032a055c0370155051e02581468b7f16942df45c18b4a17022eec5a70bb9176e2d385da8bb3169c2ec45d78b4e175a119c03b046508ee01d823a846f00ec11b4239807608e21fac03d07e90d7636a835c86bf1b541af43618daa0d821b1c6d506c5170e2d285c29d1b00ec74651ef8da647ba401c04d100545b601e916ca5072d74940c377145d35de15682a91aed1c2e385800ea4ff038c0738fa0823b018408e87430e3d40f681e8661205d49f693e82e905da283293ecacf05c629ea93dc4190b520f5434552798d16046488f44f589ea13dc016511f8c36186404c91ac8f7f06dc0d8808b01551bb6364864f092e1bb488f87bea4ef19e435e52758092013416c5273809e14e2938c64d0d2a1bb2937c4490986125a850d0a1078e3f92936ce210576408a935c6a50a961b02934c54b0a71499e22d80c3013149960b581690d81498e33e92618d7a497e35f81770699497622784ba9d2313b43454e8d80ce007411b4dbb9d2236ec2488e8ca4b73eb46f384911f5d496679d8ec1038e37c292bc54f0d791fb658f87ec8b97168c326869d0492172a3bfc77f058949561bb836b10ed494e35091c68ef720443bd5251840e3242927c2251139493601c803b22762392925c039006e06ba3dec8110f794926189868aa48f1a242845245807200ec89d524386060d0c19d524184ce32ea91fc2c7059a0d92916c061245a029291ec67b007200f4284482d92de206e27685088fa71f4c41687e10b311fde3fb881b0f75209e2a585368fe720443f946498c921722390c8190e4201823e1c7c300c11fc63f8881b104d48ee0b4807ea4730b2412e474d903a1d3290fc7f90fb120560b9921e8cef209440a8676a38715b48e15237892248d6287893ca467)) (q (ReplayFast.packedGroup 6 0x3dec7cd8213063a04949d48226a7570aac0498fb100ba016c02f841f1f6e45ac2168fab079e140472993ab0e5a02740528005000e118408f83f50e8e16b43b68228a757024c7d8842d1f56140472993b900ba1d1408f80ff02023adc1edc5250295014e15580531f6e45ac218842d1f5e3eac0778de701060f3c0498fb1083e14042e793bf1ca604042d68eb707ea149426a92e480a74f1c7d584291f5e03bc6f380830556016c9d58075278e3eac2148faf01de379c029800b08423eb4155805f083e08a42d683dd00aa17142e993c11ef5015603a85fa80a7020c2108fad0556024c7d8805b00be107c04e872d0e521dac39a8053045208441098f7b0ba6097415993a1091e152c20d405388423eb402a8053083e16b41ed870b04263dec2e985faa78f0aac9e380050106379c0778faf01263ec402e805b0a02394c7d9811f08d61d1c39780a4a78f0aac0498fb100ba016c2808e53013a1cb43a293c5824a0c7435d8f9aa77f016c02f85cf001608a49d5c76b0e5a02722e7c0931f62017402d85011ca610ae04e8143a6b2047a049c42f084a3ebc7d6809301de379c0a193b72755050e2178faf012603d46af80ef1bce03ec7c5807508563eac2128fad079e10cc7db841f18fe3204230847708fa135420b85c50b9e174c3108f7b02864f0410882131ed24eee2dc823482870aac7b485b9042e08d2049d3bb1d6e10ac7d584251f5a0f3c027842f1f5e10cc7db93b900ba017c20f8c7f1902479c1408287051a0a2c7bd8f691f363e2c109833709b6118423f847708fa357c15593bf1bce129c20a84170a1a17142e7824f0c421dc40498755019606e40a153bf80b6017c15d8083277e092a26dd3b709b54eae2198fb708563eac2128fad079e107c1fa85b91ed216b42178faf00be105c26d85c50ba603d407d8f7b1abe3e2c10982bb27554f0e081811e81434e849d380a0a7570aac12693ab04514f0602d805f0576020c12693bf81424ef63958772a77710947d6841f085e3ebc2158fab079e3ed4251853108294ee620f85511f6210947d6842f1f5e01cc26f93b789463ed29dace53063a4eb29d9c80f27631d3c9d7c743023d4eb602e805f04564ea409253ab8e4a1d9a9d4c76f0e914e5e0419396a74f1cac39b53a59ca6017402d846108fe357c041811f26b2027a9d1c12126d204fa9d0c08301714e5e05b93970e6d4e7e35a8fb8a73b04140c3813f0ea21d729cdc41f091e108c2178fad1f620f3c20a93998a3e3ed29cbc72b013d4e5604480e901954e4e1418236a72304cc9c7c32b065e4e361428234a71707040a9937b020a1ce43a8813ea3cf00f48f3538995e60da4511538786e64e161b38a40a70702240554bc396f20dac5e15381a7024dd61b59374a7032df41bb8a36a6ff041409e537d81b2035c7c8537b810e02da8d8c0e501b6378a2f8c71f0ef217c234ac4f50a75192634a91cb236219228f5c43523d54de61098226a6ef0b3407682f4a6eb0da4531537386ee0dac1ba8a12a6e31bac5d5859ca6df059c0a6536d81d6033a9b5c12126d31d0c3a753678cae18829b2c65123354d8e0e38de6a6ab0e1c9aa5361853614829afc27322f54d761d2829b238e19f41b2535b86be0d8433e86170dfd4d663978746a6af0a6c1b2535582761a7c9a85353821e05229a8c34306060cf22fec83510521bac37485fd0cd61b629a7c20722594d365b884c316cd4d2e1d586fea693150c97953478cae1aac20985d6a68b089434885b4a6870e7c3ef53418c0a0d4a99fc3a10dd14cf606e80a4a67719741d28704a61b0c24986932ea6732c042618b08a66f0dd458051f5889647d28f6c24923d947fe38087030cfa47fa99ac6a10e014cce044802c8c6718cc36c53318d46177a997c30906bd4cb61508360a65717842ec5329860e47b2984c2492045479609d91e4a60b05ac0a652b98eca1f72941c44f0b114a0613f8260a3ff185c1ae49c9a5064c144e491b9a26647fa4e4cb4f250627242b5930893932724103928123722d7c1c79283260a3f7485d83af227218dc31d92b915c204cc184832b0d7205cc991850b041e13bc993c07707e94c9617b82e320e54c8e0998504a64313ac282531f87d6140a98ec07309c14c6e184832a9e3b3c740e08e34a633059c0a353178e861c7298ac19923794c1e0cc912ea60b4a0498384ed260a163c22c856703322ccc1b48a2ea60b4c1c2769304a627197c31053118dd22eac2cd530f86121a2a986c36305360eca3e1c7c309a54c2e3ed88350dd14c1e94093070b154c2688e8b40a60f13ac982c54b0a0a04cc95d52c7825e4b1a981c62d0d1a1b62940d1b925021c1c5ae5301853e4bfe15091cea5fb1ad4099850aa5f705cc03f51c58d46471297cc45323fd4bde8ff860d0db52ed635386550df91e0e5da85550bfe180436c87830dc94bd61c786e8a5e7178435e52f18bc20fdc2eb51c58be64712973c7db0aad47162eb85dd0c1219648e292e704b54bbe2768502a5db19642eb52eb843208ca974c63d0c414b9e10a85bea5cb0f3c20a52958ae24a84261929510514b8e2b884c321f147a6099830b23d21422970c6550d4e10e422385d6a5bf13ac28140bf853a02fc16d4fcd9faa3f342488df687c31ebc3ad83e0a5bb13ac34552db8502096a96cc16f06994b5e10e825aa5ab1e941f352d3a37e) (ReplayFast.packedGroup 6 0x4f56161824aa6cf0c7411343d3883210541e99366a7a705a435993d182964f3e08981110d151cfe3d1873ea79b4e7c38753cb82020482246d3310bf5121e246860d090d4f26187829f06c54f1e3ca8748a78b10841e6811f23f20f7a9e0c76f0f514efe2e3824ca777008c05553b98002027a9cfc74d0e4a04f412581b905660322850c0dd005e010c08087229bcf183c30f84888eaf05cc07591e6897b1e8c3ab44b7896e12f2640c6550e0917961c6837f070a2cda050c0a11fca179464090790d423dec87e90a10b2e4412640c5e500fa01dc9cf45e581423f94104820724124aac64084df09ae179483c82e905da379a640cfe521fa165c88290a1190145ae1ef879d0e6542868b586bb21414ede35086bca76b03ec27051f7a3ee441a9d6c0f509bd4e9625284e0801704f4005824aa73f4aac17e4d5fa3f2047a050cd5f273e034c07b80f101d643f426384cd1c7a41e46d882e905da020c050539f8d421c046af939f02ea083c0dc81d703ba07849d253ab85161afa9d2d0fd1ebe3cac71e84c709a213349bd8105010e1ce439b87450e561c9c04f81851b6206b474e836702454e7e6af90fd220a16448845095878242529cdc4ed031e158a9c1c43b0835497632d925ca70319ec28252a98cba0ea438152158c1218542444d5fa412357a8fcc79d0e9544460ae93c29abf4cd49038d5f074e077495480f909be18242218437240644428f1c6150c12122a888d1051e5643a428793809abf4a5c35487012222357c90380f903ba137c21b91f8a2d743f4330910ca2d343f42ca9108a22344446afcd5f05da0ba48f1929721fa131c5005111a2223f928aec07d00ea137a888cd5f040e4a5c26b82ed05e20ba43548de709be3dee22292149bcf03d47bd8de7010636c27bdc0ef1c79379e07a8461016a1cdc39580a51b61357e8f18c8185ee41e22f2c0fb09be174603e82fc894b11e42408620893b09c4019804302aa45ea1f2c05700b21e541a340bf8d461a2a049c4fd0d15014e02d805d2772024c7d880531f1602fc07d80ed01e63ebc6f38d5f084610a40418fad1f564e6c2808e531f664444235809f0e5a1ca43a28735023e02dc07f81010372052475b40bf80a63e2c9dc841f017e3eac216842108523edc7d68faf0516457401b83e509be1294253849d0916183c8b485d309b70b7c17c43e5817e3eac2148faf083e138205fc0531f164ee401e80bf1f5e108c2188fad1f6e0a2c8ae40bf807a014c7c580931f624ee420f80bf051601fc02580491d6e379c2808e5302024e9427040bfa2d60f9423080531f16107c01e93b9009e01fc1418f6904fa3dec10982891f3602fc6af8fb701263ec402e805b00be1404729831d275a04942f287410e8e1c94397824d013e0acc04080831bce129c06643e580a63e2c20f803d2772013c03f82831ed209f47bd821305123e6c1e780931f620fd428085ad27690f76074938280a7014c6af80bf01264e7c7d840bf883e3edc8b58431085a3ebc7d580f508fe136a029c3dd00a63da401d82e12772107c05f802700360f94143807f0ba2379c0778faf08524eec7d545d18036107c01d93b9050e01fc07f8029013602b407e85d11f5a10847d585b9274a0fd22e8c4f1083e31fc64091110ba14e6608a868a8ba30a1c0138029083217442f9868b061a08da1f2c41f1f6e45ac218842d1f5e3eac88893b725c902fe1ee80531ed20b8420f83e51f6e45ac2188faf017e01d413d93991bce129c26f53999ef63edc2168fab22d60f7472993b900ba016c20f808322220aec972848f01721ce40a587451d6e146e080811e817f45ac7db842d1f560f3c2188faf009e00ec9dc841f18fe320403f851b07ea16ec88891eb25ca195c24e8621042e1a8c01685d9017e096a888c09327323ec228dc0ef1bce394c0498fb1083e13549d292e50202149475b43e580a63da414380931f6231fc640851b1f5a10847d584fd0b721abc345821907ca08da28dc0931f621abc0298f6901263ec420f8c7f19024eac9df8fab2222146c9e0868a8a37013c344851b0be649ea888c0531ed20a1c9dc803b22ba10a47d780ef1bce444411a53c180a63da41f2c32107c94efe14380931f6231fc64084fd0b721a2c10c8234a757014c7b4828701263ec463f8c8127563eac27e85b90d164ef610c8236a757014c7b48287277200ec8ae84291f5e03bc6f382332223020c0298f6901263ec402d805f083e31fc640802b0422085410c8f7b0d160aec28d8fb3083211b42e2809f277a0932192c219064a08ca1f2c3c11f350f760298f690076024c7d893b900b6107c63f8c810a0213fc7d58fb3085a1084214846d1f6e3eb47d7828722ba03bc6f38083013e1cb43d2813307ba17443458219078244447cd43dd80aa16b41f283cb0a961062029d3c11f564eac155805307ba394c9df82811ef6084c1468f9b00b63ecc23680a50e5a1dac18b87e8a7830f7472980930a023ec29dfc03901263ec49dc915d1f5a10842808faa8e63017402d805f044e1dbc3a487310b9f0484002809c87bb4eac02982ab27724efc21583dd1f5a10847d591e70096012475b8de70202020c2e7442b80ba016c003800b08550f7602993ab2772013c15593bf23ce3eac0498fb100ba0f743a393c487bb016c02f872f0eda02941ee8228a77f017402f8281051a))) (q (q (ReplayFast.packedGroup 6 0x54c60ca8191235954be33d86c0aa5b16a42d386850cf214dc89ac437082d0b76a57810522690b5616e861705a9168e2d18641100154ae31b9138aa531484a93c60f227154962b2856709e6163a8a2d3f10eca20dc8a25523a35a0f3c345830f00592eae4028bab0b3d548607592aca1bf4d0c9f88763106938d671a90ef0922437aa8fc56703b21582a8ec7e1163e4a12a8dc57d0e014ec608093b0aa33054428d45318a620522a8bc72b29e1545603c8075041d544e23f80aaa8ff0d1ca3f813ca97b512c2f65399882a52f420c4117822e4e62a88c46b2a1f020ca8751298c7244a2a87c0d5013d5436109824aaa1700d4214917aaa13006c0098171088601faa83c43900fd52ce04394b2a8ef021401780e502a606ec021870f0e3a1d64395818506d251daa82c46b27ad540e0e594b2a89f07c4a2755018966078c9ca516b88d245aca7b5135a26a04f2a7fc17529494ebe2a493af0f9953f62878548a9f705d407594f983c6083aa7bc0e108d2027aa7ac1d3028d53ce070846b29e3021404f54ef8d5215fca4f54ed851a01faa75c4ed0acd53a60ba94e781d6083aa72c175041d51fe3ca8754a76305449d8947ea9c709fc1a654e18c1a12fa9a9c1d326a5537e0ec820ea9bb020c06a80b6a9b706e410754d9a79e0522a6bc6ad279d53560bb9160a9a710e420a54d188ce0f7aa66c72b0eb65332a67c4ed0ac51c0e32d8702a99b11b41ef8009013d14661848518a997004c00d807ea993086418954c78022006403f54a983ce52a22e7c72b0b9d5316236809ea987110c07c84d88ed70f441fa442b808e0f34968405f80be0aac21582290ed61db43968747013a001408f54c1864208daa5fc3cf23d61054a5ec6570bb1023e0ac93c2811b02340478620a953148ca5454bb8b720fd2a5cc0e501b63792a5bc2c3016952d613d942ca967124405b54b1838e0aec05a54af838e4dea391c0310e4552b6018815d085e1c8aa55c3cd0b8e10120f4c1e9259152a60b59352a94f13ac2a054a5806e03c403f54a388861382a50c75f0e5e027aa4fc65b0e094a5e2bf933a85a315fc94b42c7858e0b44310549d8a1e04faa4dc103063a0482a4cc213008a1c7438f87690ee2089c171824a849f011421385c70e3e1dc412754978066055c021843326bd525620d841d00ee0094066549384ce084c115549189664ab28a1c4eb0a96141a3fac0fb22851ece04380b48b6b16d43d987f4a91f0f0c1e28cbea91b02448d6538b81ae4e2a26dc04900c6136aa45c04b021e46b40c58146a8df51bc64b831f186d522606b8c1ca90f1984643548588d2038405254838632056c090548182a251fe080813ca8fb0f0c66e546d8f561f62920d46d24823292a3dc31f26f151e60748089019151de06e9475810a02729c9c5a50b564e4aa39c0e701b23072a38c1e305bd51be18c8317186151b6139826d192551ae01a803319355196a32871ca8d303740728bfca8cf1c8438e872d0b9f1d0c2e754658e860492a31c3272869518604480cca8bf517c66882691975517e13b826d1951512621c9448a86b16942d59434a8bb16c4641545b82a604faa2cc04700863152a2bc16928ab19e434285a70b5214f429d84a3082d514e2d385ab04bd349ea2985970b2a349aa29cd1d0b263462a28c5a50b560a1c11b544f89564e52a26c4e50aad45b6948916ca8971de438f54498b4e16a428f8418a88f34b46928597192150ce01c9432a88b3294621831d19cd510e030879d07cd510625c8586a87f10f407a847f09c150f62d285a700d2019c2fd543b992e16c466e543981ea1362967c679259d50de21b84bea86b0a1411b4d299a2634a42878c5ea867042404591aca7a716942d392a780f601e42fd45d581f6137a297c197032600b2013c0431ba630a46138047008a38ac6ff80270ba6175435e86bf0a4a4f4a296c21d0625009e0228dff008e38ac6148c27254e097c013821d0a5a14bc0a543db82d60f6a953c0471c5601f403c92a71c6e149420c802902954a9e0228dff04fe0a04953453589d613c40a5452d8a5a14d4345452f80f601e4297543184fe097aa17c5d30baa1af2a16c215046550ae11b9177050e1762a14c30f053e0d7296dc5df25b6175aa13c5c3050e16f2556c4cd098e2ab2a12c0f10911508e07592c8a8433a441b151bb8d1246ea748c61f053e0a84748541f89ca156aa0ec13b1e45506e142823aa8331cec3af54178d2e13943c1c56d0f0520962d18824a82b1a242ae911506c9460e36c9183247d502e32d858505f54d1e2099347281615042ef92290502009c12d54139f223ebc1dd8fa0a82304ec761540f82d20532a06c073028d46ee2b4845f2375502e20986ab0a6d50262248494a80f13042f08662a80b2c7c8f947858bc619048d942f384ee037c04e82f30e561e12a01c6ab0bad46ce31591b2a8030a1c11d53ff8be61b0a9fec401250a20cc3de8494a7f7190c31493f9899a198a9fbc5e124594fd610a825aa5ff1a249e492ff06c54fce229845d07e94fc61cf912ca36b17848da919aa7df111426f53ed82ea4fae07c820ea7d30c34094832aa7cf13b499153e58bc616ca9f1d1a30dc94f860cc9130a7bf13342b88598a7bb0664279912ea5af17dc96b85dea7b7077491453d989ae138407784bea7af071c9cb53c780ba017c1a393c70241) (ReplayFast.packedGroup 6 0xeaab1fc6372ba158f60639140ac771eacb1b56398fc61662b1bc645098e198ab1ac6410cc558c60439630a74704049d151e18c5247823f8c7f10db158ce1e783f4a6831e5c8df9340a8e30794a385631838e4e72339c673251958be2638666ac5b13343148666ac57190c33155a5898e2ebaa04c4c32811091e12395a4ac5315b42b88a488e2300cc3889492867f0114021833e8263140c28283ef02614d069a0855aac4f18bc58d4b97898e13345cb4af7899a2bdab12c4cd0b31588e21f8508826304c403f562188661c82b0fc79b106e1e643ed84e5233618042ad561d8c3e0b62584c64f1611586e327919aac33190c32789e288ab029c22a84888c3b187416d416582ca052aa01c6592805585e088814e89f7053c8e984faac2b189c36c41a1862206841af5613833257f41b052f18892198c9788494818301d406092beaaf74f3c0a747c9aaf61f22b08c18f0ac9583e0b4814a9f4b11247d2560d850209828d4c6432351582e063865f23ba582630f82daac0f194c22488008e031bfc380865b0b1158160d881b701160692065c0eb0195580e10c868a821b063c08656018d521a2a2b2c4590af61592086c577021957fe107924aabfb187c2b355fb807600e4197477f82ca1dfa9b2c38d26c957e67c58ee10382380aafbc0c705a957d63159196aacb0664ab255f3887614e28efc6d10cba477a0d1c1a3034246b22e8c0770ba157c62bc9188abdf160c38055ed831a162288ac1992229120e2be83a7033e120aaf5c6a90b060beaaf4c57d031e5592af3c3092579579670f8f0103823ecaac8c4c70c8a5642af1c1f70dee07e29b5c10102a24daaaf0c3a92bbf1614a4f5585ab0a4b6aaeec201035d4af61d292bcabb70b84ae755d98caa175aac4c2e92b11575e26084b6ab931aa432e95c8abab1eac3f24c818b0a3202ae9c2e92ba557262c195c8aba7191c33355d1807a00ec2e155cf840e0e1c1e455cd874e5702ae5c65d2b930ea438244fb89f644baae3c199053656eaae2c7b708e1570e04d81b2ab83063499755bf8c321a2aaded5390d1556ee1848362ab7310c439055b7853656d61d18360ab6719f436155b1809a013c2ef477784961ddc3a955af93560b8c4d955ad95120b8c51055ab94d20b8c56255a9a3d612d29b5d36b02794926014802b2491168e2d18808ab4f1fe441255a5801e1d4aad1c4f30d154cae6c884671b191f9e13f82d48f03191c3c087ab0fce46cc11e932a8e231dbc38855a18caa1a9c2ec559f80520692acec1170349566e4eb83691359566684784691b2555a607980aa9f4b18d43034ef99f4a55a477c51e18c8a4782acbc3a52b2b0a6c1b04e919d2246ec1b155938ac61594344861f06c5120e1b286170c3e1c1433d856888f711ec2418620a6af0e949ab55918f56199aac7c3c31f25563630486150909562ea938362ab13191c33255878d461762568c3a326c1272e56889cb14f9561602784110059560e13f825cab0318542b44be18bc62f82956c2d705aa197c9564ad185da0b8c56841fd809601240fe557f81f60bfa411c8230c3e15924e5c2e9141d26d60c683608b9b17341c28387136917364e5838b152d126e325840109361732abec0ed05fd509e2e19427046555ee3fc85cca3bb197c8ee557985360e8c1b252d3871e1baa19dd1a909ca4b4c41742c586760b143c0878aaaef3ff41578d96aaeb178433245cb8c9a0ba42e55421833e50823bfc1070291180e301919a8b9709243bf85ca8b6b18942f185b50b97178c2e553a581ea4e929d7c15d275d10ae210842aa8ff0554a3f424f84da093a26dc06709b502fe2d380bea5af19f496b527b809e49eaaa1c4332a8554f606a953c85bb071c16e45198daa1462a81c0db2a0551de0829476aa0b036ca8254cd81ba5332a58c08729614f5e06a93d6a143054c85053fd8c9e4ff2ab5c6552ad514760b5851c8283055c0a0553f82b654faa89c43d2a25484e0259212a937056ca4d54b381b652caa55c42d295552fe21a94bea93b055ca4e547b84ce51eaab9c159023d4e5e06a93968eaf0a343ab53bf84da4efa9b3c27126cd55860799560aabb05acaae529b89564a6aa60c285298152ee22094baa52f1aa494b537984ce4de2a48c1eb292120963258824a7b704449ed53a181aa4e82ab8c28304694df606d937ca363039c8d8480f82a2203a403c27d100d55be14487d0aab303a4aac53f584f64fd2013c041004d5186074946099031a9c64052e5886a4b928bec21522f945e621a9178a2df00ec8b7556d8cbe031c16f556b8d4e4b6aab4c1c11c2d54e61869538aacf0834105807eaacb114c2b2520b8512482aab1c3f5004a02aaab0c28305fd557e1418232aabb149c0a5451d8a3a052aaadc4370946106a0a0c50f020a0502aacc089272a197c0645557a77608d2aaac6ab0bb94a6e0f8929aaaa7010c0ab8720aaa316f411a422984da16c41098228aa9f1a8c2eb554d801202e2aa5c0ef095655260f592acaa8f183425d55458cbe12e2aa1c2792a83058c3904003806a1e94390800307bd54fe18e8124aa7b11b49cb405f837a1eca02ec05d00b6017aa89c03d01ea11fc03f801f07e91fd607a9512812f0a2c3fa4095812e0254310553b81f21382a9cc30b005954de07c81b6aa6b00ac11a521382ce484a987c6d5261d54ce32e83a90dfd)) (q (ReplayFast.packedGroup 6 0x152c48685db24061ad43568707245a177449289090c6611249fe45db898e24722bbc48f00c601a426f89150aee248431686c70b42013c0268049123a191426385db124a4a1431986a30bba177c2f086b50cb258dc71990dd205e229c4058493057e2d6a942c62d23e6178cb1d88328bb72474263891500ce01a435386330bf6178c87f86f70d7242c41da90928aef245403380690aee249435386330e0e24742fd84c70bc643fa2bbc9150bb62bbc2bb884d00ca018c027804d0d6a555448e820f0c66131c10385e31fa515de577848f0aee5a1a577c04f009a243494286b50d5a20cc2ee891d0f5618cc3128aeead0f1b8c2a585868bb71b8c247804f009a019c034854b252224342c389090db6130c2248609091a176c9fe8632ad0b178c31946a78caa1a9cad8568383823f1c2488fceab031a641c49242a24b012c0278540928b251c4a2802c8907067c241867d0d1256021ccc399267e449491555078a1e3caa8c7c171020e148c0a5518b809e541a38cc653060e0df434f8249230e1ff438c878f231e462aaa6d13109ad487e22687ef243e461a3d1c0610e421e8c39c954d08094a7e2b7929ea6530e4c99456819d861bdc763567f81924b24996469389da1a4ab0fc65b097d180e272961f26820d4c4178602acf310dc20c51878d36461aadfc6f71dfd56f6369861908be56f22b4c6d32b7e15a2b3ac45b018612fab39c37f20ad59ae053848aacc70a1c11a565d861e0a7c1b2519b8ab2155c30086712335461e32591869ae708946b95659889a1562b2bc08b00594c2e9858558ac6b4f249c855a38da6568aafec03b00720cb2ad3c18d2b75265e17689969d7f133431495d29bdf37bc0e68ebe9dfb386c77e81c11f515606ac08704ab3b3ecca90cfe10dee3f72a25c2f10e394d1e30f8484a62341742d88ff4a5130754a9051a587121ba28c4c36b16d540e6327865115392eae0cc95fd2b752e3e32191b68fbf0e243ef4b8d80ee01ec1074b8b8eda1e4a3e4c7c90a2d2e0632186ea96f3469494f4b6f8bc658d25b2c58523112cc6ad387d895df178cb1b4a3d8cae4d1a2f7d44b0bdd274e103838f26212466266913e922f10e420c47e585d24782349c4590af21582348c6a50d8518ceb2b86930c66150c3f2965c8c6718cc5c093e715de1a44b2c47e58c662e0448b86930cd6598c4e982070fca2dbc2bc8b8f071e1ba441a87172b3a167a3f2ca3d2cc6274c10384c30fca167a48bc63323722e02349cbab0d262e3488e8b65147a598c4e982070c662e049448aef27ce150c5c584cd0b3e2cc43f2869f16de44645bc4693922e24643198b812cd62d948988193032e46b45d5869309da1b4c34591e92ce92eae81c8b6517562e34b35c571254259ac0999674acd720a438b966313a6081c3198b8109da14142a1859aacb354ac5c34baba0722d94b3189d3040e18cc5c0928915de4f9c36f8543171613343838bab171d4a261b98a3c8fcb1f943d5966aa07328f488e8377171918ce81c8b8f0c662d942b5966313a6081c1c792890b3a56762668b8a8bfb15ac8cf85fd0dd21f6c338928ca5131f8c3f091bf163e4a3433886e8a07359645c5863316ca28f4266856b2cc6274c10382ed0b3a1f943f187ab237e47849519672954b0254ace46338c6615b481c4633acf22a94b3189d316620e1c3838b8d0c6620a438b928906ea150c577932309d613c45bc814f02763c8c37b8f00acfb03dc17f5679954a598c4e98b8f16624d0c41787130c6640e688e8b8c954b598c4e99109154a2e3c1c783af21792a96b3189d3040e3f84230967909d615fc3548aa50cba2cc437f90391e4e148c0b39323041e2bbc03a8343069a427281cd0391c76071c7ae81a9034e36bc74d950f2cf74d64a8c503981d60b4c8a69039066e4272552cb6f2cc6274c55280b326da38eab3cd66313a62de4b3c8f2702762cc28d2d1a52ba559e6b3189d3040e4dbc7f052fd81220692319d303170e48b41f992fd0c6628f297ec68f25fa2bbab3bc4911e3559d61ba8aeea9db1114a76567396f20b445b7566d9c7a070479556678c860ceab31cb8b2cda2dbcb3196111701598eb33966d16de595cb318b7925461f6c41a91a9171e1614b38c6a10e0e4622b37c585241159b6b3396572cc62de4261966d17024a8c2b587d90fb647543d588350fc24a142cc8b8f0a861a8438386bd0bc22e2c3149636acdb599cb318b79273615f45c7928510661eac51e966b971659a617691e0accf5974b2b5665831e44c2b31c4eb0a964c8c51e837315dd59868bc8502acbf15b4981565da23a2d92b2dc21f06254f6621e93d88a7713ac2a5853aacaf595c5c646d98cda1b62b2cd6570e0e2e32b2bc377147913761c4856b0ab213743ef56558d421c12005c7510eea002ab29c083016959460a681470d4a4f3ab27c43f007a0124076920aac9b152c281564b877e4202b24c15d0206047288ad115103d591e007875f030956d614d818d2b694c6e099931aa6270a6c98955ef89ca48faa81c50b09de0fd2a60c1010e45465622586068bb34654a5a85d8a963021ca81534581b252c2317c6a92bdd147631793448227044c28e475780921d5a899c2192981207e0cc9133103d4f3602293ccaa47013ca91549980665262239c44b0ad611cab22c12b0625590e22184d8abb31a9caec56418532) (q (ReplayFast.packedGroup 6 0x2722e7c031055602742e7886f000e1cc438e56e18106027208dc11b2d4d07a616681e8adbf1d0c04756dd88d60292b66c1032d995b6e18f8120adb31bdc68556d783b6083ab6ac0e10e395b4e022826d0e392e2e9b98ae2844f0d1c5c58226ada3059cb4c411d82020472b67c6190c1612141ee56cd82b204829bcc2af26f15b2e135833704955b260c591ac951b0e2454656c78b4e16ac15982c304c632bab62c0d701c630525f0c03917c15b0e33c95d70d7d5adeb5b81bb037a302ab60c6110c365afe024804d05bd5af61c3837d13b15aee67383331975587e33c85a50b4e587c35f4ca98b4e16ac13e825e989b313465456b98a021b0a98bc125008e109c98b56b7988e071c60756b5807216ac2d48091021200b2626c33718995ab62d385ab288f0a0412f48e78b4a16acab883289187182c46196ad11ce44e44ca837906de511c49256ad91865ab44728a2506d2469c57a56ad86e60d9c44e91a714854a3e6258c610b8e3152461c8c30d0e27ca5edc07b00fa0d325e6c68d251d27c66468c411806428462f48c3918627c42d285a9179a44741fa4bcd80f601f4b59834c9187230c5e68bdaad435ab46865471ad4232125edcbe30e122f6c69c4bcd93e25ad421f9471007a4b3c46186790d0e19fc2d387091a66152c93d96931a2e2f32b5ac8c30e1249da695c427084a34aab56cd210b8e32cab50cc790b8e323aa38d2cf1186169c027898b0e12345e68b8d38a71b0a142d585a504694b3e2d385ab2861345e65e85c71a2d4946236911aa3bb1a1428149f18b5616949c689f097b716942d38bda93e347744f8520f851255fa8eec6850d72140a653cd391a1616c465349f1a8e2169c2d5828904be230c30c85a50b5234e46858ca7197a16c493b8bd716b205dc12485c724a22b2468b89f1259e483c20b944923b95176a2e8c8ea8e3230c2d28d391a16329c66a85b117b20bb453a54478c361a1cb568362a34f186c34396a09ef716942d38445258126de0f0914c9187230c35b86bb0b4e16ac146825f0cf2184430d85a525825a547bd9447229a51c469b48c3ad721aec14696b7069a5af446196b515320e1c4db48c3ad7a5ae446196bb0bc9230e30d86870b5616a44618a99118a0df455591a706c95af635b8cfb2d731aec146861b075a5ae41d956bb8c360a3435d96b9ad6e569c1a656b78d0a05bc28256b58d6e186c29085e519f55ace34385a50b564e42b58c37506d62bd2b57cbed18f60aac63b56ad913e2274a984c0d988a30340e08c64ad570a0412e56a984fa200a64bccbf192e0aac5fa447f88fe0fd2b53c6850a115a9668885951a195a8e2d385a90a4a1062a2bcc930b6232ba928c1b924024942907c5a5130a260c07d82890cf21a1c33f85a7086e483c905945724f55a86a988362a8bb517463b4be1835a069c88f4bdb97c22f6aa4cc0df293159ae30c860b2cd52f362b68bccad2716ac2d496928fe31fc42d9569f81d201fab4ec60b22715a6e6538cd50556301ab4cc1dd041d5a5e1408802ad2b16942d3805580ee0152b49c52f23dd5a463308cd4ad1f1c2435f548fa91e31f41e08c7aad1b16942d59570a90f323ca438c7aad1733ac1e18c90ad1332842d88d04ad0f1a14b1cc43f0a0955ce0029572ac3f1b042239270a91b043ca4655d78cf216942d382812aab1b04aa3c4470bf5547622184dea41b110c90654e1871a50161749056a5ef3f84881859721f14a7e3049546a4d316542c990f297bf0b8c17688ba95df152c35e47ef8c125382372d0f51c72124487245dba1fa43a42488e3c8a2315dc031804f009201a42a185db12421444492929f123a244437287d31216137c263870721f91b9648e8063009e0124034890909c213342b584b712161fbc2cc45118bb624842bb854317be243457789090a221ab49344511809e012c79590e925ee1444488928d0ad647543f086e4a4d324242bb8063009e013402480690d6a247427085dd099a12dc31990d90802242a577cbdf121a176c4908577009e013402492910d5a1ad448e922d0bba190c8d489150c6620cc2f1862515de1eac48595d70cc52f7e2bb804f009649a2372c04f009216645ef84c1096e242a2edc577009e012c2ed89110dca13cc35285408dcb176c488929f124a15dc2a1890d0d2e4be44848571280a242c22c86e4a80b54745ef529f8aee018c027804900d21a9c319891d250a242c26f84c7224a243420090d8a24b1aa42799124a50b1164b0f47d38cb6113c25f45dba50a24242b68577009e01242a185db121612dc22784c1097e166432d86570fc21f4c49245db8ada15dc2a187ef0bb616623f7c44d009e012c3f187e1237e2c7c91f87ef224e138c48689250d521502942c577009e01242a19285096e242c261866ca50b150c260866c92331aa427591248cdb15b433696388aef15dc942466da37e1c4c946866d253d1b96031804f009201a448485710dca138425c47d3a80a18ca372c63f0dca246448e45778aee242c031804f009201a43e989110ae61164aaa84e1097258ee30491388fa724742a1854b121a555448484cd0ad61f4c9515555921a54ac48a891d0c4a15dc485804f009a012422792910d5a1c1c35a89250bba190c8d486331066178c3d595890cc6229c2609544a7fb081c92c45778aee4a1690d89208aef15dc027804d0c6e) (ReplayFast.packedGroup 6 0x1ffa68ccd21008202b4663947304ee462469c8d1902ba2fd43918c5701fe07749614d3982e618642d2860b0b5210fc69c51899a4209dc30c85a50c1616a4685843f02ea34e61fa848917ea03c4b4c8c569a1719e4361473d8d0a16942d4843d01f20fd4230873d272e06e468594e50a09342e39e85a50b5210f41fa8461272e06e4682c0f914a705b4107473d88fe0104602842714a62fcc06c82770e7a34140b381d327d5341623f8be9034e2f9c5fac15129811cf606c843d08fe00f45f5873d17d2071ca5787390e8a1d44682473d97d6021c13b80d9084e03e402080ad0096484c0b3911f01fe041c5f3872302b62fd48b0828517e22fbc15d821301724efc3b8873c94a711fc602843d015a00f45298beb010e33fc6858057016e1ce43a287511a0a2fa4025911f0ffe041c5fa815b17cd342e23f80f9007a342c15996a917e2171c1618bf72da22fac67f80ad0cf21a14343867f0b4e300c0f2885d240205b493c4a5388fe294c0ec8c029a1711fc056803d17d633fc04380bd0e721d143a88d0517d2012c88f80ff020e047c5f34cff81f2072c0e38bf72da22fa2529c0f91a111e861fb84410f42035406c8a5308fe33b45f947a18b4a16a422083f508c20fdc3d0872d0e72543c52980f908fe33b45f98cff017202ec04381b917d63426342820f034e34060ba850499ff0acc15d969717e1294e0568d008f4316942d4844107ea11841fb8041015a184430c87a103724e5c5298cfe9a0b54640828be7293a34123d0c7450b4a0fdc05686850b561e840028083010e340423f8beb034e14145f386bb0246598ca3747a1815a0fdc3d085a50b5211041fa8461008202e439b872b013e3404529c47f14a5341e8a69211041d294e3a285a50882169c2fd92c104ca0a1c5fa8bef006654fc5298be71a0b14045ff4d018c22186467fc4b917fa186c34385a50b5606a4b4e81ad2cc60d8c1978c3d1936327a3d0c5a50b5211041fa82b32d2e1e8465982bb198e0a2c30c860b091203c417a4ced8b4a169c9384cdd81f24532529c4252a811e8607c93d3041d10262d285a70b52321c21e847f07ea2fb4230802f0106035404f93970e5a1ca40dc873501720acc204969718f20aec9388c7a88131d143d08041191e109c5298c890a0230bca8c8c47081231f40ad82790e4110269678c8f084e0fdca3884090a1a503a529c42700821a142a195430a0a31f4a318c7704e6554c9638c468aef294c2bb8c8a94a715dc08d861907ee184405684c10972294c5b54caf84be4902633c0ad16d5294e30d86870b4a16ac0d4969d035a0d8c61f938f0b4a16ac11c8c9b194115de30c83f70c2202b426084b90236186c34385a50b56294c2bb8b6b03525a740d68363185a4e4411c8c6719370c7c5738b0b06e2285a634c2730e452f8634285a50b5258e41fa4b6b8c32169430585a909120fd40349687100704ac5f0457798ca15dc26086190b4a182c2d4848907ea10fc2c88c888aef186430880ad098212e401e860b0b5616a45a68c47227215dc4a588030a5e06244f281cd191a31fc6418c908aef186430880ad098212e42d585a9192215dc297856d16d515de30c8611015a12e42d3804d0aee250c35a947096d724fca98918894a718641fb8611015a130425c868502f2159c634856d14a6186c343836306e22daa634c61902f20fdc30880ad098212e434385a50b565a7452d8c6927220db45854c838dee1632634c61b0d0e5a741b18b7298a7148c2c44c399a725a44692447f8b4a16a421e847e9833347c2488d128fe31a3431687f097f3059c9a94b4d8096043c4014b3f8d0a14122bbcc87191202b430886190096013c2bb8c47097248dc642486fa74e027208dc11b23b915de33c86850096013c29e411b8a96046a127d629149d046e08d8c3923ba05c408d8c390aee1dfc6298039049e5a4c8f781ab034e2fe4641886f2dc62102127cd07289233fc60c8caf023630e42bb8d050b4a182c2d3858b02662cfc7468c9b28d6084c127920309b6171ca1e8d0889b725ac2b68988849f018c0248d07289233fc60c8caf023630e42bb877f18a6184430d86b90dee1ad466e820f09b634240aa833719065b141274b3f9a0e15dc2c5944919fe3064657811b18721dfc6298d050072169c09591ad2cd631a435d8d090b8e2cfc68583390dee33b259fcb4d0ad62cfa634c5771a0e162c66e96d9023630e42bb877f18a63064657833702aa00e409591ad2cd604cc683858b289233fc33c86110b4a16ac37f8c69046e326ca358213023630e401c854f0d6a01fc68480d3049d31a62bb8d0500fa01d4270820f1a0216546414c19823630e42bb8d07007219e4308861b0b4e16ac0268c190b16162496796ad04c632a409586bf235a1bdc06282da9833046c61c80392d2515de683857703be07cc64183b919d915de6298c190aee31a260ccd07023630e401c81092cf2062c0f691ad183233b402696c1195e5b1c681c339114515de683811b187200e4342861b0d0e05e468181ad03c607941b18ced06a204ac2818577223d340e6818c82a66701249994d039a0a164c6818d0b0d7251f2b71c11b187206ec0e08c692cf23062b5ac107235959e602496b4acaf169c2d4967899871caca3a486f855e0ab4661968d1935200e2d585a9006e595a165c27d0596200a398c08501be))))) (q (q (q (ReplayFast.packedGroup 6 0x2db20b1c4410a021152093c0a301d615dc08d844119da16942d483f50d6e178433c86190d0a169c23f8c1909be17ec2558281050e1ad42b085370a0a2dacb3c8d29223a049c64b8163178a2d2c1768c4c82c7186c343837906e20d8c1948ae8824f297452f8a630ada1fc2051c11b0aee10246078127014604b634286b50a09049e2d285a9014611041fa8049007a186430585ab0a0232240b18c87091210bc0748089005a03fc0838127025a311c8f3945102ae09941468281051631dc63e8c7918f600cc19b821301ce4f320b1c5a90b4a028c2808c8908820fd423085a708fe306435b8ced17da17ec6428c7d18f630541328047084a058c3e740a3814610f407784df09563232051c0a30a0232242f38c8682630e0c31940a3991e321c2188c2f02622fb407081890146056c0ae8c7d2c9e3222051c0a318ee0b2c63c8213008a323c1398033007a1c743a185ef278631922f7c2cb18f203b402485ab0b520244a46802d188e03fc9e6833903d231fa0c4cc8702622fb40708c2f191e10c40518c7704e6012401e94872d5e22540d7948d17ea311a098cc2f0262056c0ae8c7d0d723222098c0490b5216ac01e8089005a03fc6178c87191e028c63b82730d0a17bc0738c7b059631e4109818905660b346298c6702421d0439293bf02623212633cc2f063e31da629cc7f18ee0b2c63c821301fe02240748c2f188e0ce49cf87412db5062602485a90b5600f4044802d01d21a1434394610192314c0c4811898a7184430c85a703e20514ad445ef991e028c63b8273190e10c42f780490b5216ac01e8089005a03fc3918c2e8bdf1a140238043190a311c098c4352d461412051cc8f0092186430580a3271a31f413c8131185e5a345f0803102b612240748c53191210fc6438c7b01ce521c6478431007a169c2a5855123d601fc642827b008e51c42f74c538cf2150c3614131a71a19e4b5c40a3809200f434285a50b5210f407783f501460a14a1a807f02ee04c2051c47f17da028cb4682ad18f5028e63e82790b4e30646428427008e16942d4843d07ea118423f8bed01461404617968d02b631ec3e7c0df2235028e2d285a9087a0fd4230847f17da1a142d38c890a0a10cc0b1967918ca44c404280a30e5a1f3c2a4850d191a47ac2558c850b12143c0f88c468aef10242bb8c90984f0a348b84c158b4a16acb3196ae8e7b0fd430c860b01f250922e7c5ab0b520124044873c8aef046c01e86190d0a169c60a8501087e05d48b685cf0aee03e423f854b23d6083ca8f84db157206d260cc4a722f115de2e785768e7b00b40edc6850d0e076c0ea81188aef182c2808be10c32122407881750c22169c2a58c190aed173e2808be102ea184430c860b0b4e173c39e84890a9603c460cd1eb097253e425a45cf8d76140421f8ced08fe03e40ba86870b4a169c2fd96c304ca0a1c19685cf29f65b5c6318cbd19d60cdc0aa8c411806333c651831d02024f1ca4c4c15823649dc60a8757184d305633c86c096db110422ac6190d0a169430585a907ea11542824b6b83b61dfa2e7cc0917ca305c60a8c1102b654fc18e80df26b2173a3e1d20b0d7d136e2d38049009a306c6128c211826171c26d45778c1614045f08619091219e435f8c2702ea03c421f803d22c2184430d964f0aed1cf6305850117c21864244843f0c22186c2d285a70d7649c4aeb8c270aef4e54a3081e105ad11560d684888813046c2048577023602b439e8ab70d0a14142d3848f22f2306401e86190b4a182c2d4843f07ea12240d486850d0e123c30c85670f86046430581750c3616942d585a908aa00b49c883630a2216ac03385a5046e0d34a37836910e12c1e0a893a2957306241074a57891e137a3e1c1df18a51cf608d848f087a03e426f45778b4e123c8bc8c850922321c64685a50b5210f41fa846108fe2fb4a87872d0e8a1a142bb8c2f0a0a06bca8c94a9188d15de3e7847f007a140464484250aee311c28781570a9115de095812f015a012ca45911e8813046c2d384090aee32148bc873d0f43128c646473d8b4e45e405686110c32321c25d94491912179e2c88c8a8aef046c2d285a90aee10f423f83f508c2179c5fd9397037203e439e8c5502ce083a39ed50f0e5a1d149eb951918d6069c61d45e7887a11fc07c80ad007a179c33fc04f0cf21a14343867f223e04ac28296a324f1179e0278d0903130624b644577815a046c30886190d0a169c2bb811b0bce02b430c86110972169430d86870b562adc5b58c3b2cc606a4b4e8c9d229e0d8c64d45e7815a2adc39e80ad0c221864342861b0d0e16942d387a10972345461d8c6717c211840d4969d0ace31ac1b187c10bce2edc319837114ad1f065d98a5506e22db22f3c0310862036c02085e30bce134c3e187c102a2057439a8c551a1e4dec0dc8c531a251ffe397809c8f43184430c86850b4e45e425d94490a091cf605686110c321a142d38d0d0aef45e425d9449156e1412204c0ad023615dc20487a10e7a1ffc55bc1ad16d51ffe3d0873d1a42109c30c83f70c2202b425c861b0b4e1ffc6788ab719525a8465982df05862ae255bccf11a4202b4308861b0b4a169c66382db057a2adc55c85e315751ffe61e86190c2202b425c86870b4e16ac68c88072d421ffc66f968d193e0cb418e8b068fff169c4a1803d2d0e) (ReplayFast.packedGroup 6 0x6224f8cd3718c652a463a47f18146046c0ed850117c21184102860b0c3212242048b4b025a16942d5950f267a1fc435a96632d351fc66398c252a9634d2204cc070d6a3012093c0a3040a04b408d81db087e11fc3f896a3169a5a9459f8047011e1d1c2048595198e049c69244098236076c10280a308fe1fc45a68b3f011e1d1c2b08737087e5a8cb52804702d6012c0ac8031007a3474211840922f63084132969e8fe3046c23f80a3040a0564018812d03b627c43a387f11a3a333462d80431a5e34cca2496a5084645ec13b82751a621adc67147f1823611fc4f88747014604b40ed8595198e315c68f8d2500865124b528127824e028c102815900621adc69087f1112927c610280a313e21654a8c8c5693e30814a8c8c5a8ac3046c0ed820501461d0c047850117c211842b0951913e211fc59f8b4d18ae165462d4b3f814631b42ca8c6e93e3076c5f58be92952300a2b0c72b0e8615823f8c12d0b4e16ac132825f28bd1cf609680a301ca038c66342058236076c102850128923102102c11b03b614040518c3f18761cf4051812d0236076c2808c35040a310c35d83c7186d081608d81db0a0211fc5f3802f0146011c0968c3501c62f842308277084e27c461b92cf0fe230cc0778c092a1e0aec39687290e421cd4102965293e304b408d81db0a0230d41e380a28fe3109c096811b03b6140461a827708fe2f9c051804701c62f842308201007a05dc3f88c09009248341428c310556446c0d78153291a30aa3f8c11b03b6140421f8177007a458461985c717ce04b461a8be108c2184430d85a7015a543c15d82d90e5a22e43ba807f277e0a141098c308f9f076c08d85a70fe230643e78c6a8fe3306ca248c228f9f169c60c954b1a2504b608d81db087e182c2808be10c3204b42448ced0146080401e85a70f9e012460c82cb2d1a490459f954b291a34d4689842713e11f3e3e787f1167d2d2e06e808f26b253c259fc11b03b6140409695dd01451f3e3e7860b0236076c2808be10c3204b424480fb08c210fc3088c231806543c26f872d097e1d14b51951918bd1fc63e7811b03b610fc305850117c21864096848919da03ec051803d289252a43f88be5184a306c6058427214209e41368c1729aa304a3f8c7cf0236076c21f860b0a022f8430c812d091233b407d84610146035c3f88b3f14ae4e5a59fd459180a2fec5f4842717ea09b455ccca917e11fc605180d702b200c408d81db087e14045f0812d19da11842d385ab038207145f4818918c23144a8788070e565b4c62547cf8c16046c0ed850117c21864096848901f6118421f80a317ce310426f848f095630249cb81c1037a30aca548c2c8e7b165461e412d81e616ac2d29571023611fc0ed843f007a1cf4096964f24161864308804f0972013401f804b0146058c0ac811b03b61404343832f0b4e5a943e78c9f183a315c18f81c12746236c20088d28f9f028c2ca84231942316c65b826717e904b6051873d02b2046c0ed85010b561694ab8812d28de04943a387f10f9e16546508ce31a5e09c4a248d11008e2ade211917a8f9f028c08d847f0f9d2256213917a8fe3082405147cf8786337a39ec0a30236076c280847f187a165461f467f8b4a16aca2f9571248117be2d285ab046a32520f4c0ed03d1173ea8b871c8aef03b4aa44561aae6027a26dc28d23cd115602596b4881306f4a5941db8146046c0ed847f1a4d076e0ed811b0882028c67684091996164c666440983b6046c220860b0b4a16a41fa861909121a14282812b025e00f422a811b03b611042d285a907ea1a1499194510c16186424485770812028c67685e708c2169ca2a84db23d615842e783c719c1173e35b8d2c8aef16942d382650bf515862b082ab0b2632822b0d459223610942c98d10881315dc05141db823600f4342840908fe1414097812b03b611562d485ab009600b4a4581470296447c06181f12a59076e2048685264616942d584550472028c2d3811b087a51548f5856109b6516423f8577023611fc0ed80a301ae16942d4843d07ea11842d385ab2a1e1cb43908265195d115620486850a0a04ac09780a3023611fc21e85a728aa47ac2b0857708aa028c06e802f0b4e046c21e945523d651642d285a907ea118423f803d0b560124077802d00fe020413285ce8bcf038c06e8bf28b9f136c38e872b013e15de5ff8593180115866958d0f0866345226dc16102a6316222acc1f0b263082204cd270145076e019802f17dd058e0729488825b00c40198c30824f0f1c66f40a38236028c093812d02c6076c3059139007a01248d3816d01d619e4308820f136e04cc0f18705118633d49b9922482c7058c68541db967e058e075817502c6083a0c4cc61084e3152048c089012206d20b1c049007a03ac21f850117c2186430d860b0b5616a40ea85cf03b61224016926709bd04b609380a30812046c09681630d0a34020b1c1631812083c0dc818900ce012c0268c0b18265acc9d88337069a305a0c4c163041e00f455c8be1007a1a1434381b5014e46b408c81df1845058e2d285a900ee1cf2096c03d0c162adc0d391ef035a10f489c88030cfe136a093c0a3024e04b4a1e8802825b04b42bb4127823611042d285a907ea028c01e86190c1603ac0938163031205d424485cf041d062608d80a3024e)) (q (ReplayFast.packedGroup 6 0x179e18f8f668ad300e401e92472bf911fe33d8508835f01b403581b90d4211fc8e3820f074a4cec14d803d0072197401b806f00e2142c0d786b505fe4ab416d8015292257622b0c03d0072206a25ecf3726c63ada23fc03d0072206c009801103720694036806b2bfd115622784de8813244cb1f891e86cb23e4b1f89008597020c06a886f2ca5081688e870883df0134024861f0c2a0b7a098c4352c6504b60cd83112af104a69b393a9293504661c783811555015e86384912185014608c80a307b21a1402b8051188e06b4284405180ae046402d81ad00a2321c06d81ee80a3046402b805b035a16ac2d282052ae231dc0d58c65020a1a1c30d83630c1644e402880a307b2169c204945d0252303c043812d190a0f340988ca918f251c4109863306de1c42098cc652d6e16942d385ab13de2f540fb880728e104b608c87a108a904a62d585a52ae2028c1ec81ad0812517434381ab0c360d8c30591390b4e0b2c096813128e204a43198b1906de2f52102c05700b604640d68c7b01b207be607812b025b00dc2d585a92665015e05183d90d0a140c096805701c2035460e8119190e05d4069820f03c6347a096c0d30259062605183d90b62515ca1d8337189104b605183d90c32182c096416381460f648ee405780ae2fec05183d90d0a140ca248c0280af015c02dc0a307b25a9a02bcbe901a6028c1ec86190c16015c2878c0317fe016c5f280db17fa04b6221848b09c1015e02b8bfd1806036c5f2805b82322fb40b680d329f1015e08c8bed01460f345f4805700b604b45f280d917e6102460281a717d6041467f813f0ea61ec420385c7157104b608c8bed01460f345f480d32cf22fac082812d0312123c05183d90c321a14305848b2986140a096c16d29b5046602d80d30146037406b812d023251a45f28409059630145f8813117f60f342e3816317d207bc5f581050376081420384bd28b508160988bfb0a1e300c5ff84ab2a3907beaa58c0282c7037408c812d28d2102460280d717ca0b2c5f8813117f6171c0f78049291a058a0f7c0a30b4a169c01d89770b622fba0b1c0dd02322fac096968d0232037409680d717ca0b2c5f88bef014651a42048c050b6204c45fd85c70b4a169c0b18bf7037e27b40f88c0282c70b3494d8c02823304640b180a307b25b3a08cc119025a10249078d0a8233035c08c81ef1836028c0968409184a16ac2d29571182216c401b80d30b4e110c1028c0b1952304c2e389792416305c19b8b52840b110c05180d7023207bc60d83cd025a102461285ab0b4a55c460885b1006e016c069804b02d601fc13e8c130b8e08143d483e2840b016c02c87790bd9062602b805b031107be06b811908aa128c6114131894e115208cc11901460f6402494332d4d048634c83070c0504660248037011246b409682cb081216ac2d2957100a2034c33c86870b4e04640f791f1019a0acc166881102421154102944f06ca572c6498c9d1932230c2e38130840b03fc05186190d0a169c6228c49189631549478213079a4efc3198567040a1dca22ac5a70b5244d21b2c121011200dc22a944f1882028c2d88049006e02248d680ff00ae016c06980ab08c2357c1f380a2824304b404480d303de033416682b30232012401b91ad01fe0b2c20485ab0b4a55c402b805918c232ec6528cf908aa310c1b281210e821c94a86920f2d7507be08c8049006e02248d680ff025a10242d585a52ae2123c25584a703dd0d962d585a52ae255bca224205814600d42d285a7042616c43868183179107be34386790d0a15a409682cb00a2034c05180350c3616942d38cb9194631c462f8d131a6a084c10283cd0b62171ca5589ed17921ebc0f7870d06ca060c5c34409888a33b2102c1b9037e03241668cf4823304640dc81bb272a12ac6384119825a02240248037235a0b2c0698205019a123c25584a7023232e20c4c189027d04663428687026a046407f812d00ae034c204945b027a34a419b950905123392204c12d00b61d4c3d88d13026a028c1e68403295634a469a844319d908de1e68402840b04b40448049006e46b43428687026a0464166820501fe04b4165804900ae034ca2d813d0a1a595c11b8339066e33bc66d949d051205bc9068cf2846f03fc6568cb1066a52746558cb505125422102c12d059a0acc02482cb0b561694ab880590eaa1dc41028237077232b211bc5ab0b4a55c401b805901a60ce419b8c9919b6084c1448f7b02de093403f8cf9086e171c67742058ee20ee464c950d1959076e3bb813c83131d4c3d88402825b179cb628049006e02248d680a307b2049e342811b82561422051c11b014604b409385e708fe1cf2093c0a30236076c280812717c208140ac812d08c216942d58561031209942048b4b0bde1fc43968745024a546418a89f1046e1ad492092cf288917be132827704e617ba204c1db025a2fcc13b84088ac3049c102811b03b614045f08461014615845a58c0328922fea2b0c0a30236076c28081270ac21d3c3058be10c32122410284610b4e1f3c59f81012a3207043a3945b0e5e1434a8791eb17f52cfe08d81db087e2cfc68996a318bd2cfea248c55295231aa0c4c0a30236076c28081270ac22f8410281590062118402383f70e3a109c2048b4b0fe21cb43a2951913e21ad46398d352952) (ReplayFast.packedGroup 6 0x46008803708121fc44c94011802e15a4008403d8d420bea00bc011035e2f7c4494013838a07347594011802210240d7806d00d601bc17e87f1117e004c1a6890106860e1481f83a706ce247a009c7f1081206bc45f8861071601ac03782fd00da083c10391571f150046009803711ca004420488e10d42502c1b588c8802323740d788a105d201ac03782fd0c8e102447086270d8e00dc47280390022005c01e8071019a234426f84c72ba638148368cc51016450c20a905f20d2124c37b8b5b0582413a009c03711ca004c42281af00d6237445082e900de0bf4036820f040e455a009c1af114221141c5801100d6032446e82e900de0bf401b88e500da004c70180b311a253bc0a48ee10382083c7c547119b160abc7fa44098dbe1c1c2044569835e2f7c17488688ac3456c37f4463862e0c7c7414409806e22741b48373249a248a02bc0571c490d962d88fe8806f00dc1a785610ad20ba41c681af00d601bc17e84632c7e1b8c01d803d075a3fac8268365101210241b48888881318942d8958886cb00dc58f83690e2100de2b0856905d20e340d7806b00de0bf432883650dc600ec01e8037248a102443b83ad11d23fac82686e70b6246da01bc0370ac215a417481af00d601bc17e846310da01ac01c803b00e2447443d84e1099a39bc18f8fec806f15842b482e908c606bc035806f05fa0dcc88e88cd00d600dc01d807109c213346c182af1fd915be58f8b808ad315a448d924511ba0dcc449456986d2224a231c463035e01ac01d806f0ade0bf42b48ff48adf0d944c682e90ac1118e1b2898d0ac20ba42b483650ade238423188988adf06bc035806f05fa15841b2898d29c21b8c92283ac88c715a41b2898d0ac2194436481af00d600dc01e806f052618ac11282f912fe41746c58cd30f0615bc405893508c62d6a3c1c03b007a57442e086232ae91dde23590588ad31b8c38445618ac206bc01c803b227622941b488688ac306bc45d81af11420d9445f963f116a158411288688ac306bc035806f05fa06bc1b288bf10d206bc2b088b100760bb42b48fef0ad622a2388c1af0f0621a22f5c571099a43e21b2c365007200f428585430eee450c28484ed0bd646a438889508bd720d438b93de86cb00e401e836522861424494868909da24aca0b868f2bf623321b2c03d006e121c260803b22521ddc31380390a12450c27683652c5617842f543658eee202c4048713163e46a41b2965f12a117ae01e80390a1213b48a1806b0eee06bc037803700e2121c26f844f09160be4304848f007644a491e806d0026201c40d868d0bd2178c2f588210bae457c2538d75200e3fc47318fff1bf2037c020953d17ea06e40a48ece903701ac0d7806f05f200ec4b288b5111215b41728fee900f01ac3bb81af00de0be401b88071036259445a88890ada0b946c3481b8eee01ac01b803d0d1a178c2d888211b32457c2eb48078eee1b5c371806b100e1a342f185b11042175c8af881a9043255ca0b8968903700f438490d0900f0abc44447f186ee0dd443647838dce21ca3bbc37711251cf618187ae8cef20cc3d5962a8adf00ec01e86390b85145632191b286cb25ec8d48954835f01b40358039007a01bc038851522860d942b7963f0ac225544b38569125e13940d7867725190d9601e8039228606bc01d88f906ca23c42e091290bc223b447e873d0c8646a441987ab27f115be28a856f11260ddc4c6456f8eee22642b788888eef06bc1bb862b0c861a6401d803d12fe17041c491b48adf06bc321803d0072450c01d9129110221ec2b7856111051dce0218bf48ce3468c8e845158ce206bc01c803d2286145447886970a12138c27688f511fa46a441791bf251a23b42b489010d1a1e0a33bc7db106a1f7a28ac1af0d3200f401c91430d921dcc418882f106a1f1c8df87170cee1fc42b485610a1614242a184e3100e254428a813b10ae220c1b48776900f138c0d78699251a24a48f284e3251a213c43d8369100e0634483480789c61a2494689072af2213a3f8c039007a20b401e8039228625740d791bf254624d42728699007200dc01e850b090e150c26091e50b3e2184100924b02f2063448f8395060e4d0233bc5a1007200f434693030ada1424271868909da19dcafd830311a91f3e34692a08ee71f7c0d746718ce200f401c914310422c7c0d788f1235223f2338c1af0d32208458f91a48adf112c2b7833a8c5b19c440241af807200f440d81ae8ad301ac01b803d00e21dca0d7c1af12e601ac01b803d00e215a449c862d13261dce31d848708ab1154245462d835e00ec8948983007a00e48a1896109ca1dcc035806f0ada1a34316918306d6253449182ff232115a60d78973035e15a4472856b120a01b401d806f069a1f3c1a189932c7e260c9278ff88ad306bc01c803d0f9e264c36f850b0d7215a23e7c1af0ee60dacada89228f5f16849134773835e00f401c914312c22194009806d029201ac10782070ac2162ca088904835f1a842b081af2a66578438387728f4344f4951477380d601c426f803d0072450c3b9895d12de25244c687a1126a4a8c3ec87ab2cd222623d0c037007a121a3bbd5b5121d1dceada92548e7b188c31686272ba225ea0d7c1af0e7a2184383925310960da441f473d835e0ddc41f4711899a19b22f7c1c71d85))) (q (q (ReplayFast.packedGroup 6 0x177405784b70f9e162c22c954505620e648f988330fe620bc38983fb0f5644e449b8629118224dc26695d287f74a841fd94eb03320dac48443fb8c4e12141ec93e5253a44c40cc888d06e224521ccc0af0562015c3e7804f009212dc2c584590972195c4ac91a9105e1c4c1cc8989254224c4898819924390e660578057009e012425b87cf0b16116425c865712b246a441987ab2a8a22e475f911d12610ac602b80af0f9e013c02484b70b16091422c84b90cae177433582b1100a20d438b8399227226221ccc68d07fe25e494e89308563013c0248057096e02bc3e7858b048a1164aa285dd056219ac40288350e2e19bc1fd868f07fe22ac46784ed29d62eac0bc839912110ffe266857111490fee1fd913911810fee89c866f0cd653ac0bc819907322482158c66b009e012402b84b7015e201441987ab0ef61f3c2c5824508b212e431f95450bba122404d911d07f6230444d862b05260b941588665044617842f185bf13010fee34694eb02f206648ed866f0cd622dc1cc8914848b2154027804908b212e442f865710ba46a441987f32a8a210c3d58ebf10a2177424283d9048a44e443142458c4e4a7442d85e30d1a16ca120cf271c7607047f041399e4e071c71d413783763c9a058c4eb0a961412057c7cf0092013c02b80af127612dc2c580b1132a4f8444f8371124902c6057911d127502be02b88a90cae262c4c8865f118a20f44338049009e177426685a32232258c0578571132a1fc436d40af809e013401f804900963c5481490d71c5a04dc09c824504820fec1ff80b1015d168e02b88a9132218a426686571316197c462863f0092013c02689750d9615ac225902921ae38b42e382bf0b46198a454c049009e015c25b84b908b222262c587cf809e012c352854b23411776304860d0971015e02b894f1176219a02bc5dd11121f3c46188b110a2130c276805711a222a443948d190b62144034801f07ea018c00c801d00ce11b411a80ab108214246b882250266211a02bc8890bba22c4034801f07ea1f3c276804f009222a402b48cd931e4c0c4be48c9809e01240258dc109223aea461c8bb0f9d22fe0e281cd1d7922c644484ed254a22a6454858e910304040a893c48f9f177444480630032007c0348853128222c441988350fe61c5c3e7894b223a249c1fa80ab12820074033888109da1424099823510fe234c112912108da119c6b8488190a6019403188a5117e083c44048bf9282007403384ed0a1204cc11a887f08d235cc46948a58092012c78a8e2d03821672440c04900963efc71181c11e0d1f3e458882f0e261f3c49384ed260e22d22eec5dd11022294469837910fd22c69a188ee914b229444085dd11120dd494e88ce914b22042ee88890092012c2b884c310e63c54716858f1162211c34792950a862292458c06500c6013c45f48818bba2224026804b116215c4440885325c6130c4398f152052163c4248337211e1ae445248818bba22c42b8888100ca018c0278049009622d42618f151c5a22fe1079682916b242c1b8887e91632224458929d124d22c644488bb253a2142440c889110222d449388b110a222660328063113122d618485dd0b4a2224027804b0ae222d442988bf0b1e24f48728f230d2e143c4e948bf8d4a568a45ac5dd0ae2222443988b18b1e13cc5d548819112114c0cc95248bbb22240328063009e013402488b1117e218c36e820f10be131c45a858f10aa21cc44090d90b26100471a885d0d6a1ab42ee48a5809e012c45248bf916222ee444806500c6083c10388810b1e22d627988a8914b13cc45248b1aa56252a44cc8731132083c44048a9809e012c2a588a58d4a14f2450c50f1c6922262c68888913b3c342488f1691270194031820e911301940318889041e224c429893f1296081c2b68fdc912721cc44088931133012402585951c5e070478b489390b215b4431488980ca018c1078889127e216410388809113006c00c80490096222442982071be63f742f7856b1e7a249c5ee81a49113012402588730ad622042ca8e2f1e2e0704441d11d10a1220602780491fa237cc2488fc890f716447e84877a23a2652439c04f00921b9240ed2a325322072094c213025121be075914c90db05a40a3814d0a664f3a409d1fd10251cc6156873090d30044a7645cf805e173a432c1bb027d218639d87b1016e00242014857820252721f1c3cd08420f8a427c27f02de0c8c1a6484b879a5342413c02f01aa1c3a3fbc4eb0d4a209a2e4c5c90fee12522a0c0110cf61af4a97828d25f5104e063865f07464b2a0a2c0110cbe1aac20985df2c7a59d412c91cd09ea05142a04845a14e387c24890ac907f110c9da482d885210c48624821acaa0b4c8a0481b8c8a1eac3de84c525e1201e224864509291fc6b1d87088f871a9457747838f063ee41dd8fa88f070f1cb2546c782d259422b4c03326bd124e186832e8813059c1edc10f29e90b060ab813e835f0a6c16b4149802201fc90593aa812f004407d80970f8501c6008804b247501be29283db00521062036c335290100ee008813306564fa434491e8807300d4234842925a10046008836b0071004601d801110ed01ae174901880770ddc01c4011a48a004201cc011007200ec89d8409123e0da444c40378c520af416091e12c0e202200bc68f2c29) (ReplayFast.packedGroup 6 0x222c50382f705d2092411f83c920a241541048153086652f2068ca2d00d629d434c8389233a20c43c48a1d2b0208f41a188370f3e03442ab8a0705ee53822abc29b2ada197c4d395db05ad03460358a75145a0e2452a8ab7235501ae035870701a228ec2ab86c7143a0c24290829f27211b1e1ba8a728aaf01ac37b85568ceb15b42b58a7317ba292a068c06b0e0e2d32035c0d10d5201ac50391c714760dac36f8a7281a3155c52f80d114ce15e452a8a71098e28b42be89a70276081c24d84d7240e13ec763449b9e364dbc7ea40d180d6281c068894d134d03460358a07145a0e1c1038aef02f205fc9ae8a3a80d7155c035857d14ce160c59f8a2c80d728b44d387c914aa02cc0358a6f049219d45b58a670d3a126c9358a5e80d71f24159920501a20eac363806a8f9328b42ab857905a21f723c7d36f1e0519d651682490d3a19342ab85750af2297c52a813b230e10043e487fd0cea1e3c40340d1a40a0acc516855701a20eac2c1857d0fbb2cfc53340d1a40a28b41c28557074e269c068857905a21f7453340d1a40a0e9c4d3916f056628b452a86c70166034470d8343143a0c2419440d181a2033c011807504b501ae4d38a5501660acc516806b14e20bdc174904b1c1e0cdc06880cf1dde0084a0646c7945a0e1455c83a7134e295405982b30da22dac53785a714e20bdc17486c71dde383c95a80cf1e9603ac0dd8f9880d70acc53882f700d52dae15985c504924a046ff92b501a2033c7a0802100e603ac0a38f8703763b72491cb6d16d6248c5334b6d94be13ac2a59323121d2dae88b8a73111a0dac51d819f11a12d962be939a9697081c5a58a73145a06e437190df06ea0dac0bc8a1d261a28ea5a5c38f040e2d945a58a7096cb081c51690df02f2447489c8a4b0c1a15aca758a6696971a5c37488350e2e1674266911d1495248e1c186970dd220bc8df92a314960dac88e8a72921f0d9c50e48ab88ba248a2abca710d422234050870714e60dac1ba8a3b143a22ac271855714ce06644874b3f870a1a841598ab9167e28ec1d58b65169629c25a6c36b14e52d2e52a82b305d20dac26382f720da4a4c5394b3f8fba0e9c4d34ab9856629c417b94048fbb297c34f84e50276155c9a88787237e4a8c1ba8ab91495155e50e8557128229ca2abc88d0d4222ac2ab817911d1155e44686a11156155c2758a5e8aaf0c2495e8a072b9a269c1c5856d040e155c3ee8765039e04ec5164aef827613940e78761237e4a8c2ab8a4b0ada2ae69488a72956f2f6c8ae84df156301cc1a6451d8bc6147254ac31103360d7a51eca7d099a2942334c629099a19a24f8c25b04fe0a0435f44dd889613724f6c6a1240a555435f49d380f64c724dbc635232d082e0fd81ff0416052a182c3050f5d2656b1185049327128c2c3498d83e64b1a4c1c085030925fe080948292fb0354a3a497b805e037c8bd497781d652424b9c105038e061a0edc2ed05c62ac205ac5a50d15002e9738144800b09a40058739016a001400381da8fcf23f43f3496f83ca480228bc4e5243e100419c851692d30a0c1944145906a1ba441a86eb0c9e1a6441a8b81168a25a441a91cb17022f2c351863f2b621a5c34c814492d320d45c086510d322a524b3c6a30bea495a4b2c53d03ce1fda0a2cb49028a27224b0c1330161023604680aa92bb111427049598d9646524abc9571f8e16447e249578b26165c86b4955809203a46134951850a0d324a6c6a12a652526b0e954492831c1c36f493982f253aa49ac02b042e11ec1fa4931820a07240c2492f866e4daa495d47b063e1db43a385ca8f771a6c200864b089a13943dd84948023004490649298022469a492c0112d25248e00895bc923f0044ab3491b8022462a48ac0112229244e0089584921f0044748490780225082482c01124252406008953891fb004490548f98022548a47ac011262914be008852e91e30044a0a48ed80224c02474c01125fd239600891ba8d2b004434a44f5802213d2470c01123d11efe00887be91bb004491048d58022444a468c0112379233600891cc88a3004422848c38022473a45dc011235922de0089160805b0044016407f802201fa3bbc8b70eee419c234905a8eef11b43bb48b79b0e360c2338d8091630ab41548d70915700448d3930e91531b44b0048a584c24a0414086c490cf1a1433d86812af5216e008844323f520f694581cd038a3b1a40cc155027918c63188b7886e3011c1b84807873647b2301c6970c0505162c081448fe31314403477b8daa4c4a346c3892d7919ae07589b68b9705449e54237884208da037c43900dd017e06b805e89070e9c24145b38af24a122d1c0d52ca512260ea9422885715d489243ff8d5628f21fdc3850b950e8601a842a87330044223828b244100e623480030e5a027c000800900710dc60728ab68563566c1b583771339091635292dc83470f64b2640af8022068c8f740578092013c02b84b70bba02bc3e7858b08b212e4aa28657048a0ac445e895b17960e8440c8831105e1e2438983712272263a1b8c3a106e20e6433791ed13910e6636b88cd2542476c49943718ae224cc9f0889706e22472158c057009e012425b87cf0b1611642ee83ff090a0f6405782b1073247cc41987f3105e1c4c1fd929d223a226c4c0862b27c90ffe024804f00ae)) (q (ReplayFast.packedGroup 6 0x1384a1f922d0a121a241979391050a0074a7f47f582664c8c2858689087a0cbc142840ba98e1fd2102c0f902664534205843d287e05ec26f81b5040a075c0ec865b2ca9102e35c850a812300ec09981b701ea02442218177182e1384344824ba45a0cbc9c88285003a01fa048c133036e06c404587f50a1500ee12586610782297c099840b01a6036406f8e131b220124048803b0155102e52f83c1049619844f98c27081605d40998e7f04ee30c46c881b5055a0edc83e81d727b6083c77a80eb1756020c7094c31826627cc34485090cfa0cc49f48c2702ea39fc0188315035203c47a681030162304c0918ef50e8e054444a9089123609eca5f440b8266092c33083c114be39fc0188277062a3e8493f8159024a1d1c44a840b2111307617083bf20fa1bdc5ef440b881627ca44ac0471129297e6118c1c8fff3e746158eb480030574219812514be1d1c00087fe985f19841708da70e621b1a616d4d71825309e0998c26985710b43b9422d8bd208b2613d3810d853096087814a984727cc344932302ea04cc4ca85090cfa03e4a1f820f09c2137c0da81d7223a577cb474bf185da446a10bc0f509c2137c91680a70cb62fc410b88c3183f019c11a4c1d93e61a2460b4c1b85a64fd260cc05b0e121a84361855101621b44a6c4c17826606dca1f8508982b03d4270424b84960f041e28fa698271b0c2a8854b0295102e0278133036e06c43448133011614241e789008497092c1e0840a981f03e40bd440b82663a0c02689f3066219f4344917d04f6452c2058c0b0bae3bec6ca82ad01be2eac0408083010a240470c8f51081e4a22605c133132a53fc991440b82ce01349f48331028e052c13d914b27ea0834a01840b00fd092e98d82e102660c545ff8c0b07823a0c80f95190e821cd4125907f181e0ebc8518c118dee427a607c1d703c23d449a28e188e4b0cdc1a3424baa321d04392833905724dac12581c9000e3d440d48d95055a037c5d54c0ba6360f041db8ce719d241fc77d816703ba0ebc0a681470d524f3a604ce5b0ee63b12603c80f26d2546239fc6d10d9e1c220b2c10702c908de24894b30e7e08da602c04500823782601d0990dee42725ffcbff180609dc134901e98072ffc807826d20912ffe135827904ea405a5fdc26d04f23de25fbcf8504d63e9a5fac08322d52fc625280aa97df18842af8aa497db47e41f148678a56219a3d1c0410922108c3d14beb82d6246a5f4c2792b712f9e48d844725d92f9654a81d917c34cb40164bdfa08e4244330909e97970fb40164bc99d4a3cdc0e08dd885770aec0e581bf0392370215dc4bd037a06ec6e34005857600122f7cf3d0bde37ca5d5d67b01392db65b68bab1b5e119c6cd4bab88d211ac8674b8780ea0d325bcc22111852db68658da708da43e237ec6fd03ca1bfa5b5ce0f0922418a5b0cd47092236725a6c46b09224f5a5a5c42900711c466bb8710967f42548364b2d8ad647d2385c3eb005914fe26386450c4e15b491f83b70a7d1016406963682fb0fb42e0417b887a138205cc08708420f3401a80410e421c3c39c87ad0e164dec05c840502f605f41248b2c8a27139428995ee9613031c32f83a9257d04860bf812090d305cc07c886895df15aca8746738d9613342258667101646fc3398b5a957301240084ab78d6644cc0494a75842e08ca539c6890a0529c630c8611097129be24894b10e7e1012533c16b04fe246c12f917f2aba175a52fc03128cd22362dc95352975222e2878101275d15062a085048bdf06f42f743978cbe222a011c02311190e461c8839694ab087412f4a4b826a49640dd81c11bb500a693d8029083128ee0ad815f1c8128b679583392075281e2618a588183030403e84e08db71b6c30694ea872f0e5c52149a781da01fa491c9231a96037c737492381c2039c6a442dd9ec6377c7578f2f066e0b72487c6431611223601083129117031c95f48878c8619445054807a27e2e023fec21904711fee30686090092013c25f47dd855e16c4068453b8d4a14ea3e4d34d099a131c5b046c79e963d6c3308f608ceb1a94af986bc873b183c30496be872f27f41ce8a2687230e5c1c845d9806a00cc0178d6e8aaf1a8c2f985d889333edc2d88faa805300a40158312872328cc1c88a0e872f0e5c1ca89fa83470c24ac540d181a2299c24c8a3b111a23d2068c499147603441bd806b14ea19d40a287db0f72155c5399139223a188c5258a71251a112c95184cd09c6297c0d184708aaf01ac53a80d106f605143ed8499147619d48d7817906ea28741849634893312644d3806b124629d224cc34f01a201ac0dc83ae88bb117422f802c85af474c7814245843e1882068ca7101a228ec4878a3b00d629d449189a71696258452f40d180d629d451683890daa034418495290e1233ec1228a5f169657044d340d180d629d45168699071246744188789143a56041a180d105ae281c17b82e9207d0b5e11e806b14ea1a641c4919d106e1e7c41987bd0c860a6c2ab8a55098e41f48ae957f05aa0b5c07793ef20fd0346516806b14ea1a641c4919d10621e2450e9581047a0d0c41b879f10661ef432180d10d721adc363829b0aae295455b84c721621fec16bc23d05aa0b5c05686590932171c53746c780d629d41c48699233a20c43c493510686560441b879f110e) (q (ReplayFast.packedGroup 6 0x215c52f84da90af06dc19780a91119212e2208133036e0cbc2dc92c12722196449a440b81ea102a3f4c07100021aec991441788820f3c09885f3082d01c6038868913e5115622a84e08e63196cb37934a8a6b0bb41748a008a4b076c125c2e913fd0816031890082f736441568e7f1b22384c1258ef480e327cc038800102660cc4143830b088e05ec2fd85b90a1105ee14385f30469044e32c95b0814b3d6c7ea81bb1e3502461e283c11f5101c600381332a5e1412003c0010d6e001a02ed46d2545011e06c8dec80770c3434480a711c1001e00089f30d121ad4991400185c204cc18a80910002011c36380070076198474a810302461d1c3978c2e80770c546d98e9f0206048c3a3872f0e61001e048800105c2011c363803b02f605cc099831501e2017433082771d2a00c408181230e8e1db40038f1b02a201c405282851236215c86e40a59d2a0cbc292900280e301743308133008e024474a80071e36010c018827700020b84363831521e610cc1789648800f0c5402e86610266011c0488e9500020b84363810302461d1c3b6817b01e200ec025800700e20a140898c0a80e33a541978493040a400a02ec17b01e2024400082e1008e1b1c01d817302660c5474f810302461d1c3b687a700ba01c487f80e722163cb429a8285123643ac211884b0ee6434c134843f014914d674f832f201a149634482a928f62654052c8b7207901c602e8315026602440238e9f00020b84363810302461d1c3d3876d02f603c401d81730096029488580710a4a0a14a7f8beb087e43ac42590d28a4b3a7c1978493201a081618582a928f6299c81e4071883e108c2148071116e43ac86982850a4a52fc249955c814b024402390fe80bb024402390ff221616448834047840a00ec35c813302f600ec05280f100ba09dc330817301224c8c2858689065e0a140e980470a6a00c40a895190e8e1fa486a885785e222523f4c27708661dcc06c914d111638a40f190d88a6b03c409993230d120cbc14285d702e6142c0e984eb1d1e3a2c28785352299175e88e952b2aad14d60998e8b0e125764ae6914b1786171c7334047807605ec0b980f10266142c9918689065e0a140e982770cc200040488e471d4e3c4c785803102ba10cc88880470e86512a177c63d0119017602e8205800204cc0da40ff8d724c8a02ec03b0d7200ec0bd800100ba312c05280f101ce05cc099831526464e042858c3b0d121d04197874d050a074c10282ef04d214d407f90308a6b45340dc8857204a45f42eb914a85df04040218773295a108c870420583a6039c7558f1f02063c3c02382ee83a7013c21a807e814b1ae4003405d8002024409983151eb23a4c08181230e8e1cbc02e87311b4901761788091007605ec02e8f1901e205cc35c81331d264c8c9c0850b21e21a24275832f014a1dcc134902d01ff22dc10a83f12721029620f8425116e52fc86d405d81e25b441db90b0800f05cc29a9322800300ec0bd8173012204cc0d48001000e198413b8e951b4e037c15683db1e361dcc5d5841f084e17a404190dd00ba38cc027900301d60a1403f4007862a36cc74f80df21fe442c23582ad014a1cb43a285cb02463cb407f94f4800300ec35c87e9000e19840bd81d30352024409993232702142c27784f109d60bc413b831512460004a8c87730e8e10cc213872f1b3e435404e804f297e020410240019e2600046a9492384ee248c3b98433055a367a491c2ad1aa51fa600382770cc205ec01d81d30352024417081331a960ab435c81330352352c0178e4712463a3c21995530e5a02740418db903aa21ba003c03b0d72001a175c4cf0ee5001e01d809102f6001c0738c4d03a606a40998315264630ec27784f10e8e1cbc3f4804302020bac4ab8dab05df0bbca56495781ce2eac052808108d6132c622877304d240da175c0e705d652b41568daa8fd3039c6aa82ad12ad074e09980b117f1001e62681a902e604cc18a8d231b4a43dc0e980df055a3c64a8c8bab0e8e020400380830e5e1db43f48e31014a400402480eb08da0a1403f90c9083e26541f4877309e20814134902c989b04cc7498c4b8d7204cc74c85911d2d074e099805b03a659420bdc09102f60f147f34c4194aa452c19746f18da2052c37893ce92af3554b6e8f248e070a14197417b82f61ae401d417b82f604cc0db417ba25604cc045932309de13c4622817b04ee198499184eb02664e0428594bf012200ec18a87031896255c2138c411d7a0bc43b94c41806209dc0718159262d255e4ab90d482f70244620932309d604cc9c0850b297e00ec381817a98970f1472c4c4983d64bf20bdc3c502f5311602682049883038c0738fd2987f577c2c2866b0fa530f609285cb02ba3c8261dc1250b96057478f42ab85560292619c2ed01a130c60de94dc984b0d2403f4ab7a5ca10541ea85088ff7572c066470382d23092035c2ed00d512fe79681c11c7d0e4615696e08497020c5d54205920200b410a832e82f7458c7ec8fcb084a3022048c03b0266016c04880f9040a1fd40bd844309c248b407c844309be06d417084e1229a075c0ec870302e622dcafb81d5031a113c1a4807f12361fec25f848b0c262adc6bb8391217d05ee09980f902e64c8c2858689087a092c0bd4a5f85da0ba443547f581f205cc09987f50886) (ReplayFast.packedGroup 6 0x137c6c581d3a23a04cc9c0850b184e1c240b9914d03a630fa036c0f9062a05d422184e109be083c03f8461091e06e4026806d272e36dc7078dc31bfa1ae4425406d9a92362c6a78d790d7224bc6be4037840a2234b3e80ff000204cc0da806d26461a244f9832f0662318c18a8001264613ac5fc8c610e8e1cbc118800102e64c8c2758bf9062a31843a087470e6a1cbc1ed950f07a2083c0dc81d707e253742d18cc9198a00dc82743db9c0e38142c88e0887a3018c03b8315000231843a3872f0e821cd499184eb09de1a0409993810a161ac402d950f08c20fd4a95822f0b761c244618c17012a52fc3798c6720d63b94832888b20bd0cc66c38d830b223612036c20502ea04cc07f81b507b60004102888d2cfa04cc35880ff036a31940ba8315066206e410681d903ae246c73a806d0d720f4239fc0d501c23812036c6830e7e1d046e18e011c061d34036473f8d060fc43fa906b04f2410a198c13300021ac410280ff111a59f40da8c65066239e41e8c2310e5a1d14a8c8eee866308140ba820f01a6018c03b813300021ac407f888d2cfa06d463283150e7e1ae41988e6f1ce6308c6db4331840a2234b3e80ff0d6200041988e051c1a370c700843104f21dca198c02f026606d4102967d0d62016c000831526360cc44f9868317d219f418587410e8e1ddc11a87350e5e54ac1f685bb0e1214bc55280b1182e1bcca5f8bff07a2319ea88907298cb05d46c48d8b07b6048c13c86b91af9318e7388e6f0b2239ca630d519024a05747734c2388d62fa260cc1c71dc92fa601780412a1e1cb43a286831c8639bc73b8e6902aa2fa260bc25b04be0accaec8c172741302e0ba820f1b12362c35c8c19228e09e4091488d81fe0814099807d00ce01d403c888d036a1c0c344830d041e13840c588e0911b01e407f82050d6204cc00081b50e061a241ed8509036a099403c807500ce0c5410781b903b2062c48083cf06920cc4141827b024639d434187f51bfa370c425c92f1c011fd63a3802f01aa0fc41e84683aa3204942ebc15b1dbd0fc63a087470e6a1cbca6e84c52a1d048e0918d4887a33b940a88c508463383c836951120ed048e69e8d891b06353c06d8c4a81ff081435880ff0fea308a07fc20501e204cc01d80ff223a175c055832f00321a2460540ff840a00ecb3e80f103521ac40008133062a03fc3638e790206048c3a0873507a24c8c285868913e605cc8a6906d1c1e074c0dc823087a305d448d820f037241b47078231a966418a07fc0f102661c2435080ff2646142c361868902e608c41f883ef27764e42118c07f298e0074055922d272103fe07881750d72153ca528331298e0074055922d046900ee10280f103521ac40008133062a01f403387030d1200ec28495630b5a08c4198827f051203fc3638e790206048c3a3876d111908160998205036d0b1e16380dd01ca360a163cd5b01c23e420bec0670266016c17b828310961a0c344830d11c22404284817d07a218f416349359bc6356c75989351f151fa63f48de301aa356a62fcc5f18c631824edc4cd098e276a61ecc3d1bd9318e07080db1a7531866b280d51bd9317e06e80e501ae350a62bd043077a413a102cc570409316e8218335209d316679f8df7038e3b1a62bc07500ce04cc381803b0f7d08160998205036d3156aa5907898a71bdc6174c51a0d6225482f4c4d9f223e5c7598c4b88621dca61ec8bf1f5d30ee77581c11c15305e2478ab697d704042188c688eaf38cc0e08f1a8d6f057c0a98e44840b1adc102817700021ac45f587d109b6305c07a84430d121d5c03f42058d620812617d0730b2a41a25f5c6b9040b04cc0d8808b04092f0e06b8e32932b4df48d88e0492af39cc73785951c9d0816099833113e61a241858509046a48b41f682050f7d1ade358813327021b0c1a4834b0d6d222e219888a926b07349cb488d932a3fd2425c28305120cb2381c1330e0627ca35bd3230d1204cc28581b703620cbc3ab808b0d6d102e21e840a8fd3037406b8d3c8d6f1adc03b83ef0f7d1d5e099801d00c64e4491687be8d6f13bc03f88c3015208bc1fa46b1826600044ab86b7051a0d2c35886bb0a16212c3ab967d026602c499184f10296142c220868927ce0c5470790711cf23bbc61e81010e821d1c39a874d0eb21cbc3f4888d1e96021c0e3949d030a418c1a79079009e4b9448f87310b1522360d491511b162234230950e8fd359f4707932309de1a24099850b05661fa4a5d914f22a2362c7a581c70b45212e4ab86bb0d6e000449a82f712ae04cc35d850b26461a24340805b1095299e2c99076850301d4140828b1a0e40648258e791dde06e44974a01a2d23f924cad4932031255e099833113e61a2418585090b72598a49acf9910af41dc2f5c59320e115068258f99077a415a26dcf9900e341dc003c59520d9000626d807100021aec9f3834b051a001c36f8133062a4c8c28580b109e211043ab814b10ae49f452f8541294a03e42f589230ada36bc71d8e9b2a1e4d6461e492385da0ba4502485780e2000435d9323069604cc26d850b0eae13bc34486b1051a001c17087e929760cba3f4c1330a16110499184f10d120fcc2fd865902261504a5280f91bce0b648b7825922a2114404c88c289b701c400086bb0266142c3f486850d121a041a5828d1096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55418e95190e8e1d243d387950e4a3e147bf85b107c50b7672a8fc31ed63df47dd831d066e171c56f4125a97e50fc7e28ebd1cb23e847e98f6f1f02109ca8c8773063a0cdc1f28748801b1c1c2a886ad0d72153c2a586b50da2000409284ff0a020ed4006834501da31442f7826507863194072804302a60b7401a84290b2a1c7c7fc909b203a1dbc2d88498868b003400086d1076a0d1433f87930b2a3fe4139909a8f2709c413c87798b2a402233fc3c318ca176407284c10086054c16e8429007201846b68d931b2a1e742d8932b07cd0d1e0e181c11a821bdc6a24345801a000436883b5025606ac0798c51068a099433f918500fe1a2cacb801d06250d1607983c3068a16547fc434598ca03940218153068a0b74a85875f0b2a38545258f4f020a021c1b38184868b054c021803318a2039416e84290e3a1da42ca901d1786426a16ec5952109003600086d1076a170426082dd01da212c628800d090e0d147d18d5d1f4e3d9c7ce846b0b622ea45cb856d0d262e821a2c5c100020d1c0aa834513dd0d1e26091650b8200041a383171aae3dac0708038868f27bc2688346801b03b42609165001a3e8c7d38f671ef23e742d8846707ce1ea43b78499a9260dcc114400d893205540064499898245947608ec518c23012006c089035613048b2849918c2010c18b8f711ed63d8c797803508ce0cdc08284d1279a003496844998982459426883471d8a3abc7588eb90066084cb6985b10ed208aa1a3c043068e3dac7b1950b18d10d1e02184c122ca00cc24e80610f261e743928f851f0631ac7be42dd80021b441da82dd09320d1c2f6c27104f23dd21dad3930506580c11943478bce170424c83b5068a0d1a2f3c04317ed126626091651f4635747d38c671ece3e74235872d0b624b521dac5d90982317c8b280610e421e743968c630bce0ed424c80391aad179e6b380391f7d126663583b59ac254446f443478bb2130462f91650da227bc1da804302aa179c38f872104fa1e543bc872d28a60d1c631868b066a295410e85c522ea17b424c8f68876b13042438fa31aba3e9c7b383b51f39179e0aa871f0f2a179c39280391ef927be26084871d8235347628eaf1d720ed623585b115f90b760d580f32ac2578c42585c118a256841da8c6105ba3cd46f28fa71ece3e740e385b10ad30dd44f742dd82aa15a406d831705b931ae2d8846707cd15a618b8dde876b1704000856907693146026827d00fd15a62e084c122ca0004ad084d10ad205547608ec5180b3abc7588eb9042616c4233822b27820f9a1dacf351d6a37947d38f67076a3e722b4cc050982459416e80330ad21c7c7628eb11d721dbc5e1c5b129250b7616e8ddf091e124420d8f6c8ad312743c987251bc23cc47c28f7d076b071c2d889be824b154435686b90a9e152c35a8569024a0ed40d881e907860ee473d43b59ca206c40f483b51ca504962f7827d050609940ad8125178603941758319063e3b2a5e1c0e50bde09f413284cf0b2a1dcc5e180451db104965fc81248bcf35346ae87251ab104960ad85e702492fe626091650862108ca5f8fca8bcf0c642f34125806204943a184d10ee63024b698eb08ad31ae435a8bf9036e55843e8826504fa15a46288e51062e392a2b4c56918a30f0c2ca8e808ad331447208e511cb6392c7268c0502aa10c42b48c698f261c92628c0db01ca36d25fcc5510d72153c35a8bf918a206da633cfa31aba54446f24c639fbe37d4a888d6a98a303ccab08c5118c61f441328c670862118c18c8ffa98cf1dcc18c8c658b2a3bda631c84b18c21dcc21884631ee9318675783171d69314618c94b897f31ae42a8854f0d6a06dc0ad81250e8e03cc2688bf9099e165462882650fa13146018917b0ee601046e74bf982b6212c2678bf8909709941ed884a987f30fc7a181cd1d45312e7078f4b038e3bba61fc1cb038e3b8239fd2d50e59048e02c873f024530ae7cc8e0f03823bba613cf9903763bba611c59720dd20f641e8e211f7207047814c178cf61af2246c5bf0ed51106220813109192fee30782992aa12fe63b98bc317ef01046e04bc981c203547194bc3806251924d3c67d0d8124167278f771f2e09b4626488d85860b2a445c0e51785056e0ad815902a23ad2425cbfb17ed1fd666c8cd50d150d26737906b20b2410c1a48ee48d63055401c46839b4e5b847194681a90a02740418e268bdf01244d344cb81a6317c024807e87e3531c05543db809a01fa1e8d5330cba2a921a4c2791855081610996ca82fb19f435f40ff85762f240e281c31b7d030e19c93b08077081c2f740379f3200461e1904a800304cc07f803b040a00dc07580490d6200040ba84430022083c27084df03c6078488e80c302fa41e4198c70904631a84aef41d38b2241c201dc133007603fe2858205006e03ac02486b1184e05cc8a681d5069201fc1f783dd036900ee102803701d601240ba803b0a9e01fa01dc03b040a05d401b80eb0266083c0ea81b480db1cfc01786830e8e1cbc0368be908c204c407f904302b6314207fd51109961dcc774406d9c0a38346258dc2806f03fc1028133111a59f401b806d120a10f4221850a80db0004099806d046204cc285843d01f21ac4000831509c2137c23081d31c1e39e4a87935918c108c6099850b087a03e4358800109c2) (ReplayFast.packedGroup 6 0x19847de94a309ae03bc2478de9013a459c2518fc0813b020c0178721044e1cb4172809c845b034c07180e701b2037c69d8d6509be12ac6b440f5824a018400685510d5a1ae42a786b500020c7427f822d245a0d94163922d08c2000407a86d107863e347598f9718f6010c0aa82050d161ff47b24365890e1b4406980510fd2137c3458ab9094212b425584a72bb21ff4147821d1042098a116c12500c2003435c854f0d6a00041168365058f35f47c490411dbe4124822802f0086054c21694cd058e1c721b2c54f001a018411681250d721ad400080f506ca528c07783c31ab63e347598f971f26179c6f1802f02aa10b433f43658786356c7c68eb322ca1ac47c8431d80c206da163c273058d0bae39693b8858f07a47f4422d81a6138416340f583d203d210bc77300723b8a092c0610a0206da030c00d0e0e1ab435c854f0a961ad4368812509fe14040308217078a000476f9041209232fc822804302a61a2c2ca9043182a118491687fd1fd209cc17542198ffa08e42d5868a842f1ad42a5854f0d721ab4383800d024a13fc28083c300c107a6132942d17fd03d613882791fe50186368800122e601841108fa11f123e9c7ce8c7d01ea1a2c270922d0ffa3d9c2d8815b85520342030c3c10da200047598f9718f63e347c9804302aa1a2c0308f912292138491687fd1eca16c418b8a1d06ee2c72030cf971f1a10b401a800108ce134403083a125a208143ce8f8f07963d941f38419043216b432a942a824b003435c854f0d6a1b44092815b03d208b435b831d1cfe39a47418e45186e39f407a80e304ee010c28484e108c2081410b8e5e863b0f1c3688e6f1cee390c7368c3501ea09e4021850909c2118410b8e5d05d70824102422d87860f143688edf2082410c8248cbf2a3210b407a87470a1213843d3846107ce085c1b241e9824a003435c86b522e607a47c48e511f4e0bc43ff41e982b60494006854f0d6a07a41e08e4e83d30f043688f911d663e5c8a48c7b1f1a1384a8c842d08c214243a382170f4e3d942d883e682b7049400686b90d6a00040f48221045a03940ad831d0cc23bec8438043020210a4391826504de2ffca168ffa83d30f0c260917322ca0ed417580e703d10ed672786611cb50bae2608c090cc23132092c00d0d5a1ae42a586b50da20f64a1f80a3012604941759043183a3e8218ec59520890bae175821907b2028c3688001047208cc91685bb00ea02343798bde85d708b40ad822101ca0f1476f8fe92092010c5f5422d9cd2198474142219f1219847d34125a87e088409283c307823e42092c219287e049410c83d901461b440008239046648b42dd8075011a1bcc1e38c2e824b00048b994b504722fe491683dd02490886a1f8221045a0ef41e38c53209d08b67c891731d7a39647e98f6f063a54fc3a382f105da1db4116849c844350fc11080e505d61de4330843104f239743b98ec885d70ed417583c71dd90bae17583c71ced0bae13880e505d50ed6072866108620ed42ca8ee8876b09c43b98956844345cc11080e70cc2133c60442219c9e07a62688c4c824b46c44828661181100362a886ad0d72153c35a86d10002003409283b5044207a41f284ff0a0204ac0d9849901f6137c22a8c510cb61a4c305860f0d160bdcaf0847889333bd484990831fee3644847804302a60abc216827301ba49421f2c1b703d31ad42a786ad0aa21c1c1da86b90a961b440798c512b4212642e081e909fe04ac0d583e51e9a3bd484990831fee06ec2d884cb05ee565caf0802926e61f048448bd508022f02265c569137d07a60798c510a1206c4344808b0fa2019c0f44499ab421404a1f94bf1dea39fc849908920363fdc18f85c712560ddc59043b58da255841da84ff036d11e61e983a509324cea1e9c023034908861e18124840b00cc2d8842d288507a6461822105320bda092c00d0d5a1ae435a86d1000204941e984ff0a020ed42e082050bda07a2102cd5d1f4e3d9c3ee8f9c83d3000436886b50d5a0f4c27f8501076a1704006812503d235347628eaf0fba3ae20f4c50100021b4435a86ad09fe0ed42ec85c10e0e15442a7804302aa132c0d982051ede355c7ba8f6b01f6137c216848f0cb60bdc159822703d2377a113c8270e6a4e82102c15508f220fc23082f7056617bc1028d6b044e3e12102c5b1085a0f9c3d48771040a1f746ac45ef82aa35847be8227866e084c1578317044d132e026827d0bde216c2658ded1f9e3ef48b28d650cff1c84041872d298911e623c8fd2893312ac16f44799f9e3ef48b28d65090e3e042d8846d07ce2ea43d4876f06ee08a21e9c001001a04940db41e983d2552cb2a42dd82620f3c1e941258aa21ab435c854f0d6a1b44079956110963144ad0812509fe140409581ab07ca3af47e98f6f1f7a16c47d08f39020a3e0410982dd02aa0cdc18b8089273e1d9c11543e581e620fc26f8479014e120432d82f70fa2019c45d83458da21a2c8ef965b0c410b767c08f391bda0cdc0828317038e51fa092c54f0aa203cc62886b50d72212c356854b024a14242e0868924f60b747d08eb51ca23e747cf883f02b604041f242dd85ba3b147208eaf1d723ac475d85b1063a171c58c42dd82aa0b741a28e4b1ede3db4080883f07cb11849e24345868a396c7268e570b620cdc2e38b52868b)) (q (ReplayFast.packedGroup 6 0x1ad42a7894105be00042dd85ef2b2e17a22f7c2632cba17a22ddc001051e247c263887f11a60de44a54463800214040d68487077d0bc617885bb26e6131c5d985e3176d0bc61788661099e118a16fc00303ba00a437b86f30b0a15f42c181751282153c10684df0dde078c0ec85430002314417b82ff05be565c033828304a6183c30d861f053a230c1a2812b0bde0b942538adf15ae2b6c3dd8ad88bdf00042f4c45b0bd20da49b98a228bd3131c573445b86ce4dcc1b2c37314810d2626384cd16710bee5f48db684ab131c477411ba11a426c70c8efb1ea22d346ca408984aa046c044425595520df454b411b86ce0e1459a4089870a0dfc56940298006083436880010d6a152c2a786ad2b96022432d949f281607840eb80290b4e1a9cad0891f27ea095408d94a303fe06d49d280a7054507fe27f812b06c9046eaec86a70cb612ec92e845b2332233409888c3023503369b984cd16d20d9c58140298da200a407187d329450226356854f0a961ad4368800101121954aec82fb082a0f5411040898006153c10684df0bd21ab4ae589410a96077400080cd035a06a404481ff074e17bc01c8e75208e4dcc18c84c71615033610684df2b9603341d381d70cfd048e09183488cff00040da8501090e0efc2f7c03920d103363828617136a083426f87050c22572c10686d10a86000490a85ef03fe06d406684ff00461a2a2f7c1a7031e0efc9b9927d097a39bc18c90428bdb0d0c1c2903e8bd31ab4ae582f687cf13f41f345e786ce0ba44fe45d9a1260f0483545bb9fe60c5c824446388c639943b98ed083bb0774001854b26dd077635a800303be077436886ad2caa184461640038d72000a278c02d11860f5a15bc2b7077f115c1b387c8824f575433340038006049c29181650006049c37783bf0a4605ac0a584f10a1116c69b984bc877f1b441ec80a3279e1ad460942b7a826315c1e383bf20f90a9615282b70595129e2538319062e39822b4caed06d65a12093c00302d61b442a586ad024e595430893d08997122c24280a909bd12f65858b21162a1eec5874127897a152c001816b0de2049c0a544bd8d5a152c001816b0da20f6405193d0895b18cc5be8b730f762e12253cff7063e39fa250c27f14a912760e181c11c39126629682e488f311e40df81bb1dc111e67a181c31d4509d613a877288af131c57b43e784420fd21f2c5830aea06921efc3d901461dac97443bd804a567a1ddc2e915590ed61ab868a86cb56842969154868f028c5f98cd10fba325218ec44f09710bae211882c844f16f42e082270bb90b96172907d1dfe0cdc81042e585ca3bd41998ed685cb0cd419c901a81ff51e42c2946080a703fc02942c789e213b4b0242bb9c924ec475342ab9d0a4ec477f426f8ad615c44f5422d8c1e4d1a110c5a9249103a61768a22811303a404487fb2729080e1e183c5208507a61748996824b3e441e08fa081eb372c45f8efe81c7196c25d84b708ae106204ec0e31329018632e92be80a712f415d8dd5039a3a82023d37327110026004899480734dcc93e400d87763ada004c0e7008d000e00086b50a96153c35c86ad001a018409280f5045a027401c8009078e07a4001842d077e304483f4003a45a1184368820304423bec77b8c4f00a6000c76581590d6e13fc3fe868a8443010c0a98bf0840700d46a88d950086054c10292d1074235b41e582211b1d07a69168461210e3634779820302a6010c156911a801348b4230822d0da200247ce8c7d1aba3e9c3ff8e5109fe1a2c02987fd1ecd014e21685b10e7e0aaa004d22d08c208b436881e9001210b41dd915900a500260048c471a9a3b040018a3b09fe1a2c13787a50e5a0aac3fe8eae84df3b141f383df0b620f2c1e68eaf1d7608868bb93988007000c17582e4801300d4021815507424b44001871d07960024396875b013e0f9c6b58d630b624e648bb8d5683d3118475c8fc303d2080e2f48c3283d305540218bf11ac100e600086b50d72003409280f5013a153c030822d0072088204ec27704de09d40f48ffa80731ae435a8039040610a421682c7294603bc1e38d951df6027470c42c7878e424a113c233005608549cc420384060f1c7794203858e528c07783c71b1a384404ec1c105da0ba41654039844e00e418e94a309ae03bc2478347078e3714020809d1dee080ca9e4347878e354218ec3c71df6198477a4039806a010c0a980392946135c077848f063a0b9404e83c71c290c760a980430e421ce41a383c705d202ec69f403982a6010c18e82e500720f1c847431d878e36443308d94844f089c18e8ef31e12057c3308f052946135c077848f1b92010404e431d8086054c16394a309ae03bc247809d078e3842163c3c7210619848434227878e3632110c54f00c2049407a822d001a1ae435a9173044e08848b29167085a135c2518fe28443000435a86b900c2049407a854f045a00348b982270d5a1b441638221188e3ad476286611d7a528c26b807501de123c2f38dc10106027451d84ff0d163b0423694c50e5a1e941f385ad0b624ef47574221a2e60c740aa82211f42528c26b8fa301de123c6f2953d1df2073437b8f9a863b010c01c82e51f9e528c26b80ef091e02746f842e5806a1c84396846d298a002496842c787823572113cd611d723f0c7ce804302aa) (ReplayFast.packedGroup 6 0x3cc358814924a6019c353848524c112b63bf8c15095a12f40528955091b02442464499800617642c4848f0d4216d437d855112de1262265c9370ad625c224cc0030dbe12b435080010da253a4a72807501f203c426581b5260a042c28084ff0d1616fc24c92530a5a0c4c10f82d889332db424c82e90cff2acc2b68aae8bb315442a786a1000659bca9985d903ca0e9c0d9867f0d6303cc8c28067029119fe00084d700060efc2f7cfd5078a41b22ecc6a100061bfc308966f26b654cc2a886d10bb206cc0d880ff0216052c0fb45d98aa2153c000820d0bb205242f4c06705f9176626b83bf0baf42cc1db906c8b7f38cc7ad81c71e3504e609c8f5c8b7b024401b45bb8b7602d2052c4630d8e06ec052848d0cc23cb22ddc5c106420a1497545b58dfe1c0430a94ea8b631a84a9982f68a4b43e483b866122151346253906c897b316425e8ddd03823ab2267d31120f5132e2d385a52a8e30e225ec1bd0376374a256c26f13c215b44ee44a7924615ac2924275899e300c79382751d3512667078d8b1dde54147a54137826e5482246cc271e9504de09b8f5c890b01fca6585fb003a0c4c05a44639fce3e62074d3c901d1114676081cd1be1103e7c581c91e650fee22791da863749f42b6892285f70c4c52a829905b10bbe0cc95ec85d740fc770833720210aee305861909090aae305861909150a76228870b09e1038e02d80e2852350a454a8be0844f13345724217836e06d4101c17529bd04a67398fef1e8e4114094901483bb3bac0dd8f4882f73b047d981c91e750496a248a708247080c092411b8872106a071c093090d00a6145957c80471a344e183831399000e35c854b00050056a6594c70349000e00181750d6a00a4ad08015041e01d4368802309fe069c05f821d01c603a6acb825a81c71ad401495a10da2008c27f80bf043a0004b2240238002000c0ba86b500525684a5a95d90caa169c00a820f01e203ac07c806324022504356854f03ba1b440da8ab70d26008c24385c10c7a2a9408d83a501c6048c25382de81c705d410780f901e2121c066c4cd00db05ec50a83771605008e014800302ea1ad4aec854f156e103c35685a70da2005410780f1036a045c00095a100c6024c10e802d032a008a014c00302ea005410780f101d603e4031807524022504356854f0d6a0774368800100da121c014865b0d26038c11386f70c7a046c27f81a710061a2c066959723260d8414880e905ca0aea074c48701d213340bd8afd150a0fec57f417b86ea0dcc52740e9890e0aea066c23b019a0ac49b982ef11624e1407440cd890e033208dc509036a016c9238aa511da0d72014c175041e03e407880eb00c601d490086d10002106c0bd84ff034e200c34592eb0b82295410b959711a2162401490690bb230cc458927d0bc60dd450f4029890e115c556811b05d21ddc1ba831b062e12b40144217800205d4107812b01f203c424380eb24020c4c10f82530756085c17293730539094e32e82d8842f05d410780f908c505ee0ba820f01f203c407580d300ea4804000850909da162412991d704c22ffc0bd8175041e03e4078848701d6034c90082eb155a0ba46058e75042e1dcc2eb4253890e0efc0bd406d800605d400a820f01d603e403a86ad0a9e1ad4368800107b213f48f580a30d164bac036865b09721774227848c80db0054001817524021ad436886ad09fa0f64051868b041e01d400081dd01e214040da811714aa4bac07580f900c625042a1806d06ae0654a14961305aa00b41f58253094e0b9415584bc80db05d490086d10d5a13f41ec80a30d16083c03a8a5517fe4bac08b850101e203ac07c894107a60c4c10f82fb08c248b490a92f905b21bdc0368499095f129c5c542fb89fa0f64051868b0626087c280854f07ce0efc2df84a70c120b641d5849917150bc646684b880db14040ba820f01e203ac07c80d324020bc416f8c0b00da0bea256cbad0b6a2ea20bdc123078205ea177cf451832381216fc2ed05d227e208dd0470cc2046a014c4c7168d00560ee800302ea1b442a18001041a00a40ec86f70dde1bcc2c2857d0b061ad400a85a725c21a9cad095d909be247c628827b095e4b9420a894104ae17041ea822106c2183c26582ef04a60aec16f892324fa22c4336834986ea285216fcc5b1dc90aee14e837505570ddc508429da4fa1ddc5a1425388ae2ab41a482e90bd9005600181750052160c35a857d0b0a1bcc37786f703c6076410681dd0da2153c4a084df05be134415582e5002a094c1af95b52325094e8a5804d0a86000425682db04a60a744618221005a04ac15d44ada296150c13185ab043a1a2c27f82bb894e16c2155c5830b0a153c20d89410afa078c0ec81b90a86000415d959705aa4afc16d82530556013430f829d0a0204ac27842bb8a9e076400082bb06be59741b091930c1e12b497587fd00ce509c1f68be4895b0004147891f1206231c1bc88748577150c0009373095a0d9c25e42198432532405a42ab85760aac9b983510959134600181dd005207640f186f70dde16142c186b50a9e250416f841b0da200042dd94b505aa13441af965d152a0d8497587fd0c1e0a840338bcb0b7913462f494b517fe086427f84fd05d64dcc93e80891cd63b8426887728bd348b41df45bb800600a40ec86f70b0a))) (q (q (ReplayFast.packedGroup 6 0x2bc1da406d801204cc004850100061b742a780b5276a01b205ac0090072069c10b86d10d4213fc05a8357006e000c36e81ed0d7603f210bc0370d76153c00484ff0a021a8400186d1240a1bfc30486110cb6480c345821724e204cc26b80cd819a2cfa10bc5f9064a170a01bc0090266000c35080090d7e05c43e580090072000c35086bf0da2140427f85bb045a085c37d81ed0dbe18f41298579006e09d634583571549094e00480390df607b400186a102121b4426b858905de30e440a965b17dd08b6193941a842f000c01c80090d421afc36f86d109fe1bfc308865b0cba1a2c19181a705de0bdc26b84630a4a4dcc93e8006840729d431040898df20ed2004c0390112000c0048443275a59bc2bc86a10cb61bfc368805b182a12049d28359154903fe06b80dd1a8d03f6a548090818715c42b58ac6811711b46c54089801254dc10b406ba0ae3bbc80c80c31cf100de1a38ca700d5002636880390d42022407e822d04a61bec0d4808b0d7652a4001805b0dbe045c00481a500020b1c2bc88150a124e5416e95690121002635080890072016c00180fd04a61b7c2a881a90d76111ca54925306ae03fc3588815167e0024101803684a700e407e822d03521a84a5480030e021bfc2bc86092ab2480c177848c845b000c01c80890d7603f40f681d90d421bfc30895330b0a111c36885510d6209d4129803901121aec07e858503da076435080032a66154422386b104ea1a8437f860924061b4430881170c2a022c92391db07d627b4033822d1202011a13ac18d00020ada129c0932b19024615880911855045608a82fa81fb06dc12986a10da203f413a80e285f700041e9427580720d5c4a08001008f116c0234203863609d207ec03900b6250404484470d42000c36882030be603f4000925307ce491c40a863d07a103f604482030bee17cc35080390da2094c02d81170df6000407e855d102a0664284852d088103f601c8253128203f435080030b121cc4000805b0d420d52101c6a100721b44129805b022e15444b786fb01fa000c189925329d2080c03a8001077a0bec40a43bd877a1622189c6a100721b44129805b12821bec07e800309120c4c2c483bf077b0ef455289170bb90efe000805b06ab1b441ab809300db2db403643138d42016c40a83570755094e07e80890d761a8400187010dfe16d4304865d2406000c01c855d0a1248140db94a9040601d402a8001033209842dc80cd05ca12ba116c19d061e00b207ec6a1000600e40ec81eb2a660bdc07e82168113000c35083bf0072094c0458355045a1b4402d811701121bec23f81a5058e000440a850905bb0c4cb20847a81131a8401c86d100b6045c0018551077e48b492b929104a6022c1aa822d29521c0437f8089102a182430b865d2ab20b74358845f053a0c3c246c83d0561117e52f84da877f000c350803906aa094c04586d100b6045c1df847f034a000440a845f24c111fe35086d10d7e0d5c1ac868b00024984033828504fe2de21dfc6a100721b4402d811700060d5412987010af220541778001077e117e03a93bb06250efe00080030d42497a1dbc7571fa90d561aa80030d4254cc2be822d25220bdc23185250636001a1aac03904a6000c35095330afa161492b85510d6214940c68001077e1342129c1b7045b00e400186a10002080c03a926081733ea476383371f0d01869028060814f114c94140a5889e551204ec3b720f500e601c845f2262000c35087010a9e02e405480a700021624227865b0da2341c05284a3095612040d884ff02561dfc129822d013a4e94345821f06aa0c4a129c6a1241e587c1a282f6845b4a44240943f05621a8492993c903d20a74a1392db0fea019c2fd9262814b1a8401c845f017202a40018d0722621c04948822d01fe0b3492993050562029435d848c845b117c89880390b121a8405c80a90006341c2a8854f0002113c32d86d1024a12e4982804f029212f40d8850109fe04ac116868b08fe494c296825288ff07a426d40b988be44c401c858900061a840da8501090e135405c42818e2226b44ce836f133102e668381b2813b5adc6064089ab1a11fc37f40398b0a117c898800325221b44350854f0aa254cc000809d09be022428084ff02560aec243868b035a03fc358958d0dfe4f441d3852d0626088400e821129a601fc13280b90d7600e40488010807300e48ab40b98012149423186c706363bbc83690191c1e418c5b5905d02a602e2044c54f0b0a117c0018001013a137c35095330aa24a440d881b50dfa077c0f286b10c2a19549ad91db01121aec2fd828105da179c16f428188b60a02044c4df01110ede80c85c720c502262eb808920ae19848604089876e41ec2b48088813b02a410681b28013027400445b5a42a1bfa24cc0f901e24852002c0d900091216393818688bf1764242930529d6117c2bc8003093206cc9ca956909ae12f44ed85ee89331a8424291ef102a176400185b50df61544000896f29d6187ca7494e500c603c446881b5075604ac29682d8890b000c2a8854f000212642df81b3036213fc60a86a10da2121429286bb012241da2dfc4990bb21624247800329d2539407c80f1036a4c142808b6d1c7604e4256d3971b5d12662ec85510a9e000400186df093206cc0d884ff0d42000c36884ad090b) (ReplayFast.packedGroup 6 0x5940b88131287e51040fc436daa560db4257852f1b5a0ab41579073250e401a1b6d52b06ca14bc1b685931ad20ab41578f95250e3dca1b6c36d1b5114be89c911d09ae18343048171286e30521b6c2ad055e41bc9439004860b23d40e7c0a9039e445ca95911d060a0db45218b93000213461b98af486db11741b684d1146d0db61b684750a1315ac22592a306761f6c321883509df1f7c5994475946a0dcc572436d97062dd45b18a390c8646a426691a3136d0c1605491390c4644740e791172a5611742848383060a0db40a287db0f7211d422e84ee88eb15ac225928d0ab2138c0bc850307b2570c23a44ef86ce2be21b6c36914b90c1622e83830d2e1ba441791bf106213bc27292a306da0c14292c36914290c16366830486db0db457e44ef86ce13561b48a1a86db0db4068445da64604cc277850b264e1efa0e7c0a90d9e44e431d81cf0b16117426d820709aa3f745df856b173d136e4ec8369135d13561038fdd06ca274c1d796511f6a504423dc381166d11762c5847b0046117223dc58b075e11ea22ec3af1f6a42dc2c990ba839f02a40e7845d16fe0da4532405580aa257222ed52b25de0f649f3845d139e279c26a838317011176a95838f09b62dec5bb8ae9146e11745c044db89a20d9c50c41cfa27218eca9584ad02f24bbc9f381cf09b614261b383691449136e57a83731485073e1ec869709b6081c1c781cf075e3ec226dc4d5100a1ba41c189d489ab20cc3f984d513722744890899c89ab0da41b38998839f1a5c09886e9106a1d8c0e7850f075e3eb2268c37306d22ba2054c0a911ea1c241f78223015213442bd818f2a99134626893e726e5134615882071fc2488c1c783af088112fe4eb836713810fbe1f792f68447088c884434b86963092257cfdd21ea165c88044ad89da094c2b14441a172164c7dc43efa4d23f6c2c88fd486cb0d9443d8fd686cb164c2ca90ee815302a422042c7a382505a117c44d0faa586a054c0a90ada0ddc1ba8a690002286a054c0a90e12088c2c595b524fa0bdc2f58f9884473f942c991048317081c86f40a987de062c1118b9516fa2e140548b6925461f6c912814484470d94579418b87de4dd41b48a6b24460e0c0a287db04461a5c37488330fe6062a111c36906ce288a0c5c36909ca4c8c099912b0d120b1c2858179065e062c1ec86030ab6088c461866f0bfe08bc2db80d087df0fbc220c7091fc2440c1dc8597217a43e488489930b16161c87381ed03e607d42478f270a1e11021f7c56d06d60ddc51c40a982664c8c28581b70d120fbc05489f30e060d2c03f4205814608141d08c9c891b2ec42618bba84e3028c236846717f907766508ce304e2028c6458c0103ba038468e40ef81de137a244cf111e5a171c76e41bba1d244342e3903a8187030c33f417b837605ea241c4830386070470f44839e0207146e741bb8906070c0dd8f5289073aa40df8f008903028c21684211a2911fe024804f096d11ee103838f1f6911a61c1838d1361118e2cd87170289117e4ef84c313c511763f6912088b7345c4bc4459aa1e4e9c2d144419c763c9c7ae938b1fc10f9e0ba920087a713342638b9a859f0b3c16485de87a33f7479181c11c710af693682b9057a37fa1dfc42314dd0c4e61f8312877b203c430875286af04141ab43b5acda3f92070c0e116950e5607096dc824b4a040924121872a04821abc15310c90d563139636868f15f424140978886025a1a2c68911c10ca632585c8864b03742e743238d56244a18dc6d511f10c4e7018dc30392375a185cf871dba07046ff4013abf2004c6e181c31bc50bee446905682330e2c08c42ef83da0ada16ed0571dde0cd482542b78f061502155c581096d0a067868f290b8e3b6a13ac08712e5098e2568e3a84a7162c2c7845929d5091632f96092a8908b67958db11ebe442471e950521f9085e10b90f51b5a11a4866421fa65611ac2369082842f085c6cc84671b45085e235846d218d07fe17482ed140507760af81531ded05c688e83dc824b4fd4131830b0651045622e94ea82132bf42f18afe81fb4f8c33340e78c4a18ac06840cd81de4b2204ad075012a361a05ac0f92a3902be07894e48123036c0738e0e80db037c070906c8013002400180a0807330ec7ca403783ba3e52004c039001206ac36880030072002435080370a0213fc15591e30d161bfc1ab81ed00da15e408a406d806e002428080390d42000c8f186ff03da1b4415584ff0d160d5c24381a72a96153c36f94a90baa01b435d809080db00e400480370a02121c2a785d52a961a8400191e30dfe07b4053848b0da20aac27f868b06ae04cc8ae92eb0c72069c36f94a903fe01b204acfef0fba416a036c7110502034403685e3097e4562036c633143e0dbc53c4037807200240d586a10072002408480030da213fc01b96790d1601b432d85790dfe0d5c624406d8072002401b954b00061b7c0b895490aee01d4099834d019900de00484ff0da2000c01c86a10dbe00dc10b806d03da1bec31e80950af209d4b4a94a30249025636880030072002435086df00da18f410b86fb03da13fc0848589016a157c2d386a722aa025431080af0266087c1a282a2816b00242808039042e07b42c4855f09fe046c1eb803700da153c2fd80670df61a84368863d124a14bc122868a815f)) (q (ReplayFast.packedGroup 6 0x26ea11cc5e50a4a1a5c310919d10621a1434386e308ea19e42c586370c1e139441a876310661eac103823902f24fc4514800106e62b5211cc7890bca1a5c36493c92b760d8c11c83012c2e1a2c9aa813b142a2bf462e8ecf0a2a16bc40b468b95aa1ebc59e46878dc211d2342c4750bca14943108684896b1824306860f0bba12d40fa89b48d0b19e434b919d10621e2441987ab2a561b845d0860914921e145d186a30f022abcada8001167627749aa8afa8cf3549c40f452588ea18842f286970dd220c441a87630a4a2c040d18179031a277c10393f1168114964998915174a139434b86c92a562e9c39e8b4088eb11d429283691499149623a800106ce149223ac47500022d9a310c38907060e341c78b29138a56d454745f7829e044431045e58bca17da33ad527136917de57c8373148d17960008b9c89971a9426543bb877617dc2618a5905c62aea23ec5e508f9186e1c7838913351756322880088fb175430d447788fa11dc214467382ae04049d946598802144a310d2c7281e0caa30dca9906fa2aaa125c9232b55076e0ed824b0bed1866314863514f9080e34d832880a30144101416980a205a2252c0510949182e028957a8b6f0144a6c45ab80a24f42046c051011916a6028886c8b4f01443bd45a580a222a22cec0512b45153602896508a5301448ef451980a24c3a28bc0510a31045e02881168997014496e448b80a24f3a049c05101251206028881488b7014446a410b80a2042a22ac0510a5110a60288620880f014434543a1949a47445144345879a101a197cb312bdd022602886d101110cb64128ac2833b50a40ce431b8276474c761430d870e44b2163cf1d1fad066e0cd831a857715ac2ce42718b6e208a135c56d058d056e03e815a84b34b5caa740a380f6028a04bc155012d095e2a68674840b196412c41dd8cb2095a0b1c69f0a2d057e3148672801b5a0400640db81b61e8a0adc0670fcd03ee1868344814701f45f3409784d61c9202dc0fb088623f2028c0a307b2186434285a50c1616ac028845b00ce058c0af86b500b644e404b848b107e224c11a951f0312056a02dc60b2272016a0c4c4cb0ada15c4496415f88b6028c1ec815f0c16018c034809708a9057e305920300b7116c02880a307b20aec04b805b034e47bc0af84cb0ada09c4496415f88b6013c2148049014634446108d1d18020f345fa409780a206b402d40518d0e1adc04b88e70d6e025c0b1832f0d6a116c02683a1009e12040518035007e012c028815f0e3a1d0c0c4860b272644e41028461107e0cb40d5827103b90cb630d868706c614441b5836711c50626027804d00961a1c2d285a72d1a0cb4a3788c711b2236c0c4928f19ce25fc621445b80b604cc30591391252011a1d0c3a104f209b465543a199ce09ac65d432fad16025e35b81630cf21ae40bb86bb05120cbca3183a101f64b3c04b891b01460f642d285a7194e116a1d0c1630d721b1a197c6b7065e1adc0b181770f95081602880a30b4e16a42a583a1122e3454a2c820482b7028c1ec85a5199a34c4650968902b51ade0b186b70d72523a35bc6b7192110a6051842108523432363cd331922165469246b7878a3352358c65f129111e6034806309c1057e0af8c7d02aa311a0afc15302be313a0f4c1e92b5d05962998164881f11e42078eb2814f029c25c46ab8a9600220cec291033a00b234ac26d11291a2601880351d1108de11b906c857b0af482b90190586383a283d64309b210f42834237a0c6383c82e82371e9519fe29e867b8262140a33bc5d32d5519be29c804f0d2919863e4838306091926098853c8bab0e0c2ea463984fe45fa18dc54b09d61a944b2819d06350b7e16f95ac88af115c99c428780ea2ac2101d401050e18e41014611886e54ea2ffc385169d167626687a0824f0bb431581270b3910168c685ff0809180e86b850f1e2917e626195a487f748b4a0383fa8bef076c52645f385c629822f7c02b0831179e34f873c8bb30bdc82b45d7833e239448342998cb2553a12cc29904b1095e12b85f72b0d05a60b493d08bab0e3454643f38c720fcca1345cf8c52206a194c4010651172635193fe85eb0a6c17a45c3843a27c2006ceb5001a3aca2dfc1bd272d035604380db01aa09d426194a08b7704bc099834c8b6f23c42b345b593a64faa2cdd5030a0915de5ed89d3170e13822b4c28504650cbe343968d065d12fe25f836b06ea26e222fc9db08bd157e1b494748abb02140438d46895f12bc83941c3838637ba252c019003a0a8c25243b9878a0ee482b40d581aa150613a9419295d0cd619a88188907230c98f802c88a3120c22895e48a5f440c793850f21cd12be83785931f29123633d850288bb13b428243d38cee2e02182c3d30919073e18281cf0b22164c7d7436d8bc219220e1c1c3038a3732179c2ad01060bca1b2c43d086e0f5a182c1cf215616547d8425984b20b620e7d0b5215a165c7d940a982c602a40e78305223a54ac22e85410b160db42ae855f02f206cc2978365095d157e2c591390c1a182488e952b0abe3f741b285691f8215dc297846d1ad115de4cf8a4714a2437c514456982624f622afc2070b260ee44d789a3134a002e272800a8abb3f5c88083c507860d94837920f212d150689c860f0c1a182488e952b031a0d8c0d881b314e6) (q (ReplayFast.packedGroup 6 0x8dc221843f087208a20ead07903b20794b2e81d484b7021c221843f20da4174a5983cd255d075683c81e520ae01140ea82608453418c836905d079a0efa04ed07903b23d2c2998eef020a079482b8045037202743a983352096096c940965d03a9027603c850d0a663bbc2879063013a41ec83c81e520ae078c0228229086e41b4048949727ea3fd2114c1e503b208a412d424d9c1e123c251937b012241b2114c02b2cba10640ead20508f9027621d86770ba617ba03cd07903b23d2c0dc85331dde04140ea907105821d3c04e906d03c6383c3a9873b010e024405b84c300f1027683c81e520ae078c7078229013a0134132409d813a08de022891e813b06e42998eef20f207647a5810503aa41c416087530f62078c70780870086011420f8445087a10dc82e9063006a0f341a2800f0b8a0274108825e845306e42998eef20f207647a5810503aa41c416087530f621cec3a7874303c6383c0438043008a08dc20f8445087a10dc82e9063006a0f341a2800f0b8a0274108825d0566168c1148d8a846f41e42c080f9037214cc77781d91e9604140ea907105821d3c26c846100f107562998eef20f207640f2905703c6383c02281b902ea0a440ea80f9050907560dc907903b2078c148804503aa013c48f41d5a0f2078c83680910a663bbc0ec8e0f0372418c11b81d508460ef41264291888610fc21c8236850b0f6c03f901905aa0b0c6814265a0320b5416188ae80f31cac3a182291b16543c03c4229835a444473c41f1811e39e203cc0791c1d011602281f11e9608a47cc85331dde0414132874f0e4e41e40f181e51c1e415c043835084cb14cc77781b9066a12aa114c04504020d042de41f183e201141a082ef20f107c60ec907883d71c9c1a841d596d601e60f19078808b412c0ea8f9900e2011403e93ad20960a141468045287e133c82e806b20f601d403e8079116e406424784e108c207ac83183cd07c252aa0f5c07522be41e2035d07b086210b4836943f20b9011682581d51f320a147fa803300ea01f403c88b720320114146907b1b1601ac0f5907903e607b40fa8eef1e96383c0f88431086610b4213906d20e24174831851f0d0907c606e826500ea01f43879477064a1cd483684611862123c26c41eb9f32054c777806f83e641e2035c1d51f32362c1428ff5006601d403e8079116e4064109828d04ca06e482b806f1c1e01ac0f88eee80d706e4132807500fa01e445b828d050a3fd480c8213006607547cc8d8b20ae01bc70780dd20f6054c0359071292e1d4c09e8f4b03d641e2035c153026a362c06e828d20f601d403e8079116e4064142826500d63fd401980450a024174216871d0ed21c44114424d8a0239e20f8c1f120f101be06e9019008a41ec04182c3296e1ce43ba93d5049a0ce42e2809d1dde01bc83881612c41075603a807d00f222dc80c828503720a440ea81a903ae383c6c5871105f50a462998eef050a3fd403a807d00f222dc80c81b9052239e418f936b067212ae82b81e520f10a467a58687050a3fd4019807500fa01e445b90190426011403381b9035a362c38880850dbe04cc023834f1306591c3af83cb0e5e0a444be81e11c1d03be25580ee8d0f14cc777810502021a1c7a545338d16059c66c814726de41e4299848a8d17077c83c4687834e39e20a1c1432a211a1625192e48d07054c0ac8eef258e39e22f5cd8b08da417428085ea8d032f243418bc90d01192670b90910922422a31bc89d1ba1188696381b68b6f08041e18efc8b6309241718293058916be9fe845106b200522cec1990229157ea2394310d85156e32e86fe8a4b452c10a917f2a9d0d461a889308a2b157c4c1413d820a0ce409e449b9e2e424419b902a878f37fc19b8dd28693122c914433da4ca16da16bc04b24e508e696195b2818f1a942ce40c1818205e417682e913fe0e8452882d707520b8411c8585018e582c6408b0903f601f4a9d423985da0ba44ff83a114a203040bc9597146a08e419e40c185da0ba44ff83a114a20b5cae485e50752197417080c1146a0d1c8c09191149202b452284e50c8a11342ad87d90f7a131c24b40c185da0ba44ff83a114a20b5c1d4865d05c20d2411c85852c1632040608b0884730bb41d08a5105ae1c1c11c434985da0cf61b58a4e85af0bb428a82ed0742294416b899f14520e1c17489ff0cba0b841d29181252e291426b84c7040e3ebc43795e720fa0d0c50a42d785da267c514838705d227fc1d08a510bca04ec1a48a4909360cf451a83a505ae4d7219ec4e50d3e04ec1c3830702fe4d043b08787061a0f1c19e449b85da0e8452882e913fe1c1c527836b06ea28d4af38a1486930bb41d08a5109361c1c1a4449b85da267c51485e502760ba44ff83a114a24aac2bc84d7148a081c263849a87430bb41d08515946a000423ac36714290e8617686d508ea179428a8a29074220c43c4852500022852292c6a507121a649a8813509d6132ca95854b0c9229ca28ac2ed069111d628682ed02120d260008349149d08e626b82390b6241b417482ed129a27fa11cc4c7148a0ddc4a08b988213179434b85250c42467441987ab106211d434284e50d0e182430786230c6e08e40c695b52b4e0d8c180867d0a2a2a1450a95890f02042228ac6c90f5e0dcc06842398a4a08e44cf800106e6) (ReplayFast.packedGroup 6 0x1c7cc8533001e00d47a59079189603ac00894e520ee083c838911100f61d1c077872f29e641b201ad07920ee00d40038f990a663bbc00881a7035239e46c58151023e1d1c39780451c1e050ca87906d08c216d2022c0071f32004483b94e92a9641c42c8906c806b001c3438f98801f001c7cc85331dde003c83881570d0e00d473c907900b2143c831907700c23d2c0d489771b16017c0224061800e3e642998eef001e41c40ab8687006a39e408f87410eb21cd402c850f20c6143483c801100c216242a9818704ea02040658e0e80c312cc1264059806a39e40038f99001e41c429986731ddd00d60038f99002205b402c803480bf001c7cc80f90a663bbc287915f20c5016683b81d3001f41dc0038f9902ea00449f58059000e3e64008800f20da41e4235805f0a3e01847078b6b272d01860038f99002253a202fd06d000e3e6402c8011229a11ac83c80071f3214cc777801100ee03ac0308e0f01aa4e5c7a5848f16d6069c55b4059a096001c7cc81750a663bbc00880591cf20c644bf936b125e1d1c16e90190e5e017c836806b015e362a035c09b072a54443888c1b1c1d017e0038f9900224faa02cc0071f321a1c82580590a663bbc0aa8011035a069c6c58f4b010a017c2b5907900c2143409f874f0e562bbc04f8e0f01de01b2030c5530b161b7c004806080bf00440038f99035a362c0d38f4b010a1a1c0ba81870ebe1404397905d29ee00d202cc0071f3214cc7778155088610fc223843920da417483d906308ce09e44408e79035a03846c54045a0da050c7074035a7d641b2007cd8b01e24532003c07114ce41c422180071b16037401780411e960044341820719ae334c83b9079295203bc77780271c1e020c01a8e790202546460393b117561d043a387350e5e02dc2d1950f0ca6003c149846508de0e143be4035800e362c0208f4b14ce41c40088207006a116415983b90dbe13fc09984bf01120eca01ad0770bd6001e0208f4b000e31540384007806a001c83c4035806a123c0208f4b14ce41c41038011033201c4221943925220ac201ad07900823d2c0d58e0f14ce41c4a548eef000e066473c80d700221a0c103851b0e821cd405d82b307560ee2003c0411e9606ac73c8a6720e252a477790770022081c003943f20ba00d42c484a320c6220436f826e8083010407280d720da0114707404194ce41c402081790a02417483b82070022001c02f90790886094c02c80092522305404589de80b3299c838804102f2140482e84ff20ee01647078087040e0044003907900be1dfc1298eef001201842a08275091e1d7c2c4872f225e5314a1c8d8a80c315b44fa405fa0ee41e453390710082140482e80591c1e021c0088683040e1434291851f1dde418c082813f273a0f34210874f0ad64ac202cc071008b299c838844301de41e2020ce790206023c3a087350eb2010483b403594ce41c4103850d0a4600d2020ca6720e2081c0088007088641e40778e0f010e017c0c282b306fe0d3c1d59056806b301c7774011802241c401a8a671f31004601a8f9900e200d40088e0f008a2ae40bb82b70022383c0fa9078802300447a5804103da41e2020c03507723e62008c01102660102008c0351f32010406980108083018404381b91cf2040c0208eef01221d043ac9079030a07ccb3940419cf2040c01a8f99010e035c0dc809d0e721d7405b818500825b7c3a7404180c20a543298179015a00d409a81f706f6040c7cc81590062021c06b804103720d5c02c869f060e0d9cb668747001e0f0c162400f8a1a123c11f824322f6003c20f83f9079610548314061806a3e6402f87390e8a07c4030904b006a0f0c7cc4061837200d47cc805f0e721d440378eef06ae1434082815302f202b40fc80610e6a1cdc393872b01ae010406983271fea00cc28a80790d76362c83d806b04e61c3a03cc0351f3206e4838949d20c6165c836942f2ab501be037807900c200d40bc80ad03f60adc0b2810719b2213cb07852b080d01e601a8f9900be39e439c8745011d018603c9019017a412c199833700c102f601a8f9900be02f409980d382de01141a640bd8e7202763a28091806a07c47cc4079806a3e6402f81b90e721d4402c8eef0e8a05e4056807906f607ec0f880351f32463c42b4079837200d47cc805f0e721d4402c80619dde01bc82b405982a64dfa01ac5331dde41e40ec81e303ca3d2c7079057010e00d40f58736806b06e42998eef20f2078c0ec8f4b03ca415c03c8035203201648388e0f0586021c3d980bd01a60244247951d20d9016619c8e0f058614340ab850f027a418c3aa87530ee21cec3d980590122094483685c52ab500d603c850d0a663bbc83c81d91e9604140f2905703c6383c02180450372013404e8061006a00ac108965d040a086c10a82db072e3fd420e803320c6143c8388175016a096c03f906d0932198201ac04d008a247c04e82b300f214cc777907903b23d2c0f18e0f03ca010c02281b9083e0754838850f20c610dc21d843520da41ec82e8091006a1ecc39c95432aa6412c13986391fea2fec16d41d5a0f207940f18045013a018403c850d03b23d2c70780870a663bbc08281b9088610e48369063048a52cc2c387370aa6121204ec04d20f2079482b81e31c1e07647a58045013a41c40ea825d0b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1344a7898b0cae4cc201dc11f01ae012402784b70096044c4a5812710a6224c01d812f1216066449f856d07a104be0258049009e12dc429803b0d4e250c026801b00320d3c0d2842b127a23bc09d831b05023c5c2cb86b5058d049e024804f096e044c06b894b023e246445a801b00920e9c0c6820a8227047c0898127025e131c355804f21b20124717804b0c6e14e471a81570a1e254cb18818f1ead04be5b2896c824f1a9c027889910b2217421588550802436426192f910a1044e08f80d7009e012409781131c6a000c027804b024e256a089c0d7023e04bc027804901ae012c2a185390226257a097c049009e012c31b850d025e131c00488a121b104be439856d131d049e35494a6823f035c38441138ada1b9207fc37710fd035e07f8049009e12dc06b8707129d035e027804d0e0e264426380d7020a262c81590d90802171c4b190fb0d6a0b5a082c6a30225035e4c8806300ce231417e82e901ad04064ad842b12d903fe04280ff00ca01340258067020204141a6849b098e237a042c01d003e01a4a958133010a491c9c8411590e20bb446f41058f9e040402780490dca1b8c02b81b9009618dc9d88dbb026646e446b856b02074474084410182020dcc43a4101862a0194027804900ce0d0c1a6864881ff012402784b710fe251c000837311a5035e027804901ae418207ac58d2392162a02cc06300ce0acc174805881df0664a6740e5a1da1174977877f25ca180a070c6452c5d037635586a10e0e1b0206bce0b092241a204fc0b3013d035617b89cb000d034e2f98abe811b0f74106808d253e18443f740cb8b2241ca05dcee9208a0cdc80a40af8b0a59c401ec5850176032c057803d17220da453d40cb96ca0dac01e80af170602bc2b6803d06d616145539325147d015602a85770d8502ee95483a9066102be05d836b015d0146227800100a102f6024804f08fe1f4c23c40bb815e0d9c1b48001144501469168051225102be01e80af270e000457940af807a000405740b786ee27f2057c37506ee284a01ec5850cb600f204fc7e51026191422484c5092d027696381b48137046c9c186bc812f131c32281268127100485440918fb220cc3168554811f30f424e80f4810b4474a9583f4810320ac88e958b0cfa020203cc54b00f202142c692df011e44740d98c0f00f202142c692df011e06cc990812f223a54ac09891390c1a1824a7384b8811f4474a958131227205c4a1f85dc811706c40da808981e2083a042c6a9010a1bdc94886dd0a960206990898d0101021e7c58e03037a3d0a042c6a90e0e1582041c0b1258e152c040c4eb0cfd01e627585670d9e1854898912309d61a94265854b0f9e02c496f92c7021614f408a9179082e0874ac340718fb220cc893406ba6324dbc354848a808b0d242939304806b15d400440338372224a008c04506d601141bb8035002237dc01981a900c6019c43c95bb05ea0a6c0038a5f112d01160088df7006600d436f81a900c6019c02289212b760bd414d8061a4fa001a022c3690dbe226a01ac0111bee00cc0d68dbd00c2386c0268dff0096374c0328035125625446fd4035802237dc01981ad1b7a018470d806500c6007403380690ad20fc46fd9291063e0ddc471403380f2351c0308e1b009a37fc0258dd300ca36f401a8dfb006625440258dd3009a37fc6de80351bf6007403382351b7a012c6e983150b961d1c0268dff006a37ec0a880111bee013c7158067004e16e471f826d084e25ecb3e80068067351c0088df700c6019c0198315008a0ab417f80068067012c6e9804d1bfe00d46fd80331d1901160278e2b1c4e10840258dd302a2351c2e587410e8e1d2c3d6872f0f8a1a0402294fd1c6d01160278e2b079a10840258dd302a204040308e1b009a37fc9e284612986123c20194ab008a38fa01ac2af125500ce713804b1ba60544080804f1c5616b45f6811e80230074033803500d6012c6e98153009e38ac0268dff00ca019c019826700e2389c04180811b7a00443a3840b06e238ca041c0711c4e01346ff804b1ba6351c157892b1b7a02062808e3b0b2638da038c04d1bfe099c0258dd302a6013c7158027084201c46a380ff055e446c2368e3a80e301c46de807980c2386c03385ba80e3012c6e9804f1c560194031806700d20fc42308880806b013c715804b1ba60194031806700d204cc6de803501fe222c20583f108c222047134035862a012c6e981331b7a172c3a387a70e8600c40a980611c36013c715804d1bfe007401386951c7e01c46fd832100f21c7413480070102389c01a801d183d02062dc957080f3013c7158c29084210947138e370d5e024a038c3150096374c0998dbd0b961d1c3b6803102a6013c715804d1bfe0194033802704ce084c9bc822b06e245ec6a385ad1c661084a898e2680df0f04003406d80c601a4270805680c3018418a806d062e37ea036c01d00ce08ca035c2331bf50186026804b078e231c6e98dff012e1e443a185cb026636f202fc1e51125016617e8006808b143c35d8e36806b16b41f14011863e172a007c37306ea26b2003c0350022001c7cc80450a66003c62580eb14a501160038f990a66003c01a8c4b1dde3d2c0e490570cd6412c83c80111cf201146c5950128f2418c169897f20321d0419b874d028253a483840459cf2) (ReplayFast.packedGroup 6 0x12c871859321d24b3402c805d8b0a4faa02cc01f00c601a426f4057809e012c297403f8092007c032804b27d6090201dc0a51321007e01f803b003e029401d801f00ae016402e862700c6019c17f80a1000e0bb48e1888480bb016401d801f00c6019c0534057807e015c02cc03b003e0164024801100c6013c026801900ce0bfc055800714be0bb435882d510fe176c047805f00ba0b2a053c2ff000e0bb4948889a814b018c03382ff113e0bb400340a180c6013c024806705fe001c52f82ed014a21fa047c04f00922d846d3404180c6019c17f800706ea045200fc041131e013c02481550082263c00d8019003a007c4a2808f014225b49488933098615ac87c40a1831e1b6a047c06500c603fc42f404186ee225a01fc03b007e023c02080a1128e050c42f40a18142039405980a681cb15fc2c1885281670194031820f0b0600240328063041e013c025805f0b0a3c0c854923521710106059806500c6006c00c8049009606e41078041076a12f41f280a780120fba020c06500c606e410780b300360064024804b128e11fc2bc81a5097900fe01d808f007e013c024801100ba176c02f8126807f00ec059808f009e01240088127009e01242ed86a7007e261c48e885f0b060ea4072895a807f012402785db00be3f3409780a70d4e00fc00d8019098e4374020883910ba213420083fd10aa10ac1f288591eb621240c18181048e0d5a020c04f21ba0124008806300ce07b42c183a91eb6002417e8041246243ca082c04f009a012c87591f70a1e1222072c8bd0e3223fa059c0e5027e0414047815f027a02cc0a091ab115904f6032804d0096019cae0813d069a297c17540b382be039404786a70092058c42e8141128602cc2638e1c82c70394082808f009a4c220afc0e5027e041404786a7009a261c98488bc81cb041435383a7074a057c4c388bd0492217c0328063009a012402580e482bf018c03383a505fa0562082c8ff020a0e9402c88a2820b057c47f408f811e04141c288fe820b04141bd815f827e04f40acca5f000d023e1bd8105027e1a8437f8617011e26d4421408f86f6041409f88bd028222b4263808e8283196c35086fe827f07bc1ce8528820b050409f837b02b2057c08283811085041635086ff0cb622b435388b90c5e546c45781051165057e09f814106fe05661bd86a7114e18cc35093350dfe196c485838b109a15f43178911020a24320aac5dd2405050e2c2847e828304fc0a088a700b224720a0c13f02820dfc460414186f61a842b0413f86f6018c026804900ce0bfc16a413d80c617a2097c0490022013c02596771e21049e85984912151047e4c488c10492240a080c369108103fe107805c81cb083c18540a780920044027804d204e1244817405d8092013c7e6801100960edc0e084911e2100ee02e86d700761c2202bd66500ad00ee01d804f00921a9c37b80a70aa615f42d9857501fe00240328063041e013c080885d10a62154263840121aa3f142c980e4820301240258451039e0124025808f0b22070a07fc06500c6083c353804f0036006400e801f0092261c4a2885f0202081c200925b023e07346f540a780761bcc37b805d00ca018c07f820f014e25b4089c56d0225029e0328063041e1b5c027804900961f3c0008589014e12e40c481ef08a2211c42888430d1e133431840a7809e0124053858882270124025845110bd03fe01d86f70d4e017436b806500ce160c01e80ff069a044c000898712da04144ad41138002251a082c4010d36192c226803f0ada487caf785130fb21f6c2a385450f7a1fe44148495104a4c0c26384c904da20ec2f840ff8dae00f4353804f01fe23fc47988ef11f623dc12a840109ca14fc85240ff8dae00f4353804d00960b9407f8113024e0414263895a824f131c4b64113898e261a082c04f009215b4af787d70f8e058c422405d82261c1c02e911d1322007c00e80190036049c4a2810500ae06e4031804900ce24cc17f8897015604bc4b6867906d22472097c64f0d9215ac0388d1b1c5a419c6d082a51f49049e024804f0bba44e2082c4c3223a24ca02ec707027e017488e812e80bb00ec08281270092013c24780d712ea19040a182ab12c604f402e81408287049c44441418c52013c02680492c5a574c17086b1118904be0828063009e013402480670c860bfc3588a5f1c0a404c097962d10122c7c8d491f317020b0c45c91c9115d041688e8105129e249c43f8643136e202458f91d111dd041688e805700c60064033814302aa0bfc0558159089218a432281b9009a0e0c0a0913707a620cc3de87ab281249bcb1695d314be0b2c0828d7b0b8e223a0acc36910f90556097844900c6006403382ff015619140268049028221e433c95b5110a297c435815f1c0a0afc80941418c521b24322966905da050440541438c8a018c00c8067127618a422482ff0156227cb3482ed101633240a0ccc51b060a9c5ad413f8e0e133409ed11d127604be3e78108822700ec4c787090d4e1bdc3798989025e25c409e808f10c600f42c1894b12be113440e869b0652044c49b408f80ca018c024804b0372083c047413d809e012426384cd12960c7449b412f80ca018c0278049009615f42d9820f10c6252c263808e824f15ec02b411f8096232475e41138bc64fdc4c040d7809e)) (q (ReplayFast.packedGroup 6 0x29203cc0f51556039403c8a9d207244dc41987ab154e131c07d407981ea2aac03c8a9f01ca03d455586970dd220cc3d580b715522a9c321911d1536133407dd5f513f901e64d880fb040e15cc55080f507622aac072854b01fa01e417b89fd154e4c8417681a71f1503f6554856d0e1242f207dc0f507622aac0728cf70d4a03d455580e509d6152c26587f70a760ffc1fb848b04720db431940f5954e0004541837512822aa2072c11908d1035e3d58090817b19c4b1640b3836634140da40ab8c52190c19d84cd028a201c9b883d30fb61ee40b084330a9208242ac847319861f32054c4c30b3d029e0848bb0814b0bdc00340a185d2001a002c0050b39023e002819c80b7001402d4085800a21a203fc00505e101b600285d680d300141384067800a120a032c0050695018e00280a880bf0014278405d800a0a7202cc00510b5015e002839880a700140a44051800a22aa027c005123d013600288fc8097001447a4049800a23a2020c00509e900fe00280fa807b001446e403b800a116a019c005118500b6002802c803f001403f401d984641a200dc37f06fa2a4200cc64301f9005676e90270a1e40ca008c62516dd00160028015003d003e03c8252800b007c00d801d001e240c1c4801911c6001400f80651312472c41887892b02047c00889212b6e4fac01d8862803b0dac00c803306ea232c00f801b0032003c3718063009a01a426f8709082600fa00dc06300d2007400d403386ea019400f93eb0032003c00286e30092012c01988468077003c00286e30092012c019c7090979007632b84de8037013c02693308033006490c921b00330014add829b00ce018c17a800f0dc6006444d88c105c61c24003401986ee000444b40058076001400c801d010a00cc00786e3003e018c033806909be1c2417f844f000e006c2d3891d05da21e201dc01d010a003c371801f009a012403386090c1e1c24abf800705b2006a00ec019000a0074465819911ae15b42b588e317ba233a00ec01d00320dcc43c401d803a007c03180690dc218ec27040338312066449085711211007600780190dc6007c031804d0092019c03484df0e1255fc003801b05aa197c93a83590082248200dca5f112e0b8c45e4019803e004400ad11d08f100461b59216801746fca0f4005802a06340c7800502f2003c00c800b12220dac4b8400b8016248438d87df11d5002e1c1836b028a002c3ed895f0b02004200cc019000a005400f806300d2160488e84d8803300140078015031a07b40c786e3003e161c254849f08f21b3c00f8019003a18ec214803b0545005600a800502f2003c371804d0036216407a885d23e620bc38d91bf10c61564225888280370664080884c802b019403181b9041e06e400786e30092012c00a8199075e114200ac1b9000a0194031806700d2005403380630372012c032804900d216bc36a800f0dc6007c2c684a9093e0904214806d0c761c22002c049009600141e88033000b01940318005003642ec0eb820e8037003c01e818d07120e0c4754005801e001400d803d8712212200dc005001e1b8c00d885903320ebc85d401b800a05e4007800b0f9e2152002c179001e013c02581fd031e06341bd80050a22244429c800b121900160c7817903fa0dec00d800480235964008401b8f3620dc007801b170225b200dc79b106e1e643ed919a800b07f41bd8063009a01240258067003600f481a8f231c723f740a9800505fe41ca01ec00f0d320c1c1a986052615006e1b4888480230dac4a5400f803e003c008806300d2138443b800f1322171400f84c10c4e006c916898516de202c389965f12ea00049f096b08037003c4c8801d00ce01a42fd800107e50046031806914ae035a007c00f00221b4400f806500c6013c00d80190092012c033806909c2137c05e8461091e16cc32d86f70b0a069401d820f00a6210c17e84a510be2134174837f1e8624d46bf85bf1c05003e0088065001e5734031820f00ae1b5c01e801f009e0124025806700d2137c05e82fd0b661bdc02880130002217a02bc00f2b9a00f400f806500c60124025806700d2083c27084df017a0bf488e86f724fa004c431400f80ce00f4031801f00d2137c17c80bd0b0a1bdc02780490b660194025820f0e0e0144009800f108d01460328063041e49f452f8113049500fe033806305fa05644c388ff11be22f434e838506860c0c32685b1112d00f61d2813e8077013402480672afe0b52008c03b0d4e1b4400f806300ce01a400880590cb60b4427092911312263c4af800900a226042fd85e3020900463e78011003e018c034803d09b2179490485850ae200fc42a403d8d42004435386d1003e018c033806909be256c32d805100124ada008c01f00c6013c024806900ba00442d984de8023012c793804f21ce130428785990fc646fc02b86ab0dae0124008806300d2137c01e896d10be071ca26405d803e018c034856d00ba1aac26f92090af225b202ec56d003e0194027804b00be3c4479085932a0e3b1c02e86a7003e0194031806909b20284af493ea80bf15b436b86a7003e018c034805f0a1e441404784d901424f849f380a5080248ca052c90b06de234a050c96b080224fa047c6a70da2013c026806700d2196c2bc818912d647dc4b680510bf5017e00f8065009e) (q (ReplayFast.packedGroup 6 0x46fc286800f01ce2baa063c09f0d2e14341c186e9105e46fc06380e789ca4a3408140cb81ce589c51040c7818e003c1b48a68818f003c00084d4813f0d9c04f80c72272188c06584e508964a342b587db2cce056c0a240cb801e032c1b98a6881971a5c00784cd23520064418824b05da1e24ada8a2b26aa2692063c697001e142451c8635170613341768018813f1434081405182160862007d117001d004683480cb20dd003e88e800f02d600440288679018e250426b820702a6027c1d78faf2a2a59f482782ed018218a40c48149215e0f4c41a858f0bc21c5c2cf854301ca1a420c4c67902f70d9c521409f928219e4028809f144a0da457a409f82a6003c0088051018e243c0a488330f7a1eacafa8a17142a027c9fd87f113f217841fb952b053203442f18a1e82a719e4028815314420da457841538022081c007816b00a219e4063894109ae0ebc4e48faf068641f4072c2872299031e33c800f02a501468dc800f1282163c279801102d6031c35280e500a244742b3818902f6069c058417b8612081c7d781538f920da40a98a45098e2932008c9412372003c89c8609223a117ca95867902d6163c35284db2c321bac41987ab02f626844cf89ab01a2173c00889a882f757d41b489d482d719e44a080238d1a008c1c7847a81bb05ac2d5400f8d2605ec33c911901ba003c5748a1315ea1a5c57a8af105da18ac00c911d044d003e0bd9611223219e4007800102f227245c98b7b031627520c1c001147d05eeb08911906d21a4c0c1817b0002063e53089ab1392062c53e418386d21a4cb08911901ba28644cc8a25040e003c0bc90df1421037633c80dd06ce0dcc51f40dd86ce03720bdc179001d037688c867901ba0bdc03882e902f6001c1b98707148505ee03883730c8e0ba451b91a910661eac0c140dd82f619e406e8a430e0e15e495540dd8cbe4464b08867901ba063c5bf89d90f164d5459b418f8fe619e418a86cf01ba2dfc4ec818f0c661a8c2ab81dd04762e24112860b166e0ebc09d868d1d9905ee1b991192c2219e451b899d235220c43c4817a831f19e4521851d2a562e220c4d1390c76135a00dc01b00e20e145954187a4d61f0c14685ba825f081c097418585da190c0c1d62d02050376383831505da001c88787cb01b9020e3528bdd010502463148090830306349e4417ba6aa289a0bbc1e9000d05c60608a4c82df087cacc908482cb0bdc125800681430bdc050415b86f60e240ad882a80ab063402a4163ab4e0eca0b0c69b0cb104be183838709ca05fc9a0876106190276097809c82bf11dc285415b831a27220acc1c5037e375a018c42f2aa5007e00f834d083e0c54018401d803a3e520aad11d15c9054e2668a06828f184c30e40ed96aa051c5ac894116ae0004076414781a2051c1b48b2e828f190c0a38b5701a2054c17688092c5a2f7459e4153963e190c96989c717020e0c597838d15260a6c1bd89b482930e3c5c0414786ee0342076cadd06f20342021c309008603b49bb82f50a41050e3598406828303641c8411d8c3e0a8414f805e80870a244b44031808600c408e413f9d0e0c7c7fe4091889615ac26695c50121003e00794ce827b1bdca928c82826f41cc1e09098826305cc4a8412f88121882093c36b1771048e0938e20823f162c884406185ee0182040c56b0101046612b8064822b026c78840d383fe034a07fc3a701fd044e13d852480d71b44035407580ea056a051c0770145044614582fe821b04dc0bd41058a9e154400f4101832a00b207fd1ff03b24d6a02bc9a70cfa015c35f40fd828e053427b81110b4903ee0ae8031085e5b5201ec283007903d613e803c81cb14641d7408f952a023a055c0e110121b2c22685d481331c2406a408d8c164c14963938080f30154adb8675074e272cac583110cfa4f24a9581a32272183c306860905ee1b7c024911d013201e407282f700c6153c35c8c15024628f40468373099a2c12046c373164901e60b891390c1a182488e86cf03ca08340d6808d0a0e01e204cc1b303ca078404c802d00f20d94a9d407989760c148344055834606e4adb805500f254ac055911d2272562c31183012576194436486990dce20cc41888370f121e7c19f80f514d228844488a4d01a20d0c92193510896168439e82430c0e139c27284e9056a0a5c1e4870d0e9e516a07ac6e710661944149837316262c6c58085a112b102ae544837314150156adb81a300aa02ac540837313f502ae8e888330f56447402495b72a5619d41bd80e72272190c055866709822ab425a81310a06152cb1681088157248c25383a105da020622580aa80ab015403cc37b0ce90156adb807905d21b7cadb82f7034619d402a86b9208a41cc0f2958e80ab562c33e91390c1256dc17b952b00924474281813104b2015483384cd0212020429b4079ab1619f4a958049223a129c03c810901cb152c040867b0a6d01e6321962d0ade2022038caa700f2039454f8071021a2a82038c0f5155603ec0728a9f00f227f417b82ed0c5641cc2c08a9d2b2201c207dc0e5153e01e40868aa10ada15ac554911d1535039607a8aab154e190c8d48833105e1eac8df871301ca2a849518a9b223a2aa4313826b2cbe2a741fd8aa281cb03d45558aa7235220cc3d58079031e27f42b282ed0c56038454e40b785da) (ReplayFast.packedGroup 6 0x4ac0308a211332286c1c382070ada5674a8a967d013a022c05d8179034e1aac9908137012902eeacb81b501d20b7c96c80ba81175454b3e81a9035a4f24acb808b01d208cc16f8128813b02740b38088825704ac0bc810b0d421464af3811d06ee018400084eb03da282c5308a6913560e2c09bd44d25724d3a095c10b0d42012428c411d8096042a051c6a30bea028c35e410b80aa0ddc1b58182820b15b48df87130db248fa07ac50d02761e3a076c09903d6059417b800701a607c416f40c1843a13b428293e702160014296403fa262065c01f4087810e0564799808702b2072c6f1409586ee0dd450c408facba56541b0835f0c2e0a84188832280a744246d890fd08d60ab40eb403d80a60144280803d01e203e4243809f001205241ba81331601014e01e80510d72140407b80f101f21ddc1e0816e80a300f407c80eb041a1dfc09981a701e2140424384ff01ee2db4028825300124cdc0a44051800e158c02880c121f204e422f4051891e08b201ec1ad034e53940f085010a8613fc099812b0a9e041402986ad0d721ad40a386d100122d94aef80b5007a04dc0f1808f04f60144ad0836102360472047c4870b820a3c0478095039e03b41254095890e02543bb81e481db0eec33681da807b05b428081ad03c25394aef80b5090e002401e80f50b825684093814b01da0b941ba8456828f027c029408fab6e051c296840680a704cc27f81a703c207bc02985630a9e5394047800700aa56dc0f5809905be034c12581f18d1e505a047c04d00ae023a029c16d0a0207840d381ad09fe04cc0f7854f00a619f4047c35f00a9014ea7281e300a6001c047804b00a9023e0dc8587091e07c4243844f00aa457c1eb808e83e3528c5b68263018303040f241efa9ca03fc02a41e5974a15b40a44137890e085c5d281490ada04da0f0c1ad03c204cc02a41e1a9ca07840f281b906f601b41d383a305ee027c00381eb0132059406985fd04d615b413141ed94d215b406541eb839e02920b1c1630a4107a60c283070341049e0c081490346067440e871481db2d3c5a080ed16922f340d0407f8a7a01fc2c44047808e1ae49f3400f801e049a04cc00f0131077600785f883af003c12740c3801e030a0eac00f07bd074e00785cc839f003c93e41cd801e2d420e4c00f158d07160078acc8387003c54541c1801e2b020dfc00f13c906f60078b0a8367003c59141b1801e27d20d2c00f1579068e0078bc48343003c5ae419d801e2ee20cdc00f159d062e0078be28313003c53f4185801e2e420c0c00f179d05ee0078ae282d7003c593415b801e27020aac00f1629054e0078a228293003c5d74145801e2aca084c00f1419040e0078a6a81cf003c53140d7801e296a068c00f1359032e0078a7a818f003c31e40bd81be48ba053c3110059024636984f90441011e0078091008d022e0d881730115027e00787088123003c38481992b26020e37b808183424f24002407983ca4532030c061145d018e000805480c3003c518800106ea284202ac00f008d0066007870900c1003e4a080630032003c041805514ba298488e810901020e0c031809f0c350156031800f00aa29a40418063001e01540488079147225841b38a1a80f3190c0078bdd2b6a2924515824b01790156041809112c244740318055142a01e41b38a3480ab018c02a80a714420d9c51f40a780c602041c1809f80c60e341c489fb2b6a289a048c063001e02444b0807914360d9c51c4091a23a018c04189610a9601e496f83d9013e267c04889aa813f0e3c04f8a3f010228d204fc38f028a1f6c59684748107018c00c8a6512c2289403c817a80c70064031894106d2020c5e3800106e62c42041c96109a201e62a592df001e54ac041819b00f1018e03186e30032003c04f911d026602c45de80a7169213740bc81a306d22dea04fc0630032027c1b98b0c813f54ac04f836906e62bc204fc0550105018e031801900020da406383731372027c4de40c78c8605241b988332a5644743d595f5030a020c113409faa56020a031c00100aa190c007837306d22bac1768063089658b42b580d680c7055402ac00f00a9006603183150032027c4a0952b018e4a8c225856b0c321f648ea87b70f561f8406580d117b2133417695f50b32574c23886690c82150c56483d90bc22f5c246850b0d86077496c40cb8032027c06392a30fae250403184e50d96179c1b98a32818f00640318941223a0dcc5284063a23a006428680cb0a86039c09989412a56018c2cd80c703722e32073c09f0a1a2504073820100c5032e06582070372027c286800f1282162c0738001176215ac5af85f72839039e58282bb1649032e04f80cb0ad6039a065c09f01ce4a8c8ea87e10195039e4a080c71609032e4a080c7160a589459240c7800244e453e89f70c1e569c1b48b92813f003c36f809f0dbe003c3838bd100022c5a04fc70706e629b200cd52b013e143400780c717ba042407380cb00322c4c272928d0fb620d43ef8ae080331a5c00791a9099a20bc00c91bf05da4a8c50d40e780020c242868bdd02121a5c00780e7105e20d48df876325464e44a9481a303020dec0bc8b4f269e27a2073d3650dd20dec1c793612b8226ca063c09f018e039c8d484ee81cf1434007882f237e039c88e8109254600045c140e7905e)))) (q (q (ReplayFast.packedGroup 6 0x16241d582070caa04ec00486a10da212044b3860b003657642ef91c5059e08f406086bb265200343c680510ec6491c18693f31271006e20a8ab70266024200bc1b1033a27240d1813b0e2a10043058114802b13ac3fb854b2cc10026350855b014a002404e86a10ab6034a004c0150d42006ca8d9205013a1bfc32d811b0012150c01180170ab6009c01584012152409c2ff824902c215b40d0402b968a0e149844027ac1a4a0435f401ba40a027435086ff0cb6046c0048023002e156c368802b00aa006c013833d024a3b544e4402b813a1a8438086ff0c2e2f4a013c0d506fe024a00dcb7113aa100400d4023a40a027400a8009002e1a842ad82f7000e0b8c53b401580461a843608017013a156c90286d1114a05a401382f7000e0ae400a4023802e027435086ff0cb6156c9029495083a106c9c1802b0d8a560c2e882bc80370e2c8544017802e1a842ad809d0046002490286bd0bc2006c05b8a088037131c10184051049005e350855b002e027401180090dfe196c90286d101361b0400d8169004f4acc8544017813a008c00486a10dfe196c31f86170ab603a401384c7034a2ad43138031002e202c29a8664802f06942b68016804f03a404e802300121a8437f865b0c7e185c2ad9205004e189c0178ab50ada00c4331880b002f1c4c00b8521150d00c62f093b6805f4bcc3138355101a202c8c681050659009e0e281a503921134979820280471a8437f865b0ab648145658abb004e008c0748070804f066c562856d02c24d2419740238d42156c1b5819a801f003c013802f1f720f0c8408023007a06ac00f80312c0a5584249403183563a1c85e80f305123ee418a819325863c0c024803100c90126abe883c807b00bc0db8133004d008e01381331d0e003c0178fb90786420485e81b701e6008c0268440804742f401381b9001e00bc7dc83c321020a2418a807b00623c0c0f3802280632c1c2ca90b3088610dc85c850f215100be01781d9217d00be0078027034e03dc8a683e723b20caa013c02f034e009a017c00f1f720f0c840828925b2009e02a801f9d0e003ca14801f004e42041e183191f7206a4007808b2abe55dc0a94027801e007ca14808b051208cc09f81530fa255da00fc2e126c21762007c049000e007c6cb80df005e00f41dc8fb9001e42e40b98cfd229a337407590b3004e38840a0872d0e521ccc39587350f6a42fc027848f0246014c07d80311d0e3c0c083853080a733f413b82692182408c2e9938309421152027c42f000e037c01793a105d20b9c26980310b5211ac7934049800e007c6cb82ad007a0ee47dc820d217e06e46cb802f001e42e40b9800703b2078c0ef8f55004e38842ae8f030596055c17382bd017a107c45b401f807a0ee47dc800f217205cc00380f1011206e40d681a91d0e3d540ae91110e821cd485f81e303be388478180d90f660b9c15e827f003d00f603790808043008406440058746597409680048047088c02c8a00801f008c02480f9088601940ba86b9007a22dc02d800f016a08c4b0895f701d9012601186b9010a1f0a01ed3ed0047008c2a5803d0d7205d40249201001e5454a74834d0002272402782bd157e26cc1c380f4809f1acc9fa85c322a5008e35c800f00461a842ad40238d720acc0ba80492402001c35d800f009e4d8404494e90046365c710800105e64302027c17500924804007804f29d20b52027c17529c5012635c80490d761f0a024c6b30d721aec92b8049041a014a024c00f0d72012435986d50d76495c01e81b902ea083402795c1031a22dc06e808101da01d40f18f2b217e3a7451693b080931ae40079205001202bc35986fd2a36083407f80492b1a10fc029c06500a901260458126801f1ae4085866b02ea150c02480792da2083c029800f00da014435d806500fa110c21f8439075a028c62082b30d1240ec71e8f2b1d3a44340dd90fd21d209b40a880da80db042c02480792da20462007c5430216012403c8175041e014cb68866b015e04645da80650012046c22185db001d014e1bd820115a20e9c0368099003205942b684628093083407880f701f2042c35986bb00a601240458001012b06141b480ca8093146402481a706121464af386d109fa038c0038b6d03b5014e07c80f701e219ac1d783b30daa146404a930d06120a6c0d38117032a454402982d902260f546224053800e197c90a858d00a5042e35c810b02ea1f2c003410b850e05d403c96d10a96014409894e31d3a3cac81d900b055224aa055c62b015502ee00184eb017614ea068c10b01a2056a085c001036103461b980d081d3066404040d5837e0ddc4d0400f801e2dc205dd2c70a0902c609c936d021902560cc930c8117042c1ba83770116027c04a8a21016256d405089f8816302541ba8377023a286c2b6808b013e047c04ec18701610256045809f023a042c1bb8095013a4c34ada806101aa059417b87df000e467c0b8409d8216022c18486d506ee05e40c6809c812b042c045809515a24c341bb86d5061205e404ec0010996063a04ac3770216022c04a8309013e04740b180d502ca0bdc30f829f110e001c1e2856d26e213048ed9390812b01841bd838507124d84507408b821604741ba8377011656d4ae683a705be0bdc4fc806114360e142b690528117042c08e837506ee) (ReplayFast.packedGroup 5 0x7c0dc801500d6001400d801f0026005415986f70372000c37a801127d616d40b68021003a51e405940218daa0d640af401d9dd63d240e38e0a802b006c00986f7003e06e41598005002a00dc01c80cd0006007200ac01f0372006c00986f70d421b5400280bb0c15004e00f81b9004e0084009808723a64b1c91c92c5032a043c15986a1285200540168c1322860fb49534021804e007c0dc82b30d421b54010840f032a064495a92c90cb6527c25984b100ee50a4016805f006601741f681d506b6101a010c02129de033c03980fc804305340a780730041009e00f81b90566009c075967e804f007c0dc801b0d420014074800300d60c4c0ca8191034e50a48ec850b006600b41ae83e907d60f3c30b953b00fe1c1200fc08b01a20e9c1a380af2b9a001400f84c70045007e00f802381ae0dcc0de401f800a007c1438bdb09be413c6628385039a008c030401f803e009c0bd837300c1009e1c28cc1207e0d0c0a98023852602aa00fc1cd0bda055200dc2b30142001200bc03b23ad0056a14956b011e10440c88100801b160caf586550029002e0cc8068800b022c04a800b0daa001418484eb13e604cc0a18504801706cc1b980ca801304d40e3853d09c608ba002c1a1012a00240d880050316032cae68373036500163718019012a0a6c00481b10746068c00286e30d3e027c1c486e9217e20c42c38789082608f492195a70365001604a80090362067c00286e3003100260d181b90016062c004818507261a84006934f025e081c3b2818106ce1fac276848103661a4c01f9323033a05242a180a8801306e4005818b034604ec00483a5003606e41c38207002d006eb0b91d326ad005e75b936103660d0c0728ef08013002c0c586a1034606e409d819b00121c541248207002e002c0c586d10372182a004c19b0736002c0c580090372068c09d801b0dee1b4400f82f7039e3b8200fc8672c2e02fa00dc1a30276002c0c586a103721b4430582f7039e3baa004c1b90016062c004925303d5005e17b81cf1d663b4ca8a82608017002c00b839f0dc606e400d8133261a0ecc04f801e8037068c34f800b03364cfc4178797073e1b8c0dc818503d20484915818102f212b2005c0170016571c00b839f03461b8c09d81b9075e4f9c982809f1e05005e0d180170365002e0d181810242061414d8017036656ec0bc82070015005e34f93550f1220c497a400ba7e245143b08601001500360d8817f030205e44e48393069e068c09d80090d2606743699131299e023426b81dd2b7d00260d186a1036206144e480092be204bc0c040098d421b4400b81b1034627240048185176a)) (q (ReplayFast.packedGroup 4 0x460208010801f02dc1768007002e0074887923900261f2c0458373001e05ec16482cd0b6e480405c401d80aa443c3e586d5003a2044009801f0d8a152c0a692010979007e009910f022203dc25e926b02990076009910f02fa015c2a680290979005e88787cb00aa0e8c096818d2af2443c935817d00ae052c01481f6802b2e3c375401381160342008c66f0a7a10342c6400d81160062001c003003a0bda005c30f014d000e00180ef0016000c00880070332020a005c0030332002c3508005074a197492991d7035e005cb2e8047006a031c2e4855e80070074001800b01860014008800d20ce13344ff837702890036008800b001a16d400280130d5612ba009c0070dee0052006c3a70029002e00e8013001a0d1c22993dd09f655940cc8579001604f417b80b102ed00360098003000a007c04581a5039204240e780970c560384103880b01a246fc00695ef0381007e057801f05ee004c04581d3039e414c37b9072803f0bdc00880068027012c00e8003000a0004009856d06ee281200ec3a5002b007495e8311002a50a40809429003a4af432e831105361b54012802d000a1aac53983ed00ce0fa40ea401d8006006e002808b02120dcc00081c2802b000cacb932f0116004e08483730385004604581ce80070acc17b800505d2) (q (ReplayFast.packedGroup 3 0x20d43b188330f7a190c371800f05c2081c02581030016008c26380088017012c352829b0026197c16c80ad018a07440bc93c906c60044005400f80c247440098343106e1e7cae74007802a0bb404580630036004c001838f0dc6027c00c8007221e005c0a6800f2b8e010c2c583b4802b0bb403186d50036004c001838f0dc6005404f8007002e003c28b8043008a0ed200ac2ed0006190c00d8013071e00542f086a500c6000c371809f000e1b1460b910f0a321f2a001c00100aa000c00e401b801a56d4031400d803600340018062801b0acc0064009889a125437683f700110076045816b06e6062200bd5152cf9) (ReplayFast.packedGroup 1 0x14000800d0006001c03091d110621e2404580630036004c0a9935501ce152c030801323a220c43c4815326aa039c3528699071e4d4409a9581047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32749 : (runProg 6 (evenMask 217) (s32749,get4 s32749 0) p32749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32749 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,Z7555,(R u1 Z8 1)⟩,⟨Z758,(R Z5062 u86 86),Z758,Z758⟩,⟨Z1782,(R Z6014 u110 110),Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z6971,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,(R Z4154 u86 86),(R Z7704 u64 64),Z175⟩,⟨(R u68 Z1006 68),(R Z5193 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z6316,Z1966,Z1966⟩,⟨(R u121 Z2940 121),(R Z7124 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4362 u91 91),(R (R Z7843 u47 47) u110 110),(R u1 Z389 1)⟩,⟨Z1235,(R Z5359 u120 120),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z6606,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3260,(R Z7261 u110 110),Z3260,Z3260⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R u32 Z1556 32),Z5561,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2445,Z6821,Z2445,Z2445⟩,⟨Z3540,Z7417,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,Z7599,(R u65 Z28 65)⟩,⟨Z859,(R (R Z5084 u86 86) u120 120),Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z6086 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),(R Z7008 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z4190,(R (R Z7731 u47 47) u64 64),Z251⟩,⟨(R u117 Z1069 117),Z5227,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,(R Z6386 u110 110),Z2007,Z2007⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7173,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z464 u42 42),Z4416,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨Z2221,Z6666,Z2221,Z2221⟩,⟨Z3353,(R Z7286 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z644,(R Z4910 u86 86),Z644,Z644⟩,⟨Z1573,Z5681,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6870 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3620,Z7438,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4052 u86 86),Z7635,(R u4 (R u1 Z89 1) 4)⟩,⟨Z924,(R Z5113 u86 86),Z924,Z924⟩,⟨(R u68 Z1860 68),(R Z6158 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7038,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z315,Z4248,(R Z7796 u64 64),Z315⟩,⟨Z1143,Z5283,Z1143,Z1143⟩,⟨Z2030,Z6457,Z2030,Z2030⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7198 u110 110),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z517,Z4532,Z517,Z517⟩,⟨Z1394,(R (R Z5450 u91 91) u120 120),Z1394,Z1394⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨Z3412,(R Z7331 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z710,Z4950,Z710,Z710⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5805,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2610 u122 122),Z6902,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3689,(R Z7465 u47 47),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4114,(R Z7670 u47 47),(R u4 Z158 4)⟩,⟨(R Z968 u91 91),(R (R Z5161 u86 86) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨Z2878,Z7089,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),Z4306,Z7825,(R u4 Z347 4)⟩,⟨Z1182,(R (R Z5323 u91 91) u120 120),Z1182,Z1182⟩,⟨(R (R Z2082 u112 112) u120 120),Z6514,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R (R Z3209 u94 94) u110 110) u122 122),Z7229,(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z564 4),Z4618,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),Z5521,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2342 u110 110),Z6785,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3462,(R Z7397 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z739,Z5000,Z739,Z739⟩,⟨Z1735,Z5868,Z1735,Z1735⟩,⟨Z2666,Z6933,Z2666,Z2666⟩,⟨Z3758,(R (R Z7485 u64 64) u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R Z7562 u110 110),(R u1 Z14 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5068 u86 86),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1790,Z6030,Z1790,Z1790⟩,⟨(R u117 Z2737 117),(R Z6978 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4166 u86 86),Z7712,(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R Z5204 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u110 110),Z6330,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2944 121),(R Z7151 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4376,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5369 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6622,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7270,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z626 78),Z4704,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1560 32),Z5576,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2449 u112 112),Z6827,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3575,Z7423,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R Z7619 u110 110),(R u65 Z32 65)⟩,⟨Z887,(R (R Z5090 u86 86) u91 91),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6100 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z7016,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4206,(R Z7781 u64 64),(R u78 Z269 78)⟩,⟨(R u30 Z1087 30),Z5233,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2011,Z6402,Z2011,Z2011⟩,⟨(R u121 Z3037 121),(R Z7184 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4478,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5419 u91 91),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2226,(R Z6678 u47 47),Z2226,Z2226⟩,⟨Z3372,(R Z7290 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z680 78),(R Z4916 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1599,Z5696,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6875 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,(R Z7443 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4064 u91 91),Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,(R Z5130 u86 86),Z935,Z935⟩,⟨(R u53 Z1874 53),Z6178,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),Z7062,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z328,Z4258,Z7806,Z328⟩,⟨Z1160,Z5302,Z1160,Z1160⟩,⟨(R u48 Z2039 48),Z6471,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7203,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z541,Z4546,Z541,Z541⟩,⟨(R u124 Z1435 124),(R (R Z5477 u91 91) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6736,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3418,(R Z7340 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z717,(R (R Z4962 u91 91) u120 120),Z717,Z717⟩,⟨(R (R u32 Z1631 32) u64 64),Z5823,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2634,Z6909,Z2634,Z2634⟩,⟨Z3721,(R Z7471 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4122 u86 86),(R Z7675 u47 47),(R u68 Z163 68)⟩,⟨(R u4 Z976 4),(R (R Z5168 u86 86) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R Z2885 u64 64),Z7107,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4314 u91 91),(R (R Z7831 u47 47) u64 64),(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),Z5331,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2102 57),Z6528,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7234 u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4630,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5530,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2347,(R Z6790 u47 47),Z2347,Z2347⟩,⟨Z3489,Z7402,Z3489,Z3489⟩⟩,⟨⟨Z745,(R Z5032 u120 120),Z745,Z745⟩,⟨(R u106 Z1740 106),Z5962,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2678,Z6938,Z2678,Z2678⟩,⟨Z3763,Z7501,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7569,(R u65 Z20 65)⟩,⟨Z811,(R (R Z5073 u86 86) u91 91),Z811,Z811⟩,⟨Z1805,Z6046,Z1805,Z1805⟩,⟨(R u117 Z2742 117),Z6984,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4173 u86 86) u120 120),(R Z7720 u47 47),(R u65 Z212 65)⟩,⟨Z1023,(R Z5211 u91 91),Z1023,Z1023⟩,⟨Z1984,(R Z6346 u64 64),Z1984,Z1984⟩,⟨(R u57 Z2955 57),(R Z7160 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5389,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z6638 u110 110),Z2204,Z2204⟩,⟨Z3325,(R Z7277 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z631 78),(R Z4720 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1564,(R Z5582 u120 120),Z1564,Z1564⟩,⟨(R u48 Z2465 48),Z6833,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3582,Z7428,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,Z7625,(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,(R (R Z5100 u86 86) u91 91),Z905,Z905⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z7025,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z295,Z4222,Z7785,Z295⟩,⟨Z1099,(R Z5254 u120 120),Z1099,Z1099⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨(R u124 Z3087 124),Z7189,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u106 Z482 106),Z4496,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5426 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2233,(R Z6694 u110 110),Z2233,Z2233⟩,⟨Z3378,Z7294,Z3378,Z3378⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4923,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1603 u96 96),(R Z5704 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2576,(R (R Z6882 u47 47) u64 64),Z2576,Z2576⟩,⟨Z3645,Z7456,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4076,Z7655,(R u4 Z144 4)⟩,⟨Z942,(R Z5137 u86 86),Z942,Z942⟩,⟨(R u117 Z1903 117),Z6198,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z7071,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z333,Z4270,(R (R Z7816 u47 47) u64 64),Z333⟩,⟨Z1165,(R Z5309 u120 120),Z1165,Z1165⟩,⟨(R u48 Z2050 48),Z6486,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7213,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4590,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1450 30),(R Z5486 u91 91),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6753,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3425,Z7351,Z3425,Z3425⟩⟩,⟨⟨(R Z729 u47 47),Z4973,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u65 Z1692 65),(R Z5834 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R Z6914 u47 47),Z2647,Z2647⟩,⟨Z3732,(R Z7476 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4128 u86 86),(R Z7681 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R Z5179 u86 86) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z6282 u47 47),Z1945,Z1945⟩,⟨(R u57 Z2921 57),Z7113,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4334 u91 91),Z7835,(R u68 Z371 68)⟩,⟨(R u32 Z1202 32),(R Z5336 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6578,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3244,Z7239,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),Z4644,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1509 30),(R Z5538 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u48 Z2362 48),Z6800,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3498,(R Z7407 u110 110),Z3498,Z3498⟩⟩,⟨⟨Z749,Z5046,Z749,Z749⟩,⟨(R u106 Z1752 106),Z5978,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2692 u60 60),(R Z6942 u110 110),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3778,(R Z7509 u47 47),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7577 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z5079 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z6990,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R Z4182 u86 86),(R (R Z7727 u47 47) u110 110),Z225⟩,⟨(R u117 Z1062 117),(R Z5221 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2002 u47 47),Z6366,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7168 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z436,Z4404,Z436,Z436⟩,⟨(R u30 Z1300 30),Z5403,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2216,Z6654,Z2216,Z2216⟩,⟨Z3339,Z7281,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z635 78),(R Z4905 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1569,Z5661,Z1569,Z1569⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6860 u47 47),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3595,(R Z7433 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3898,(R (R Z7629 u64 64) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u86 86),(R Z5107 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),Z6138,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R (R Z7031 u47 47) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z304,Z4236,(R Z7790 u64 64),Z304⟩,⟨Z1134,Z5263,Z1134,Z1134⟩,⟨Z2026,(R Z6438 u47 47),Z2026,Z2026⟩,⟨(R u124 Z3097 124),Z7194,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨Z1358,(R Z5443 u91 91),Z1358,Z1358⟩,⟨Z2237,(R Z6710 u64 64),Z2237,Z2237⟩,⟨Z3385,Z7301,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4938,Z705,Z705⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5748 u120 120),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2602,Z6895,Z2602,Z2602⟩,⟨Z3677,(R Z7460 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4092,Z7661,(R u4 Z153 4)⟩,⟨Z956,(R (R Z5144 u86 86) u120 120),Z956,Z956⟩,⟨(R u117 Z1911 117),Z6214,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2845 117),Z7076,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4292,(R Z7820 u47 47),(R u4 Z340 4)⟩,⟨Z1178,(R Z5318 u91 91),Z1178,Z1178⟩,⟨(R Z2078 u112 112),(R Z6492 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3179 u64 64),(R Z7223 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R Z5498 u91 91),Z1487,Z1487⟩,⟨(R Z2319 u47 47),Z6780,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3441,Z7386,Z3441,Z3441⟩⟩,⟨⟨Z735,Z4978,Z735,Z735⟩,⟨Z1712,(R Z5859 u120 120),Z1712,Z1712⟩,⟨Z2661,Z6923,Z2661,Z2661⟩,⟨Z3738,Z7481,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4136 u86 86),(R (R Z7686 u47 47) u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R Z5185 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨(R u121 Z2936 121),(R Z7117 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4346 u91 91),(R (R Z7839 u64 64) u110 110),(R u68 Z378 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5354,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2126 121),Z6594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,(R Z7245 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨(R u30 Z1518 30),Z5554,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2441,Z6806,Z2441,Z2441⟩,⟨Z3505,Z7412,Z3505,Z3505⟩⟩,⟨⟨Z753,(R Z5057 u86 86),Z753,Z753⟩,⟨Z1770,Z5998,Z1770,Z1770⟩,⟨(R u124 Z2707 124),(R Z6956 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3789,(R Z7518 u110 110),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R Z7556 u64 64),(R u1 Z11 1)⟩,⟨(R u32 Z764 32),(R Z5064 u86 86),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1787,(R Z6018 u47 47),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z6973,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4158 u86 86),Z7706,(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),Z5194,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z6318,Z1969,Z1969⟩,⟨(R u121 Z2941 121),Z7126,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4364 u91 91),(R (R Z7845 u64 64) u110 110),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5361,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6610,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3261,(R Z7264 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z619,Z4690,Z619,Z619⟩,⟨(R u32 Z1557 32),(R Z5562 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2446,Z6823,Z2446,Z2446⟩,⟨Z3543,(R Z7419 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7604 u64 64),(R u65 Z29 65)⟩,⟨Z864,(R Z5086 u86 86),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z6090 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z7012 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z253 u14 14),(R Z4196 u91 91),(R Z7732 u64 64),(R Z253 u14 14)⟩,⟨(R Z1070 u86 86),Z5229,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2008,(R Z6390 u47 47),Z2008,Z2008⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7176,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4418,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1317,(R Z5413 u120 120),Z1317,Z1317⟩,⟨Z2222,Z6668,Z2222,Z2222⟩,⟨Z3355,(R (R Z7287 u47 47) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z645,(R Z4912 u86 86),Z645,Z645⟩,⟨Z1593,Z5682,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6871 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3633,(R Z7440 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4056,Z7637,(R u4 (R u1 Z90 1) 4)⟩,⟨Z928,(R Z5114 u86 86),Z928,Z928⟩,⟨(R u68 Z1862 68),Z6162,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7041,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z322,Z4250,(R Z7800 u47 47),Z322⟩,⟨Z1146,Z5287,Z1146,Z1146⟩,⟨(R u48 Z2032 48),Z6462,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7199 u47 47),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨(R u32 Z1395 32),(R Z5452 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨Z3413,Z7334,Z3413,Z3413⟩⟩,⟨⟨Z711,(R Z4952 u91 91),Z711,Z711⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5809,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R Z2611 u122 122),Z6905,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,Z7466,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4116,(R Z7672 u64 64),(R u68 Z160 68)⟩,⟨(R Z969 u91 91),(R Z5163 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z6230 u64 64),Z1931,Z1931⟩,⟨(R Z2880 u64 64),(R Z7092 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4308,(R Z7826 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R Z5325 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,(R Z6518 u110 110),Z2083,Z2083⟩,⟨Z3211,Z7230,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),Z4620,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),Z5524,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2344 u110 110),Z6786,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3465,Z7398,Z3465,Z3465⟩⟩,⟨⟨Z740,(R Z5008 u120 120),Z740,Z740⟩,⟨(R Z1736 u42 42),(R Z5871 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z6934,Z2667,Z2667⟩,⟨Z3759,(R Z7486 u47 47),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z7565 u47 47) u64 64),(R u1 Z15 1)⟩,⟨(R u78 Z785 78),(R (R Z5069 u86 86) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R Z6979 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4167 u86 86),(R Z7715 u47 47),(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),Z5206,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),(R Z6334 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7152,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4380,(R (R Z7851 u64 64) u110 110),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6626 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3317,Z7272,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z627 78),Z4708,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1561 32),(R Z5577 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2450 u112 112),(R Z6828 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3577,Z7425,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7620 u47 47),(R u65 Z33 65)⟩,⟨Z888,(R (R Z5094 u86 86) u91 91),Z888,Z888⟩,⟨(R u4 Z1833 4),Z6102,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R Z7021 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4208,Z7782,(R Z277 u86 86)⟩,⟨Z1088,Z5234,Z1088,Z1088⟩,⟨Z2012,Z6406,Z2012,Z2012⟩,⟨(R u121 Z3039 121),Z7186,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4482,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5420 u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2228,Z6682,Z2228,Z2228⟩,⟨Z3373,(R (R Z7291 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4917 u86 86) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5698 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6876,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,Z7453,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4066,(R Z7642 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,(R Z5132 u86 86),Z938,Z938⟩,⟨(R u53 Z1879 53),Z6182,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),Z7068,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,Z4260,(R Z7807 u64 64),Z329⟩,⟨Z1161,(R Z5303 u120 120),Z1161,Z1161⟩,⟨Z2042,Z6474,Z2042,Z2042⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7204,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4548,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u124 Z1436 124),(R Z5479 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6742,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3420,(R Z7342 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z719,(R Z4964 u91 91),Z719,Z719⟩,⟨Z1659,(R Z5828 u120 120),Z1659,Z1659⟩,⟨Z2635,Z6911,Z2635,Z2635⟩,⟨Z3722,Z7472,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4124 u86 86),Z7676,(R u68 Z164 68)⟩,⟨(R u4 Z978 4),(R Z5170 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z6266,Z1939,Z1939⟩,⟨(R u57 Z2914 57),Z7109,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4316 u91 91),(R Z7832 u64 64),(R u68 Z365 68)⟩,⟨Z1195,Z5332,Z1195,Z1195⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7235 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4632,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5534,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u48 Z2350 48),Z6791,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3491,Z7403,Z3491,Z3491⟩⟩,⟨⟨Z746,Z5034,Z746,Z746⟩,⟨(R u106 Z1743 106),Z5966,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2679,Z6939,Z2679,Z2679⟩,⟨Z3764,Z7503,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7572,(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5074 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨(R u117 Z2743 117),Z6986,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4174 u86 86) u120 120),Z7721,(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R Z5216 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨Z2999,Z7161,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),Z4398,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R Z5393 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2210 u47 47),(R Z6642 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3331,Z7278,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z632 78),Z4730,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1565,(R Z5583 u120 120),Z1565,Z1565⟩,⟨(R u48 Z2467 48),(R Z6835 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3585,(R Z7430 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R Z7626 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u86 86),(R (R Z5101 u86 86) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z6118,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z7026 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,Z4224,(R Z7786 u64 64),Z301⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨Z2021,Z6426,Z2021,Z2021⟩,⟨(R u124 Z3088 124),Z7190,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4500 u120 120),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1346,(R (R Z5427 u91 91) u120 120),Z1346,Z1346⟩,⟨Z2234,(R (R Z6698 u64 64) u110 110),Z2234,Z2234⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4933 u120 120),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5741,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2581,(R Z6883 u64 64),Z2581,Z2581⟩,⟨Z3647,(R Z7457 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4080,(R Z7656 u110 110),(R u4 Z147 4)⟩,⟨Z944,(R Z5140 u86 86),Z944,Z944⟩,⟨(R u117 Z1905 117),Z6202,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),Z7073,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4272,(R Z7817 u64 64),Z334⟩,⟨Z1172,(R Z5313 u91 91),Z1172,Z1172⟩,⟨Z2053,(R Z6489 u64 64),Z2053,Z2053⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7215,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4592,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R Z5494 u91 91),Z1473,Z1473⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨Z3427,(R Z7366 u110 110),Z3427,Z3427⟩⟩,⟨⟨Z732,Z4974,Z732,Z732⟩,⟨(R u65 Z1698 65),(R Z5853 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6916 u64 64),Z2649,Z2649⟩,⟨Z3733,Z7477,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4130 u86 86) u91 91),(R (R Z7682 u47 47) u110 110),(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R Z5181 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,Z6286,Z1948,Z1948⟩,⟨(R u57 Z2926 57),(R Z7114 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4336 u91 91),(R Z7836 u64 64),(R u68 Z372 68)⟩,⟨Z1205,Z5338,Z1205,Z1205⟩,⟨(R u121 Z2121 121),Z6582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3245,Z7240,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z589 68),Z4646,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5540,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2438,(R Z6802 u110 110),Z2438,Z2438⟩,⟨Z3500,(R Z7408 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z750,(R Z5047 u120 120),Z750,Z750⟩,⟨(R u106 Z1755 106),Z5982,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2694 124),(R Z6943 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3780,Z7510,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7582,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5080 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,Z6074,Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R Z6991 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,(R Z4184 u86 86),(R Z7728 u110 110),Z228⟩,⟨(R u117 Z1064 117),Z5223,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),Z6370,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z7169 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,(R Z4406 u120 120),Z440,Z440⟩,⟨(R u30 Z1301 30),(R Z5404 u120 120),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2217,(R Z6657 u110 110),Z2217,Z2217⟩,⟨Z3341,(R Z7282 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z637,(R (R Z4906 u86 86) u91 91),Z637,Z637⟩,⟨Z1570,Z5662,Z1570,Z1570⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6862 u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3596,Z7435,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3958 u120 120),(R (R Z7631 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z916 u86 86),(R Z5109 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z306,(R Z4238 u120 120),(R (R Z7791 u47 47) u110 110),Z306⟩,⟨Z1135,(R Z5264 u120 120),Z1135,Z1135⟩,⟨Z2027,Z6442,Z2027,Z2027⟩,⟨(R u124 Z3098 124),Z7195,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨Z1363,(R Z5446 u91 91),Z1363,Z1363⟩,⟨Z2238,Z6716,Z2238,Z2238⟩,⟨Z3386,(R Z7303 u110 110),Z3386,Z3386⟩⟩,⟨⟨Z706,Z4940,Z706,Z706⟩,⟨(R u32 Z1611 32),(R Z5749 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2605,(R Z6898 u47 47),Z2605,Z2605⟩,⟨Z3683,Z7461,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4100,(R Z7663 u110 110),(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R Z5146 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R Z6218 u110 110),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),Z7080,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4296,Z7821,(R u4 Z341 4)⟩,⟨Z1179,(R Z5319 u91 91),Z1179,Z1179⟩,⟨(R Z2079 u120 120),Z6498,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7224 u47 47),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4608 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1490,(R (R Z5499 u91 91) u120 120),Z1490,Z1490⟩,⟨(R Z2321 u47 47),Z6781,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3443,(R Z7387 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z736,Z4991,Z736,Z736⟩,⟨Z1715,Z5862,Z1715,Z1715⟩,⟨Z2662,(R Z6928 u110 110),Z2662,Z2662⟩,⟨Z3739,(R Z7482 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4142 u86 86),(R Z7687 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),(R (R Z5188 u86 86) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z6302,Z1957,Z1957⟩,⟨(R u121 Z2937 121),Z7119,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4352 u91 91),(R Z7840 u47 47),(R u68 Z379 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5355,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6598 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z7246,Z3257,Z3257⟩⟩,⟨⟨Z611,(R Z4678 u120 120),Z611,Z611⟩,⟨Z1553,(R Z5555 u120 120),Z1553,Z1553⟩,⟨Z2442,Z6812,Z2442,Z2442⟩,⟨Z3531,Z7414,Z3531,Z3531⟩⟩,⟨⟨Z755,(R (R Z5058 u86 86) u91 91),Z755,Z755⟩,⟨Z1773,Z6002,Z1773,Z1773⟩,⟨(R Z2715 u120 120),(R Z6958 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3791,Z7520,Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7558 u47 47),(R u1 Z12 1)⟩,⟨(R u48 Z765 48),(R Z5065 u86 86),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1788,Z6022,Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6976,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4160 u86 86),(R Z7708 u110 110),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),Z5196,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u110 110),Z6322,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2942 121),Z7139,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u91 91),(R (R Z7847 u47 47) u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5362,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6614 u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3263,Z7266,Z3263,Z3263⟩⟩,⟨⟨(R Z620 u14 14),Z4692,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1558 32),Z5564,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2447,Z6824,Z2447,Z2447⟩,⟨Z3546,Z7421,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7616,(R u65 Z30 65)⟩,⟨Z882,(R Z5087 u86 86),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6094,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),(R Z7013 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4198,Z7776,(R Z254 u14 14)⟩,⟨Z1079,Z5230,Z1079,Z1079⟩,⟨Z2009,Z6394,Z2009,Z2009⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7179,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4420,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1322,(R Z5414 u120 120),Z1322,Z1322⟩,⟨Z2224,(R Z6670 u64 64),Z2224,Z2224⟩,⟨Z3357,(R Z7288 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z651,(R Z4913 u86 86),Z651,Z651⟩,⟨Z1594,(R Z5683 u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6872,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3635,(R Z7441 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4058,(R Z7639 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z930,(R Z5127 u86 86),Z930,Z930⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7042,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z323,Z4252,Z7801,Z323⟩,⟨Z1151,(R Z5288 u120 120),Z1151,Z1151⟩,⟨Z2033,Z6469,Z2033,Z2033⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7200,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z532,(R Z4538 u120 120),Z532,Z532⟩,⟨(R u32 Z1406 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2247 48),(R Z6728 u47 47),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩,⟨⟨Z713,(R Z4954 u91 91),Z713,Z713⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5812 u120 120),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2613,Z6906,Z2613,Z2613⟩,⟨Z3696,Z7468,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4118,Z7673,(R u68 Z161 68)⟩,⟨Z970,(R Z5164 u86 86),Z970,Z970⟩,⟨Z1933,Z6234,Z1933,Z1933⟩,⟨(R Z2881 u64 64),Z7093,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R (R Z7827 u47 47) u110 110),(R u4 Z352 4)⟩,⟨Z1186,Z5328,Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z6522 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7232,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4626,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6787,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3467,Z7399,Z3467,Z3467⟩⟩,⟨⟨Z741,Z5010,Z741,Z741⟩,⟨(R Z1737 u42 42),Z5954,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2669,Z6935,Z2669,Z2669⟩,⟨Z3761,(R (R Z7487 u47 47) u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7566 u64 64),(R u1 Z17 1)⟩,⟨(R u78 Z786 78),(R Z5071 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1802,Z6038,Z1802,Z1802⟩,⟨(R u117 Z2740 117),Z6980,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4168 u86 86),Z7716,(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),(R Z5208 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u110 110),(R Z6338 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2951 57),(R Z7155 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4388,(R (R Z7852 u47 47) u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5386 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨Z3319,(R Z7275 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z628 78),(R Z4714 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1562 32),Z5579,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2451 u112 112),Z6831,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3578,Z7426,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7621,(R u65 Z34 65)⟩,⟨Z890,(R (R Z5096 u86 86) u91 91),Z890,Z890⟩,⟨(R u4 Z1834 4),Z6106,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z7023 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4212,(R Z7783 u110 110),Z281⟩,⟨(R u30 Z1090 30),Z5247,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2013,Z6414,Z2013,Z2013⟩,⟨(R u124 Z3084 124),(R Z7187 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u106 Z476 106),Z4484,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),(R Z5423 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2230,(R Z6686 u64 64),Z2230,Z2230⟩,⟨Z3375,(R Z7292 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z689 78),(R Z4919 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5700,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2560,(R (R Z6878 u47 47) u110 110),Z2560,Z2560⟩,⟨Z3642,Z7454,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4068,Z7652,(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,(R (R Z5134 u86 86) u120 120),Z940,Z940⟩,⟨(R u53 Z1885 53),Z6186,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),Z7069,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,Z4266,(R (R Z7812 u47 47) u110 110),Z330⟩,⟨Z1163,Z5305,Z1163,Z1163⟩,⟨(R u48 Z2044 48),(R Z6478 u110 110),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7206,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4550,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5483 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2276 124),Z6749,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3422,Z7347,Z3422,Z3422⟩⟩,⟨⟨Z722,(R Z4965 u91 91),Z722,Z722⟩,⟨(R u1 Z1663 1),Z5831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6912,Z2639,Z2639⟩,⟨Z3726,(R Z7473 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4126 u86 86),(R Z7677 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),(R Z5171 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z6270,Z1942,Z1942⟩,⟨(R u57 Z2917 57),Z7110,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4322 u91 91),(R Z7833 u110 110),(R u68 Z366 68)⟩,⟨(R u32 Z1197 32),Z5334,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6570,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3237 u47 47),Z7236,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4636 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1505 30),Z5536,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u48 Z2351 48),Z6795,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,Z7404,Z3493,Z3493⟩⟩,⟨⟨Z747,Z5042,Z747,Z747⟩,⟨(R u106 Z1746 106),Z5970,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2690 u60 60),Z6940,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3775,Z7506,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7574 u110 110),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5076 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6054,Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z6988 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4175 u86 86) u120 120),(R Z7722 u64 64),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),(R (R Z5218 u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),Z6354,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7162 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨(R Z2212 u47 47),Z6646,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3335,(R Z7279 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z633 78),Z4732,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1566,Z5586,Z1566,Z1566⟩,⟨(R u48 Z2469 48),Z6837,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3586,(R Z7431 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R (R Z7627 u47 47) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u86 86),(R Z5103 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z6122,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z7028 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,Z4230,(R Z7787 u110 110),Z302⟩,⟨Z1130,Z5260,Z1130,Z1130⟩,⟨Z2024,Z6430,Z2024,Z2024⟩,⟨(R u124 Z3095 124),Z7191,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨Z1347,(R Z5429 u91 91),Z1347,Z1347⟩,⟨Z2235,(R Z6702 u47 47),Z2235,Z2235⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4935,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5743 u120 120),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2582,Z6886,Z2582,Z2582⟩,⟨Z3651,(R Z7458 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4088,Z7658,(R u4 Z151 4)⟩,⟨Z947,(R Z5142 u86 86),Z947,Z947⟩,⟨(R u117 Z1907 117),Z6206,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),Z7074,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4282,Z7818,(R u4 Z335 4)⟩,⟨Z1176,(R Z5315 u91 91),Z1176,Z1176⟩,⟨Z2060,(R Z6490 u64 64),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7218,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4598,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,(R (R Z5495 u91 91) u120 120),Z1484,Z1484⟩,⟨(R Z2316 u47 47),Z6762,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3428,(R Z7369 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z733,(R Z4975 u120 120),Z733,Z733⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6917,Z2659,Z2659⟩,⟨Z3735,(R Z7478 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4132 u86 86) u91 91),(R Z7683 u110 110),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R Z5182 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1949,(R Z6290 u64 64),Z1949,Z1949⟩,⟨(R u57 Z2928 57),(R Z7115 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4338 u91 91),(R (R Z7837 u47 47) u110 110),(R u68 Z373 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5339,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),(R Z6590 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3246,Z7242,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z590 68),Z4648,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5551,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2439,(R Z6803 u47 47),Z2439,Z2439⟩,⟨Z3501,Z7409,Z3501,Z3501⟩⟩,⟨⟨Z751,(R Z5052 u120 120),Z751,Z751⟩,⟨Z1761,Z5986,Z1761,Z1761⟩,⟨(R u124 Z2700 124),Z6944,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3786,(R Z7511 u64 64),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7584 u110 110),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5082 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6078,Z1817,Z1817⟩,⟨(R u117 Z2750 117),Z7003,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4186 u86 86),(R (R Z7729 u64 64) u110 110),(R Z249 u14 14)⟩,⟨(R u117 Z1065 117),Z5224,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z6374,Z2004,Z2004⟩,⟨(R u57 Z3014 57),(R (R Z7171 u47 47) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4408 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,Z5406,Z1302,Z1302⟩,⟨Z2219,(R Z6658 u110 110),Z2219,Z2219⟩,⟨Z3351,(R Z7284 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z639,(R Z4907 u86 86),Z639,Z639⟩,⟨Z1571,(R Z5676 u120 120),Z1571,Z1571⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z6868 u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3613,Z7436,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3970,(R Z7632 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z5110 u86 86),Z917,Z917⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7035 u47 47) u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z307,(R Z4240 u120 120),(R (R Z7793 u64 64) u110 110),Z307⟩,⟨Z1137,Z5266,Z1137,Z1137⟩,⟨Z2028,(R Z6446 u64 64),Z2028,Z2028⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7196,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z514,Z4520,Z514,Z514⟩,⟨Z1364,(R Z5448 u91 91),Z1364,Z1364⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,⟨Z3388,(R Z7304 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z707,Z4943,Z707,Z707⟩,⟨(R u32 Z1612 32),(R Z5792 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2607 u122 122),(R Z6900 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3684,Z7462,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4104,(R Z7666 u64 64),(R u4 Z156 4)⟩,⟨Z966,(R Z5157 u86 86),Z966,Z966⟩,⟨(R u117 Z1914 117),(R Z6221 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2847 117),Z7083,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4298 u120 120),(R Z7822 u64 64),(R u4 Z345 4)⟩,⟨Z1180,(R Z5321 u91 91),Z1180,Z1180⟩,⟨(R (R Z2080 u112 112) u120 120),Z6502,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R Z3206 u94 94) u122 122),(R Z7226 u64 64),(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨(R u4 Z561 4),Z4614,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),(R (R Z5504 u91 91) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨Z3445,(R (R Z7394 u64 64) u110 110),Z3445,Z3445⟩⟩,⟨⟨Z737,Z4994,Z737,Z737⟩,⟨Z1724,(R Z5864 u120 120),Z1724,Z1724⟩,⟨Z2663,(R Z6931 u64 64),Z2663,Z2663⟩,⟨Z3741,(R (R Z7483 u47 47) u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4144 u86 86),Z7699,(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R (R Z5189 u86 86) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6306,Z1962,Z1962⟩,⟨(R u121 Z2938 121),Z7120,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,(R (R Z4354 u91 91) u120 120),(R (R Z7841 u47 47) u64 64),Z384⟩,⟨(R (R Z1233 u96 96) u120 120),Z5357,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z6600 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3258,(R Z7247 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z612,(R Z4680 u120 120),Z612,Z612⟩,⟨(R u32 Z1554 32),Z5557,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2443,Z6818,Z2443,Z2443⟩,⟨Z3538,Z7415,Z3538,Z3538⟩⟩,⟨⟨Z756,(R Z5059 u86 86),Z756,Z756⟩,⟨Z1777,Z6006,Z1777,Z1777⟩,⟨(R u53 Z2721 53),Z6959,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3792,(R Z7538 u64 64),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R (R Z7561 u47 47) u110 110),(R u1 Z13 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5067 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6977,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4165 u86 86),Z7710,(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),Z5197,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u110 110),Z6326,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2943 121),(R Z7144 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4374,(R Z7848 u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5368,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6618 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 Z3291 124),(R Z7268 u110 110),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4696 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1559 32),Z5572,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2448 u112 112),(R Z6825 u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3574,(R Z7422 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7617 u64 64),(R u65 Z31 65)⟩,⟨Z885,(R (R Z5088 u86 86) u91 91),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z6098 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z7015 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4200,(R Z7778 u110 110),(R u78 Z263 78)⟩,⟨(R u30 Z1084 30),(R Z5231 u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2010,(R Z6398 u64 64),Z2010,Z2010⟩,⟨(R u121 Z3036 121),Z7182,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4472,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2225,(R Z6674 u110 110),Z2225,Z2225⟩,⟨Z3359,(R (R Z7289 u64 64) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z679 78),(R Z4915 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1595,(R Z5694 u120 120),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3637,Z7442,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4060,(R Z7640 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z932,(R Z5129 u86 86),Z932,Z932⟩,⟨(R u68 Z1864 68),Z6174,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7047,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z327,(R Z4256 u91 91),(R Z7805 u47 47),Z327⟩,⟨Z1158,Z5290,Z1158,Z1158⟩,⟨(R u48 Z2038 48),Z6470,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4540 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1418 u60 60),(R Z5462 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 Z2249 48),(R Z6730 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3417,(R Z7339 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z716,(R Z4960 u91 91),Z716,Z716⟩,⟨(R u32 Z1623 32),(R Z5813 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,Z6908,Z2623,Z2623⟩,⟨Z3719,(R Z7470 u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4120,(R Z7674 u110 110),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R Z5166 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,Z6238,Z1935,Z1935⟩,⟨(R Z2883 u64 64),Z7101,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4312,(R (R Z7829 u64 64) u110 110),(R u4 Z353 4)⟩,⟨(R u32 Z1187 32),Z5329,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2100 57),Z6526,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3233 u64 64),Z7233,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4628,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5528 u120 120),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2346 u110 110),(R Z6789 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩,⟨⟨Z744,(R Z5025 u120 120),Z744,Z744⟩,⟨(R Z1738 u42 42),Z5958,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,Z6937,Z2670,Z2670⟩,⟨Z3762,(R Z7488 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7567,(R u1 Z18 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5072 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1803,Z6042,Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R Z6981 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4172 u86 86),(R Z7719 u110 110),(R u65 Z208 65)⟩,⟨Z1018,(R Z5210 u91 91),Z1018,Z1018⟩,⟨Z1977,Z6342,Z1977,Z1977⟩,⟨(R u57 Z2953 57),Z7158,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4390,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6634,Z2198,Z2198⟩,⟨Z3323,Z7276,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z629 78),(R Z4716 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1563 32),Z5580,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2452 u112 112),Z6832,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3579,Z7427,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R Z7622 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R (R (R Z5098 u86 86) u91 91) u120 120),Z899,Z899⟩,⟨(R u4 Z1836 4),Z6110,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7024 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z289,Z4220,(R Z7784 u47 47),Z289⟩,⟨(R u30 Z1093 30),Z5250,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2014,Z6418,Z2014,Z2014⟩,⟨(R u124 Z3086 124),Z7188,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4490,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5425 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2232,(R (R Z6690 u47 47) u110 110),Z2232,Z2232⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4920 u86 86),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5703 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2575,(R (R Z6880 u64 64) u110 110),Z2575,Z2575⟩,⟨Z3644,Z7455,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4074,Z7654,(R u68 (R u65 Z118 65) 68)⟩,⟨Z941,(R Z5136 u86 86),Z941,Z941⟩,⟨(R u117 Z1900 117),Z6190,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),Z7070,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z332,Z4268,(R (R Z7814 u64 64) u110 110),Z332⟩,⟨Z1164,(R Z5308 u120 120),Z1164,Z1164⟩,⟨(R u48 Z2047 48),(R Z6482 u47 47),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7212 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4552,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1447,(R (R Z5484 u91 91) u120 120),Z1447,Z1447⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6752,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3424,(R Z7349 u110 110),Z3424,Z3424⟩⟩,⟨⟨(R Z728 u47 47),Z4970,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u65 Z1689 65),(R Z5833 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R Z6913 u110 110),Z2645,Z2645⟩,⟨Z3727,(R Z7475 u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4127 u86 86),(R Z7679 u47 47),(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R Z5178 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1944,(R Z6278 u110 110),Z1944,Z1944⟩,⟨(R u57 Z2918 57),Z7112,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4328 u91 91),(R Z7834 u47 47),(R u68 Z367 68)⟩,⟨(R u32 Z1200 32),Z5335,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6574,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3243,(R Z7237 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z586 68),Z4642,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1507 30),Z5537,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2356,Z6798,Z2356,Z2356⟩,⟨Z3495,Z7405,Z3495,Z3495⟩⟩,⟨⟨Z748,Z5045,Z748,Z748⟩,⟨(R u106 Z1749 106),Z5974,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2691 u60 60),Z6941,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3776,(R Z7508 u110 110),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,Z7576,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5077 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6058,Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z6989 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4176 u86 86) u120 120),(R Z7724 u47 47),(R u65 Z219 65)⟩,⟨(R u53 Z1039 53),(R Z5220 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2001 u47 47),Z6358,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3011 57),Z7165,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4402,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1299 30),Z5396,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2215 u47 47),(R Z6650 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3337,(R Z7280 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z634 78),(R Z4904 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,Z5657,Z1568,Z1568⟩,⟨(R u48 Z2472 48),(R Z6855 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R Z7628 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R Z5106 u86 86),Z914,Z914⟩,⟨(R u68 Z1851 68),Z6126,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),(R Z7030 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z303,Z4232,(R Z7788 u47 47),Z303⟩,⟨Z1132,Z5262,Z1132,Z1132⟩,⟨Z2025,(R Z6434 u110 110),Z2025,Z2025⟩,⟨(R u124 Z3096 124),Z7193,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z500,Z4508,Z500,Z500⟩,⟨Z1349,(R Z5430 u91 91),Z1349,Z1349⟩,⟨Z2236,(R (R Z6706 u47 47) u64 64),Z2236,Z2236⟩,⟨Z3384,Z7298,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4936,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5745,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2585,Z6889,Z2585,Z2585⟩,⟨Z3675,Z7459,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4090,(R Z7659 u64 64),(R u4 Z152 4)⟩,⟨Z950,(R Z5143 u86 86),Z950,Z950⟩,⟨(R u117 Z1909 117),Z6210,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),Z7075,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4284,(R Z7819 u110 110),(R u4 Z339 4)⟩,⟨Z1177,(R Z5316 u91 91),Z1177,Z1177⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6491 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3158,Z7221,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z4602,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R Z5497 u91 91),Z1485,Z1485⟩,⟨(R Z2318 u47 47),Z6779,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3430,(R Z7385 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z734,Z4977,Z734,Z734⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨Z2660,Z6920,Z2660,Z2660⟩,⟨Z3737,(R Z7480 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4134 u86 86),(R (R Z7684 u64 64) u110 110),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R (R Z5183 u86 86) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z6294,Z1951,Z1951⟩,⟨(R u57 Z2929 57),Z7116,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4340 u91 91),(R Z7838 u110 110),(R u68 Z377 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5352,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z6592 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3247,(R Z7244 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5553,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2440,(R Z6805 u64 64),Z2440,Z2440⟩,⟨Z3503,Z7411,Z3503,Z3503⟩⟩,⟨⟨Z752,(R Z5053 u120 120),Z752,Z752⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u124 Z2701 124),(R Z6945 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3787,Z7516,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7586,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5083 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7005 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4188 u86 86),(R Z7730 u47 47),(R Z250 u14 14)⟩,⟨(R u117 Z1067 117),Z5226,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,Z6378,Z2005,Z2005⟩,⟨(R u57 Z3015 57),(R Z7172 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4414,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u30 Z1305 30),(R Z5408 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2220,(R Z6662 u47 47),Z2220,Z2220⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨Z641,(R Z4909 u86 86),Z641,Z641⟩,⟨Z1572,Z5679,Z1572,Z1572⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6869,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3619,Z7437,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z4050 u86 86),Z7634,Z88⟩,⟨Z922,(R (R Z5111 u86 86) u120 120),Z922,Z922⟩,⟨(R u68 Z1859 68),(R Z6154 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z7036 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z310,Z4246,(R (R Z7795 u47 47) u64 64),Z310⟩,⟨Z1141,(R Z5281 u120 120),Z1141,Z1141⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7197,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z515,Z4524,Z515,Z515⟩,⟨Z1367,(R Z5449 u91 91),Z1367,Z1367⟩,⟨Z2240,Z6720,Z2240,Z2240⟩,⟨Z3390,(R Z7306 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z708,Z4946,Z708,Z708⟩,⟨(R u32 Z1614 32),Z5795,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2608 u122 122),Z6901,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3686,(R Z7464 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4108 u120 120),Z7667,(R u4 Z157 4)⟩,⟨(R Z967 u91 91),(R Z5159 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),(R Z6222 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2848 117),Z7084,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4300 u120 120),(R Z7824 u47 47),(R u4 Z346 4)⟩,⟨Z1181,(R Z5322 u91 91),Z1181,Z1181⟩,⟨(R (R Z2081 u112 112) u120 120),Z6510,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u122 122),Z7227,(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩⟩,⟨⟨(R u4 Z563 4),Z4616,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),(R (R Z5505 u91 91) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3446,(R (R Z7396 u47 47) u64 64),Z3446,Z3446⟩⟩,⟨⟨Z738,(R Z4998 u120 120),Z738,Z738⟩,⟨(R Z1734 u42 42),(R Z5865 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z6932,Z2665,Z2665⟩,⟨Z3756,(R Z7484 u110 110),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4148 u86 86),Z7703,(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R Z5192 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6314,Z1963,Z1963⟩,⟨(R u121 Z2939 121),Z7122,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R (R Z4356 u91 91) u120 120),(R Z7842 u64 64),Z387⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5358,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2166 106),Z6602,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3259,Z7259,Z3259,Z3259⟩⟩,⟨⟨Z615,Z4686,Z615,Z615⟩,⟨(R u32 Z1555 32),Z5558,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2444,Z6820,Z2444,Z2444⟩,⟨Z3539,Z7416,Z3539,Z3539⟩⟩,⟨⟨Z757,(R Z5061 u86 86),Z757,Z757⟩,⟨Z1779,Z6010,Z1779,Z1779⟩,⟨(R u53 Z2724 53),(R Z6970 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3799,(R Z7543 u47 47),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32749 ok32749)
