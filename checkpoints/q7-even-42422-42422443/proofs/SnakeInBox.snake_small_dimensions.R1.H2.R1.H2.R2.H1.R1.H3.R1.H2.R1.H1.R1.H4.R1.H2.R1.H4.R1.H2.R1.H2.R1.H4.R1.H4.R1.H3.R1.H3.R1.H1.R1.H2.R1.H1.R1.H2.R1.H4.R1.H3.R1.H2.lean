import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 846767993571999782) (lf 90117)) (node (lf 1035923583015338118) (lf 1026943869269082208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777865) (lf 9372026952319524274228) (lf 1777865) (lf 1777865)) (node (lf 2056363) (lf 1044959917515800588) (lf 2056363) (lf 2056363))) (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 1116991671687872540) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1144052852273938486) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 124809335062566) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1144037459110920220) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 1008918473160212556) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521802424) (lf 990888684440387596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537051025429) (lf 1035940073407561804) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705583) (lf 1008901980485795886) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 9372062999808240975958) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 120956211675156) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3440987) (lf 127555160834096) (lf 1138823)) (node (lf 11879653541) (lf 1117018059967332359) (lf 11879653541) (lf 11879653541)) (node (lf 1495254455082893324) (lf 112156226453558) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1941733) (lf 1044959918052671508) (lf 1941733) (lf 1941733))) (node (node (lf 13624270987) (lf 136348368306183) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 927843783054671900) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482329) (lf 9150512904345811009594) (lf 16443482329) (lf 16443482329)) (node (lf 8121131109) (lf 1022425979681292348) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147957909) (lf 1135006071070359604) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 810743594062610478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218701) (lf 8855401038958056620110) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 8559955861018387841038) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10738679950) (lf 1035941170838618117) (lf 10738679950) (lf 10738679950)) (node (lf 13624713411) (lf 8855473078959908634670) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1117024657037197402) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 103364159832086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3359079) (lf 120959432949822) (lf 1613957)) (node (lf 12550791339) (lf 1135039055815114757) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 1026938369496236086) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734831) (lf 1022408385213284378) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 131950455947292) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 1117004865827602460) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 8412724206189379584058) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 1044959922616074328) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 131950321729590) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1035923578652377134) (lf 1531963) (lf 1531963)) (node (lf 193520556769312) (lf 9371972923417646891086) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260675) (lf 990888684574605326) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 1026938371710943318) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1144013269854765108) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 9298240000213807661152) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244337) (lf 846761396502233114) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598021) (lf 3506545) (lf 598021) (lf 598021)) (node (lf 12684927117) (lf 963865983540641820) (lf 12684927117) (lf 12684927117)) (node (lf 16175079631) (lf 1117015860944044086) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792527921200) (lf 124809335013408) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3288604689) (lf 918829990421299246) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1080981565829988380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 9298276008120105762874) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050661371723990) (lf 6051198665889813790732) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7969822190145161576596) (lf 1080966174076698682) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 8412724221582542372950) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260685) (lf 5903651739295679725588) (lf 3260685) (lf 3260685))) (node (node (lf 15369314469) (lf 123154362794074) (lf 15369314469) (lf 15369314469)) (node (lf 8486466154191170060422) (lf 9371909858729212428340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 9298276032309361573990) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 118757993938976) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3375437) (lf 11140579366) (lf 155655)) (node (lf 3825541159) (lf 1080987064797626464) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 927843783054671926) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 1022413881966198798) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 112155286749212) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586627) (lf 8265060181606887161914) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 1022418282294476848) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 927840488210939956) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135032458745249820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 9150593979034708475980) (lf 16711950553) (lf 16711950553)) (node (lf 1024123) (lf 103363488743436) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 1135019264605519877) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090977) (lf 1116988373153300526) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394310) (lf 1080987063388209242) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 108861583835156) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3162463) (lf 120958627594296) (lf 1597579)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 13758980237) (lf 1144026463994478646) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1022405086409916438) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 95666571690012) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1026922976333217820) (lf 16174686383) (lf 16174686383)) (node (lf 16443449493) (lf 8265105217603160948794) (lf 16443449493) (lf 16443449493)) (node (lf 7852564533) (lf 16845865020) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256632912558071889926) (lf 113258623778870) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 8264952088618760306734) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305359) (lf 1008919572671840334) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054572732) (lf 693632412101591054) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297054836503805968) (lf 1117005966212005966) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530505183301) (lf 9150666020136072118318) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642281) (lf 1144050653250650202) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 108861718052886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3539303) (lf 15570108478) (lf 581639)) (node (lf 11879669925) (lf 1135043453861691397) (lf 11879669925) (lf 11879669925)) (node (lf 13893197967) (lf 1135024762163740726) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 124804905025562) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 136348502523932) (lf 11745239183) (lf 11745239183)) (node (lf 3959840787) (lf 113255738097692) (lf 3959840787) (lf 3959840787)) (node (lf 5839151175) (lf 9298167921729048674362) (lf 5839151175) (lf 5839151175)) (node (lf 8523800679) (lf 1859804) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 138547391594550) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1144009971319881774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272225) (lf 9298239990318203011150) (lf 15101272225) (lf 15101272225)) (node (lf 3514795) (lf 101164599672846) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1080981565829988357) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8486340042399976734772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 9372081019704308629600) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424565) (lf 118757591285786) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3473779) (lf 335897) (lf 335897)) (node (lf 1062952877965000844) (lf 1035923578652311580) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16174915785) (lf 1080989262411497526) (lf 16174915785) (lf 16174915785)) (node (lf 958563) (lf 16845635616) (lf 958563) (lf 958563))) (node (node (lf 1187983) (lf 963865986829303854) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 123151745499164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769417) (lf 927853679464792140) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 81373255860236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738724379) (lf 1135009369605242938) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 8486430111093989425198) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644005) (lf 9298167937122211463254) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 6936696429023057936404) (lf 3260687) (lf 3260687))) (node (node (lf 30239724199971) (lf 126450683035653) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 1144013269855060020) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 9372063014101892137072) (lf 1958125) (lf 1958125)) (node (lf 3244349) (lf 96768029491236) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 101166881374256) (lf 286739)) (node (lf 7046766629) (lf 1144037459580928096) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1026922976333217846) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 15234875406) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 123151745204252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 9150503897146556252218) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 15235153968) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1026919677798285319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1135033558256893980) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930377) (lf 9372026965513663807564) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072827) (lf 107761535320076) (lf 2072827) (lf 2072827))) (node (node (lf 10478020867438799912972) (lf 963883575726948357) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12617973936) (lf 8855446057362144362542) (lf 12617973936) (lf 12617973936)) (node (lf 1908841) (lf 1035953265466703962) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 87970996813846) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1117019160351539302) (lf 3959808043) (lf 3959808043)) (node (lf 13758931085) (lf 1026933971449659446) (lf 13758931085) (lf 13758931085)) (node (lf 7584210991) (lf 1022418280549646358) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000833945388945089052676) (lf 102263507337244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 1144016568389681180) (lf 1450153) (lf 1450153)) (node (lf 1098999269854691524) (lf 9298122885732774887482) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114357) (lf 1022425980218163268) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 8926216246) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 9297969756748374245422) (lf 12416622761) (lf 12416622761)) (node (lf 8523620431) (lf 1135020364117262414) (lf 8523620431) (lf 8523620431)) (node (lf 14093884496544902529086) (lf 87970459942926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 1144027563976278094) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758931139) (lf 9372062977818008420398) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803303) (lf 9150612004428334268512) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 6936696432321592819738) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3457387) (lf 118760544075846) (lf 1630343)) (node (lf 11476967565) (lf 1144050653250650119) (lf 11476967565) (lf 11476967565)) (node (lf 113813078204559) (lf 126450683035702) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 15234973722) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 139646903238684) (lf 13892968591) (lf 13892968591)) (node (lf 12550824099) (lf 1080977167783411740) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 9371972912422530613306) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 5903597691702104670220) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 918836587491065914) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 837765194242801710) (lf 103916399648939) (lf 103916399648939)) (node (lf 811075) (lf 9372081009808703979598) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 1044913185855356942) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 1117010364258517078) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 927840485325258804) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052578913616040) (lf 9298240002412830916708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424567) (lf 91270202834976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 1144009971319816220) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079625) (lf 1117019159478976566) (lf 16175079625) (lf 16175079625)) (node (lf 974931) (lf 1022425978070679588) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1026916381478387758) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 136347495645212) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 9371873843126332932172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456441) (lf 990876589812301836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404368996933625331722) (lf 1144016568994218042) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16980091067) (lf 9371873826633658515502) (lf 16980091067) (lf 16980091067)) (node (lf 8707908163813707907236) (lf 8855473100950141190230) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 747678906165018644) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 136348368306266) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 9150593965840568942644) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1022398488668962828) (lf 1941675) (lf 1941675)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 107763951239216) (lf 1138821)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1135009369000722486) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 1022408384810631188) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 8925708295) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 136347495350300) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 927843783860142138) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 1022435875017654328) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 1116991671687872517) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 1144046255204073500) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 963883575995449422) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711436586065756268) (lf 127552744914956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111055) (lf 113258623877198) (lf 10403111055) (lf 10403111055)) (node (lf 103366442483872) (lf 8486529190285791756334) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642343) (lf 1080990361923141722) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211553) (lf 96767089967126) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3424613) (lf 108864268189756) (lf 565253)) (node (lf 1400995) (lf 1144040757645852677) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 1135020364117164086) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 1044959918186889238) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758505101) (lf 125353251864604) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 1008918473160097820) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269451923604) (lf 1080966172667232314) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007269) (lf 1044959921408114758) (lf 2007269) (lf 2007269))) (node (node (lf 1677910037) (lf 125353251864630) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280857) (lf 963865983540707374) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523538511) (lf 9150593980134220103758) (lf 8523538511) (lf 8523538511)) (node (lf 17114808558) (lf 990883187016384526) (lf 17114808558) (lf 17114808558))) (node (node (lf 15100813457) (lf 117656804606038) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 1008905279020384308) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 9150621011627589025888) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 990888685379911706) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598023) (lf 3408241) (lf 15571058792) (lf 598023)) (node (lf 15906250917) (lf 95661135872028) (lf 15906250917) (lf 15906250917)) (node (lf 15101190349) (lf 139646433181750) (lf 15101190349) (lf 15101190349)) (node (lf 13577312605488510992432) (lf 1022418281220735008) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 810743599498428462) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 117653784674332) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068102) (lf 9371981919621785370682) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 990869992742436876) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877013) (lf 102263507599418) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486450842) (lf 8855274920576303972398) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859779) (lf 1080981565830021206) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 118756785979406) (lf 3326217) (lf 3326217))) (node (node (lf 11342749859) (lf 1144031961552699397) (lf 11342749859) (lf 11342749859)) (node (lf 127008023044291) (lf 963869282344288308) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 9372081021903331885156) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 103364830920736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 963869282075574300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080977173958426768) (lf 1135039055815114806) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 679987) (lf 1022418281623388198) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 1116988374025961518) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 1035951066443415580) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 8855401037858544992332) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 87970325725196) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888236565) (lf 112156226453509) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980091061) (lf 8855401021365870575662) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 9150666042126304673878) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 990893083023835156) (lf 3326229) (lf 3326229))) (node (node (lf 783718705347707014) (lf 138547525812314) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 9298194940028278063156) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1022408384273760268) (lf 1958059) (lf 1958059)) (node (lf 3260741) (lf 990888686185218086) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 8560136018197622521894) (lf 155653)) (node (lf 1384489) (lf 1026943869403299936) (lf 1384489) (lf 1384489)) (node (lf 1908937) (lf 9372062981116543303732) (lf 1908937) (lf 1908937)) (node (lf 1663147) (lf 15234859020) (lf 1663147) (lf 1663147))) (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1135006070465789980) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 7600977394952135344186) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1044959919260631078) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 98964972421172) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1035953265466703900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043081) (lf 1080976068271882316) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 96766418878476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537051025421) (lf 1080976069681348684) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 1026916379263713326) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777063) (lf 9372081014206750490710) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293463) (lf 9932619796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3473755) (lf 846777889176649784) (lf 1204359)) (node (lf 12416524453) (lf 1135032458745249797) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 1008918473160097846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484301) (lf 15234924564) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 138547525812229) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862660448272) (lf 963872580610506780) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832836757) (lf 9298086856935755857978) (lf 14832836757) (lf 14832836757)) (node (lf 8121131061) (lf 120958896332860) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 1144013269854748677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 6862999539014284247086) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 9150548944137946316878) (lf 16980353229) (lf 16980353229)) (node (lf 139104127525053) (lf 81373390077966) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10738647182) (lf 1080977169192976462) (lf 10738647182) (lf 10738647182)) (node (lf 13624729795) (lf 9150620984139798331438) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227529) (lf 1135039055815114842) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227941) (lf 120956345892886) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3408231) (lf 13288128574) (lf 122887)) (node (lf 11745452171) (lf 1135039056419192944) (lf 11745452171) (lf 11745452171)) (node (lf 5302181903) (lf 1035945568885194806) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 1022413882771505178) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593105863934074886) (lf 136347495137285) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959873587) (lf 1135019264605519900) (lf 3959873587) (lf 3959873587)) (node (lf 5973401671) (lf 8486511182484352008250) (lf 5973401671) (lf 5973401671)) (node (lf 8121147495) (lf 15235481688) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 136348368306230) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399019) (lf 1080959575597170734) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305049) (lf 9298194954321929224270) (lf 15101305049) (lf 15101305049)) (node (lf 3293443) (lf 8560081961807954444302) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 7527109350565335220276) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 9372026976508780085344) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309873) (lf 103364428267546) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 846773498378748044) (lf 95663551791132) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 15101190289) (lf 1135030259721961526) (lf 15101190289) (lf 15101190289)) (node (lf 16175145137) (lf 1044959918857977888) (lf 16175145137) (lf 16175145137))) (node (node (lf 9731956877) (lf 927837189676056622) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 1117010363385823260) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108003719927611542) (lf 9372062984415078187066) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1116994970222804997) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 7896134300734210031662) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280612) (lf 8486511197877514797142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 6936669407425293664276) (lf 3162383) (lf 3162383))) (node (node (lf 15369412773) (lf 125351037190149) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 1008905279020679220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 9372063008604333998182) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 14765260832) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 108862791794726) (lf 155659)) (node (lf 7046766631) (lf 1117015861816655968) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 963872580610506806) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1022418280012775438) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 131403384938639) (lf 113254932594716) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 8412634134196832010298) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 1022425978875985968) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 963869285229969460) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1144039658134208540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 9371954907919625748556) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 120955674804236) (lf 1040507) (lf 1040507))) (node (node (lf 33537050976269) (lf 1135019265209892940) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685025441) (lf 1135002771931217966) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394278) (lf 1117015860944044122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 118757188632596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3318163) (lf 12348538936) (lf 1335443)) (node (lf 15637881001) (lf 1144039658738401380) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 963883575726948406) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 1022407285433204758) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143932939) (lf 3624108037) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879702697) (lf 1080966172666970140) (lf 11879702697) (lf 11879702697)) (node (lf 14832672917) (lf 8486466146488078221370) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 15235514430) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256777027746147745798) (lf 113254932594695) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94300641405253634983526424) (lf 8412526041208705155118) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523620443) (lf 1026933971449757774) (lf 8523620443) (lf 8523620443)) (node (lf 1139548160517701820) (lf 990876589946519566) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10625756950164750401552) (lf 1117005965339246599) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953832472922519257092) (lf 9298239972726016966702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 1144052852273938522) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211559) (lf 118757322850326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3260777) (lf 108864805060676) (lf 1171591)) (node (lf 12685025451) (lf 1135043454465704056) (lf 12685025451) (lf 12685025451)) (node (lf 16040714439) (lf 1144031961552699446) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 1022425977399590938) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 138546786828293) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 1008919572671741980) (lf 12550840499) (lf 12550840499)) (node (lf 5839052823) (lf 9371954898024021098554) (lf 5839052823) (lf 5839052823)) (node (lf 8523800663) (lf 2056412) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 139646432886789) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 7527109347266800336942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709823844512) (lf 9372026966613175435342) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 8560136005003482988558) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1080981567239487574) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8855274923874838855732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855486620552901755048) (lf 9298194966416557129828) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506485) (lf 14765211674) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 1062952877562298508) (lf 1080959575597105180) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16175079629) (lf 1117018059967332406) (lf 16175079629) (lf 16175079629)) (node (lf 958547) (lf 1022408385884373028) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 95666437832750) (lf 10805715085) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 125351037190172) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769369) (lf 8486430127586663841868) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466033208) (lf 82472767504396) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738707987) (lf 1144016568389681157) (lf 50031738707987) (lf 50031738707987)) (node (lf 1423205656064065564) (lf 8855364992568851546158) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 128108474179749) (lf 9371954913417183887446) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 87970862596116) (lf 3293455) (lf 3293455))) (node (node (lf 56628540203047) (lf 131948912263173) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 8412724202890844700724) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 9372081028500401651824) (lf 1941731) (lf 1941731)) (node (lf 3309885) (lf 103365099356196) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 103365904662576) (lf 548883)) (node (lf 3825606697) (lf 1144037459110920199) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1035930175722176566) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 16845488142) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866318) (lf 125351036895260) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134467) (lf 9298077849736501100602) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 16845766704) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 1035926877187244037) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1144040757645852700) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930329) (lf 9298276018015710412876) (lf 136904298930329) (lf 136904298930329)) (node (lf 2089211) (lf 108861046964236) (lf 2089211) (lf 2089211))) (node (node (lf 10805797015) (lf 963883578881130574) (lf 10805797015) (lf 10805797015)) (node (lf 12617973920) (lf 9150593962542034059310) (lf 12617973920) (lf 12617973920)) (node (lf 62129454243941) (lf 1080989262411497562) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490077) (lf 90170020102166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3514795) (lf 120958896029756) (lf 106501)) (node (lf 3959775267) (lf 1117019159478976519) (lf 3959775267) (lf 3959775267)) (node (lf 15906611405) (lf 1035941170838618166) (lf 15906611405) (lf 15906611405)) (node (lf 8523735143) (lf 1022425977131155478) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797105876965343236) (lf 102263641554972) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 927853678659469340) (lf 16174686377) (lf 16174686377)) (node (lf 990910679371776148) (lf 9371909862027747311674) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549861) (lf 15235317828) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 123151745204229) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 9371756733043346669614) (lf 12416622745) (lf 12416622745)) (node (lf 6107619407) (lf 1144027563506221134) (lf 6107619407) (lf 6107619407)) (node (lf 140204511772910) (lf 8560027918612425900046) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10625756950164750401552) (lf 1144027563506122759) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 9372080992216517935150) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 9298185957018279116896) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326247) (lf 87971265249306) (lf 3326247) (lf 3326247)))) (node (node (node (lf 139271) (lf 3539307) (lf 14765572166) (lf 139271)) (node (lf 12684976269) (lf 1144052852273938437) (lf 12684976269) (lf 12684976269)) (node (lf 131405532684431) (lf 131948912263222) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762097385646) (lf 16845586458) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7600842263877932630150) (lf 139646432673799) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 1117005965339246620) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 8855473085556978401338) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 6124958620587021942796) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 927843786745823290) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648923) (lf 8264979110216524578862) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 1008923970718351446) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 9529966606) (lf 3227913) (lf 3227913))) (node (node (lf 10773132748219717271556) (lf 1117010364392734806) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 8265069185507607035956) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 9372026978707803340900) (lf 909421) (lf 909421)) (node (lf 3473719) (lf 7969786161343779700768) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253511) (lf 3424633) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 98959670804508) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079569) (lf 1135033558256894006) (lf 16175079569) (lf 16175079569)) (node (lf 974899) (lf 124809335046180) (lf 974899) (lf 974899))) (node (node (lf 1319057) (lf 1035923578652311557) (lf 1319057) (lf 1319057)) (node (lf 103915996995749) (lf 138546787336220) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900407449987383320) (lf 963882476483821644) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775325369) (lf 84671790792716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627475) (lf 927853678659469317) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 963865983809404974) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 9150621006130030886998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 91269397528596) (lf 3227925) (lf 3227925))) (node (node (lf 96218610196643) (lf 136347495645191) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022399588180606988) (lf 1958115) (lf 1958115)) (node (lf 3178821) (lf 14765293604) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 108863462883376) (lf 1204357)) (node (lf 11879653543) (lf 1080989263820882020) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144016568389681206) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 1022413882368851988) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 113258757996549) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 138546787041308) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564352149) (lf 8265069188806141919290) (lf 14564352149) (lf 14564352149)) (node (lf 9224480056518695862450) (lf 1044959920468590648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1116991672560844852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 1135043453861691420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 8265105228598277226574) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 6124985643284297842702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87971266216078) (lf 1008919575154917454) (lf 87971266216078) (lf 87971266216078)) (node (lf 1597507) (lf 8855464071760653877294) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 1117019159478976602) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244321) (lf 6936804516513626652694) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3457381) (lf 118759872987196) (lf 1155205)) (node (lf 1532075) (lf 1144040758250029158) (lf 1532075) (lf 1532075)) (node (lf 130306960629901) (lf 1144027563506122806) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 15234940950) (lf 8523735087) (lf 8523735087))) (node (node (lf 918813498284261508) (lf 126450682527749) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 1026932871938015260) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854576788) (lf 1116994970223067194) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443547829) (lf 15235334214) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 126450682740741) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 95663551856686) (lf 16711622825) (lf 16711622825)) (node (lf 1576329145255379022) (lf 9298167932724164952142) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 140204511772910) (lf 8560036925811680657422) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1843361) (lf 1008923973201428566) (lf 1843361) (lf 1843361)) (node (lf 15369576645) (lf 1035926877187260468) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 9298194964217533874272) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522863) (lf 96767358402586) (lf 3522863) (lf 3522863)))) (node (node (node (lf 139269) (lf 3441009) (lf 139269) (lf 139269)) (node (lf 12685025421) (lf 837765192095219740) (lf 12685025421) (lf 12685025421)) (node (lf 16174932173) (lf 1026943867054456886) (lf 16174932173) (lf 16174932173)) (node (lf 13577312605488510992432) (lf 124805307678752) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 95666437537838) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 1008923970718318620) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 9150666026733141884986) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 78074720927756) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 12416458905) (lf 12416458905)) (node (lf 1126003273486385306) (lf 9150422825756193669166) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1859747) (lf 1117010363385856086) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 14765113358) (lf 3178765) (lf 3178765))) (node (node (lf 12148056227) (lf 1144031962022789206) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 8265105214304626065460) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 9150666050922397696102) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 10737926176) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 98962086723612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080987069697327248) (lf 1144046255204073526) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 111830139851395718072385586) (lf 1022420480646676518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1135002771930857477) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1080987063388209180) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 9150548943038434689100) (lf 14564384921) (lf 14564384921)) (node (lf 136904835801273) (lf 7231862344203410636812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236557) (lf 112159112249420) (lf 18143888236557) (lf 18143888236557)) (node (lf 2072765) (lf 9150548926545760272430) (lf 2072765) (lf 2072765)) (node (lf 108203214782563847118798918) (lf 9298239994716249522262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 101165002326036) (lf 3162391) (lf 3162391))) (node (node (lf 8486285992611741450374) (lf 139646433181701) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 9371981916323250487348) (lf 1646789) (lf 1646789)) (node (lf 1859787) (lf 1022420478901846028) (lf 1859787) (lf 1859787)) (node (lf 3293509) (lf 96768163708966) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 103365233573926) (lf 548869)) (node (lf 2751782949) (lf 1035951066443415557) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 9372080995515052818484) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 16845471756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 1144013269854748700) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151171) (lf 7896125300132025040954) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 15235072038) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1080989262411497500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 1135019264605634636) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 990893082486964236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 1117004865827602437) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964668462) (lf 1035923578652672046) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 128108608413863) (lf 1026943867054456922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 107762072190996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7969840217733447778360) (lf 1204363)) (node (lf 15637749925) (lf 1135032459349426276) (lf 15637749925) (lf 15637749925)) (node (lf 1495254455082844172) (lf 1035940071326974006) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2072813) (lf 16845537300) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 139647037456389) (lf 13624369291) (lf 13624369291)) (node (lf 1450159) (lf 102260621656092) (lf 1450159) (lf 1450159)) (node (lf 16443449541) (lf 9371873833230728282170) (lf 16443449541) (lf 16443449541)) (node (lf 8389566565) (lf 1044959920737026108) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1144013270325116980) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 7600869301964008489006) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553499295948) (lf 9298122896727891165262) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 82472901722126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10335993998) (lf 1080977169327194190) (lf 10335993998) (lf 10335993998)) (node (lf 8338874188302428700867) (lf 9298194936729743179822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 1144046255204073562) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 10066837526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3424615) (lf 14496235582) (lf 188423)) (node (lf 12550758563) (lf 1144046255204073477) (lf 12550758563) (lf 12550758563)) (node (lf 12322920480632667160590) (lf 1080981565829988406) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 1022418280818081818) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961593105863866925062) (lf 136348368306204) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3691405347) (lf 1144026463994478620) (lf 3691405347) (lf 3691405347)) (node (lf 5973401623) (lf 8855446063959214129210) (lf 5973401623) (lf 5973401623)) (node (lf 8121147479) (lf 16846094424) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 136347495350279) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 1116988373153005614) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890961569) (lf 9371981930616901648462) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 96766553096206) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 1035945568885194757) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 837768492777685044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 9298276029010826690656) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375413) (lf 120956614328346) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 1062952877965000868) (lf 1008901980485435420) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 16174932113) (lf 1144037459110920246) (lf 16174932113) (lf 16174932113)) (node (lf 1085498367919587504) (lf 10738229280) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715087) (lf 963865983540641797) (lf 10805715087) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 1135024762163740700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 9372080998813587701818) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7231790286609372577804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50029725442067) (lf 1116994971095728186) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570860085) (lf 927837186790375470) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598382910851810972958756) (lf 8855446079352376918102) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 990876590349172756) (lf 3211535) (lf 3211535))) (node (node (lf 8412526037914533249156) (lf 125353251864666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1080962874132348980) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 9372081023002843512934) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 127554087092256) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 14765309990) (lf 286731)) (node (lf 3288670245) (lf 1117015861950873696) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 102260621656118) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 1022425976594284558) (lf 7584194637) (lf 7584194637))) (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 792729753094504590) (lf 117653515976732) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1761491) (lf 8486421110491804434490) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 1022435874480783408) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 98964972716084) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1080990361923141660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 9371981929517390020684) (lf 16711885001) (lf 16711885001)) (node (lf 1007707) (lf 9395748876) (lf 1007707) (lf 1007707))) (node (node (lf 10478020867438799962132) (lf 1144026463994478597) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12416589985) (lf 1144009971320176686) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 1135030259721961562) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 14765162516) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3375457) (lf 107764488110136) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1080990361923141637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738501) (lf 113255738097718) (lf 14832738501) (lf 14832738501)) (node (lf 8523751535) (lf 1022408384944848918) (lf 8523751535) (lf 8523751535))) (node (node (lf 42333143965709) (lf 9060139036) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 1116994970222805020) (lf 11879702673) (lf 11879702673)) (node (lf 16443482261) (lf 8855401027962940342330) (lf 16443482261) (lf 16443482261)) (node (lf 16712114405) (lf 1859646) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546404981246148614) (lf 117653515976709) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511308765289750265880) (lf 8855247898978539700270) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510272591) (lf 1080977167783510094) (lf 6510272591) (lf 6510272591)) (node (lf 2089087) (lf 84671925010446) (lf 2089087) (lf 2089087))) (node (node (lf 1297089471455658008) (lf 1135020364117164037) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 11953940559313576148996) (lf 9372026949020989390894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404901) (lf 8486529217773582450784) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 14765178902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3359083) (lf 14765555780) (lf 1237127)) (node (lf 11879669901) (lf 1144050653250650117) (lf 11879669901) (lf 11879669901)) (node (lf 13893165199) (lf 123151745499190) (lf 13893165199) (lf 13893165199)) (node (lf 17114718415) (lf 1044959918455324698) (lf 17114718415) (lf 17114718415))) (node (node (lf 11745222795) (lf 138546786828295) (lf 11745222795) (lf 11745222795)) (node (lf 12148170915) (lf 1026933971449659420) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 8486529196882861523002) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 15571116136) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 139646903238710) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 7600896323561772761134) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 9298276019115222040654) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 103363622961166) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 9371783757939645825076) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 9371981942711529554020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522869) (lf 127553684439066) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877964951692) (lf 1116988373152940060) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15101173905) (lf 1135032458745249846) (lf 15101173905) (lf 15101173905)) (node (lf 958515) (lf 1022413883442593828) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1008901982968873006) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 126450683035676) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 8855365009061525962828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643491687329514818043960) (lf 5903651734897633214476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 50031738707979) (lf 1144016568860000314) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 9150512897748741242926) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 9150611998930776129622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223))) (node (node (lf 88858040197222780681601030) (lf 131950321729626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 8486511179185817124916) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 9372081032898448162936) (lf 2056429) (lf 2056429)) (node (lf 3211583) (lf 11006361636) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 120958090723376) (lf 548899)) (node (lf 7046832169) (lf 1144037459715145824) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1080966172666970166) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 1022401787740766228) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (node (lf 1071953480082833550) (lf 126450682740764) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 9371864826031473524794) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 124806918291512) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 1035926879268028468) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 1117024657037197340) (lf 31339772698647) (lf 31339772698647)) (node (lf 9150593986187843141784) (lf 9372062994310682837068) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056379) (lf 118756651761676) (lf 2056379) (lf 2056379))) (node (node (lf 10805797007) (lf 963883579015348302) (lf 10805797007) (lf 10805797007)) (node (lf 12617908384) (lf 9298167915131978907694) (lf 12617908384) (lf 12617908384)) (node (lf 66527500755045) (lf 1135032458745249882) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522845) (lf 6936723451720333836310) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3375461) (lf 12616974396) (lf 172037)) (node (lf 3959775243) (lf 1135033558256893957) (lf 3959775243) (lf 3959775243)) (node (lf 14832738445) (lf 1080977167783411766) (lf 14832738445) (lf 14832738445)) (node (lf 7449927759) (lf 1022435872735952918) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797112474236461060) (lf 9060433948) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450129) (lf 963882476215304220) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691476) (lf 1008908577555562554) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 1022435875957178438) (lf 2072821) (lf 2072821))) (node (node (lf 963853893275631750) (lf 123154228576310) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 918829986595913774) (lf 16711622837) (lf 16711622837)) (node (lf 8523571287) (lf 8486511193479468286030) (lf 8523571287) (lf 8523571287)) (node (lf 140204511772910) (lf 90169483231246) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1319065) (lf 117653784674309) (lf 1319065) (lf 1319065)) (node (lf 15369543875) (lf 837768490630168628) (lf 15369543875) (lf 15369543875)) (node (lf 136904835915977) (lf 9371972933313251541088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408175) (lf 747682204699901978) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204807) (lf 3285391) (lf 127556637229126) (lf 204807)) (node (lf 12685025445) (lf 1144052852743716988) (lf 12685025445) (lf 12685025445)) (node (lf 1071970524325265550) (lf 136347495645238) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 1022408385615937568) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 139647037456412) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 1135020364117164060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 118211661586583) (lf 9150620990736868098106) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 6493893502061884063756) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780629) (lf 963872583764852794) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 8412553062806469427246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876195) (lf 1026938369496268886) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 107761669537806) (lf 3260681) (lf 3260681))) (node (node (lf 10773348921001831055364) (lf 1135024762163740677) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151171) (lf 9298086853637220974644) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 9298276031209849946212) (lf 893027) (lf 893027)) (node (lf 3522871) (lf 96767761055776) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384583) (lf 3449251) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 837768490630152220) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069697327304) (lf 1144040757645852726) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 1450129) (lf 1035923580733145134) (lf 1450129) (lf 1450129)) (node (lf 103915996995733) (lf 139646433181724) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 8265105227498765598796) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 6493974566855176880140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 927853682350473292) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 8265105211006091182126) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 9298194958719975735382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 990888684977258516) (lf 3277077) (lf 3277077))) (node (node (lf 127005338443943) (lf 138546787336197) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646791) (lf 9371954894725486215220) (lf 1646791) (lf 1646791)) (node (lf 2056431) (lf 1022401787203895308) (lf 2056431) (lf 2056431)) (node (lf 3195205) (lf 127554355527716) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 118759067680816) (lf 1335429)) (node (lf 12416524455) (lf 1117018059967332357) (lf 12416524455) (lf 12416524455)) (node (lf 1495254455082893380) (lf 927853678659469366) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16980484325) (lf 1022420479438716948) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 9060433925) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 139646432886812) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832787605) (lf 8486430117691059191866) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 15235219512) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 1116991671687872519) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 1144050653250650140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 8412679181188222074958) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756220) (lf 666610814337318926) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 87971266216078) (lf 1026933971449659397) (lf 87971266216078) (lf 87971266216078)) (node (lf 4765294659) (lf 9150611976940543574062) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 1135033558256894042) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277089) (lf 101165136543766) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3506533) (lf 14765490236) (lf 1220741)) (node (lf 1400971) (lf 1117024657909678192) (lf 1400971) (lf 1400971)) (node (lf 8707854107422429315212) (lf 117653784674358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 16845553686) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 126452897726492) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1035940071326973980) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1135009369000984634) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 16845946950) (lf 2007221) (lf 2007221))) (node (node (lf 3825410071) (lf 126452763508790) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1008901980485500974) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 9371954909019137376334) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 1008923973335646294) (lf 15100813457) (lf 15100813457)) (node (lf 15369609413) (lf 1080962874132054068) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 9371981940512506298464) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 990893083426488346) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204805) (lf 3457393) (lf 204805) (lf 204805)) (node (lf 15906349233) (lf 918829986595848220) (lf 15906349233) (lf 15906349233)) (node (lf 13893214353) (lf 1035951066443415606) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792662171696) (lf 1022425977802244128) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731789) (lf 95666571755566) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 1026938369496236060) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 9298239979323086733370) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 5682263784414951669772) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1035930177802911802) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 9297996778346138517550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 1135024762163773526) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 127552879132686) (lf 3195149) (lf 3195149))) (node (node (lf 15369281699) (lf 1144031961552699399) (lf 15369281699) (lf 15369281699)) (node (lf 7896134315035445444742) (lf 8855401024664405458996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 9298240003512342544486) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 107762877497376) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3375485) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 1008905279020367900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069697294480) (lf 1135043453861691446) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023669) (lf 1022425978204897318) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1135002772535476270) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 1117015860944044060) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 9298122895628379537484) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933528) (lf 747674508118507532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477275) (lf 1026932874152804428) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 9298122879135705120814) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 9372026971011221946454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 8560136008302017871892) (lf 3211543) (lf 3211543))) (node (node (lf 1035920284480454790) (lf 139646903238746) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 9150666023434607001652) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 124803965501452) (lf 1859755) (lf 1859755)) (node (lf 3342661) (lf 6936804525309719674918) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 120957419634726) (lf 90119)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 918836583665713206) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1022405085873045518) (lf 1941613) (lf 1941613))) (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 102258474139676) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 918836584605384762) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 16845684774) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 918833288956182580) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1117018059967332380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272265) (lf 1144026463994593356) (lf 15101272265) (lf 15101272265)) (node (lf 1121530463204868280) (lf 101164465455116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537319477269) (lf 1117004866700378188) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685090993) (lf 1080959575597465646) (lf 12685090993) (lf 12685090993)) (node (lf 135805189808295) (lf 1035951066443415642) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 8560181044298291658772) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3539291) (lf 103366441533496) (lf 1335435)) (node (lf 12416589993) (lf 1144039658134208517) (lf 12416589993) (lf 12416589993)) (node (lf 14832738507) (lf 1135019264605519926) (lf 14832738507) (lf 14832738507)) (node (lf 1941709) (lf 1022401787874983958) (lf 1941709) (lf 1941709))) (node (node (lf 7453250302387237781643) (lf 95666437472284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 1008908577555300380) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 963872580879171642) (lf 14564237461) (lf 14564237461)) (node (lf 8389566517) (lf 15235252284) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 102263507337270) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 810743596478529582) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305367) (lf 9371909873022863589454) (lf 6510305367) (lf 6510305367)) (node (lf 1139548161054703804) (lf 6125012664882062114830) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 1117005965339246597) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9371981913024715604014) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1135043453861691482) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 107762206408726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3457383) (lf 1802302) (lf 319495)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 13893198023) (lf 1117010363385823286) (lf 13893198023) (lf 13893198023)) (node (lf 17114718439) (lf 1022420479841370138) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 136347495137287) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959840803) (lf 963883575726948380) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 9150593969139103825978) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 1802339) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 138546787041285) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 1135002771930923054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304993) (lf 9150666037728258162766) (lf 15101304993) (lf 15101304993)) (node (lf 3482023) (lf 8560117990604973473806) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 9372063005305799114848) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391797) (lf 10335272986) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 1062946280492531852) (lf 1026916379263352860) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15101173961) (lf 1035953265466703926) (lf 15101173961) (lf 15101173961)) (node (lf 974965) (lf 15235022880) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 963865986695086126) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1144031961552699420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 7896134317226884448332) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 990873291277369356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50029725442059) (lf 1116994970222804999) (lf 50029725442059) (lf 50029725442059)) (node (lf 68723570860061) (lf 8265069182209072152622) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076771388835266596) (lf 9150593984532266614870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 84672327663636) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 125353386082394) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1135006070466101300) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 9298276037806919712880) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 91270471270436) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 127554489745446) (lf 548875)) (node (lf 3825541157) (lf 1135030260326170720) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 1008908577555300406) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 124809334865934) (lf 8389501029) (lf 8389501029))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082866342) (lf 6040240156) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728707) (lf 8855355991966666555450) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 124809335144496) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1026919680013271092) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1117019159478976540) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 9150666036628746534988) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 990899679556829196) (lf 1007675) (lf 1007675))) (node (node (lf 10478020865789331144716) (lf 1144026464464650316) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103366442483872) (lf 8412724199592309817390) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870067985174806694) (lf 1144037459110920282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375389) (lf 127553281785876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3408225) (lf 14765457464) (lf 1597603)) (node (lf 1400875) (lf 1080990363332509798) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 1008919572671742006) (lf 15906480325) (lf 15906480325)) (node (lf 7584211023) (lf 1022413882503069718) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 102258473926661) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686383) (lf 1135009369000722460) (lf 16174686383) (lf 16174686383)) (node (lf 16443285653) (lf 9150548933142830039098) (lf 16443285653) (lf 16443285653)) (node (lf 2040053) (lf 2056254) (lf 2040053) (lf 2040053))) (node (node (lf 10256777044238889312262) (lf 117656670355510) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511308765289616048152) (lf 9150395804158429397038) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620439) (lf 1117005965339344974) (lf 8523620439) (lf 8523620439)) (node (lf 8523735103) (lf 6493974567954688507918) (lf 8523735103) (lf 8523735103))) (node (node (lf 1297089471455658000) (lf 1144027563506122757) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 11953940561512800755716) (lf 9298276001523035996206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 8855464099248444571744) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260711) (lf 127553416003606) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3391851) (lf 127556503011396) (lf 1368199)) (node (lf 12684976293) (lf 1144050653720461432) (lf 12684976293) (lf 12684976293)) (node (lf 16040714383) (lf 125351037190198) (lf 16040714383) (lf 16040714383)) (node (lf 17114718383) (lf 10335576090) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892706443) (lf 139646432673797) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 1035941170838618140) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 9150611983537613340730) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 16846225512) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 139647037456438) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 7896044228741662457902) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 9372062995410194464846) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 120955809021966) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1117010363385823237) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 7896134304032744914996) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150666052579047833768) (lf 9150666049822886068324) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408183) (lf 90170691190816) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1135002771930857500) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 1144039658134208566) (lf 16174915729) (lf 16174915729)) (node (lf 974947) (lf 124805576114212) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 1008901983103090734) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 131948912263196) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 9150512914241415659596) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456473) (lf 6936669403027247153164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404224881745549475850) (lf 1144016568389681159) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1548475) (lf 9298086850338686091310) (lf 1548475) (lf 1548475)) (node (lf 9003074085041039229092) (lf 9371972927815693402198) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 90169885884436) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 136347495645189) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 8855446060660679245876) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1022395190134030348) (lf 1941707) (lf 1941707)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 11811668016) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 1035953265466703877) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1116994970222805046) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 738671709393289236) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 131948911968284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836819) (lf 7896134307331279798330) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 1022425979412856888) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1080962875541815348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 1135039055815114780) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586587) (lf 9372081008709192351820) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 14765096972) (lf 2072701) (lf 2072701))) (node (node (lf 10805764239) (lf 113255738097669) (lf 10805764239) (lf 10805764239)) (node (lf 12349472928) (lf 9371954891426951331886) (lf 12349472928) (lf 12349472928)) (node (lf 57731273498665) (lf 1144039658134208602) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 91269531746326) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3391845) (lf 107764756545596) (lf 303109)) (node (lf 1433771) (lf 1135033558861054054) (lf 1433771) (lf 1433771)) (node (lf 15906480269) (lf 1117005965339246646) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 124809334931478) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758472331) (lf 123154362794012) (lf 13758472331) (lf 13758472331)) (node (lf 1974449) (lf 112156226453532) (lf 1974449) (lf 1974449)) (node (lf 1098997070428668052) (lf 1035930175722438714) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549813) (lf 124809335324742) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 123151745204231) (lf 1253401) (lf 1253401)) (node (lf 136901614280873) (lf 927837185984872494) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523571279) (lf 8855446074954330406990) (lf 8523571279) (lf 8523571279)) (node (lf 17114808566) (lf 6936723447322287325198) (lf 17114808566) (lf 17114808566))) (node (node (lf 1319057) (lf 117656670388310) (lf 1319057) (lf 1319057)) (node (lf 13758963909) (lf 927840484519755828) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915945) (lf 8855473106447699329120) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440943) (lf 91269800181786) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335879) (lf 3375473) (lf 14765719640) (lf 335879)) (node (lf 11879620749) (lf 810743593928343580) (lf 11879620749) (lf 11879620749)) (node (lf 13893214409) (lf 138546787336246) (lf 13893214409) (lf 13893214409)) (node (lf 1657386792662171752) (lf 1022413883174158368) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1144027563506122780) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9298194943326812946490) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 639588117061419020) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 963872583899070522) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450858) (lf 8486340039101441851438) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892579) (lf 1035945568885227606) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 108861181181966) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 1135024762768031830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 9371873829932193398836) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 9372063007504822370404) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 101165807632416) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3473785) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 927840484519739420) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008919579920498832) (lf 1117024657037197366) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 811059) (lf 15235055652) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1080959577006932014) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1026943867054456860) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 8486466156383682871372) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 6936696424625011425292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102264984453258) (lf 963882479369502796) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548469) (lf 8486466139891008454702) (lf 1548469) (lf 1548469)) (node (lf 1892455) (lf 9371981935014948159574) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 96766955749396) (lf 3293461) (lf 3293461))) (node (node (lf 127005338427555) (lf 138547391594586) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 9371972909123995729972) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1022407284762116108) (lf 1958091) (lf 1958091)) (node (lf 3227973) (lf 6936768496512700645414) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 14765391920) (lf 1597573)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 1495237412451287052) (lf 963882476215304246) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 1022425976996937748) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 125353386082309) (lf 10403045515) (lf 10403045515)) (node (lf 1369121227842846736) (lf 918836583665713180) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832836805) (lf 8855364999165921312826) (lf 14832836805) (lf 14832836805)) (node (lf 8389599349) (lf 16845832248) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147925139) (lf 1135006070465789957) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 1144052852273938460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 8486466157483194499150) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 990873291411587086) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10738679958) (lf 1026933973664432206) (lf 10738679958) (lf 10738679958)) (node (lf 13356277955) (lf 9371972905825460846638) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1144040757645852762) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 846759197478977558) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3539301) (lf 127555966140476) (lf 1351813)) (node (lf 11745452195) (lf 1117024658043895920) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1008923970718318646) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1022407285701640218) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 131950321729564) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 1080976068271767580) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 1144016568389943354) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 124809335472216) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 126450682740743) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424494424216) (lf 1026916379263418414) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510288929) (lf 9298185947122674466894) (lf 6510288929) (lf 6510288929)) (node (lf 3195139) (lf 6936768483318561112078) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1026938369496236037) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1135006070465806388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 9150666047623862812768) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211569) (lf 101165404979226) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335877) (lf 3482023) (lf 335877) (lf 335877)) (node (lf 15906250893) (lf 927837185984806940) (lf 15906250893) (lf 15906250893)) (node (lf 15101190345) (lf 1080987063388209206) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662138928) (lf 1022435873407041568) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1035945568885194780) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 9372026955618059157562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 5903624713299868942348) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 1035930177937129530) (lf 14564139161) (lf 14564139161)) (node (lf 1126002723126591642) (lf 9371783754641110941742) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 1144031961552732246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 82473304375316) (lf 3244301) (lf 3244301))) (node (node (lf 12148088997) (lf 123154228576346) (lf 12148088997) (lf 12148088997)) (node (lf 8486430125394151096454) (lf 9150548929844295155764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 9372026979807314968678) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 108862389141536) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 1080962874132037660) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080987069563076752) (lf 1144050653250650166) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2056437) (lf 1022435873809694758) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1135030259721961500) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 9371909871923351961676) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 91268860657676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 1035940071326973957) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 9371909855430677545006) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 9298276023513268551766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 103364025614356) (lf 3227927) (lf 3227927))) (node (node (lf 1035923583082487942) (lf 139646433181703) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 9298239976024551850036) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 1022425976460066828) (lf 2056395) (lf 2056395)) (node (lf 3162439) (lf 101166210285606) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p33059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd844b4870f0582252436881eb06fa15f48b28346a33f1ee43f1519d840a3a0a1afc28106bd466e01d803f0cca17e41335199a2a600ec01f85f9056e099a8cbc63f0b15283e507852b13ed465636c919389fe1bf28c8c645055e19928aac5550d5a16e42b64e879d0e00ec01f91550c02198c133518f89f2136241dc85f1075463628484b68183010c060518b8c6615ea3a9c86d0ea601b23d0c06d0f42074a8c4c83910ea220a8bfc151011945ae0d8916d09e1456e409877b90f21dea8a8c51301193a7e0ad915a90cb2204432867a9d0f45548a8917f0d0e19fc74f87010cc63a1c8464ebda2d61dfa743cec51d261a4434386010bea0134025804f00a238f47098e8705223af426f8273098e23a28c3c8150ee321ec3b8517f88e611bc2928eca83671e6c0d94e9f9d3e11cc23284f922fd1dae3e1882b0ed53a7e37d86630b8a3a7a4dcc53713713a7e287808d0bea012c300804f0522013474f8e931c7a384c743831504e623728c2c0f9025545fe389917f2307460c29385290a56349a8c1d1831a7a14cc6b551838a6a14dc68d517f8e2645fc6c791819a5214e46a9517f8e26457c8becd5f0a5a34ca8afc52f0a623462863cdc922be36323aed0c70eb945ee1f08454a2f3144c8bbc473011945d61c18b5ca2af30648ab8c80977f0b041618bbea2e722443e8c8750fa145c6354886790ea219c33d47c791021f1a40bc86d102d45be3cb876390f21d8a8b6c81722d721b43cd5169a28236ac6a885331b0545068b491411ab945a629a91678a7234c28b2d1330fc5458e1be8c80a2c321ec3ae515f8a6a35a28aec15d22b703c4046515986fe455e1c08b46a2ab17d48a9c2b70cc94546343867f0b86453e20086fca29b03cc046514b8a5635524f3c9e713ca0232501c5350a6e3472500ca01140602323d0c7a10ea11f3e83387ce8eab01b43aa8818a2930e1c332514780960a5a3d1c86d0f4528ae5148a2b01194516074808ca287057c04651418a6e349289fc2bb0572023289ec2a92277191414944bb841a074a259c4b30d0612ea89cc2d305a243da39ac7130db6191c39a50d58e22435289bc0f501194246387816921211f9e3f887e6a26b0a94147513390be211a86cc70f06fe4362898c3db0b11222e44587dd0e631c2c3988673068d44be842887ca1071c54841512d910220ba86ec54f21b944ae1e1857aa2531a1416884b1076200c2841d08306ad1c9e30b8726a24f0ffc046478790f21e1a892c79d22471d540365121844a173a3edc82b0fb5446627a911890a321442f347338c821cca88fc6dd0e651d163a2887ea23b1c54120835aa23709043025119891a137288bc6850d3212d288ac7150482193c889c3570d1a1cea418c4e509692076446881c8e73190439c47498e9220c2888c32305320e3a887c48f092200c2886c71506bd138638a873a89b7138434584daa21718ec38586cd07061cc2884c1eb200d441e3218604a20b106420b8030a2071c2c38c874722031c2c36486330e6115fe2a7857ea1ff155c32483db0dbe163a87ec41121d143ee10f82190add21362ab855b03f51d363a6884d0bcd1c8639090f98bce21f4446884c904b1d24412481f9102207a87bc415082600c287ac845112143ce2ac855b006143c6442880d90be2032290c5210c461caa877c65921db21fc4408858a1d7172442b50e98c4e42ea873c62d21cb1c2c39847df9fb63e0c0c28f0c8f77072c10047b581a209041494747a1a2222a220c54f0fbe1f8c3a287470f6a210c428827d0afe11042f3474b8e961eea871c7b7108b21d442250e1846209e2427c84f0bcd437e1bd908ea1bb0f0c2bf50db8bce208c42f8850a1b30b0c1a350d784620b0c1a750d58a3e1ad439250d3903a4346446887c8f73217c3dc50cf83f2192c0fe50cd809e07e4325909c8eab21543aa50cb873e0f7a2c1c04f0b060a140fd430d807e08640e181e486070c0c342830ca1931dc4863c87b0f31041606e81a882070414081869aa18b0b2c1ab50c38d1a1a6426c50c1807a055c04650bf8b0a0fe485650bd80a20e8c20883dca1771c5411d8604a17319242088604a15b013c85650b7809e087404650b58202048a859c213065142c60068001041e074a857c10102ae048a850c20d001a00040e990a1053d42b60fe802f07c142ae02883f9011942a601d90a782020bf409150a58176189c13250a3871a405a850c7bf0f4321ec3d0509d8432427284fc00d0002074a84ec04f038607f284dc04f043607fa003c00f000e000403683c50e9e1ffe43c87fea1331c4c36a9092a12f119c04650958e9a21f439050938c9e1cd2848c34d0cf2146a847c7110c3a1acc393508d86760cf4046508b88060232844d0890e4221f43a687dd10c60d1c2f1867aa11317542ec867b068e219c43a87e0a0f341e46cc50878ca21152842c88d0fb911ee38582c30d9a0d3c834873088eb11d4042847aa1071a14393508187aa00c283fc71504760dbc1ad507d81a20a4a83dc62506f609a283cc52b1bbd41de38886250d6a0dec393507585960c2a839c5550ad941c619a8306a0df0ff437e47298e221ca2836c1e320d715541de8574a0d3223c833c8810fbd41961608346a0c71c4439350618bce223c427c881109d417e3898738a0bb0b0c1a6505b85a207f22e4c88d1115171e2e3808b0b91) (ReplayFast.packedGroup 6 0x1b54889c64d0e75435e1cf83e0909f213c42150a78b2a1b9a852c73d0e8142468de8524a1130b4c89444418c7a1102832c70921110a9e15391dca0bb15548e94eef804245ea74fc47122f122362049090910300ec852456d8aaa15b243dc6cf225521e6389911288f70dfc23d48758a9e477a439c68b23750d7e38a835e90db061c777486b8e1e4192434c0452309218e2a7918a90bf186c8df485d8c3646ca42ac2271d3d12ee01b84ba90a70df486b484b82ae429a1a5c70f069515862a68560822f00d408b457b8a9e15ea0eac03703a9075e01b81d683a700dc0e943ab80720eaa1d6c039075902ce01980b2815f00cc05740b1806602c205ac033016904b6022812c82570114095412f808a04ba094c0450251046e01a811a817f010c05f40c580860312061c043018507be02381ee83e3011c0f841ed808e07b208ec03502390ebe01c83ae823300d408c48418e1e41721e3c049078d0f2602483c8878b01241e243cb80920f2a2bec54f0af920de44088368eaf22343ab4833911a210200bc855002d1fe642a87f88f5f21543d747a590aa1e923b0c8550ec1200e42a884a8ed321543b447f790aa200a3f8c86d0fed1eb643687ac8eff21b43bf477390da1dca3eac7f10fa91f363f887cc8f2b1fc43ca480f9066203a3c9c8330f25214642f88509073217c42e482b90ea21ca3e4c8750f911ff643a88388fdf1fbc3fe481b8fde206a403c7ef100d1fae41587ea8f8720ac3e147b190561ec23d3c82b0f4d1cfe43d873e8feb21ec3fa478990f61e2239ec8790e7920a643c88288f5321e43d4467b90d619ea3acc8690cf51d5e431867a8bcf214c2f3406d8eb201b23a8c75700d91d3e3a8806c8e831d3c03640178e82005a3a1c743002d1cfe39f8016868f1c3c1a3434f8e1e0d3a1a4c70f06910d36387834c8e331c2438c471f8e121c7a28dc70d0a35158e2a685628acb15342b245678a9a159a223c051088d46662ac91989d0f1c4474351ed846e44f239cc7130e711c9e38887268e671c4c399511f8e26447a3ddc04f0f75160e10d8582a19b086486650cf809e433a87dc55521f5432e02890ca8f6b19443da45218e221482862c715218942be01e90aea17f087c85f50b5807a42d2854c1572151424e389909283f3013c0fc41fb809e07ea0fec04f03f90806027820087c301441f043df80a20f7a1eec05107b90f8e02883e28e6f1c4c39b473b8e261cea0ffc04f03fd416e027905a817700ec05d41cd8ab607321d2c5590749048e01e812281a7012c069458f8aae163a09ac04d026915be2aa856e8ae715542b9458d8aae16322c5c5570b1516262ab858883cb00fc0f243bf80820efa1abc71506ad0d6638a835886b71c541ad435d8e2a0d722b8c5550ae115d62aa85748e571c4439547258e221c928edc70923b5475e38491d6a2ab18548aa51a58c364692426c04f10991cf639e80168143028430251eb893e407a8f4c1eb0b32403a8f3d021203a1b9480851e58bfa091c122869b23c7124c24a8030a3c317f42fd80a721e5477e319857ca3bb08dc07480ef052242741334447888e0e8c1ef51db8e1a1c3c65e51d98d5a16e437e51d78e1a1c2c6d551318db2190c2ab85b12261475602884daa3a7156c2fe81e504cd4746357850f0e01473e7a98273201141be83785310a5e3492837cd3b0a7235a22b6c6ad20de15b28c6d1b1231947367dd817b1e05472e36c84dd0d061c028e2c6d90d5e13e438051c38c7618cc5d2517b805210648bd51bd887246e624684b6a36314c42958d30a31b34ec29b8d8c8e0f1abc8c647058e0a19f4383519987ee0ff41d251518a2245428cbc179030a3bc2896c6af229d01be8d2806e8fbb1c243ee509582d227f2037c03d007e468c03748db87020df44a648478a9e18dc36891c480df3a1c8cc91b9008245548e091b100de235c4878905124a183c3528231108d01be7439199238201ba423c381237901be8d891b90e1201048aa806f11e2256c51482b723360e0431d90d10b22419450c87e30a9e1b2442f88470afa07ac49c406f8d4e46c48dc803b00de007401f807d0c1e236c0fc9197212a237c47f88f5056e099c1bf8633045e222a84ad1b9212a0df41c1896ca12b01bc03e801d03f2465c8dc803b007e470a46dd09511b521fe2a0912d10fd42568d891b9212a249c1c0894ca12b183c35391b1237200ec01f90950c760adc133822f111646e449351c983760e5a8e3c5910cc9470e84a82b704ce08bc31d860f0d4e222c8e151c583d615f28e1d10312b9470601d803f06c246fe15b826ca37b18ec445c709111546b601e8041235946ee34184cd0e0142560209155212a28a28dcc03f007646ca871d0e304f146de35291b58c1e1c6e384871aa32f155c8cb51b3856e08ec13351b18daa1cca8d7cfeb1efe0b7c81351ad8a1212ca38ec7090e3941961189064a32f16c436b91968497092c30251ab9ed63be40bf8fb2a1a316c47d8c63f0cc9222e38d90d11115204642f88109def3bbc77b817f1f613bbe0bc81851ddd425630786a70e1225b447f823105820d1c3eed0950fb946a616a869aa34f1c3c118837d068d46668cc91a5807600fc154823704cd466647e803d007e466449091a3866a46861bb8302a33346642d88a370c6e16440209155144a153401d803f056e099c136822f0476)) (q (ReplayFast.packedGroup 6 0x2cbc1b0836906ce2c8c5a98b550d7a078c38c869f16b6142419a86b126cb1a341824b2f8c161c7a595d3651125236630588d906c21c7a46ccb270c161c64942869d26da2ca459788d911ae2cac310823b26de09942ba856f04d608a415a83bd077602ec893908d01324744346835ca6df1424938868d0d320b4c38086fd242615ac25b536b83c618841324b278c162c9c9b58b830e3e1c641b0869f165e2d6c9b6c2cb24c14ba697488908ac316842b04b2f8d3e1a9c597536b964e182c38c869f14d94da62e490e4964f2c9c305852b14c62d445c1c3670e3d2c9e3058b830e321a9c2958b26a6cf164c2b05365907219625c1c60b0e3e182c1b087190d4a0b2c3578335060a14ac0f18b82a6c714ac53153618d9a29629afc60b0e314d7635383650e354d6e30586a70e314d662958b50a6af14bc9735355877a12e2949c6212525431638a90c4a6a743ac32b5351a0f236da96ac84703d621243ea83208deb1714037808c821711d423f80e908a90426084810b0dea1bbc34d50bd87c20f7485e92d48df3054437c86f3269f04d49a6c10b02121a6a98fc4110ca24c7a403c3c50edb201c3b6534b847e4d260fb93478c960a3a9a2c0f9023510ee21d842b0c091dde3ed8776a68715e40f753418c4215ba99fc151267b087419f47b38af207bc1e588070f654cee3bd8128a6730374019804501f21d3c99bc77103a14cd6015802702ed4cce0c280b483a3061408c406981f605e408c40138fea1dc403580690232047400981d107594cc635d8574a65f201c3c2532d810e1452995c0f508fd4ca60408514a64f10d423f532581de11f2991c129002207b2990c67d0d1612d298fc627254d3eae2658faaa63b057428a531ba636149c2968b64a6372dcc2948b62a633022c041847ca5db182c9765317885210dc30244a58456101437d85d089331264252869aa62b11340695313a2661d62988c10d0d354c3e07c8118a61b071c0f2530b85ee048a984c21903f14c1e2688134a60b1bec19f530389fe04d2980c09901754bfe3d4879ea5fb023c06080b125f745843b252f9822e4b5c09552f7814605da398c5c9210a1cc297ac66f0cee4bce8729069a0d20d1a978c09b01de02ea840d1e325ba13640999080a5df08840f252eda1de1c62975d10525a9449e0209126a5d320ac37452e78a562dca972c6bd221e12da6c2c52f0a6a3612971c5d321c94b868c48560a5bf024c0604f6d806a00e401b8f6c9cff3ad473f85791d814b768f184dca1af0fcc86b514b905622426b0cd6f2296358296dc23b06b54b663a3871ea5af1dc43be52d58c921812969c21122454b4634f871c8ec31d843ba52cf8812108a965d12325954b3631d8b90a597206427751e5a3ca0d5a964c6130e3d4b1e15f831ca58b189483152c38d7a1a6a960c625257f0dec83152bd8c921b7c1ed8588a57710142e852b9857e219a95bc36510d54ad61528377072949c61b7926090f30dc4938887920c51fae3f58742a5671b0c43352b18d6e0de483152af8bb20d32956c36706ca29fa955c5d90e354aa611b8292a54f08dc30250c58596479486252a586a61a6a951d1050c09482e35d920aa54313fc94b526f8e6e417c346926ea4831ab4920529f8b22211a94ec6d50e6d4a6e04b8030a5330a941ca52978db21ac2919c6a724654a5636a86b18d620cd4380529383c615ba948d0f5108d4a3e2a786d110cd4a361658358a517091c1ad52898b22162a676c40b081233b2836c6b920d94a1e120924ea50b0da4941c6a70e394a063ab887ca4ff19d44285125a24a06a293ec1eb201149ee34f91faa0e31ac483852798c0609a293bc2c3069149d693a8bff06c6337293ac36906ce2f2a939c21d03fd21e62f485f110f149c633e86850e7649be2fc8356a4db123425a526b810211fa934c2cb060d499e0f192658c4215d2931c6510c09498611d8356a4bf0b2c34d525d911e496e3a28718a4b3183c92bc6a50e31495611d924ea4a70914123910ea4a3076c13252418dae4902927c36d218947de2d791f6a49b16bc37e524b866a1bfa924c02705a949062d790fb8b1216342f4864b21f649040fc524789ca1b9a922c7470e35490e3258588a483070c2b7523f873e0f7291ec21f0ba148ee28885b50df948e624684b0818f090c0638292a46f087c0fc523582060bc4091523386d21c6a918c3ab0fde01b2392c61d0d661c92917c83310dd48b619a87048adb16fc2b643b98c3e0ee4839522ba26621ea914c3610e35489e1208296a44b0c8c18252038c3a480a911c74510e148862038720a43f00b41ef521d82be145290dc22b0b95486635085950dd1485e1498295047e07f290ac7c30ea1484e0ab8122a42309041ab51f78c3e47da907c555077a12dc906c1030245482e0f18304a4131cfc3b252078ef61d02902c6b920e5480e3599072a30b1b6404385050e0a461438052018a3a0ef424684f50d7212c28ffc6d50e750ab615682ab011947f6327905ea3f7184c38c51f98c3e1ae48fbc3bd20e547d636e9092a3e308c48f851f386e2423a8f8c3670e3647be897834aa3bf188c83151dd8c9a447a8e9c6230a461c928dfc591078215ea390c70904620d9c39051bd834e0e5a8ddc2290b9546ce15a82b10119462e3099102a30b1ab42e5517b89ce1b9a8bcc231069d44ae11485cea253) (ReplayFast.packedGroup 6 0x3d64372891d27660b7c0918f22928b072c16a4911808e3cf47088e1300923d5c3bc8587095e4d3444c44af80923d5c0238f3d0ef216147ae85870012384c70886850d5e1ae499f830d1e923cd42578f59093212a47aa89111e45228631090728ef3011c79e80491eae384c708877903fa00ac0e588a109aa42b409a48a180923d5c0238f3d0ef207f401588991eb2427479a80090d5e1ae499f8f49095e3d741fc85cc895f1ae43578a210dca3d5448e84af05be3c8a44cc153260d1de60238f3d213a3cd40248f570116021c3bc8f5909a20f8401681348ef3011c79e821d1e92087c7ae8087001213943728705123a0b7c791805581fe048a004c0471e7a01247ab81251c26384435e87790012134426a8f59057a072c165805503fa080410f821d23ea3d747a486e5128a259c5288a330d9a0dfc1909173220101560248f570012011c79e84d11eb21de42c283db0e6a3d7402a821d1e921b944d58a510a6e27ca02ac0491eae002435e805509a245ac79888991e9206dc4504055808e3cf47088e1300923d5c35e800909aa072c2688087029e07f48b58f308013011c79e80491eae0024796815102a642b47a48f590b0a1b947ae400985ae002402a8f2d024213cc79188150ee2046a796d3bd0d7a011c79e80491eae384c7088f2c89e7015402c814f02a63cc47ac853f09e51de69de86bd05ae011c79e80491eae002402a8e131c221b8c9e08f2302361de440d93c3217e3cb40a881530e094f0e0248f5700aa016425e84d109de3d629e0c0ff029a04d49dfc6bd09aa0bc48e253bda77a01247ab83f707e6022435e84b7091a124409a53bd81121af40248f571c26384407f93bf1e920bc49de53bf80923d5c1fb808b0112021435e88a0a76b0b7c79a4a218dca157c51047f98ff22062488c2df0abe2442796c135005a4d342c383e09133011c79e814f00923d5c7098e1109aa072c0fe8193276a0f4c796933f036e0e2417890b71e9a3c8c0c088989143011c79e80491eae384c70888a103fa00ac0e593bd89aa04d2450cf59008e3cf40248f57009a384c70885850b0e4ed47ae934d0dca04d445083d30119135626a84d70d3545ae0248f571c22384c26b84d50d3612f47ac853f008e3cf4004805300aa16149da8f5d22d61b947a4933f05ae0bb41788f4d1e4606c40c387990ee2045a8b5c05300aa01648b553bb902e1e6c0d850ad8112021c85653b9843a07f29dbc0ff029a04d29dac5850b0e1bf29d9c14d02a23c8c16f8f48a3a71ad48e94ff784ee3fda9d8c21b0452163287dc68d0d0a41cc1cf90faa75f0b441228356a75b055409152378b1e48dc2c453ab8aea089483953a98c4e09aa9d3c159216915863508560a74b03cc07a8394a44b013402581a4862f0c5c535922514c21ce4538937b8a6a298a9b1d08d011a17143825225a6c6299418b8a6b244a118452f5225a6f6489453853a38d9a43929b1d37b26c629c29d0c6df21894e7e2ab86df25854dfe25b843909691e363b4878ca6f71b7418b8a6b09c3190427052c3891a4b0a869c63914bd21ee2a7887a90f3434c28d47298c9a138218bc31714e21ca439a8a688e534dfc530937b14da18ac43c872914dd4e7636284e727371c6491186e6a6f7298c9bf937b14c14e162bd86e70782139426c537f862e29c4915c6dd0e6d21e618b887894cf4e1432b47298c160c5c53887290e6a417c9378a690c9a0d842a7859914be299c38d5193906621f2533d22b1109295e44288390cad21de27284dc862f298c83b8a6f0c161ca438c887726c62994442888310fa44cc2e4853514c2295c240868b14ce29a43649101062e16442cc919314d9299e316907714de14d45308a67110a20e430592bd0b22195a52bd36314ca299c316907714de21f429a8a61110620ac442913310ee182c385872909ea4e5c534854f0d924dfc28e8a5d081229643a6822f249e295c9cd86d914da166419286e8a7371b2426c83c110c616442cc86fd14d94e5e1ed86df09b14dfe0dd854a83671d4c0d953618c4209a2533d22514bd21de9b086830cfa4d8c532907714de1abc35c8a6d14ce168443b922514be298c29a8a6109ea13641e083db26fd21de3058729108644cc41b874510ee4e5c38d43178e161ca42a7887510ce0c5c52c53998b421b9a9cbc7290d5e1af435c8a6d14ae299c2d086e905b6158a9cac6b520c54e4e291872a90f321e453850b98aae42e29c8c7e7112e4392835c6b920d54e3e373938da45e15ea9c5c37b26d94e2687285df068d4e1e37493859056216a9c1c6df0b114e06320911ea6ff218c534537d90a21d629bdc5350a6629c48948a5ea6ef0afc3ab53718c4a4352394c69d26e229949bb8a670d4a1aa45378a570a3e1ca29bbd37714de18749b890d514c94dde9bb8a62a6f316bc3815377a6e2299434f8a6d0a121a9c52b8335238a4a54530853514e14dd61d3841ca6e34dc4537936314e21a7c53686a714ae0cd48e28a61225214b452f5371a6c629c49b8929d14d94dc63518a5706f24dc29b9c80f10c14dc6350908f14cd1ca61bc8728a6df164414c8658a2ab0ef48aa53538c5a1b042d09352a6db1ad43945353a6a6439292bc26504d60ad405d52258a6e298a836c62720d92366305925711b12d561d883a4964f224c448883b1056158c37481cf2449236646c8b270c16))) (q (q (ReplayFast.packedGroup 6 0x525aa2ac225290d50760ae941ca82f1054a2a52e5823e4b92a05c22328154c161159304a80b0ffca024585843e16129eec549282d41762f5905c8ac318242b053d18bd64f729e2c17b27a121ee31a887aa3ef1ab48fb48758d9221d2434c13910d1218e364886290a71c3c429484b807a212a150c0db05424e4e99387bc94b70c5c52d400980860022933c0e327891aee35d92668c47188c9c9523f87e648fa223c3f5088d3a1e2f68e86a19b070c86650cb87e6432aa52c65101a20a5a9c8c37f27224362830c54f20c24402a51d25d274551de1679476a94349149d15187828a461aa4fc7e711121c72a4ec6d50e65526e2e985d925e5526663c8cdd06fa2eaa8a1c22722851fe609f839d098e0eb43fc84eea92f134c09a54958d7215ca02bc05709d9524e372832ca9231b7c2c6548f811602240fc802b02695236105855f03820752a45c6ad0add0a2e121828b0141522627f84daa90f15ac0f254858bf2180c22a475d8eba0412a41c663265641ac2e8548181de10d4980547f8bd217e4132547d81d2034a845c2292115029605280a30c0951ee35c944ca8f303cc23f4e6b81de39aaa3bc2cd00614c260e19308a8eb03a423b54738c86104430c8604a8e3184c204841ca29b053c8a647cf85860c843e78346a4bf1c5492f546f880e1072a36d0ed0cb951ae91982bf250151a6341868b0e0121ce26d86d910e61362a33c5590aae1a5434484d928cb0fd41ef546384460e2413154618c2e4352994c7630ef603040058128852b0214994428d852a17e4146427b8c6209eaa2fc2cb06da41c2a2ed0f30d5e0e7c34d82d10061516e442883b0acd4d9e3049366a8b30d8c1a454578c164d72a2ac0b7047a029aa29c23108f541be8378dc8a8a305c43c3876ea7af03e49eb530f82724c3aa27d123103213c2a26c6150add0cae19593e902514c460879310a897171c835c61f20d551261f79122a88f07040f65445a62e02eaa21c3f7011939ae21880ba84db03bc735426384c617c4136544185ae0ca2972c0250046006c01592e4825b04b4a1fd32f079150f60ae93faa60b057c98245858b0a07f2a1dc8a103c950e607580baa86f0244058543584560232a19c13d042e04a4a18c32d27d31f6c3c153d782724fa49eb542f8bde1152a16c08f01ae0302a15c5b9285318543325427820e04d2a12c7990361508e04b80e30175508611290aaa83f193482f541d8802152428a541b81322202a0cc01b0046023216ac1c705a90bfe00c802101190bbe17f82ef0d351dde3bb811ca82f1004079847687430e841df541590ca210c2bf5413801602c2a08c1230d5e040aa07c6d90dae0f82a06c049073a48c2a05c2ef03c901a60a08068a813043c0bb540785f642ba04dc09b013a1812a02c56b077d500e13b80bea80309cc05f53d5806a4f521e3c39d0af20f1a9ffc51f26d94ff624684e2a7f700ec075808ca7f31124227860488a70f9c1ce83c507561fd440044518d3e1c6a143c45108a61812140c281050e18129fbc4c702554fd607d82df022d4676104919ca2db06ac8b684ec8ad315a418647518ea21f6c19453f38f6207c29f8c037027e01141f892d2a30f04648c384eca7df0c4c19453ed840a07040eb53eb891a13e435784b6a7d34b5c08c40058fee448c00283c4a11703d484553e7850607ec01380d2a7cb00e41f691229dbb024c05f486d90da3b740be8ee2a57f189434092bea7c717f42aa855b27ba02ec04180ed27c3079413248378ac620dc421533381ba4cca760c53f1d814f7e04f90f2a7bb17f413593cf04d14f6e16e8143022d4f6609c93d781f204a28cec3110651391e723919d1ce94f56891877502314f4e01f803b04d51f6689186e50fb20cba9e8c0dd012202ba9e7c5550ab64bba9e6c0e9012e39ae21a80ba9c8f08441058e6a9c3b38740c3817d1c29387670e81791c8d4f2e010807101754f2617e9306a78f1a0483153c5812e034a9e1c78102554f0642887e306994d4e5868ecca2b718249a94b0d8aaa155c5864f2d8256456c2764b0d9e5a2c349dec5990b422c0a9d9c0d7224501560a68054a64f1d8c05f53078aaa156c48e52afa55e36b42d08db6a55f16542cc8daea52704ec09552158176009409151818d121a5426e51739d9a3b0c3728e9c961b15542ab8b0d0b2a2c128b5c5570ab607f28a7c5e50a3542fe2aa855b044a079282ec079010603bc07a905ca15b10b47acc3fb077d3d26159822b0cc93cd6241928e9d3739d471082df1d353cb62aa85571e4b2c1c58a8593161d384e1fd80ef086211fa528d067069128ce07793269443485414f49f3861a0a3a4d5c0ef08ed259e34486810806453a48ec22303c9244639691832301200e70181851c451de6442887d1072421495786568eab03d423e46f98c5a1b0487245ab8d764a4a2c3c5350a5632a2279cca70a5e32d2004c04500123c92257c75509d901662f485f10525015e3fb88188013384c7088049008e3d5c79e87790b0a161c25780090dfa1bfc26886f88013384470980471e7a01247ab87790b0e12bc9a6800911323d62004c9110aba00240238f3d267e3d247088e1300923d5c3bc8587095e4d342c28f5d0aee016402b86e50b56200c40c93c309e604d2488c009008e3cf499f8f491c22384c0248f570ef2161c257934d0b0a3d741868f351222) (ReplayFast.packedGroup 6 0x8542c880ad01564e0c14f83c10f7a4c9c22251118c564442963c325258d56b6a4d9244ab5721f42ef908521b156a6118937ca707192c9c155a7a93649142ef937ca38f471c37455738c3619929bec7dd068d4da631f957290cb15349be45db8a9e36f22eac8650baa176c9b48718a92718b4a4954f78c8e1b6ca7b50c1844e4302940c54d25024962ad2c3d50749568e4419284ab430e0caa45583854a560aa69c82b29a5567e31294dd854a5372acec22328fe3d22acdc1eb0fc21f4418d559997b614d45f155978ca24a9e38892a6ab2316643638845105615f418886e8835f0344ac841ad835a018c0d755958c161c64ac7c885110644cc415958eab27464c42355918ca24af41ed9087290a10441498403055e4caaac7d501062215f2a92c23f2a4956362cc958b90a645944235589a3220a3410f9216ab0f496c43855738c2a55caa50c62d294155c61189570ab0b42741475583846e4daa8a7c169229e0d3a971c1eb0af92196384886510ce223c44192e2ab0316642bd557f814a05daabec5570b8e3b32abdc099287155e61918396aaef0e0437c557585821b04979c3810c7608c497942d98ac60b6437455738b5a1992ab8c63d080e1d32a8fc40b2a3d55be15b8394aadb03440d1556b9d7a04baab4c5f904d1559e30d8266a5c74b8c38c5565a4ce06821d9d4e707660e92ab1c87d0b9242149c455618b2a21d2aafc61b04d15576319857eaab713cc66551efa3de1c72aacc231069936b62d08daca2231664a8091110cb154fe1b2953eaaaf0b04940935caaab182442853e784364f9aa61c54f2985533e11b94ceaaa740ec81f86e5204d554636e869a85e70bcc34d430b807e00f41854877824a21daaa7c3db0dbe192491b50618c664182aa6c68d0e75552e2d692bc8f3f034414641d385920b1c39e879f03a519ee385867aaa9318ec87255478c5a182c9225369a6d221f2aa2d25915ed4bd63f095448cf74bd433d88670fce55164489388a5eb178c97a5543817a09f2aa0c1a3033e027c069553fa93e21aaa9ec537193554ee04780d7016552f632294bcaa730fe426d499b8a6e266a88dc7130c9e446aa9bcfe31f1a061478b553586aa1812776c18b1dd94dde3639376a54f189495f92a6aa6718742ba5531808200fc2ba552f8dba13627dec5911f7954b642d865caa57070c133552982260ba2959c54f2565005e08b80170ee9549e12b83028eb71cf43ad552583ee5342981c5132605513e1f6944eaa471b5c2c45521880e2142910c6130c7a4882a8fc63d10a1547602780510b1d1ebe0f687af0f0137763158ddcaa37220c38e551988121082a8bc1c303f515f631585990d8615f22eec0dd0cba1774210551581f6045aa80c5990d861ba28d4c54f2a011d0e3d88742805f00b401791a8aa27211442355118a3617941a5550f8c5e195a3e5c80f0f95543604c8176aa174c440bb55098c12541e2d08656aa0b207428d55038a36537e2f08866a9bb08dca6f94dd219a0992a80c6cf10cd4a263dc883904f219640f39288a9ff1e9c3a154fd8b2216aaa63c2cd298d53ee32386db0b15531e11c94c6a9f300fc01d8262a9ef079c2c552b98d8e4ae2a7ac3d9218553ce11d82cb06e60d72a78cb171636166458854ef8c5e19727dcc1eb245d37762cc86589ba3379c6e885951bb93dd62d08de09e033dd47dc817f1e0153b6204851aa9d7026c05d5257a4ae026413554e98dae162a7ded37520e53de62c881cf0add3c167bc8fbd02fe3c12a73c05107b200c286dd0db0a354e369c686e8a9cb164c6f254e39066215aa70c5991b99537e13494230519537613494232551536e02694d98096068aa6bd3ab0b9e41ca917c6c30c5616642be922f0dd1535606881a09047090488645e78812179c42887e71046223235bc6b725811f4e11882c303d60c6c13c87b90fa54d9633e9364a4a308e492854d386461ba2a68c64b051e4dbc2c554cf8c8a0aa430d866504ca53362c881cf2991532e2ef90e4a993183c3528562a98f076c0e6509788da425aa62c61b04760992974d2e90df1438e0f590e32955530e118863727831c3c9e054c184561742595c62d0c121be42d08b2aa97f165442354bd846e186c30254bb8d521684a5152ef8c4e4ea49778268a97317a433e873aa96f1c2c31d8231070221443f18823069e19e428d54b5872a0e4c14c8323270f4e1c32c54b3804e08e492b50838c4a08ec84154b18b42452a41bc6090b2620dca55514b8706528c8a586f8a48b4914872517788e245daa57c60b0d4e1b0437c85a111262244447883b10561d142b186e905b61c6aa56d35d225e4adaa55c593108d52a60dd8394a94f0c8c1c854a3864a1b1c37454158a9e505237ac5c30de94bae2ab92eaa3cb1c548f2520f8d72483a844c699211141863859060a943182ca5154938c165282a41c22929054cde0a09336a81b0f9ca06432b827a0caa002c04900091ece1f587b2a7231b349c847f987d21fe2a00c14b2925161e049940089e7161c27953e38bd64f8a99cc13b26714b5636892d4a5eb176c97a5185811246129d1c62d27454536026914ca8c7089ca3153f582864fd21e3c3ef078d4fde09f93f6a7cf039c9f34f498c363d220e8c14103a14bf606b92fca92f04fc9a2534384164d0a91dc6d724754a661b79298a4331b0c90c548782a6)) (q (ReplayFast.packedGroup 6 0x1ae48fc83bd0b22491c258436b8c864a8a190c69f03b70dfca5041d5a0ee0dfc36382c303b6195437c8891111e1f243e8882b0e8a0c841b587e9064a1a8ca5d94a3063a0c6c37585910b52169c09f81d528ae36cc31086b923f215bc83981cf07760bac07c93d501aa11fa3f4d07706d61fa46c6907706d61fa45f981db17f243646d99583172a514c0b48afe8fd30dac1bf81db0d3e524c1b38ae90d3e076c1bf949306ce0dac16186c70baa29f455c90d920da2bda260c03729fe4fb2190c047008a0c8225dc5ab26de4daa1b5c37f03b62974260837f03b61be4449907717f21b1c1618b05119a232c25d816d02d61fa454190d9161241b4ac18ac314de183420492f32bfa0dac2a885530fd543661bf915a8fd305ac1bf86f9112220ac3e486c705860c9435194bb29461bac58485910b4e1ae4310856f039e0bac29a918689770dfc37c888f20ce224c41d907717f20b0ca298349069e29bc2ec823321b22a0c1b595830fd22c243d186a11656168425d8562a1b30b0c1bf86f9111e419c1a785e328a629bc448882b0fa21954363870f064a1a8ca5192b906364ba42c8848303ce53c45724b318d7a12c425a83b72be52c161bf8bf920ee05a416186f9111e419c4189453069e179458285d9103e224c41c862d0a3614d4240853721b2560c8ad8b30a1b32dbc5be84f5272e2e94869c5990cad2cc67968d3e960b2cc429b8f2d17a913061bf81db14ba076c260837f20ee1be444988390c5a456c6ca906d0b5634142c8860d0cad130683b8b050d460dfc37c88910fa20b0c363832506360c7441594a30b522bcc0eac89110561bac3e4836325e60b9c33d82e903aa1304aee4b05a0ee2f9a52ec69f294120c60b4945883b74364aec836714ba2bec52e90d92bb20d9c34f8bf906fe1b1c16188c1117e4ab45828a6b046e0a9457785d5157e189c132826903b602dc887851d0d7a06ec22c95c9071e224419182fd105620c2582c37f05862bbc2ea8abf20da2c142a6860f21a5297686c918d14ba0b0c363837f0d3e1754aec836506ce29f455c906d15ee153430790d314ca3cb429b8acaa1a70b0c38795a128a6224caf6889094bb0b0c363837f0d3e1754aec836717f20adc30d84610d8e06ecad9839921a60c8c44887d110560c6c37485910cca18fc2358abd03d629728c6d0d9231a57641b38ae8a8ab070ca2a51c78c2654828c6d5d906ca0d9c5fc82b729f256dcace918ca1a74394ad090d2a31b22d4af78a7aa1b3436483b8da3162e05a4a298bab1e5a14dc6a450d9a0ee43648e38aff20ee05a4a298b951e5a46328e3d0d920ee2fe41bf86c705860adc23095b32b6e56b48e3832321ca22443e8831b2c02514c0f581692995471e30d82b708c241dc5fc837f0d8e0b0cadb95ad0646439444887d110560c6c8e396018a6e2dba8e3c6c728a607ac0b48b11161218fc35091c6abdb219c28c95fc906320c437550d9a0ee363483b8bf92bda223c8338af313ee27e40dd90d9056e0d8c1cc8be72b3a57baaf6d07717f21b1cad095eca9972c4415b93688bab47ec2ea851710fa172484294caabff17dc21e55fd8e1e18ec11888509f7b18342048fbd0cad57e635194a2883b18b41bf82c30c1a195c2c89073074e109420e85e52722060c1a755e7912220ac3e887c906fe1b1c16183250d460d8cafc82e906360c7497995e705cd57ee2988ac88ac315849cc83a709ca12c29ccc6a1273157e61bf86c705860c9435183630dd620ac97a55f787fa12e2afac30d26d24272af9c121011957c61d384b8abdf0ccc8bb50d986fe49dc86c8169046257b6ad98b8aabcb186c15b95e504c557ae35a8726abd308dc13255e5a5e209925fcc36117f257641bd95e90a565792af4c36106fe0b0c3638bf925ea20ac3e887c925e60c9435194a305d20b9c18e831b0dd6082caf3c4e703aa57763c188689e5b03441528651255107560e081d497f30dec1b08f2d2bb22fe41bb8bf297f357741b095d91e5a1b1c16192f306f657945fc816302d229bcaf0c1bb29a92fe61bd8f2d06c25764aee95e505860dfc1a487e70a6a225c37c91012bc2123427a939706ee2fe2af2c37717cd57862308d7aabbb0d8436395d91e5a0dec1b0837f2bc218e4872888f20ce49dc1bb95dcabc70abc8e455e186ee2f52aefc2370c8a0aa414755dd97ce05a454155db891a13d426d84dd0cfa1b7c86584b6abb31b1c34f95aa9e5b1a8c79655d78b3221ea3d3c48d09ea4e5a0eac7b10f4e07bc90c81d4abab1bac08988309e5b0d84363837f058619ec97a882b0fa21f2419294a305d21bac18e80f902720fc42608f2caba705a4a7655d187b6138aae7c61b2321573629b846115a9572e29b8ad4ab931be4577853715a1540e0b49502ab8f570c29a95c58a722b22ae1cad90a6e2b1aadcc6650b6645daad6c63b2b7156ae161837f29361c6cad595acab833dfc7b5817d03123d9c9808ee8ab7f17bc2fb8664a9e31b7c325858aa5d31b8c58b94f125d156f60418081067d096636f83d309b1092612482590c0956ee0c18ef8ab7318e45b754cba9960d3aadbc1bb073156d615294a8a627153c9898846ab670abca5455b18f820a7aa29c63b28a556be65c853519594d8612180cd05250b162a982c50ead0ece8f190f7076600c2993c60105251ef611d93608157101ca7786570842) (q (ReplayFast.packedGroup 6 0x188c6e2860f0e1215742a6823b141a282c34c82d122720b4c97780b700620ec46c583a528d6120c6b383d52c651eee57e925517e2188c6e2836918c2189c2ae8a0d141649c4346869722721384874911b1b7e191c5c987bb1b72171c2c981eb200558d604c8030ac6714dc69c56318d9a3182b17c6790cd6177c2e9937cac5b47f45c9837d18c158ae0cf809f034558a635e803f007a0c229d0c6bd05960c2c9d0517da30645f2b13c1cf299158961b3871aa2f71b148bd562390b21d148fd56218c6e15eaab8c70f2ae1587e30792e124b14e163619384ac3b102c31e8720ac370db41c956198a4e35f2b0bd0190abe3fa2b0ad22308a15816b028724ac270f04b08c59510c555864428883226620acab083112431583e61681af19314cee29c8c2ca1674cec3eb90b2a71f16549c7560d8b92442ab05c383248944261c19108ac1332f4b03c1af18ad58160d78c72ac07328c0d78c38ac0333740d78c78984f06bc61355b98c7e186ca7c95b8abfb06bc54d55fba50e0c5aaf9c6cb15c557be1b38afc968b2d141bf8b5aabdb29b48858a98aa3f08c4a8f54a3856e0ddca5155e78d0619f427155dd86fe3182aecc29d0cb957568858c46a8c30e0ca5054358b2621ea7dec67d2225375607a847899b30f5c91b4cd78d9a56aa66ac16329e5334e1b68358999b1b0c30585992735330e305857d23261c6265bc62f0c622dc2655d0eb21c932762cc85931ba9323628486af0e01304e1fb83e097931b643814b57856e557a533c5092529257e35c83bd2756425a4aec40328691c964ae8cd920be193464e8725195614cc65b495d996e1c9429a8caa8f5b0dec39347258e4a48ac66c47258e4a14dc65b47258e4a1eb49158cd912ba57523d6cc9d12be576464e4725a456336439294612ba91c966698c9d0f5a1044646860d196e48ac66c852b0e4a330a3d6cc9d2bce304c9158cd919a61eb466a8a67196d1c9628f872494cf1ad4312959716ae442c1c18893101a20e41bd8623191a456c7de8ccc8f5b32dc9158cd90f5a57724aeccd319ae182c4ae495fa3ba3362392c95d2456336466995e703761c942a58ccd09ca13fc66a86c127321684533495d99ae57b45ab895d0d3e1a9c66a92a1179125769158cd90e16579c4ae895f0e3221f440e81bb196e14dc64e80d10ca21164af081a3191a058c09884090a3619d43a6822f0526117c15655eda456336466b95ed19aa4a845e486a70e3221f42e495eeabdb48ac66c95ed2bdf442c60955ed8d3e4972af4c48d09f21372af3d5e719a618b43188cd923ea2d5aaf3c6292bce2d5c31d911f19b1579e65b91f519b218e464e84612bbb14ac66155d988c25756661852b196d4c8e10d81c904fe07e23d6c4f5091a147c35a86d90e4a471437e84d907ea486a3bfc77f0f5a4c8aae8c08f017d57260aa90b4909f213c42352638482498aadbc62b0af556b618792b2a99353248c49258ab43058c411559d81f24f52acdc40910a1560e406947085670accace557d8aaa55f2a00c2172801161e06d8586aabb0ddcac155318d925572841c3752105502e30b92b0838f071ca054b278d422c9aa35c6a728d55176028945ca6df0cc49b75521854a57a2a84c5ad23f153fe2ca8dd2a9e3550407381a2a9df0b0cacd8b08a9970ddcada54a387320cc4af75459880211da7e0c73720be19f42f4906290430ddc7e045e39042209c43387e70bc60d32220c1eb08814dbe1128302a1230224848536b8e6a355a97cc18525f9177607085dca5d3149c6d552ad8a4e365a951c5271b49491e30e9530a34f0adc1bb918d8d76078c9b5885f047a39aa8c3c5ad0ae102ae31780aaa1b303448435091810211e26cad12f161114861bd852096670df45994d058a52352a5fcc61d25612eae2d08b0a96130b0c8d34b0581f24be252ec231068d233630694ee919718bca8447eb8dbe57422b7c56f1b811fa63e892f48bab08e40fc45a9873e0efa20ec6b9114107563168656835f06bc0ea90770d8e0b0c387841d0fd617542d487e9112622442a686a1226620ac43394bf0902232c37384e509ce14ac6ce8d5d272e46c2465c6c720ee07540d787eb0b5210743f485d5112644cca5f852b1b3a16448d8852f11991fae0d781d520ee1faa3f4c52b1b2915be2958da2883b41dc0ea81af0fd216a4a29863b160a223c8338893107244cc40686210d7215bc52e85ab20da164442388cb02d234146ce841d0b5a368a465caf315862c442d68fbd162d15be35c889110561f440d781d50a7a41dc1bf86c705860c9435194a306361bac2c8820b09ce47e42b795e70a4a073c4658ae4960b06bc0ea907706fe1b1c37c90e52b422eacad691c30a5e16b495e8b7c8fd306bc0ea907717f2560c3f48a5d8a562f9a3f4c62117f208dc1528265039e09a40d781d520ee0dfc36382c3064a1fa47968a5c8fd31a8c29e87c910560bac17386eb02260d8c27284e715ca1ae424690910fd1297644892f521ca0d8c31c8ad4919b4af46ae48cb891a1fa23f5cf2d23611fa63e4882b2baa0baa2ead5a10b5314ac5c543218c26183c55d41afabb20d9c34f81d50a7a0dfc36382c3064217548fd918b10fa14c429785c92b422bb45648ad9035e298a190d5d906ce0754190852b156d0c8619095d906ce07542d385a908b657ea2d4c52b03a9169e2958aee8777) (ReplayFast.packedGroup 6 0x527e20086970d020c1c0ac803f0bfa17ac13481df01de0232a21c5570ab213441f04dd9a9ca3762a17c5550aae2fdc2c98bfaa84318ac3178d44a7bf0b041b282e6a5df39dc74e82df1c454aae04280830b95375e2ab8dd70b42164c6f14dd78aaa155ca708dd683a3002c0e852a78b2a55f2914c701080a46ea904c10727bd481e20285caa28b100423e50f98806446a87acb1d1616165458950e18be217e433250c58d7a0c2c86250a796262c742cc8b18a11f03740a081850351416e7c18f7704ea3c8a6f4c4012289379e7018e23030a399a6edc3ef240d373e31085af2915371e27c86fc9b8b184c34f859914ae47ea6dfc5c30b8a02326dcc67d0d06331a6d8c5e9285d333634f8ccc9b431b0c8534d8b8b261c926bcc6470db654726b3c72721b1351e1b490de9a1f149c2978cbe9a1300fca1043dd87ee2264268802d07b9336e66d852f0a6a362266dcd650a563562669c62103ba52ca663c04d00a2138a4d2c9a5134600c263bd20901812ff61528266975302ec30d809a97270bc49cf4b1580a2510a57ed5bd071d28fe20883b12b4914866d08a3f0a4214a46a391dd0a4e35e251fcde90a56148251ed0cb09b509e631b82788a4310942908b148ccf18ec333452195fa368451e8cdb02d214846878409147e379c1b3861317262ea47968cc697270e0450594b6947f36842048a3d19b60dec84795b51b9e2ea42a68611296d148651f85211bcd28fe6d08a3d19b605a41b38a3f06fe31da51fcda1147a336c29b8d471e5a2ea41188b93069528f657e8bfd0482368451f8a3d06de447490893af02e605d429b80311a8e105c3da865101a2529422a82ab07ae416a663c5371a8d2ff657e8bfd2106379a57ecafd1bd12ff658a8da1198e1a9435385371b9e2ff46a382cb147e28f41b6924f19a64ebc301824724a605cc29a80311af20f541da83a4998f2ea463b910b111e1d148fd9259250a343c6e7906d17f92e4e897871f0e3a1a9c5fe86a51b9e184c8368d0e95fb1cd46ed91fd20be1cdc5d486290c9a1a3435f86dd18ee351c6bc81eb0c6a210c42490670e961f5443a927119b521d61be82c321c22c2418d829906c2529a3ddd10121ea21d2393c3f507c110962128d8a8c6b1b3c31a44e18da253ba212c4251b8a0dec2128dc50d6a188c3938d091b7e183457e84091726371c2708cc702d21eea4a2c5570dbe0f6c32487eb0d36163c9a689449a731064067845497e31534aaa4b9397e22e4c69c4bf1884a37147de92c0972714cc9158d668ad3153430790f9236d10962708cc7084a2fc41b286a705822bf40b4949f0ad220942708cc7069a17642f282310f76146c5c98dc7090647d46b34c6190fa1c7a3eec7dd0699282e33a86690cde19dc83247bb8ad220942708cc70a3614dc33a8d39296e282a212c4251b723422212c7bb15fa10948368db0884b1384663854d0c1e1a942128c611a72359cb0e91f5172536e63dd84e1198e57bc30984e1198e48a438d887d18c2359c8fa91dd0e6a2e4c69c8db90a9e55c2914c4e1198e15a4412866b2ba62bf28cfc7e711121c7a630c533283e34e2212c6a509c2331c38791dd2226359c63086bf09060b0c940441f884a175c20f511b8aae15542e650698c26546244ac2f709711eee6e387bb0c2634243078db120da2fc444a8b932236362a44ac4e1198e0d9416087bb0c1e36c43098d09233e36fc6e392f30d9254246dc47bb89c2331caf787ba9117583443e47bb9b8e138466395dd233e36fc6e384e1198e222c319962f0c7236e469c8c6105861b3433d86a51b62552c3dd488b9b8e225443e85c92c624392333c88b0cce19b48344667a1ca199c445519f9b8e3184316860b09c2331c1bf86cd21ca223c3a2889595fa13845c18cc690630dfc9d1456989c2331c4188dc52bde22545c988311b8a15a46df888709c2331c8db94571b6255745f848958fca13846638b0918c120c64188dc709c2331caee88311b8e15a46df88952c62439a418cafd10621adc5f84831a33e1f942708cc72c5a20c46c5519f89c2331c1618c60a1bf182c38d507b8d9a4e222b4c88709c2331c8cf8d8b0ad236c486f8dc52aba2fc416083650d4e4aac3f284e1198e4bbc1a64569a33e0abc32292a70bde180c8c8840324523714a05938b06f64b0483d842704ca15a44d58449052148a68cf8887107a183ca6786a524514a9e8cf8645110e138466392a71b8a2bf430786a52c49467e5c98d8b09c2331c63087e525de214a13cc37d161207ac8cf8278ac5b1384b168cc6a5df05a457e50dd8c1652b2506c2371419400e35e930903f208741824f3585a2091488646358c6a43723ddcd670a6a362a270c7bb1b6213848f98dc4941b193c89a44e195fa31846c584e11b8e49545f883690d4e1c7443e85c90a6e442c69c8a0b9e5a2e4a270d25517e20afc1b486a70e121eec6d88d8b0e3a2214441913314161ca469c85331ace47d439a8b931b72211c270859123f1282e36e86db1ace3cd46dc47bb86de400c6e387bb1a12184492a8bf1047628345058c611b1649c49d7835b0d1a1a64169817515fa00c49778b93221614d44478d670e8a48cc29b8dc51a721894395910507aa420424f83a4a5df362c8018dc722373cb4b1950038f761386938868d09c21ca423a47bb84760d5c3dd8dc718c21b3457e925517e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1a0ebc06300ce3a02006c0d9001a3842029c44d022d003600694810096454c01d809721e603dc0298eb71c6d014eb20809701aa0a94069400d809600ec04b90f32c822134755825700a6035434b87af078e034c137835f1682045c0eb800d1ced075e07b8eb30aae389c7158e2d1c6637640e0839d26861c9485687aa822f155c2ac9464801b3acc5a0855f012e03541e380d32c82012c01d90f3109a1a242aa85571d3204cc84987270576045c0068e1903ae387a006c0970d120354069909305763acc2af804b007643cc07b884d0aaa155c00682e104b639ec75081d7940615e46c8411784b63872006c06300ca155408b876f0eea1e1c3d293ed03ae39040068a0302e12d06b208eab1d990f1e3d7804b0076025c87980f72c822134755825700a6018c0328eb3007211341e38eb91c723a0c7268e75073a3a640e08e2102f22d0408b876f0eea1cf43d2909e9683388412b8e7505c23a6c1c38ea4878f590412b843f089a2d044268eb30d1217cc2fe86970aae390471f8e4b078e07042bc88050e76443472487250f620aec1c0934296830344b208257012e012c01d90f301ee10fc22686970d1221340d380631d660e9c2f985fd0e76067c88682bb1d322d0470f8e7d1ce23ac40bc8e970f4a1dd408b93f505c239ba74bd3ed05c20b7c737cea1070e3a5a5a0c04b0076025c87980f72c82213412b80531d0a3acc1ce85570af20f1c3928801215a39bc1c0837f168142b675980390aaa155c0e0855f0e7e05b46c84eab880642b23d7d641012e012c01d90f304ae03dc13687ae9d03590c0954e73873a0f123d7d641109a018c03280d51ce63a040e08eb701a609bc75583190f5e04a275bc12500c6019c759843f089a58d475b812b073a590e3c087f7078959060708e90835b01a43b88799035939b610a8217042239b474441d1a2c21dc40e880b08ec303740348761286d53961f591229cdb17f42f58e6d29ca4c1aa1bc17b286d366e2998d9aa9ff08ac8934e99809a53fa74ac049008e39f273cc1471d3138c673c8e311d2958fe54681af1545362e5718d5b188e32bc0b48d8aac7b156c2ac804b012e00c434a8697032e065408852afa55e1092b1bc38b2c6d58ee34485f30e7558e61bf82ba960b04e458256378d2e1a0418393d08543023c1504911857610fc2988910ab3b58744e351bb82725672856c5550aae198c8dd4eb39d6642b476456359d6e132c71b563387020aeab0fc869011e035c3c087690181457e8af89109d6b1a94b0f4e359c6a130c2628e329c6b3ad42658e34a2a701340839152a5f74bec057478d8f1a05c2a21c3f7288558c63448695009a014426f48dd8632237294dc04b253558be13a82a0ac5b0564b14c4010a294abe2aa8557255d53fe07f90f2a7c3012c9f047278aae156439352a78be617f42ab855b032a0a4c10051538ab6156401d9634909b086c141884ca293024406f80aea17f0ddc85f4ba78d2e1a0412a8307279d07b6104831503d924062ca85930a410aee15d8e9d174e3ab418885570ab6240415d91531d9a17cc2fe85550aae452414782af2452171a718c3191c612e9ea7f85570ab64a9c1008ba716914a9e15d86890be617f42f58681051e452437f8665254d55561128264a9ff0aeca7f82b7245153fe15b92a78aae31d42aa8c6f254e31fa914c6890aaa155c34092290dfd451e2ab855b043607f251dca3b009e17cc2fe914714771a5c51d542fac5224929f0c03d0ab6156404f810100614f1e305860f1ba5454e15d86890bd61a042c891910dfe53fa8a4c5570ab6087c0fe51358f2e06a282ece45180a2f341b38a849c8b39141b4836319c9391658f8365156137667168e390af238ca6ebc5f32269362e7208e27062a39125cfc5eb278d24061008e84857741747668b9f20ba17cc2fe85eb1bae0aec6c58b9f064617f434b855705320d5c15b8ddf18f6337c368863706fa1f4a15dcd8b173e454c0af905d0d2e17ac3408dd9044e452419a830b29fe464415d8401120202328a4c22722a6057c19f9149054a2eb28a4c6810bd62e7c831915320ba464415d806f080224048464dd98bd62e7c82e85f30bfa375e2aa855b0cca53fc19d833527c1362e6eb8335285e155434085eb173e418c6ec85fd0d2e155c1ab914906ca362c66851499d4e2e7e82e8ecd2c4a58bc1c3905d22922e7c5d3ce852aaa3ab25cfc5550aae2e9c5d68593173d454e82e86890d021bf48a9962cac5f17cc2fe8387051d454e82e85eb0be6454ab16d4ff1d99398e7318e5ca9ff375c2aa85570a4253fc6ef50ad8aaa15648564e639caa15e4731561dac3a3b32a2dc60f0d4a516c92c56258aae156c9dc4eb19d62157c738561d9d0a15e475d4a3babde208a4a7c94f147607ac4804dd98aaa155c6ec56159d9a3acc2af8e76abdf05cc0ba90f2abbb17f42f5826496672ccc5e6536399022f041b28c1aa26b17f4147505d8be641742fe85570ab608ac0fe9134a0bb552c37d85570aaa0cd419e840324364d8c82e95dd1d59417647f905cabbb15542ab84032436198caaac2711d214d8e2ab855b045607f4742505d920241749b15519880a546270ac18502f63852aa5c22b21f15466114911aa667458499951498be617ac8a455098bfa17ac15b8264a9cb0be413454e1ac2a1ba2a59c6890d021c02a53c3770731) (ReplayFast.packedGroup 6 0x16544e592bd26a124364f685a113c91e8e508890d0f45283e4d4853713e1243622d890c8f8314dc4cf47a394221e8c3dfc4250a5627c23d1c03f00fa01fc83585d114221e8c504852b13d91e8e01f8ff5007a3e3c01d8f1923a628445078a110c5a1b0420d826f0d3e182c514935f25da220c06f820d053e20ac3e087bf0dd21e8c8b090b1016528a634f82e105be5382508d1fd142246946fb898f1c7e293c8e9803f20d628a4350807d00fe17445238a4f14aa38dc01e803f1f1e3fd49af8883105637fc71c4df7a3fa4694523807d142201fc7198df90ba2293c71b8df705ae293c03d807d129a0cfc19290309bef38cc8fe892506f237da71fd1fd142238fc5274e339c6647f48d28a471422293c52a869f1c6e47ec441882b1c7238fe363894c9c73249435e803d00821b9c37484e5064612dc34c942e9c6747f48d28a471422293c52a869f1c6e47ec441882b1c6538de03d8079007e010403e807f0b221684a4a8a2a9c6747f45088a4f2bf22532717c03f00821ae430a85749c43388421e4a11a3fa27f4020803d27d6276c7178527142138c62a691709c5f47f4020803d27d6276c24186af235a1c1c28e851f0d3223444c78a550c2638bc4128887246624941858361259138be8fe95d329da56844b64e2d86de3802715c67d0d1612e2714c699096d389e01e803f23453886208847c9c3f3b8c7b4817b1ec5387606894852949386e4ad8df912d1386634f939c9c1f023c06b92fb2ba1382e27f854a93371a849c7499992ee14d44bd490d9336277c29889989213242429b890c933714ac4cd4e09945614e44cf4e07936e14e44cc4993932614d429989b09327276c29b89929c030a94a7c4dff85be1ba26fec03d008213d42594dfb8c16440a6fcc6b3248d37de11b862527a537ce0748df28b530fcc2d4482382e60b4c4114df387ea113423c4def8066010c9d94dd9a19e4aa40fc4dd79d7a06a224dc49b09521a6a458d5fd16351e963d28aa711620d725a0c2df1ef9280e95e872491631e945538aa51f7a14a455048058da24c4a3d2c67d0f4a1cdc55847a58f4a1abc55647fb878e2a8a3d2c7a508c2019a3d2c6bd14ea1ad455786b915522aaca578a87154a0e0c52d85371e5a2a821e3c53515490d760298ab083af2a842948aa480cf2a84031c5371549014e2958aa4801b38ec3d283c706ba1e94006803b1d660e9c34a86970d022014458840102ba12e4029825704b646cc18280230245014e40287a51162018ca0e806700a6075a033c6890d2a138a031ceb3074e2014340869509721e94458815d06ba0034031806700ca1a5c37184f90e4e280c6eb839d168203dc09182d706ee0c14a4f93cb08360eac3fd87db065e3a2406d8e0a96832d046ebce8b01b638325a0c7a500c6019c75985f30bf60e7422a93dd08360eac3f9877b099604aa501c8b109f21c9c3d280d502ba1004006803b0096508c488841b08fa10fc75d8eb30996114a458c8051d660e9c34a86810961201695f87ab00190d763d2800d257e0d743d7c5470f5710d4292435d8f4a003401d85fd0bd60e241c68265279258f40ebce8f01b6383a02bc03b0ab6156494d400d9c06037c02b87ab23021c9c0068e8b1c5e037c74684c71d660e7406b8e090d1217cc09693e11c8603f41ae81d6825b3acc1d386950d0212da006c00d0f5e04b48a3838d1c52395418c8e5a825b1ebc70180d7001a04b4426838d1c0d04b63d78eab0f564604393800d00c6019c0328eb311620e3472f8e551cc639741ce84c7079204b4402801127e522c63d7800d071a38a23d7c7ab0f5e1a2475586810e06460439391731c6a311a3d7d1470f5e38ec18a8e848f5f451c71847ab80ae380c06f80d701aa10043d2815d0f5e38240258053116211f43d5891100fa00648b58dd701a51eae34486950f5524462f985eb1b7e1992458ceb30f5e380c06f80d71c12014c745839d1c5e019c21f84cb078a114c40080ad0ee23a3c98784a31c351ebe3d280571c06035c3d780531c211ebe1c68eab08021a2434a86810dfe1eae271931c8f4b00347334057801a015c2a485431cc1015e344869509ba380c00687270f4a015c71485471c6d1e9672f85471d7d015e29e80df01ae003403180671d660f1c7038e571cba3aac426839d098e398c02b83c8878f151c764435d8e762442006c0671d66037406c9641001a37bc755884d1c0237e40298dff073a15e41ae8df3078e37d407e87a507924cbc94947a580a6132c6ff43c79d66014c6ff839d27c237c4265943f10d10d7606e800d2c823aac70080d91bde21346fc80531bfe15e41e3804b24120d721e3ceb30aaa155c01f87a514310d7600680dd2c8203646f7884d1bf23aac70080531bfe15e42fe86970aae37d41e38dfb06ba1c941a28dfc8f4b157c6fb43c7878e00f474c800d01ba590406c8def109a37e47558e0100a637fc2bc8eb304aa37dc2af86890be617f434b85550aae37f48868725019a1cecb198b98878f0374006964101b237bc4268df91d5638040298dff0af23acc34485f30bfa1a5c2aa8557078e09546fb855f1bfa4434392873b2c72319a1e3cdf51be205e44268df91d5638042fe86971bf60d741e38dfd0aae0d143928579019e045c6ff43c7909a37e47558e010096155c6fe834511621c94879857902661c9c6ff435f868a)) (q (ReplayFast.packedGroup 6 0x3e1417082df206e0e1c81647318e2e01bc52188f71c0e289430488e70c7600f401f80411eee53e4b0b82e106de19644b4885707021cc247bc71714961c5c0378a4311ce242451288f71655242603787171486239c01f80410c421aec2ba857112421a742c8914b1291241e38b88e72c1a252247bc383129123b616092f280df00ec01f885f0e2e0dec30d88ed00de292a476c717007600fc475885d12d123ae360836111ce1c5c97982c106ee2482473c7170f4641dc47e48e386f653e2470c2db16811aae35592c0914f0d9433347c1807600fc11d836f2751199e1c086668f7f0dbc13147178e2e21f42e487c10f461efc45388ec8f7f1efc3d1852b11d51efe38b887d0b92442c29589308e2f010401e88e10e2e49649af869f11c64fac3e087be91c700fc4c3906b143d238603c807f0f821c5c32a841b08fd229e88589348f831f044708975114d23863e086af0d72238428e84a1130e26044be48e18f8237f4453c99313311f0638b87c1114e1a749af48a78f821c5c30588a70a6a4d7c34f86a513e2381c4f248a792ea00f402091fb0e3e1a7c353836113a2242c470830a8f831f0435c89de8f831f0443e85c911c625d4473910b114e24ba473c7a311ce14d447548e3910a20e438b860b0c5a1af4357890f2a0e246a3e0c8e30f821ae447b888510721c5c305862d0caa27c4486865691ef238c3e086b911ee21f42e4888310561c5c3d1910b11e252ec47c48f78a6a14dc3e086b90d0619f44718885226624bc27a89290f4e13641e089431272584449e47c190fa17243d189750f81238e43e85c90f4600f402093eb0f831f0447589b7114f442c4bd47c190fa17243d1853511ce442c4974717914e1f0448b86a70e2e47ec43e85c90f4623dc88589408f83229c35e87c112ea238a3e0c8a7120e148435e87170e5a00fc0208a090f821644a4a8531143614bc6fb89a2920f229c01e804127d6238e4e5853513d9238634c8706914f392401d803f114e0d8442f48a791c6238431d88a70e2e184c92286c10d961b344978943007a01049f548e38d4a1a9c71c48e1914e1c5c3d188d70d4e186c309803b007e217415b91c111be099c160822f26f9229e30d87170c261e8c01d803f11c20e0446b836526ba0adc43e8267103a421411788a7111a23aa470c7a3007600fc470885d11bd23861c18909124d1c5e3d1803b007e2564726871711c2241c4a8838111c52546717897d0c1e1e8c470803b007e52b4471c85d12a11c5e22d871711c60e04484895291c71e8c4714909807600fc42e47178e2e183c22d807b00f201f403f8e2f08d6267c2988a008e2f116c48486a70e2e497471647178e2e1b045074e4d92b200f401f80411306245c83586271436183c72a8e4d0d821b2c29093eb139539563d188f707062502726c6a70f4623dc31d94ad248a25841b08e4b84764f4a507c61b00de283a4acc9591c930ddc4f346678462199a4f3c03b007e217a4acc03d007e0ddc4a08303066a279a471c8e30a6e23aa4a9c9530a6e2562507c98708b6283a721c69f0d4e246a71cce2f121d38ce30d806e9c5b1e8caa490e511c218e422d88e29c130e0495b4a11807e010430a8571142216444238a309c0300f401f86bd06da41d2508c03f0082461a4f3c6bd007a00ec01f89e7035e0ddc83a885f12c1279e01d803f0a420ddc42f49c1807a46824c5c44325f925de35e924a92ab18b432c47a38f4601ec03c803d008201f403f895527d6262c4bb8df91382279c29a8a1092ef01043d1803d27d628444bb8a110d9a25547048e2d1c020ddc4ad8361121e1a9cad54e098f46381e35789df808200fc93249bb808a46ea4aac9551376277a4fbc6d70b621bf24ddc7a3142200f402093eb235a147c92c8976935305ec0bc8ee88f7f26a43df89ba93bf277c3d18041007a4fac4dd8e39136d277e50889a98a5e14d44ef498b8f46010401e93eb131628424aac7a3008200f49f58a1112aa262e497897b8a6a24c24aac87d210a172450886cd12aa0dfc161897b2711255650880410f4600f49f58e2d12aa14e4796895292f70d84700497793ee14d44eb4975807a010424684f5096d1e8e3d189751c5a28444ac81af126125d650887a30a6e28447168f2d1c651e8e4ba87a314221c2c01e804112ee147c4f88a4b081214dc30989a90a6a274424684f50f4e12dc518867d0d3a153c31984d923f60f04442913310a254c411781e7294925de3d18dfd13a2284429a89f092eb1e8c50889751c0e261a4bac7a3142200fc020807d00fe262c704897d292a38bc2e7897b0a6a14dc4bb87a712e93826396807b00f200fc03e807f20d614746fe84591c1227024c5c7a31422262c703c51d1bfa264e22c872d1326381a4c5ca11130213d44cc8a1093031a8401e80410966147c4bd898b0a6a183c38c89770a6e22142468975226612dc3d3867d1302584c26c4e41864a0afc1734e3f8782079c70e4e398a562842719c953035e24a23e0c6c1007a010434f927b110620ac373917b09ca12dc24687bf8a5626da3d1c7a3234a01e403f847e8f4728443d187bf0b2200fc8358e330f8238e401f906b12191f0650885910036006400e801f0f82168429b89a51c7318648c847c18f822842719c7bf0b2200fc835872d08b6243429a8df71382286c95e8dff8b3228626fbc5910b42) (q (ReplayFast.packedGroup 6 0x23fe0f388d091fb014402684f90db2137a47cc149028e1baa3bfc0e104e21dfcad848f583024f6a3bfc271040e1dfa184c6bd061116ce2d98fb091e300648464743803225720f7c0470e8607ba475c7690fee030400783c491cf050c16f8328875b0e741f383ac91c700cc06b874091c339ac13684b291bf02ec12f809a91b7123436c918e91af1c54165939e91a303443289226917f006432886df07b6163c86c8d3903ee44148f1813309c522e606e94368fa700d40198ede8f8320ac3e886c7064a57e418d859129ed1efe19687a3a7d204ba38bc27504e6401a376cf411e7209c47a746db8db21abc6e34659854a4aa414690cd28fd18967bf81851e11179e014802d02ed174635e83730609173607493148b97189c11e80b704cd15c604f817687c3061c9ed430b80321a3434c8cc72b4a00c203fc03725a501f609f812a80f31f943f388251112146c2eb871e80df18941318269038a079201fc019007d010600c80f5007f422c8a186fe807b18542dc948a80770064026917e803f134444c802d07c100760bf93f480370c4c9ec40198032006c15e86bd06ee0c2a00dc06f0032006c4a683770039006e01e801f00f21a94307806f0f46006c47f88db04624df41b388d08037006c1b0801d80321af4185868d007600fc39d85e90bf209aa00dc03d00f2007c8db887d210a006c441882b00fe0c8c03e87a3003a07e43528b090d8e22fc374401b80361e8c47c8b09128500f601e801f24b201e201ec0190b96249c00d89650d8e1e8c46f806f12da01fc191807d003a07e400f80790d4a153438486bd007a01044428883226620ac43394bf09021c94a7d85910dda139425b407f803200fc4e040798b96006402080790d76256a03dc69f25d901e600c806f0f4601ec03c803d0076007401f804100fa01fc2e686bb14560ddc2b881f912720c0c42f829906fa0c8c19a94c1143653ec31887d31431173600c87a300821aec47845cb9c02006200fc01f0ae315c400c401f803241dc02086bb003e0adc521401f8032007c14c857186ee53e200fd077144a195403e807f0036174483b87a311fa18c40378a550032007403e8e0112d207e44a4823106fa53ec8718a368037389c00cc7c10db641dc3d1803d007e006c39a85cb0ae2179c00c88fd11ea182c00f88f90d863e3c5148ff48ae300fc0208573297215c200cc5cb003a01f43d187c10e6a07ec32c80188b971f0439a85cd00fa01fc46b85ca8cb3412413b900e8bcf1f0439a801b0b9a196400f8a310b26287a00fd29d0f81006600c80790f461efc0698f51003a01f43d187c10e6a07ec00c80790f7e034c36d803d007e3cec7998f2104e20b8416f8f431e960e1c7a3401b8b9a006c45c8a1b0f82164438b85e7253a148200dc5cd20ee290c45c8a1b0c1e007400c801b0f7e007c4d287c100fa01fc39a83df0b9628bc470922b1395238636d86a7007a00fc43d83c310863e1c7f7874505c21c6a45cc8b90b9a260c01f906a91af00fc020807d00fe381c31085cf0ae122e62e6807900fe1efc20d84788f8301bc36d85cd148e1efc4d887c1110620ac83b806f14aa1a9c01e804113fa14cc4ed93eb129a293c19286c71c6e1ba23e0c06f0b9a291c83b8a550db61a9c6a388d08f7f01bc3d1941f11fe1efc4b6823120ee295436d836505821734523860b11a222e49ae47bf80de1734a0f8a4720ee295430586db0d4e1e8c47f86310f7e1f044c7946d23f51efe14c803b007e1efa462c60b10bb0df4a5647d38da21f4a36dc6db00de1cdc49246db8b9a245c3d188d700de249400e807d00fe1b6c36a81fb122a246c2e791e912051cc6241851a8b9b1cc44f3836f0b9a21744f38361118a23843d188f912ca287c58491651421238603787a300f601e403e807f064a1b1c71788f112b60df4a778a190e6a28aa462ce2f127122e643e9085212a0d322e6c55d00de1e8c03e807f1172173447f48bf80de1e8c47f85910b2a53ec47a48b990ba41dc03788b914aa25b430788db295922e62ae807d00fe173630d82b723361cd42e6485d93ce0d8483b87a3007600fc49088d712061cc4721885d120a2c243f38e39111246d2398d0771c651c5e3d1801d00fa07e4a7d4279846209e232cc5e71bfd18d60f586348bcf16842ca8a2e86e31c342f3406f8e621aac1b888eb12360dec31293d3047625940378363118901be47387310d560dc41bd862527a608ec4b283811bf2287c03785210c1217e411794f9053223ac48d863b11da21ac35f86c90fc64a2451843718e6219641b886251c95196639888eb0e2e196414c88e28e2f1b0403788e712c2245c4768363117d19663988df90d8223ac473871706f6196470d890f11da0d8c45c465980fa01bc03f87311bf21b8c2e886c111ce18ec01e86a10c1216845958659270e0e0442d89050ffa23842b148eb8d6e1cc639888e70e2e00fc4a483831fd91cc638b88e7007a0104398829929f20d841b7837712d2248447588ed14961b2c9f589d691ef05fc7dd473191ee239c31d8717007a00fc39889211c020cd44a48969060608c41b093908e6323dc38b806f1486239c3d1801d00fa381c51286090e6208bc118896906de4f4c0fc89490bd2442c4499133107252ac4aa8a370b2253a2398c71700de290c47b8e07144a182401e80410e62241c42b89550abe) (ReplayFast.packedGroup 6 0x61a184c90aca18442b68461000201744f585910c1600cc01c845912f2107c9b981d480bb00041a184c90aca18442b6889d0a12118c382800388be23c2000c34309921594308856d0c3a1184356853d0002016c02e806100be14d44e481bb0e16000c3b48005018213c486b88a089e324b41ba80371fe23d5c84e80d1201607ac47240038a7a000c02d805d00c200d43ce88190f0206c4278812b1ed63f847c880ff26051c2e02d805d00c2017c01b80390b221c2c3a680050f3a06c47ee856b1f9d1d3601b8039209615ac7f8470b8c160dd431986c9078215ec422885b03a9187635684ff0db21bf438085bf0b820cf430e846312f91876a448463007515b61ba86330d9215b44b98613132e14d42b389911016236c36d8845237d15b64cb861f11361ab429a899109fe1b64380856d08da23c2308c99d113e278c29a89bf08c6117c47891c48acb13242b2853713c515961a185390aca14dc4da45658aca14dc44e456589fe1b6495086ad0e021bf42df833d0676023401c8eb3006600d40778ee91c0a040c909434389920dd450e8565139e48ac52689cf20ee29242a7863324022614309861d101220342e48885220227bc40e86130e1210248fd874d0e3e19ac35383430a36246466a89628acb15944d389ef0a6a507c52645658a6627ba264d077099218442b28a49147620f4407861d8ace27ba2b2c4c906ea22ec2b24567806600e49674565a0ee251c2b286a9123e4a8453389d51276294a2b2c5090c2200e401b8567107e1f342b2883510661c142c8884711f6426452991c50eb1159601b803506460cd4489891e89930dd483b861d117626244a388372132294c2358a410b2618242b288351066218c364883f0f9a20ec385854f0992247c950875992762752264c3c1006e00d435482bf0eb20bac264832313aa13fc4394837906e25fe94e8a52906f23ec01b893b13aa4a8448f86a9128e20dc2358a40927714d44fa4913857e0baa479c33d0676284245dc0370072516a30ec98520ee29243078a3b0ffa220c30e891908d6230c4a685208c3b41dc524860f14761ff444191b720ee292492a896306ce230a2b2c0370072164c2b2437593d222ec4798a3506ea187484187248c3b23cc51a83630d6e244a1bac033006a18742ec85d706ea1c940b4818f0f1e2074842851b0cf20d321bac61d0c0e23cc51a83752729187649d866b11e628d40198039145a25fc20484231012207428d95d302c61c94a7989130d52285c30e90d5140a149c2958529138a28e48ee89a0945b23cc51a86230a4628b450b86a906f2244a516c033007228b249dc8f3146a00cc01b8039006a24ec0c78791107620342b392cf142e25fc3118523145b0ef483582611e1d24ee0b1816920fe1c921b9c62104760dcca7981e320da495a479c8f3134224ec51c922b138a14cc4f449a5905645ea49dc9e911e614dc4d0403d807a16e40f089a5141e0cf438248f3806600e449d88f312fe184c51f89e891e723cc22d8a2c948700cc01c8613259d24ee49d88ba947700dc01c86a50acd24ee1b483671226495439248f391e625fc52189e891e719544798a3b0e4923ce01c8eb30e2a24ec98f88f29277291c449841100723acc874864d1472442c49d4a4794961a945238a16949720ec208860b00723acc01b8567142e187c4a988f3217641b43268913147222ec1b4893b0706524a523c6a720da244a521c65514761c943058033007210242118809101a207444291fb0cd61a9c28d8cd5122528ee516860b1486467c51d4a4386ce22ea51dca3b1e5a23ca51fc4090e3e43c42114a3b961224ea488c13d062642ca00cc019122128de00c8de8946300649044a2f803228ea515c0192bdd28a600c8dbe944b006458a495f8032257a50fc0192945286e00c8b3086d700641b543b380320eca50cc01929cd284600c9096941f00648bb4a0980324532500c01928ed27f600c914293e30064a2e49ed8032422a4f3c01924a5279600c92ea93bf006484049db80324b724ebc01923c9274600c91e2855b006415649cb803247824e0c019236526de00c9150936300648ae4855803221524d2c0191d3d268e00c9138933f006489f4999803242224c9c0192209263e00c90f6930f00648874983803243ca4c0c019216d25f600c90aa80630064018408d803202324bdcb4507060e0460b49178d2a57c4759486fabf2245c43749758c1e1a8492c9561220525b6389955092d30064200913692cb04f40944961856e56e20e9c03703a5177630685dc83a303740e8495d859643122b4c7090ad1256e29e917c92b31c34a8f44c1808e1302492c6a51249254e38a926292a31a9c9ef494d8d4e351a4a4c69f198513861be84e091eb03ec47a494387ce39ca2e8c2cb0ba1007e1fb801e92830814a2344938926569249ec493147d24e63168cb6926b1af493449318d7a497a182c6bd06090c1e35e830691fb123447e492f856e0dbca6249298d7a2c9a0e9c2c103a5249e384946a8983070426049258e124a02490c709238d246e353953e922f1a8c9bb49158d464ae2487c6a3296124362019482921700e4a0647b384161eca484c60d28dd08a600c840504524572483c13901f2132c47593c2920b0d9c8f743478e8a419c160935d0bb20d1a445c88b23f5240e00c83bd0922443c87b80b70879)))) (q (q (ReplayFast.packedGroup 6 0xd74288cb3114b60b2c54382ef059a55343238725040249f2177c2cb05de2a1c2898a5b07061444558460783d62522289c2ef0596144c551868d0e6e2ac429a89628a270b2c1778cc305de0b2c2898aad135a2abc34f8b331556182c3038a8711660b34167868d037632dc66a95950e4934e6441935e99ab192c9218a19019a29340d04cb7853233543928cb724853356ac8885b1bb932de0dd8a1907a658ac09882ac935b0b2c1778379135a4ffc55349ad85960bbc65b460785960bbc2898aad16662aac45985910c0e10144d68aaf06f2330c28082ad295126b62728a870d8e1a7c37388710e8a4d7a303c2cb05de2ccc5558513155a47d4558862d150e1b1c45986850c0e2abc305869f135a330e5538cb7a3ea0d724d6c5910d321a340dd94b509ba0bb409889ed2391181e2c88aab155a18b454386c706f22fe48318aa90c0e1a84a5a81bb13592d1609881608a270b2c177833511661a3434286ff0d6210142898aa7168a47441564b45a1322ac41cb81b5036e26843cf853115412cce17782cb0d1a2a1c3998ab10706296c5a28b33154d2da6530852714c50bbe17785118d1a1cda177c51106fe0bbc580837d14e20b2c7968ad70a52258a177c51106fe06ec1bb837d14e22da456286990d2e1a3434982370c4e0a9413282ef071d2da6288837f06fa29c40dd837708361a6434b868d0d260a941c782ef0cb2508c13148a5866a0e4a288ca9d070229642888a97114a2a445a2d5e305da56ca5a0c61b06ee5372599c52b12c5144654e8511117528be3658a8c8a232a741c08a59115a1a343428a2f15320cd438085110a2528be5998a9b153a0e0452c8a8f153a0b2c5178a2308b214dc5454a2f8d3e22b434c868d0a6e47ec29a8a8b110a220c54688bf226620ac5178a9496672a741c08a5906f22294ada8a90914b229454e4b318d1a424a595c2f1215d28be31585992709254e5178952964f263c8744b2382b603cc3a14a67846e299a58ac2c30c56166425f4a678aaa18843024a55a10a1724161837f20f50bce35e82f294a74a448854a4f891a13dc25b4a37809628da526c09f01460a4a525c3f1029214fc25745b58b6a0232524c43101de0fec0aa8e6b2796023401481e11eb110e621c9300948f05248b64a4588361d822c1c0e90096057c3a1456b81ea198c20184788493070c2c1804f07fe15ac124898f0741290607c9292947f1c24aab4a3b8a66329251cc537192d144e2898a35855a4722516c53518a52676328899c944f072c0fe4a2395122b141bf8a9e943b0df454e4a1785820b0c5e04a05811611fa4fdcadb0a6a2ba24f7cb750a6a2e024f5c02b024527a6b0c8da493c751a425b49d58d9a1b243658c42934f0b044d349cf86fa0e0461449c9935e2dfa4e2c527197d05860da8160937f039c04649b5ac5605da4d7c527171926b60298aa681cb48940d2819f01ca02324d3c2bf181d2686027821f011926760689216932f2b1429a8ab493234c4434d924902ed2636318862f0c562da24c4c19507292616231845f011925feacc852b0a5e2f624becaf512f3571456c49738706296a4b1caf5154a0dfc547495d8db257a24adc1772449252e617837f1a79251e36c95390df924ee01c803700663bea496c92d199631941be8b96925b24b45a98383181d24b61c0837f1679248e644891f8a56321a18dc6cd063524665fa8be11227149c5f448e5a306239247dc2ff283205da472d15f12b6363a45dca91114b14ac547489f913e32fa451cc1b057e2f32450c6d91815227e2938cb2913b23c41cb489b8d4e0d9466b487986c623b2431c1b5036e28a225fc6c5108a20ac959857b097e1b9a430c1871df10d66169817306b1158e35087fd1056158c37481cf06460c1241fc3250d8e1baa41ec1f9043a087c37f47cf8e1a436a2bfc7cf099615fa0f8c01503e120de044926a906b0b04718480fabee12d2405c5271b51202627c84f508491f36048818302dd1f2e599837f07062c8a3e2c29f21424e4a2eac2370ba91d6618282cd03f1094607782510137026ca2247578066037c891434786ca0d1a2fbc5ef0bee10ac04d94388e9b0db44ae470b8c42522a32dc313025d18761c8861184420c122c7c12509b9162e36b8323067a0cec18d81e70b1e162c14b828f01ce25f22b6c3f5089a51d21a7c2c302d20d3a2b3c6d70b6a44b22b2c679069113c60b489048993102443c91fa84330864a8b43758a7e40721a1c40308fd0bae0db81b501190b96386959a80c30ed408f803080bf1b54380405d8b7216aa01ec3fb08f1000683b8343000225fc1a1907709920004511803d0eb1000e2318002807b1ab445184ff0db24a848ca91d90e02247c2df85c114820c8c19e88f1128e0afc4518037007200d423189ad142227b44c4890910161f241728361295100061a184c906ea00e4000803d253a289c45286ad00c2170402e89d909fe1b6495087011246187419e89af1296284415f898d00be1f2c484405da53a017417589ae80bb4a7435680610c1616442df88a50c560174231880f11e2218420fc65b05324722175c53313f5018694e854f12961b448ca89d900c214243824061a53a1c2401b803506460cd449186a7057e0bac3e28757090627ea02fc037006a0c8c19a89230d4e0baa02ec45913f6159c4c6403da53a289c452803d1489) (ReplayFast.packedGroup 6 0x234497b4f2b8d9623b2385c1e10e153c7e1ac94f302453b6678f8ed902fe3caa440c02703922202407cfe31e2e05ec7e54415a83e105440791fd24ce4edc81681a2882b203c25184a7253a19548fe93b720be17a4a0e84150345408e20294d70b8d1056074902301a6105421e50238802408a4c5c3350731203ea0f898b101e40b48fe8e9f2ac94206202912a9ffb07aca0a480f9316203c8fe8ffd03453e76250950a901f3e744c58435101d41ee664836317e5203e39b929d0cfa1a2c40781bb26393e764c594231f3a068a839d30103393e764c58f9d23fa3ff6a0f92669f3b03ac98081a4931741cc0a98135004a1cd400f91fd0caa4a747fe8f9d083647e4a0e907b0a3a116423680d3131541ee94e907302a658a283ac36f24dd02c606e80b0a0e747f4816941f20e5262e39a95371dc63d7478c898b20a9076628981d91ec540c61f587569e4b100479246258c4a3f627fed41f23fa195439b867d0d1640b47fe880f20623a7c839d541209703a40d15031a0460682816d29d28393dd68d589a993523dd47b3502381d211e244ac8951515402e77581851ebd3956305860d1585197e72a865ea00f06240c38ee89ffb150c23a4ff987de0fac8254ff59f963e340bf8f169fcf17cc24c8fe69fe3089c5984fef86de0e5276dc0d901ba3b6a7f6d3d71eed3f9e34d84971ec13ec67d883929beb17e42f482671bea0b527e6c1851e053ef60ba82d100613ec612d83969f3b10142e7822528953e6e0bc81871f853e5e31382530c093d967b290209cab038472a4f8782fe06047844f7d8c4e09a27bac1851de53da678c8f8f1fca1d847e64f659ff615e480d4f638c4e08e41334f618bd257fa2eac5d52612099a7a8cfe71ee640247ff8f9705be32da7a5c319062a40aa7a3cfa51f2e0c447ce4f43866a0c127a0c30502453cee96285249e733f8c81e817d1f953cce254849a9e5f01dc039851482231a340884f25906e1452073c40108fd00fe073803e9dcf3c847ea4b3396663f8a38bcf8d1fc605e47e546ed8e2e1bb477390149e433ddc0bc8fba9d1b15344934ccd9d1a3332776c415014d289e84e8a270611263e2f585fb0879144e4c785131d492fe69d7835917f13b9e13b8ff893071a5c34a89829dbf2804183425da75e00c2125c25d04950bce1798e829667465c7b2817b1dcd2cc60af833e8dd71bac5988b331dda3d8270ac36306d2306243fc08b2659198664e86610c1621fc38f4df58bd217e42f982f304cd37c670a8df102f237d224dc49b05ea3b7a78dca7d15fe0d945534f0f96362ab41b28a808e2f1c5c3764ef78436289a135c5eb0bfa09aa2bac6b90aaa129c77b85749df717ac2fe82689def0564081930b09353bd62f792789dcb17a4ab44ee38caa4ef47924ee187fa0efa76fc15924193b5639a864f2b093b4604c94089d7f509c0d14dcd8a9a153c6e64ebd8c5a508275dc6b926813ae67cd902306323ff275bc02b04013ac61be92d49d4b00c44c383a49d4343240344e9f82a6509a74dc14327a9372e3058a571d31327664e8f751b953a6635390de9d2f10148904e91806a00e40198ee49d0750ec9868e829d1f00d401b80331dc13a362c985a118e107460e887988f831f043f049178d02245a666cc6d18ce3334635402f805e0f7a726c0931c99260e0888982805f15640174e8b8b9e171c11295328abf1cd43279216875f04ecab581a8816b0fbc2af83af01693a2604780330ea61d7c0574e838ab61a6a5ddc57917751fc6027821b01190ebe3af87f1075d3a0610b87d89cfb1ddc15646618cc2109273dce931d221a6a4dfc04b137d39d6027808c865703f41954e7383be0cc41814e718442089c18149939326421a32fc65f1e5e035c77a4dad930e12e408885128cc316646d6465f81ba036476a45d38cc2174c32f4cab8c5a07544ea8caa9cdf0ffc1cf85a90b5e0f7a710ce2108fd39868db86a525c10cbe109832e8eef192ca8e432f82861ddc19740a1848602841484e5d80a20fcc0464e5b804a04d272bc1410351395606d80df1da105460a894269c9b03043b191349c973e3c70f8fae9c930124a7247d987e21f62721c27104ea3c6a6dfc2751b7d38e6077847e9c6f28cc7098401096d38ce07e891083db00440f64e2f8c421ab48394e2da3220abc02c4e278a5e25fe2938af4923325fc48c4e1f8a2a12f470dc86925ae4c3a703c3f709a238060a985149bff00e49184dfdac1e34ba6fcc38d04ae0c1230ec3310c390cae189832a9bef157c6b74de986fe0e0459d42f78d7a0bdc34d4dc79ffe081c8084dbf835245bc05f48b191622aba6a3ca25080a490a66ac2831987086c0fc4cb782720c4c00d93e906512fe6945803090db194c30246eb966206244364327864e0c7409f86ea966706040c18ede96633bdc70f49078886241a554cd3519362d9c2708c2e94bf083c1098fe891ef23dc78149ad835e2c6244acacf108e297a288c52b15b10d76165835d155e1444a058aaa8a230b2c2888aad06ba2abc177868d17f24ac455485e922b61cec558451185960d743558aae86bb0b2c1ae8aa7150e144455886cd05de225443e85c921ce4394555863908c22a8244ac9ad05960d7455386990d0a147492c8aa920d60ef444a49ad85962a7c165835d154e1a34459927b155922ce19a8c8c8a270ec4018435d8596)) (q (ReplayFast.packedGroup 6 0x473c13882751e7912968088f991eee32dc80b44999f063c340bf8fc681ab23dc7bb40b5816a001c20281c509f2127c250865501aa1126745852481ab02d40e2848d01aa1b7c29284a121590bce0d78b3c816b195400381c5093e13e425082ed0dbe02d2176c5c70c3e408a073cad715a62a840d78a8a81ab067c32a800709a6071424f80b5872e129498282f905da4cc42f692c2816703a407340a5873a0f9c1e4407f9f9a3dda003c1c50caa0d8427284bd09f21004246849f000e069c86d9479087e4af420d843323f2148c3308ecf209e114c82a84d1099e112c22681a5014a36b2003c1c509f2001c32a8dc50a4a1c8c388847501ce03a4041849f091a12842008a3300fe134c70382f3290a099a03fc0070caa412c073400b8cc23f92003c1c5093e13ec24684a109f21004251865514660d8425e841b23f2148c003847d2632035403f86df089202cc0058eeb1f5e3e9c71e900b016a0bcc7c9400b8caa1004519800a88931b7c7038589292217d450b8fe680ff19541b081c509f213ec24f91f90a46001c85993190866106c24684a10802128c51984e5097a01fc24c84d31c0e04cc850844902ee48ac01381fd051a194c0528e051c4a061484a44998802128c32a8a331bb602ca03fcf6913521982003c41b0802128c32a8a3309ca12f421f92bd1692197c24c89bb0cc2001c268807e9693106c20084a30caa28cc2268b49135206646edce4b00ff402c005c00b00fd26a67b489a91dc5371624f92030a4902ce0598f90937726ec7f24dbf86f61492520ca411b731dec3cb908e9b5b12848508f9c97fb0e2437f44499fbe3cc4221844896931954859843f08911db684793330f31001e5a480071e06406c80c876d1e892d2678c9055209e1db47ae40079d223fe410a8b49000e05047748f851e461db64a1808f0eda0302003c0090ea6001c3a087670ffe03044a18f54969300247c48f130fa63d5c0a08e8893773c647c792f91eb91f4e7c481851e2502ce3e980451df23dac7f28fd51fba04e4434821501be376a03fc13b008a3ddc7819021203221a406e818507de1e0485b807f13760b5c7f4820b061a3fea005c0e10276106c32a8a3300163c647c781851691002e070813b008a1954519842d1d22106c10a8bfd1b5a3ba47c283ef0e9e1d048b0877b0256002c0594dad8276011443481850f0251247884bfd81c204ec32a8a33083610b45fe8b491dd12ff610a80e1027621a44dd877b07de1e5c0828f10969306a43cb87990ef64584a09812a94632cec2958b48942f072c86749f18b8e4aec98c821f21fd06ae06c81aa93371b0c4cd49cb82e63ef24c7c60f1cc1228e50b88a28cb704ec32d48e78c16543a471c04311c51c2e10788e68d2304e49a245ff86ee39ca2fbc5ff0bed17062e0870a8b07012c5184493882e124a055c60d015501062008040895308dc5fe449b8c5637121a8c71513e107160e2835107120bec02a9407033d0d460e2838906a111267ef84531fb90d460e283510caa245c27c848d0b0642cc22480e9089e039c95e841b115e1a440e8d5371dc63c647f28f8f03a2423a1a8c1c507120d440d081a30132041c8584351aa6e0d4224cc43f257a3b8c8468f18887b068ca6d810700610d4632f90471e2e3e347f1901f1eb605046df41c58caa071424684f7072e0d440cb942308524c94227844d2112138a1a8d0d506a2134c0d2435186a210de2548ecb1d92126a1a8c91709ee13ec24681c521aa19540778e131c724c9425c841b086e19fc6dc808d040610f40d284d104c23db41a8443d84a64fe21a8cf8d205e407c7ad9053209a050c06d940c838b071486a865508020d44a3c80e708ea01c4074819d09a603fc26889cb0952126c217c5f50bfe11521a8c401038a1954272836123a6123427c84a706a242cc0658e210c3e0e5c0d381970fd6171c330905886a30714253898f21aa1954217835121b510be0e284a7085e43544c784a9033a134c24d442f8bda17fc21e41c5a1aa19541cb81b7122e13e427b84fb091a436c23f88af244a02341a8844d032e033c9fe87eb0cfa1a1c3468e2b0b8e36b421793f9039207141164351a44a104424681a509a6134409984550bea3d8424c83511be9392e7718e4aa1b7100486450d5a1aa06541cb50d993420a3a86ad0d5087e3d6c817901f208e084c13a829ea1af179c1ef50d589ee19541cb90c9836e11f23b5c65508f90a7e06d80c30ed60a7a862cf171f1a3d6cb0f8faca177405c7cc8313202142de7cc8b051eed42ce0749144a1630dbc0bb50ada1421c441bc8990a157134c0d150a18e2a4a9284fd09f0a6214ac5b2509f971a14a45b8509790d21dec3cb8e56a12b425484b8ad70a562b2284bc5290a622bd26dfc08f1b7d42565808acb0a6e2ba2846d2fd1eb93bf61398efca1171abc37f4f97a60254da348cf970cfe1a42488cf8d205e407c7d690471f963fcc07d82df1221422634486871f2d1a4648b8e1309721a447cb48af8d724d52455c8cf115606bc4574eed92f63bb4671837d18fd3bb64bd8bb09b0b571c5738af50a662b5a6b0cd611b0a4ab46da4ebba1ce43ac4aa4d019a16340429a8cf48be317a42f8828e83c3078475d4e27a90e06721a8c3b109320b4416983511dda00c2288c5111602389c573451193f6389c288502d951e06bc5524297852e) (q (ReplayFast.packedGroup 6 0x6419d8a25071a1bec379850d130223c42c6804b140e0a347b284cf11dd00660ae941d08024a7400f8019204607144cf4019803e0adc0ae80f3283a100400f801903260654355929d00463a449ee843f0c8650ac1d0822d125a14948148f4f1f463c2c80a9041027a50b46808d6104260ea4721422d9c5a26843cf4019803e50747438401253a03cc0ae9225133e28a400c90e12b7e008c71293dc8047116c472401fa83a100494e815d28f2007c1c5802320fe0d649d78175045a01444e0422d8a26071611689bc80470714010802312b5007e811801e845b285429a89e0803f1004079847d28f21044a0e86ab253a057400f81950bce414c11682ff144a304ca0785b721150bfe217816305fe1bbc8fc890485ff4cd4357908b262205dc01082ff044a3812482c92d2ab614444f78d6104623cf43528904845b1e7c8438d6703ea289200fc40101e651e4a0e815d20aa100423e8411244a02340d2904d20a64a74288822d2096422c2db801e845b0e4494e94851b6210bc85c904f0dde4edc09a892d0056080411682610931415620080f308fa507494e819701a21134496955b0a223e948218fc7099605a46a950538be61c9c22a504f8d5e4d3a826c79f210e07d400f504b8dae007a816d34f01c9408e1b78390a017507c20a8d379a6e35942998d889ff31ad496245718ae236327e6cfcd19523f9e29c8c9a9f9b252c66b8539187d3ef628689c09f6b24b481a4faf8c164b627d3cd8f02d2332a7cec92d093138ce8238fad205e407c7198fca9f2708241098ffa9f233b6c06b8f309f130adcab94a6793ce4432053c247014d27ce044808108f916f6533823713e516ee2de85bb01193db629f8fb28def024cb17466388b6190ca148f5887ff0ffc4d0434381ea198c1a146f18dee1bc434d4f6981f65144a8a49998626259241bd36d1ed23db44728f89276e55b40d1899902ea05cc9d788370b9a144a41bc23b24aa2d5c41b90b49f13445c93049bb84762d5a1d0c3a113753dc638a82a524220e3c1318ef51dca299c0e34f6d9e7214427b4ce4b2ab61444863836720793d8666d8dc293df27bc5cb49298b4224a27aed16f25bd27ee4fd8b009e373c6c83d8f1b06ce0da45e34f5786ce15c27aac1af18993d466448d0b035e308a79eccc91b923704631862d08f53ca61b386669e4f33045c7945318b53c8e3628d6a9e3b37046dd8b670b2636ca177c2ef060d266608080991d2205dc4cc92709e2752641b38c1516b20e0c66f4f1189e6227a77ec6af225a3bae34584b09dd30e048bc49bb8b5226ea771d03d1da73f8c0c48f16830f3f8c0c38f8c9c2b58fc5714b21a6c63854769838116413b5e7228bcd06ce3012769ce1517693b3e93a8a7f162e0d945554e9181de4c02745c22101193a060a58e80940b20dcade8a05067d3a26120913c9cc31ac434690708523391454241f783ee0a42689c6630731309e6498c271a2527c655789f1163520d69f1809927a11aa636586cd187d19ee354867a86731c3c41a433786720cda237c46f08d20232726c2390061392e7f1853f20ad390e3b188e29c7b0364726480390063322715c0e928b1389630d91069c4317f434b8a2b2219381e5d9916319c938162e58512935b148455589ad152d02de05b85129beb40b45784df1835e2a3a6edcf811f8a05fc7854dc59b6a33040d78c5a93e357f458f4755856e1d544f84803900637226dfcdc3198a06bc62f4dad9602333654881af154d2ff65fe8ccd04e209d47694ccd9dfa3b5a5fecbfd02fe333413882751e4d333679482731f692ff67218f7104e63c724e7cb61139e32525b3cc631b76294c5ca4b4998c60c945f94a178c8a56224f8c2372b9e191486c41d9a82e07624ddc64308a926a68298f5b0886431247bcda72c1236aa401c1af18c51f4e1618c5e8edb32e45c38b0918a51d5632280c925511c8e6518c3928a62dba224ccc9172a514c6314337866e0232150c2750541074629b8c4c801732e41bf8c52800f001c0e88361070e0e2c76486550aae48a484084e5080228cc25192bf0aaa155c2248803001519861188370807f012c01f45718c16199a227c3131ef50bb630590ef165d092e305946d165d074632a800708021d54995838b05da074438884110495074627d81d08497068c227824a83a30bb433087230caa001c200875501ea1fc487f825b07164cac27c908123f2106c0d181d1020242d41b685708e47128c32a800708024cac216875501ea1fc487f82ed04b60e2c1c3836109ca12f427c908123f2002c32a908108024cac8fc80f50fe21d5421f841b09ca392c80581a3137e113410182210fa63d442298f4b199a413a330c0070716067c176c00702a601340e2c4011381001e00392bf038a001c34482ed0802128c32a8a331d6615542ab868106c21394391876d1d9a380c73683ef11ee19845fe8e6691ef38ec99c8e228edb19542008a330be617eca2185830216115420d90db1c06399c3b68e228e4719540038401038a28cc2aa855706c2139427c84a3089237c4330957c889315542ab86551dc655f2176c655038a001c24f86810bd6155c27c9022816b0b7c7f44007838a127c27c84a1000e101432a80b50dbe0bb422440b5800e101405a815d036e1234663808d044a07146df84f90caa41ac4f8458996ca2dc42958b66899f) (ReplayFast.packedGroup 6 0x36341b48be28c47278435488271aca35a461f8bdb0c462dd21c7c627054a19641328269032a4dfc854838e904f278429a8d8d1b122f8c6268b810c47182c353960a80bb0174aad4379839e41aa065c2c10d46178a02ec987084a032c02e8a3f1ad63e9c6c7848314ba2fd41bc86231a1653b441387e718ca214cacf8b9694bb0d8c16086a30bc6574c8e98d0a8bc71c3c2f14a3f930e359c2124a159aa6361caeb8d2893df120cae949878d56017244ecc3f16ea211c6b1482190c622723f4cbb9165213845f6405d80ba556a2b8c5b92459017602e90c683a719144f7405d80ba31946b5836703a615c42128987104236d435c87e911061f244158a152aba2fd250ac3252bf225442c88a13839e5132410c69f0da60b0c1b3870f0a9a20824c3c69f172e24b411884f11b1d15c602e8c6506ce074c4c3887d210a2c245cb86450ae227be154942a8ae331944c388831ad61b4c161870f1b6a15343528570930f46dc6da91552592342a3f4d2d1084915a616187e9063501762b4805c920b1f740b48c4c8ad315a47968d1b0a6e354a2b4c5351e5a14e4694405d86ce074c354892d0ad2017421281af167a199c309860f1ea241b46e2405d86ce241459e8cd70d4a01745c7490586ce199c97986130c1e0b0c611915518b515a62b4886185821dde1618bb88ad34bccad386a71651074e0e98f2d11c9074e2b48dc919960d9c0e984250d3e370c305871b10fa42144308b968ad3556c0e984250ad2200a381c055096d15a60e984250d3e0d9c2b4458b8b22294a2bfc88f07ff1d141d4c367165d0bfe3538a3e83a7074c17f8f1b0752332c1b38dc887530ea46b48dc11992318c6dd8831112644cc1ff8f2d2aba34eca1a8db287ff3c74a7e8b6687530d9c65483a91e5a3f9a1d4c3670e4a303c4968b5314a653f41d442ff85fe35a46e48cc918c61b4c16192f3172a3cb483742ff83a60bfc1ff8d6b1e5a34f46c743ff83a60bfc1ff8cc518be335c35386a517de55746d743ffaab6074c17f8f2d0b6a0ffc61f456999ae2cc21ffc539185d0bfe49682ff1ad6332c6e18b9718ca36f436982c3046218c452e81eb0fc644cc2bf42ff8d520bfc6628a1517210bfe4f086a9125a3ebc87241d383a615a419a8f1b05fe370c6e08cc518be2fbc19cc6a719ad0bfe19a8f1b0c960bfc6e48cc918c61aa43168bbf06fe4e4497a822f0fa2162a17fc3351e360cf419186d700320bfc6b58ccb18ca228c5fa86d30d4e3a6444187c905d2044c3578339249a36d219cc6af0c960ce424082a51e5a08dc95484b7051e032491f83ff2a450bfe17f85af24823cb491f8e2e85ff18b4354860b066a3c6c17f92451e5a3f322daca5510fa2cba2b4c1d30c961b5c3bb80190ad23c6c152823725521af4482828f01921c0c0da81f50b6915a600c8e430ad2370c6e08cc518be36bc3528cd68ad3006472186d70d5e1c0c2c890c70ad235ac00c86d70d5e1c0c2c88e430e1215a46658c651b6a0b0c369854d0d4a20868db88830ae3219c2418d8e8ad3182c2b486a51982316c52a8c608ad318b4305856794ae437a17fc6a70d4a2faa0e9c56903a60cd478d8e9106760cf449686d70aae1abc17f8eaf0ace40b217fcf1b125a058c17f41d3925a006472181d3218e0ea61b38cc51996303c66086a52941074e00c8e430752058c36b86af0e0616440e943a9925a0ea42b88ccb1b8636d4632860b0d4a0b0c3ee8231172d15c635489e11e4e183c71645699aca35a46b58ca91eae2dd20e9cf6113de556c0e98fa702d215c20e9c2310c6220845098dc91b6a363c30586a50ad2532497687dd081a103c0e948218d960e0441089869d23370c6628b911e562fba721c6d70d5a4de20e9c20d03a534f62998d3c9c5b1a94922401980321ce4805801893f736342998d3a91df32d42998c9a8fa7476c6b28dc1198a362434f83670fa6120c39a8db72352546a00cc01913f5125e505922081971b0479140238d3e120c2644019892e032c00c8e2d06f6008c06580191c8623ba011ce43092e032c14a80191c5a0ddc9d380231f2d390e2928023092d38b615b8401243a0e626b3c1af1663359c626498791da246224bd077092d14567aa8d8e892f27ec28a907f092e00640658f2f052a145443f817502e60d8459893af07260e547698031130e27f429284132331125e24b907f0a29125e28a80cb1e5e28ac00c842510fe3d84863869f21be220c4158b31092e3816b169536892f139429284a1092e128c31290a10d7e1b9c9cc859123f23582598cfb124aa2cc228ac5150196109440183672ab5359e29a8c3e91df58b438b48619612319228ac01901962394200851502a6057cab690c71ec227bc31883970532092a37ac18b10c11bbe23286430c361bbc47786f52ae534067bf8fd902f23f0a533d1cd1fa928563e992f2940f1a349a749e18c5a4b324adc1f5268d24161b0898b1e35032e94e80ca91df267c377c45b279519ce03f8fd4830f061c81e45b79fb23e6c2c6cf7f0893128c81e42ff8752182c17f871f0cda19cc43e85c921ce2e5c8f88cca875311246e443499da212e217fc71f10fa17248428349199633149d18c0e838b3afc0d040cb8a1e032c00c94db1f79032e00c94db038a08b447280cb0a1a23c2116c1a102a2068a0e2c39700330064a0e401f8d32299a00cc15d036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b40dd851d0a9527d68a089039206356429b8d209207240c4f3ca39194d27866ad898f835e30f2481c9030a6e30f433dc6cd0cf5240e1b38c2b1a320dfc3668169120507be0f7805c930f580c6a649378a6a24ce29c8c98922b3ebc87349038c1618b48739245111e19b452848d983c6373a466c69f06ce4b44459c2c30da60d9c43e87ed210a22765848b8c8fd3300c74c85208bc3327c2998cb88acb1b5c459448786ce182c8738667111e1d1446c41ef83de15942f087e9090e15a2430c591083a3342243c7e906ce0b0c36984870d3e21846d287ed25a1218636982c30d3e0d9c86f87ed110a20e4406860b1a6618bc4308d070cae21be2c885a123f2365a430c62f0c1624244658657106f0e9c6cb88278b2210723f6c87d103a220c38484832a051fa6369867b0fd214d429c960e8fd314e465047c18a6632ea33dc2c306ce0dfc33cca55293631822f0c5e10c7335442998daa8bc3178429c8ca28bc306bc2d7c5351b4d15a66528533197d12fe369848302d2178217fc2ff1a9510863058407119a10840568a20890f353c2998da8890b189c48142d990561a8c30485a105b238c217fc5331b4908b60dd86d724761c0423c80e9045907be36b857705fe19c433c8483090e121425f85af11661abc2848c8d0dfa0c8c6d58cbd17ce34c46d189f50b2218e41bf836310f24e44a4d8ebb0ad208d4119820703dd16be0dd8339090619e433584810dae1abc2848c8d0dfa0c8c3e087d30b2216bc29c8d9717d246dc4c78883074e1f24a94870685ff0bfc2b2433986ee229217fc6d30dae1abc28488b30dfa16bc17f83390a6635446518bd51a7e0dfc16183630cf50ce629983390a6a352a19cc60b067214d465243398da60b0c0b48535124a17845fb42ff85fe459c6d542ff8f821f4c17f8be51b4a0ce465c47d386d20d9c5e242ff8da60bfc29c8cbe85ff182c2da8be91b2e153417f47c197a234cc64c8369067115962b284be8e5314cc61a45658a6614d461d44bfa676316202ec05d283e00645658adb0a662ba2207d5d723261142206c2bd0ac50e16a718ddc803341dc02e873900310b1e2b295108033017400c82c7084a0e146b28dc11b121cd46db840d24aa2fba206c54f0e12120c62f89152b450e161638019070a10346dd9255084a16642a78d8d0e1a35a42418bf310de318a206c385058e109402e8019081a1ca43469270861f540418784be881b103492a8986881b25344428883226620ac50a87e90b3257e21c2c73500b90b2692789e712610b1e94e805c80331f0402e82c7199237046c681690032109463182c910a61f8c89992e30e6a36ea164c86117290b1e02e89fb104e09bc16383671e5a2272163c4250fa6182c34f88370e362214441913310560b1c6548cb5181e120c39a87250afa56b4a8042c78c16109434f871b10fa4214441872d0e6a27840b482c71ac630fcac89276858f1c6c43e9085103a120c39895110bca103c20688410fba24dc4998385058e0b2439f87ec93c3354c6c38b15189924162a8848510cd209e4fd84250d3e01744138367198a2d4c482935e904f109434f8827198a2d4c305871b120b22148998735181e4b8c3924827884a1f4c212869f0c161c6c442887d10722074842890513c219e41618169167a544439a8c5d104e252250aca151ac614cc69a49fb8f82006602e80192529249ea7186568fd330fc3f48c2e91df15f4413c2711bb91fa6aeb8c5c8f8301743f48f1b0f82209c430cf2d11dd209e3f4842500ba3c6c3e988370d3e437c441882719522f1c6078cb50906269c94787350e49209e78d805d0fd210943e9869f21be21f440e8883106e21840b4882717b62ee436284830e620b0ca6f482790fa421440e8883134e0d342ef85e5104e1cc439a8d6290c33c6c34f90df110620ac02e8be3189a0c94a8087351b0d1f0621287c110c21f4a3e0ccc917e62e546318b49124e2efc1be87c11611218634f860b21be220c43e87d110562074842886119522f1c5a98c0f0d8a269c19295f91f7220fc2c88725098a53ec0f3831e90c32184482c9e102d224143ee8b750bca1cc24f0cb8116123132482c231161224124c3cbdb17c614cc5e947e980ba3c6c00c87e891df27ec6b4489d91de32a23f4c6af0daa426439a91130dfa1c042c883231552249c3f4889d198a2e4462f84e11b6d1fa63f48bc6924f33245ca8dbb09c2318a44ec94d110a44cc44e853310f6361a41bc7090e1e3322413c82b0d461664afc84bf187d176e8fc8af6871f1a34380405d8a220174841838f00ba176c92a8bf48bb720dc313805d04760e3c15d8d6b0e2a363c63288270da6120c6e48dc30c1634f449390b90bb5178635383690e36249c43e85e12a0920de02e9083106e017400c86a98c3608ec83f82b706de1aa4134483780ba420c02e838f1ad6363c2928d0b1b92120c6e1860d06de49546328bf50da6249c1b48ea28567495449782b706de49c41ca83910d1a06d415981c723b20cfa1c7c05d210601741c78715003208ec30d927120fe0adc1b7869704d21aa4413d47311c91aa629293cb2af620da1c7c05d2106017492a838e8c4740ec2628fa0871f017400c907f06de05cc93886850d320e3c25a8123242606d41c9438f80ba49c434c868520fe0dbc11d80190a4a0e3c31186a90a6a35a41b48bda8d53) (ReplayFast.packedGroup 6 0x44cc41c882b103a53b40b1816702ca0ce4671869f058a0d2c43388a306ee16dc68093b70c450d2e2a88e650e7e177447c9424867314242eb80030e0a4a7c39241ef83de312c19c8f2d16fd0ce66af83670c1608c4318837d14160dc41a541ef9e5a06ec305859d03de0df45c684bf0f96233419c8eec83df179422c81ee8bcb0b0c1b392c910fa22cc40e90850cd62c248a78b8c83df2d84683823103dd167662c848318b205a41b38b2f10fa2074a76845918510ea6000805d075256bc2ce8c45035e14842f28f2d16f117961b38b090fc644cc4e685090bae000c382929f1ae1178e06886510bc657822f0c10702ed16d61c085b48b3b06ec2ce869f0a4217842eb80d10ca2578422f85e38346041c77781768bc31b2c1b3859d0cda4bcc29a8b868b3b0d9c66b8a2c8753017400083a90b3a17846058caf0d3e52841c18f2d169d17862f18f2d0bc1178e34f85351975178629a8c0d28c22d422cec5090b3a175c39285e11816255c0018f2d0e0a162c5a745e183760d8429a88a50fa5175e36b8649191a547400143a98bae178430583670cce0ea443e8a551e5a2ce22f0c3670d9614d42f0869f18aa0dfc48a45e18a6a1b2c1b395471e5a37a22ebc3670a12167630581bb08c6117c5978885107207542c8870500060cf419d803b009623ec0ce459b8d8615c2220c2310c6e11022b8c62b0b3215f471f857a8ad30d9c3f48c031b5221f41608169210a55622b3c69f0d8a0b043f69284892f1b0443c434b88b233fa0f7c367090605a403c834a8003000439c800100ba07bc210c2af08d62d04116c6450c3608dcaef92a9284657d413341efa2d2017400081ef045a125c2108535147110864998ca6845b0d9c116856702d215a45bf8d271b02102c34f851b2442108228dc6750cde19dc2f1851a8ad314cc241816906ce353c362869f0ad246dc38d8d410bae469c39880cb17ad15a64598c3a8acf08b46d48d5f0d3e0d9c96888b318b108b611685370a6a348c5b1869f04620e04278422d9bfa14e44f041ef80ba00040f7822d092f32fc51d8cb2845b07bc4f3893703df0d9c0f7822d16fe349c31e823118962c241be87e314162484210c46b19fd08b6116853306ce31645c68b090d5e14243f189f7226618d46cf422d9a662dc42418169045a214c61d422d86ce1f943f388251112574c8db8cf122aa35020f7c50908d6108424b81ef0ae2159c1c0853719e608b46aa41ef83de159e29b8b7283df0e0429b8cf317b21a9c0f7449786ce2d8c68c8ce704620e0431d8a0b0883184c1b844218a1214e42108613088215c424b853516c9125e1b38231070214d46168d2b05861a949be444188822d9459284bf166d11061c094ad0a6a2f42210c53519d1107e5a381af175d103e3a392d085ff1b04aa44279811a267c2d9422d8d4a07be1b38496800300040f7822d1962328c2998cbc845b08b46a489dd1af508b68fe929d0e6a08b46bf8d5d16fa35d413c8c48845b263411682ff081e107c36295d710862124833874b0faa14cc62b81eb10e9107e2998d9c881f14cc6d342ff9a9a34c46a18c3904f305a4ac6422d971614cc5b741ef80ba00040f78279195a4a74657869f26be2214899822d23fa2d3a116ccaf195a1cd41164279a53a09e46ac852105fe47f45bc42ff8d3e08c4622837d09e109e68fe8735131a1cd48fe860b06ce06ec13c92d1110a21f441c881d210a195c2cc8d5716ee310c0b4837d058d09e65bd8d7304f2311a116c72525c6302a0f7c00103de4a742f091fd0e6a1c9411687c10d3e575c8c9935e845b32845a68607181107be02e8001253a0d9c0dd905f0e6e18a4323864f0d7e08b4290869f05fe103c0f782790a662e1a13cc27909c20a64abc440f85860d9c6968b6b09060df483242ff8e52314a116c367082a182c2a5822d0d3e1c6c442887d1072421432b859905fe0b0c58487ed17090bfe6288533186508b630583670e12103c43e871b0cd20bfc20f8d9b0a6608b45c4441f9a5e2db428e823106e233ba207c367210a0bfc5848b890a662db217fcc550a6630da116c23106fa110458441ef8a663662000c05d03de00041168d7d1b0632cc6938d771d7a0d9c08a8d811abe05a435785090c16102c597888510fa20ec4068839103a146c240866b05fe33fc28e84b1074e0ef49b38d6e85ff242432b83a70b22164c20e8d6e822b182c08a422da282240c000c22d0c7208b40f7805d05fe15a41b38001083e10843058533081e36a2210c5331b3d107e3058ebd1a8a353c08ac69f0b32159a000c6e300023af42f285331b3e182c299850918b204545f483350e0a164443d884510b6107a08ac2c306ce14cc4ff86a7118a3a644428883101a44cc41c87c9286a21ec6cb85910b3a166c8fc87051a0e0c8c210811505d117961b38d33090605a4597807910fa207428d85e5108230ea4eec5331b4508b6116914093b308c483043bb8a6a32f2116c937077614e411645b586fe2d0a1ddc5350a720d9c2da8c2c845b14d469641ef80ba07bc8eb89f51afa360c65989d913ba349c6af860b0c5e0d9c0b4840b045a360434f92d1110a220c43e880d102220e4415881d0a36120433886750912122c4ac885116fe08d4119864b0e7a1fcc15292a9017a27ec67f851d0776195c2d08d6e93f718bc4658909075a1112116c5090d5e)) (q (ReplayFast.packedGroup 6 0x507c03741e58d4620fa065c5af197101be162861b0c86032c38892bf056e1eb41bd86b31f12116caf28251044a01ba065c0cb058a079422d8f2d0f6e14f414a852f092d0a5683f836f106a0a521b1c41f16b9032e16280cb0d6a1eb2065c2c503ca116c3db853d05760a5476b8f2d0196360c5f08cff19662dfc3948613058208c43ee81691abd032e3db853d05760a5479689130f6e3b5c4d780cb0a7a1494942887d110e42143a4880b09ce150444f81a7058255640b1819f0fda068214ac6430e2a08ec87e86a906de2d5c14a8ba8858b0d8c162841103ca1edc22095970a5e13cc24bc5bf0a56329c5b984971ab513ce20895970a7a47cc66d852b0c0d12fe65c8879170d11061b187b70a7a14bc3238cda86c70b148e98363058a07943db8ed71e5a21044d784411bd614846d28c010ace337a220c53d1232110425f92e90d464a142b3888310de269225fc5691bd911066718ce50c16175c70c4363a1061c541628627047642e420889530f6e0dbc83f93af04020d640ba86cf0a250b160f287b7088212fc796852f058a14845ee86c10a350b1629e84f312320d8c16286c110f24b9a162cd5b19f62dec30682c489e714f427944bfa10614f4292836f20fe12fc0da957b216a108a28dccad10f22de2220c1e50f6e110431c8f2d0cc236045f08d5f1afa33fc6598b7f0d460d8c16081690812183411886310a364f02330c91306f6271440584e706c614f42938f2518b2281419290248c7311040f287b70a7a3b5c79685251d8e032c31c8d5f1afa33fc6598b7f0c1618c43304639819614f42928639135d032e6728ded019636aa31cc53d1a1e15a42738f2520ad110684187b70a7a14941b786cf207907960f2845b0c7211043db853d19b61aac323c7b71e5a14ac5ec8d5d26b6191c43e41e588821edc3ea86390c36190c79682b71f1250ac86885c503ca27542958bd916e621e4653429f84e60a7a0f2c36f125e4ebc0f247d58d5611043db853d0faa18e466d8f2d0fd214ac5ec47e98fd24d6c43e90850a562dcc7048ca68fd314ac6ae47d58f6e14f429284410c723cb483f927105a21f54100883d0a7a1fa448c483d989235d48848b7c8fd34a1443e852b0c8f172432346398f6e14bc22045bf8a7a24621dcc6ad0b7e0ee2220c6ab0c721edc7968ed7107a190c30d845b056e1194a1590d11b9a1fa46598d831abe2dfc67f84411aed1fa67c485c505763a1c5d4861b056e43442ea853d0a4a403429387e8907b18e476b8f2d107a21066598d8317c2357c5bf8d7d0462182c16086a702d21f7241ec7b70c723cb441e40b5816a404241eced725d24a8c597887d210a149c40fccbf113a31623f6d42300aa2cca3a3cdeb278e337c6f58c01175a217463d46398d561edc31c86cf8e8e149c367463984761c5415d836f0c72190c23294730c3653ac4dd46399e5a41fc938836f275e1f54342868d107a05d41ac87b70a271fb49d7823b0e2a0aec29e9035207a401431c8525129e188428982871e9a149c13b8b7e8fdb40143f4cb8d1b3e07ac62c47d58d1a1924a8e923707ae272a3a3cd8306d22f82367cdab06d22fa231cc6390faa41e46f58c011afa31ec36784830e8d1f562938d831ade2dfc6bb8c4b0faa2cba31ccdab1b2e36945c68d9f18b218e43eac5932b251f3e40f94ec8f6f0544000805d03761eda3e0c8ff063d1ede22c84be8e8f4f1c7468dd28e531a7c3538bde8c8f357c3238b728deb18bc8694677a3f2103233ac69f26bd05460a8800100ba19be0dd92988cd319a43e74151800201740dd836f20fe0e4c1ca815129e1193e1b7956e8c8f442c61e44bf86de41fc9308395072605d459582b5017612fa31cd285165e2f9231ac64b052518a615a8afc8c0f357c61e8d5b16e62f644878d548bcb2fec4a68de48bc314d464345ddaada1784a6a45d78b2216848fc8cd08b5f06bc62943bb8cea574a000c05d26e20002162c169081252dc0b2c6690a350006000941f02ca0b141dd459d94a630621ddccb107763392162c001283e0b1211fcfd91e1205ec7e141f7847e07da25fd5c10dea18920b3c6bd02cd108e78b903d03163e32206cc9d1ba10b1602e800102ca0b121d4d1591c0d0dc69db934f06971a2c25b42c59e5a116416243398752369a162c34b058a107c5d942c5858a08c41d483391b0632047038371069d0ce60d783388753581c6d540cb82d2360c68b8c050d8a120c4f78e4501950dc63f2882507510d2e28485d706720dc4118837d069605a41a787e5104a0ea4a298d82875314d44f78d1686970df41188dab13f236741a591c3000607ac05e870504fa1644a8987b686e32ecc5be853517150d2e1be82c3037636ac4fc8d9d00061c142c8884725aa210c0929067033a058c77443399892320429a8c56858b35fc2d78dec82cb0004a0f816483df1a7c373416580020594230805c82cb00041d4816519be31ec6be83671b4a05a4241807916123cb45d64167866e1c020b2c3a900ba00040f781651e5a2d7a0b2ccb300ba32fc2418c1b0da605940b384591929059e65f840906d22f341b089710c16059c671869f26be132444288830306203421183a70d76334449285a10819059e31881bb0672262c42282992a59059602e8459192a32cc02e8cbf0906306c369897112de25ac0dd8709165e2214441887d101a) (q (ReplayFast.packedGroup 6 0x94a143c06f072e47140dd809d245606d409180250056572402a81b7034a034caa784690a82094e25186cf09b5094602c8748832301bc1cb91c50376027491581b50246009424695c900aa044c0db81a7015202ec83f86270b760e441b08253000e06440d284db09ba1e443ca83c10d0e1afc34486df226622241438875165e3af412891b10af617922ddc52124ea06443c7879511124b4463c8cdd14aa37aa25fccb90a6e327a234c1ff0402021c4f5429f9e620a7c7e8441f8a5612fa150cec911fd027604e82a103261bda1f9c48d09ee136433e9321149e0edc29243a18cca190c23b42a1a0ee0adc04e839707420fcc1c891c900a20fdc175841f2af6080c0ca86550a4a407c7ad8f170542411a20fc05107ee0bac30c85b306de107a1f9c2b7013a0e849d38397239206541f9957b00de12f429289a887e70e441b7809d072e065403791c927fa1b7c30c8a1708b61a1c24695e724561c442c483d1899e405c7fd82771e890e8604e806f09b61fb40b083d1036e065426d80510d06123493684b709ba0e7c1f986df133e110423485bb07410f460288397055e53c41e8899e8fdb572437bc2b7072d198e45284f711f516ee2dd86628ddb1184aed45d589f2472a220c48d10da22ca20fc45b21ad027615b809c84f3048c27b802509b60f44069409da0ee02720e4c28d0932159c0e4892d1dda210451841d98932159c06a85890fda416c13a93b48393133c06a409d813a076420f94230c3607242208278883f186422d844124ce17520ecc06f072e06ec0db809d0096107c0cb81d9245641fcaef8541a08e38cc806902f203e24b47768325107d02760ec806f072e06ec0db922b013a15048f6861b04f2009c05d845b208e407c7ad82750b1115061cb81b5013a15040ec86550dd9150630d85410883464420184408ddb1bdc7824541824600ac13cc8cd03f102760ec839704f2116c0d280551fea06dc05d92f1013a3b2c7648e2484f301bc1cb81d9037648ac13c441f89f2107c3824279851a1bb42c441d9a0fe0e441b09225072e06ec0378525238a069c13c840108820bac2a081a5026622643d581d88a83128c272852508b601bc91592671f3a150424c427980de0e5c0dd81b5108a065c8f6827900aa48ac292845b0f5603545fe8588908b1494234c48d09ba1b7c341845b108a12dc2348878816b129405a8f7684f3013c30d85d50f5609b40778471004e09e410045d58c36175247fcecb1e661c5a2eac1c90baa23362d9820088773f240bd8f1481db03b421d4607891a181a12ec25d02ed231675c831306223e5221dc43b29d507260e4952a8b13162484f8b810a6e2e5a3e9ced71e3614ac3e948b38d0649b2452c4fb02c118e63728638914708746ec436386c62eca04dc0ef0135227602a895c8def376c7808ed904261bdcb17808f1de1220618986e528651f4e3e988f68f7f1b0436687be90f3015425193ad243e136a26fc48d09bd21d621292d1100521be3618c7490db2114410c683096d198613886608a833bb42a087ed0d462082422c49f1479210e7768b2110830c943e5483f84e228c241ec4db09ba20d636f83de905f1c54a9a482d9396275a410c82f105a1d142e4871d22ae0ea4703910b16b91fb63e58bb70a622f023f4c3d107a6194a11cd22517f20d6c1ea948482230f54067828704720442341c67d0d0613723eac4db00a21b7c9a489da8e9308dc3a482668f7f1b24638443d939649c2185c09903461d540999153275e49c418594db01324ebc1ac843d24e243a4018819921860f6432c86528c730c4c3df44958d32125431c47ad81d21b3a3aac1a3034204cca86443da9b658ac1b79271275e1a344ed43a3a0fe08eca0d41cd834204cca6d81cd087a27441d284d729b60a340e6843d13be28641d1886c8e934aa4866828c8e6708040ff80270106034a088c9d113be04440184729982a16d463d4711a66a4a9c10086df13211b3e22685be8d6b36fc295800a8d670264354d33513b604cc0bb45058a0a140c04646298c524c0233bc07500e60cfa330c2751e6d193e0e1888086a313e424686d909b205d41a8429597fe0a5429046478b3216845cc463981320d5c0bb460780aa128c26e45d7a75e4cd22dfc3f508f916be9f590cb11b515a67fb8f3e8877093421d45679ef63efc0bf8f068a373f0c7c38f7e8a270fd4a3c44f3829e04d2208cd5b0a52348a173c5291ab101be03786b5258201ba0a8c4e7107d01be037815105ce10445e7852917b1125e2cc935f21da239a208c06f02a214b40378151092e0b9e037841109e6144c0a882e70a523572173c41100de13cc28981510a3614a41b486a70ace356c6ac92d10e66220c39a867d187a1f244158d57057e0c94afc921905ce16445098d548acf0da43178dcb1ab616649b5451ba53a1042289cd250d4e0da494e8d2325a2220c3e4882b0a26348439987350cfa30ac68f82bf064a57e490c82e70b22284c68e45139a460da4968888310561cd468f85992bf230aa279c06f02a214b403784f302a2149c69844f3882201bc3538151250a220c415929d0a4e34bc273883f1859125e2938bd088830abc1cb81b50ea9107e2e18820882301bc0a8853d11c90b1611d836f0c9e0adc1598b57072206d4200833b27f50a5693a8bcb165a2ef4584912f25a109462c8867680df) (ReplayFast.packedGroup 6 0x1a048ff86fd0e02259c15d822b02ae486c2308473141e519c08b803b1c6a26e44ca44958296052472c44418d2a3acc1d38706887714f43db443981de10d45d443f980ee01d488d41859cce388c0c2825b1c050f7e2f985eb0cca552c1cb43cda5ae1a421d1c69f092d0ae615c846e87433d1c18984a886f71af4503436b828e052c7e9435588763f82086c693021a55fa013cf931b8d00860138021004a08f41b5435187ea0cea16fd0091e963e92088cd0105be04447b5434b8112022c19f433b886a26aa185c083010e4852150c007082908fe24c823e834319f41a5409d8c9e3762037c06f039a02740d081b706760a1e4ae86db11b60fe401d427997f205d401842538cc215a20e6c09d0342056c19f9463039a4e2c0d0809d071a0e24075815b067e088c1d1809d034207340dd838900de48ac14341cda0ee07320f0c19320fd07363d781a08393508c83941a1a0ee072403784f90341072604e81a100de3fc427a81cd072a078402a81c883c3068403781cd0266521c0f083950f560a820f0cfef2a1907360f081cd013a06840af833f040608748238f8d1f5a3f8c80f900d02720c643bf41e186a202720e6c1a3033e262413c81a10946072603781a1000e48ac1b7809d0342057c982833f043a088c0f081cd0fbe094c0e44279a902067a0e4c7470e520e0c1aa41a1861601bc0e481a1013a0cf419d895d009a000c50890af053e09e21aac7470b6a2d6214fd3eb1cde236a13cc06f0db606860d0806f0616066426d81c9013e173433783b68343068404e806f2b7a19dc0e481a302621d0c19f822704460c2c0e6854b215e3a3c99f8203011612f428e8479087e197c004867304f20a7c0c28440839b4384ab341c98616027485781a12a6e02740d0830b215e07241bd806f061602740e6852503321a0c857842d2371073604e830b215e0684a9b81cd0d561494185806f013a42bc0e6842d27d5073604e830b215e0684a9b809d00de56f40d18131067e022c1158227039a28141d086170a49073604e806f034604c419f8223034248ac18590af044e4cfc2168433084e0e540998677079a1c540ba8a2b06aa0d4c41781cd0c860a3433984cf0b110f362e58176861706847ba8055033d06862b3806f0342508c185819907bd0c2e0d094230ace10d438b41a1813a01bc18586d9067a068483f823b06de1254a6d843d072a13641e689c083430c2c03786d90342257402686b2885741dc3d5430b80de159c185875506de061a185c09d2b7a01bc91585bb20fe0dbc1599301087210ac18545bb8eaa01ba2b3c09d00aa0d46857819e8417082c724417382e60d449f545418d8e21ba28dc03500723e12254c3191ffd126624c95bb1f6512660be81891de511a67eb8fbf02f63c1a220c0091ed63e2c7c78edb1495107ea4081c887e7231475c8f9f062a40021dbc5e729b658ac0d184db0d5211341fa883485bf3e6c0c08fb283931894067d0071df2062c7b5409d819e01bc0e481bb09ea02745a294db049e270214acedb1f223be213ccef91e2a292c78c424f891a0fd41fd84d90cfa293a04ec1c9037601bc27a854b0a3a033c04e805509b60fd46ea844d034507260e4824f052a064c06781b7036a01bc24682b104f201dc663868d24e223ea14ac0cf03924894127838b036a01bc8e2809d24560a9483f89c1052a146c24c856720ee210a14ac06f09ee04b4246824d04be4e5412885f70a4a4dfc33e867f09b21fa43024279891a0ac44e084f70d06136c72e84b6849f033c0e481b7036a01bc02a95c9244a069402a82a504f227020e4c0cf0726093c14a8fb12a6e0e4c1bd80cf06de0ad415894db00de072409889c107ea0fca14ac25b1ee9093e1c98055033e04041b781d9936a067a0e4c8a5091a23ec2928663076e20820c8c1851f1504460be8f6681a73f2478a817f1f15033e83b806f238a034c1cb80cf032606ec04e806f24560e440c888b3000e1484811846881a70e441b78397019e06540c981bb013a01bc0c880d31e5a08dc31a90db0881034e1c883970376149431380cf03260274037922b032206dc06980070cc6128424f93ab0529034e1cb81bb0a4a01bc24680cf03260644341842d096d033e83f8397037601bc91583910322033c0698ff51f1a407c817826f04c2084c7f9891105be065c7ad80db0f89034e8238ff51f1a40bc49682611fe60b7c3e58bb517820e0451840cf872e06ec2928627019e3cb40378191013a034c0cb87ab0e91034e11b81a5019a436c3ea8440819f0e5c067819700de04cc0dd8391244a48ac0c88525282e034c088893d00621eac7b1411180de0e5c0dd922b03220e44067819701a61ebc24c81d91259034e98482610391033e1c88397037601bc0db85250c4e06942469225013a48ac0c880d3019e260c127906b052a001c26d84dd0d0e044214ac521052a1d1c6df86c1083d0f7e246868326fd093e313824f0d9e4fe434393fc81a7499c06980d50932172c2c4930904e23edc7b9817f1dfd0a1e3e9903c84a33e347e581812079064683b83972b9241fc0c8806f072e06d40918025005600b402a81bb050e3cb411b839104a2001c34184db0faa0f7c865808b07f207f4a1d82538be212a2128c06f072e471404e852103220a1c12881bb245601540db825308d3411c7d6902f0d6a0c4c63d425380aa)))) (q (q (ReplayFast.packedGroup 6 0x192c156952526c200c22a4c48d194a306c2a488cb10c1097634f935f110a203452188870f2621f484285c9103a220c41584bd0a7a10fc9cb82550e4a0d9c0b495d3058e22340c7818d091612241198235015a23e40d8879710521cf429d83f9127d05d6a79836d02ea09722c4cce30a6e32822c1cb2f24b20d9c35d8cce8ad31024305928729e6493c1b6816302ea175c117860300623a941ea8939099219ac33444c98812182c384935f099249fc44243858d8616641c29620861f1a7c9af888310561c243158599061e25222b3c6c30929156e616939718a115663648dfb21ce19ac3e7888e8aaf1a7c9af88851072182c67893971a1a155631590d28a93543c2a48ca50da24e5c3924549aa1e32949cb95b70e4915060068157246a1bc2281ca8f0a6a2a32254c53515c9125e556837f15311256315958088831be41fc8a94881b30544458c8e87f320c4ac8872487bf28649c1425ba50e0dbc314825a871f1684a6443379582288c37c432f8df244049d18c70864f1b04af942f98c7643948858a2e85772cbc55f42b9a1ca44043668a94850f1a141c7426b850e4712127c401049d099e0bd92fc84b70dbc7b8412d811204b2028c50300a10956360854083ef192c0fb40ab84de02aa0e6c14b0fb107263638326830b0e2c6fc417f8c3e257a096c08b1a8d045e35789e280a31a0c4a34041999a109201fc2d71d010036764803f0d121a54006807700a201042a28cc7263901460068117025901060069631007e0fe4028804f009a155c020412d807e0fe4028804f009a1a2434a85550aae331c7978e3513a626f44e189c70b2a3b047314117807e00341fc8051009e013434486950aae331c2a180419c6a5672006c041025a003401f85550bd6155c340817f030a073408b8155071a3884b1d906322e60aec7538525084a0ae4abe8b0d081a14ac1b38cba822f07340c2817f025a003401f85eb0d02418c08b844103910736020838b00820e1c0c2817f001a00fc0e4d173065e10920c2ceab00834afc020417f894604b2020c12d022e072477d803f008212540e6412d830a17ac340906302fe0e2c0964185822e04b40bf838d2c6d05fe0bf8b9f02fe17f42f5811704d105fe95f812d001a045c0e4803f1d6600e434485f30d2a1a5c2f586810e76010433282f9057639ec7118ecd1c063a741f78e6d255e037c0bf81430a6214bc72892a71d0a011c3a991230ece1e04a1688691c22160c71d412d84aa096c0c2812d00ae2e9c135418584aa099c15b8184865f399c29f8ec284cf00fca8c812c84b74afc08b4255801a17cc34a85eb0d02095412d86651c6e3bea12dc03f0aaa155c2e3954b1a25095612a800d04b6379c0204255a57e072601f90f9044a12a408bc00d0f55015e07a840113f9010601f85f30bd619949a9400d83920adc020832f0392150c29e86890d2e003402b918128ce181c0a686111309015e7558336801b0cbc0e480f51d56150c2a38eb300724f240ab8227218226141fa8e7728ce015c9db800d1c6a399c7618ecd0422292a020c32f03923aac2a185470a7a09541c3811722e6099c0a6805506da0104238899e8083053475585f30d121cec29e803f066e519c22f82ad00810cde01f87b726a5099e755803f1d6600e42ab800d23021c9c8a380571c6a391c6b9944f1cfd072601f8547065e0f7c2a381c904ce0cdc1cc4267807e155c2aa85c70a86151c0e4833722e6099a24ac3010951099e01f86890bfa15542f5826706ee0dbc2ac830d00aa181c0438727216a38d46c541c98bfa17ac0e4826527920e620e4c0ef086a0ddc02a81c8865f150c0964185807e06149a940419dda3ab201fc4950ab61524020803f0d1217cc45b873b116a14ac15d40418ab612540ae849701e61004046832f0bd61a242fe86810082555437f44978ab60e3424b455b865e159c2ad86970ad20c1412b85fd16ae48a22b4c5670ab648a419793cf2a11156e2b3855b0aae4ee411384950df6057c01f86890d0203d40208a250aae587445e4567865e0e6424bc335065e4c1caee432f865e3b2219bd3c909510cbe24a84a30d121a0424b83370d121a0424b86ff217e125c24a8543065e10042fe85eb0d56143c13386ef06750cbe34486810dfe12542aa8557240e089419745599d660e9c34486950d1e155434083771d050cbe01f86e30d121a5434b86811cf6388c74e92ef065d0be617c84a98bfa17ac133425b8be61a543408e3704b655ca24bc5570ab2125427c8c130df60be401f8eb3074e1554b12961d2c2a2c0a24ac4952965015e02b884d1d291256764812d092a4f2434485fd0bd61a0437e8eab04cd12561368025066a484a220d3c904d50be675983a70d121a5434785550d02088c17c8e82822f125473c8e5e80af01240218e0c807f045c220803f02ba01bc34b8499066a0c1483880f30d1217cc2fe85eb0d021cec24b86ff10c63aac68488fd00ae09a224bc49908821a2434b85550aae1a0424b86fe89330ddc03740578be617ec472845500de047c02b403f807e126422043379d561bfa01fc9170d56155c2ac8441022e13e460984010d1217cc2fd868123fe2394292845508ba143c037804b007e0cdc1cb449989463b2224bc305044a481a1d4d157075245d2220c6890d6201ba08bc53d022e13fc3db411788821a242f985550aae) (ReplayFast.packedGroup 6 0x55b409887f085930acc83f843d24e253d4056429fa38a1b6c44e8003053d007e11982c90b960b642ad83d90c5a0fe434f91fb110a203441c94710cba0e9c14c801f07770db41ca42d985b20bb60018d8485b31c141c983970b220d8414c82ed0a910b261198ac5163236141648b1d00461a7c0b191fb29e622142fe801e8593000c1439270846711846c240ad958a2c6458e849b1625008628e85d7015a14f4010806f0f6e05849508c27046614dc4c342338a7a1edc03792a108be11843d38985066228d41b182c919c205a411942c985b20b24b004233881233842908de10c1a153ca5b8f2d06c500862eb80ad0a7a345c672806f0f6e058464080211aa20eec1198dea877701bc0b4860d0c5e0ddcada8bb30462214c3f187e505ca20941dd402180de14f43db92a11bda05a423087a71bd63794ac68f2d1765003600680208873003421c409b801a026a086c00d02190dee006837a8cc3003441740ed801a03b21b8c00d06e10bde00682f68c2300349a74605801a2c9a050c00d0141092600682488bcb0034abf45b5801a237a2c4c00d12d9160e0068ba88ab3003487e4557801a52f2145c00d051513560068930897f00349fc4281801a0a02243c00d28211106006931087ff003426a43b7801a4efa1d2c00d26990cde00690bc82130034084432f801a4c5a081c00d02050aae00686048497003434d40ad8a3a02b20b3c60b03a9033e36c8166815b14f403787b702c2033c92a80ad046601bc94b82ab065e06bc29b8c1d049630d2197c06f252e0aac29b84bf0496320a155c5210bca223c1ff8588815b01bc92a8161015a08ce2388165941e267c19894a6815b01bc94b823302ca05a40568cde82cb01bc94b82330d3e05949af887d103a42140568367058e092ca6589ce84971a7c30840ad8d3e4d7c442880d091a325422083a7015905960378cdf1a22352c676836702ca4884a658bac846701bc6718d151a9e148463f836702d2184c204862f058605949e0823106ee56d45d840cf80de058494b848d08c2189419b8985019e08cc1b3816925a221f440e9085058e1cbc12540cf891a4e5c037929708c2189419b8521019e0cbcaf0816916b6305c3928a530b22164c2d58cce82c304c4090833302c1092e198839705320aac12585b484674e5c39283a50466323a1d2c69f09363cb41d2432f891a4e5c037929708c2189419b87bf0a42033caf08eed090e32442ac8724819f118403792970a421234312939729020edc197888f0e8a2cbc2c184ab019d0ede22f8eed076e17743288131055a293219bc48d272e0cdc67181690cc10cde2469397087e1a7c19b85570c2302b4308935e866f34446ef861308123cb419b466199c634546f18c7f06ce184c20482c329863cb45d84617801a11c423989310c2e197e1988333141d18a61d394708c4b0034231845f1262185c19883331309185e1b6841d07324d940908e8a8c2322142fec3a72b0517ee09089ec8bef182c9af888510fa44cc41c85c90df2442c4778a948be7148454c8571294117ae06585208bcb14dc2c48831186d175e92a806e85db18b417645cb8c16184c55f45bb9be22bc22ceca89035e2b022bfca9f155a126c39243d58ff60f540d785028ae30dfc4b945698d3e47ec442880d09362424589939715ad008e5738b1f158a2bd40118b1c8ab72bbc2a4c53515c10aee96482ba8993148462a8cbb0afe20c2245c6a5199d095611a8c87272e0952220ccdf192a126c4848725272e329212dc36f04b6447220ec36d1269103662a8c3d0936156a1eac3d515e10fe64cb8ab687af2a8c1b28a7884f34ebc13c40cb819636921d2ccdf081a2d6219bc54f175a337c31b872085b358146f242c9881218342a78599059205a4a5b958d19010b262ce8ce4857f29ec54786c10d3e222c19282bf03ca298c26287c0831f003434f935f110a20e4246860b0d7a4b9425b82c9031e039c29b8ac50936232ca878b131616164436f9495240a17b417b418f8ad2063a164d2e50d3e4d7c43e85c9110612349cb82c905b2126c19b8ac485b31104589401f8d3e4d7c442840910fa207441d88830e12007c29a8a8d14f21a7c9af8883105657e4a5d8591083a2b7200fcae7150a120c362873105b2058c585819f003e1ae438142c9801a1a7c9af88831056221441c860b250e0b24a79924f06da05d488883170d16058c1178603074a0f5c55e863109910f6658e83d58a6a2b8a055c25d0d3e4d7c43e90850b92221441c8811101a09541b388cb09360f54055881f1bd21be21eac6bb1b210976b078d3284ab1a7c9af8885107220444068c0d197e08d464c888b01562d4211ac69f26be21f42e48883181a32fc1fc94a084671a7c9af887d0b92221489988830c1610fc9cb855704aa1be41fc8c25180e15c41b386671669063e34f935f110620ac4428839091a182c92788d706da05d43019111074a0f54686853719d502b634f935f110e1e4c43e9085103a220c415888510722044406806f0d7a46e4089848d25ca14f420485691486126c12e83d906ce05a4ae9888d031e0634338848b091208c41198235015a23e40d887970f321d8c39e87f5017e27ec4d981af12550f6634f935f10fa17244428839226601bc35e91b902421234972860b0e4a1b7c26c83c107b20f4c2a4862d0a6e1be46048383169a)) (q (ReplayFast.packedGroup 6 0x1d4407b8f7705ae4eb22f9c04d1f3203f42f1c3231f32405c85d888127ae4074279c4a31eed048e043808b01e626847fd804d1f32048c07e80f91f763ddc0ca95c91e8a405c16b81ec824701347cc8087011603cc4d08ffb062a08947f481c1006604f4101804502521e0c3be87b10fb62504385832904de3ddc16b95c902463eec0128091202e1cfc13b839d1e8a173480d404d8a063a4c026814f09e63ddc07981931f76065c07d80091e8a405c049811b011a080c2ee85f3203e003478180d7093e40642fb901102863a6c08c83ef0bc61dba2fbc14f09e603cc2818193032e3d140268f771f7603ec08d808d203e3a4c00694628be73ddc7dd80fb0236405c80f901d0bba3eec0498f7701f6140c749800d1e06035c0a2811927aa1dbc1f885e38ec64084a0189a11ff517762818e9301aa16f6006901e82373ddc1f2840107f60fd480e9019203605141ce844309860f14400877102320b6408d459d844a40822bfc2631dca3bd42de44f389e603fc9d68377072113ce80b8e9303263eec0a7804d032e13cc02a86bd05e24e7c17d928d07fe404c1a28725036e0cc432c81ff0e863d92279c0ff09e515a606c8f5d0355156e3c680c08a93100c4d045038a06407a28fc2171c91140e28185432039140e2818f99009a13942a380028a070494281901f0a86536400140af8946407a047c08f015d140e2a3901e899f1e643b8930e89930364254ca371e89117e1f79020801b09b4519833b0c36003204cc101013249540bb44459df214fc78a443d8c62166449392e2883f4eec276440d880a4dbc046440789ea0fe6001854a87b3496c42c429f84360a7a076c25f01d90f361e6886887ab01348ea4317a9e601ba176d22b00b90af615e824b0e2a269c3bb8bc685b30b5c03742c9859214f43db8ab485932ad41648cfd05da32141b38cf305b233d42958cff253a1ce439a8cfb19f233dc60f92d10b3218ac161877885db175c55a42d9956a01bc0b1816929e63212164c0cf15690afe29a8a8e857714f4288402394c60abc53880230a562992157c02314ca48ac5b4402380460abc5304023897a41dc9bd8a71253a1ce439a802314d90abe52d88a9245629c40dd8a59035e29b427f82330a9507b6189813d233a09dc3eb877b0f5207b44b2429fa6121d6214bc4cf202d0a461938ae70d8a2c72147c28f12022e842d08ba2851f2e743238b9a84d708f4726425d8d3e4e6a12ac53515dd08d611a8a71143a2ac211ac571150e0e0452c42338a12000a116c1250b224b520c7d22b23fa507c84881c5015a51f472d819e82cb16442cc8a0282c3167454f40038a3e000a067c6b700dd032e20f81108007000c39c800323fa48aca0f80cf01d251f4aa08025019604d2067c1c50197147484840ad813e51f2055c49b15bd008e5378a6b14c229a41878a5880431234a974003800600845798021000614f43db806f004611b423380cf0155008e29e87b70042000c01180ab8bae23da010c0cb0156000c0b0802108e611ac246801f156e2bc4547869f035e222c5528a630c2e02b2010c02102c302ac50f806e819702ac23080030a7a032c21d897881971edc57a40ab8a3a02ac2e58161000612340118ab715de2bd4578849b0c5a1a7c5768a8f0e321e9c36f81af29422214848911909b22a942b8883907ea235c12094d11cfa4cfc8e440ab80de05840118003015614842eb80ca8157182c0c7816502c2008c24680030bae132412a869f04ba06bc9af8c21110a02ac203880d26e9063e03781610f4e10fc011848d02ca000c31285eb091a12f42648235035e1034610416582c2000c6838da502ca008c6d441658c261a7c24d91fb1b3e22143d3880d107234cca3788cb106e543a0b0c0030a7a058422c87b712f905860b0843b0b96000c56c8ab702ca0f545788d850d3e1c6444192550fa220ac15f416595b21b2c577862d0b962a3c0b2888510fa20e42e4865d21ce0a646c289630f6a15c20b2caef26b60aec53d8361066a262c73085fb0e09058621d802180062bd200fc6db238a08ac13540038042000c58f95cd003d02b612088232bc60abc322828f24264cfc376401f8a3a00840018b1f162e12a40118b1b11622a6c92a8a830d460c94ae5845f08c61e9c16c8b111f7229ba001c51d0042007c0018023015a0584230853701cd05862e589ad0a6e039c22f84630f4e15fc0b095e101a219442ee956d004a293409887f1052d05860b0869f035e17dc52c41619582125c5878a6d08122762056c023015a11c40c7816102c9063e5628613153a2ac4542885d14e20abc11640ad963a1a7c5628409153a2ac42468b19015a15a43d386df26be0e9c56b84d9110a21f40c7862f078220344089085052211148348b091c1d008e94b829e8007007c010800304660f5417685cb191a1c1436b85910a6a140c5518ae106fe32aa001c233158a10243098ab111a6233c3868b1900062c7434f8d8500461c640b1816b02da2214af0880d107229c483486310462197442891490aa2154c3ad4003958a1024309870d1b0a2a74558845f0006323438286d70b222c4c31582b30bc629c2159c54f0462213a00fc021003e495414f82c9056614dc18b8ad315a22a2c34f94a104b615c218bc45f08c61e9c16c831707b21a7c2fb8abf11162a5a1ecca810d4e17ca16cc8d10f6a) (q (ReplayFast.packedGroup 6 0x44c02180dd1e06025c47080111faa00740a984c88087010c01b8f4503323eec0088fd502f2395a021c0111faa00dc7a281991d423eea01bc037097a00447ea804d203e128c7bb804301b2011c84b8f98808f013401b84bd00223f5480f84a31eee010c06c84d1093e406c80c844307ce23ac3ce8e56806f013401b8fbb008e3a7c7cc404d80223f54021901d029214fc0d5879922c200dc7dd901f01b252040478f02808700dc7dd80111faa0364021901f00de013480e81490a7e5204781807f05c206248089013095606c418090190f3a297c9f2404d806e3eec0088fd5203e128ca40807e808f004405e8125034500fe1918125217500de05e801102c6067401b806500223f5406c901f01fe05340088fd5094612ac80e9019026a14fc1f684bd148d00de03280111faa03640218503203e00fc0268047094612ac7f49011003240741b59019006e083c25e83ed095d01ae17a824a80cb3ddc0088fd50282058c7738e3d00223f547bb81631dce036472b80110f32458421f8fd50a06110c80d901f06a24f14781404d80223f54037817d05f6404a023c0111faa128c1ba403f82c600447ea806f1e4205f4180901280230074008901d02ba12a401f804d017a069201fd017032a3d14008901d02ba01347cc801d01e6100473a808d1ff60a3413b88dc802301347cc84c500223eec07e807d0efa1e2401f9017034a0e24809901f068a1f349e68f02807f40440268f99002206d47dd80fd003a405c072888108064082008c04d1f3206547a2801100ca01ac01f815502b63ddc8088027120e085c52f901b2042070c2c2403f808e572401f901114be0c041c8403f808e212c7f48211040a40847fd804f164500460268f99098a00fc80881b702b6011cae482d71096501c80b81951e8a01347cc84c5027e011400e8087025604bc00883191ff626041f2809d1fd200dc78180d70f41021e02381951e8a1e0480f804d1f3204fc02284ab2902406478180d727c9011e80b81951e8a01347cc84c509ca00747bb80f901e6046c0468e7507aa3fec146827711d100fe80b804d1f3204fc189812f0f061f6c19482d700de57247f6401d8406011c191801d203a052c01f901707de01347cc84c5016a18e42ce403f808e0c8c1cb8047003a40740a5803f1f760c8c101804d2b923e6485d82d7098a1e8c194401d8656021c281801d202e01347cc80470406022c07c8cb702460b5c371806f1c3d020e03782d7079900767ea803f1f7600747cc8047203e128c7bb814729023c0c03f84cf0209007601f8fbb003a041c44c403f810600fc21a901e82473e6409e8323202e42eca1889988153025c21487ad0aae1732041c03f0836058c0238f0301063f5453381470eba22e2041c083003a011c19182030a0601347cc9017217604f407e89990f061f6c19482d700de1eb422687392129020e781803f008e080c7a280831faa01347cc813d01fa02a46f78781075502a60549019085a407a054c12308bd020e7a28f03007e106c0b1801d0106022c28191cd04ce10fc2df86190b660f8c9c09094807f058c00e80470106022c2818e9303663d1401f8fd5028e11dc1af843f1e06299ca1685690eca14fc80f901d094602a21afce391356112c2c1403f807e011a0d9c01d0a0615b2054cf7701f64cda00ec047003a00fc7ea401d8406011c80d80a91f760d7c78191cd203e03740198049075e40841128fe9094e037401981470366448c29f8775203a007427943af808e051c024820307d644921afd01f0116140c749800c8153407c25280a92036020c9808f03075e3f541af84a787d20f9c80e849f20310ebe78180dd1f32132c0238f99027a0c8c10190172176196c1d7878300de1f6ca2044a5809a0fbe0238323237a3f52054c0a9203d0eae4cc90168153011c0548fd5009a3e6421a8f030836406c216901907ce0e741af8fbb01fa405c4cc877d0fea0eaa1afc047009a3e6409e8323040606547a290bb01ae238c2219328815310d4781841b2036011c101814701ba10b44859018808f011c045850301520cec80f40a9a022011c0458503015228cc80f40a98c863d22023d0110152011c170cf031faa01fc5338189280e404a023d01101523f5478180dd04463fa401b80830116021c4c08ffb008e08ac810820305c240741af83ef23d640621afc2032022020c045808713023fec02382231fd200dc0548fd51e0603748928fd50292050480e832b815e3dda170c14907e214fc0d940d5898a04ba054c04d1f32088c7f480830116021c4c08ffb0712428c1989013063201bc53982e11eee42bc7dd8f1f06bd00fe7498503011600fc2de8f02807f0cac0268f99027a080c043808b01e600fc810822513423fa47fd831501523eec07e81290f061f6c3858f770956407a054c323009a3e640ca8f45202e02d40f682d72b9100fe0198323040601347cc80a91f7606547a290bb01ae00fc7bb84a505b24f5a01fc04d1f32011425395c9007e4072054c0a9009a3e6480b80fd02c622044cc901d0efa129c3b88f7701aa4c3a195c3230406022c0268f992032048c81083ef0bc601bc16b85f31f76177480b832b203e128c8f345f3806601347cc813d064601140ca8f452176035c3a845e387de00cc0268f99027a0c8c1018045203e17cc7dd81951e8a42ec2f180d727ae) (ReplayFast.packedGroup 6 0x9040668022848309a4569869f2c4503361208ad70c5a09a4569860d02ce19742c8859905322b3c9a586351b0a208c06683de879309a4569869f11150de61348ad30c1a47f439a8023159e10f4545426986f20f9413443b583760e92134d29d15ae09a45634379a53a4252193c6ab15a50c3683b8ad484d314d45644179a0ee2bfa013c3350a1232342b2851d1cc21c149b2802702424aac112817883b72a8c0ed8ae720ee2b941348ae1061a0ed45718a8d0c823e242c8832714f257e419288710e8a1f1c93d91b712a20b241bc8adc864f19047c48591056e2b8c54686c70d3e0ddc8d38add064e46dc1cc94d311050ed61348ae103b62b9c32083611f120adc1ca832786d60e42186c1db15ce09a4a4e8ae084d309a456d81db15ce0aee20a83b484d3076c573941f158e14a456c41db881a076c570826908d6116c56d8531158d09a657281db15c20b2419380230576385415482370c361914743809b04d210141bb830d2bbd0c9e15d8add0d4a076c5708aa30702186c15b963f15c643448c58ade8577184c0ed8ae115460aec2dc8e148577185415d919100450aee45385ab14f1076e0ed82bb15b629e455183c900460f5c572832706c24ffa193c8ed0d560c9a1ebc1db0792008c551860b07ae199a1e4c1db14f20f245718aa30d562b9444d8a8c879358fc1b7865901a2570a1dac1bb0792152a17cc35904f1076e396837703b62b8c1488a8d2c7e4a1c1658373004615c456e82f90c1224a20edca8d03b62b7446c85ab2aba2b7c2c88a530045076e92a86ab15ca1a9455181db1519013e35d81e309760ed49b28601009d0aee39682ba881b58fc3558ae281574a745708ae320ee1cd40558ae4880f151c0014405855208dcab343f98b22164c58992bd0a210fbe032939685a71244169824a87c701bc57741f188ca07c2155c26b169e2d4429a853307c62d7a135c26b24562d7a135c2ab04d64dc45ae42aba6b22d4a135c26b16a62d442958b5f0a520f8a135cb5107de0aac1358b5907f22d2c29b8b4d09361e9c39243f987de116429b8b4c87df2d7c36e9113169a0aac1358b590d3e1cd4392935f055609ac5ac860b110a20e437a426b96a209ac5a9938116be14dc2308b4c84d72d449ac8b5f0a5209aa1f1d41f16990aae5a88b5b05562d7c1f1852b16a50f8e29e83e316b60f960dd82338466382a1f1c00100450aae155912916990aae5a8853324562d3a135d1dd16990536155826b02990aae3248cd8847b08f420c82aa87c3100c7c443d58a7a336c4f4418f8376063a1e6c06f0a210f260dd922b082a000a047c7a525822aba032c3db011d013e02780648767013c20643af809e101a1d5c04f0e990e9602783f884d7013c1354375809e197a001c04f000508ce027823284f3013c13c4057809e015a0bac04f02e90dae0278b2286a3013c416432b809e1412175c04f05d50b1602782c4816f013c05b4329809e11ba18cc04f1d490b860278992858f013c30242b3809e218a030c04f00c10ab602794fe8513013c4794277809e1212133c04f12d108a602788be8423013ca1e4205809e08a20f8c04f1451070e02793a08367013c4b0417f809e05fa0d4c04f1435062602783b282fb013c4f64179809e449a0a6c04f13c9051e02789de825f013c4e84123809e0ab208dc04f1381042e02789b6820f013c4d84105809e2152072c04f13450236027899e8063013c0184077809e023203ac04f11e101ce34f860b0e32221441c855480e305a443e881d210a0b1a027c04f00e601c4037807500ee489492a88fa81ab295c22840cb8c9a156205ec0cb030d02d68028315204d013e02788d529b606ec45b852b1169013e02787391181013e02780b5141a22a205ad29d119235e445e859900ea195403b85cf009e22b40f5900e811f02d424687eb02a64af427c86df0c92547420290ff043e0234232845d146e4aec085842f0d72105c20c824b074a023c01882d1128902d695e90ff043e1b7c324951d0a022612057c5131b61027e2cc856729c6174a04ec5ab1821023e35e8a010495021e29284b080ff0d9c6ca8b8280cb1af411e826b02063b7a026c61f29ad012e161837d046218c4ac6859925c607ac0b192d5109204943a595430349011e335807880870fac2bc81f1079100fe1b682cb1e8500de31b82b2804f19f4775401d900e4b7a008c5031d2600447ea80371e8a010c7cc80450276007480e80471e0600cc06e803f1f76027c80f853f098a012c2b687ad0b9a10cc213842d0c8a406415583ed0512291c27682e11032009c891404b803a40740218f99098a00447ea853f008e3c0c06e85032036136c1f48019148d00fe01b8f4500223f540238f0301ba00fc8b0801d203a010c7cc813b0a0603f40bd88b9083615b480d8dd727ed011e01b80471e8900fe01b8f45008e1df400e901d00223f540218f990276012c808803f01a9012e0088fd51e0603743cc80431f3204ec17081a8803b00447ea80431f3200dc7a2801d146e05640af8f77202203e480b90bb00361e0c3be877b0fb61dc43cb870b07c2423c7f4901304c23c0a021c0431eee02bc80e804d006e3d140088fd50a7e010c7bb814d0332012c00e80e9011a0f941fa901b0986291c80f93cd14cd013601b8f4500223f5406e8f03008f025c136901e808700dc7a280111faa))))) (q (q (q (ReplayFast.packedGroup 6 0x3c247a681991c5629147e140ff8122005405e801e8123112402a8015074a4edc04886bd091a12f481d8ea901fe40e426b83ff076e0bdc17884252aa624341cc40ff8122007c00a8fd902920fa422184ed1e9a205c0cc879b036208fa048c0151fb2007629f903d094640ea00ad03d020e03fc0c98fc304d203cc04880152076053c75484ad275a12ac16b9037032e00e40048f4d003a0fd41ff8077001a0bc41018f09204e0e4406b817d039a40fa00ed03b07da12f481c90c3073a110c00e80d701b63c240c29012820f02440c98fc304d2005481d8ea91efe093c0a280fb207a030408c801f0ee6064c7e182691d5200340cb8f09006a3d32060c00d1f0d02fe02a86bd247102460c98fc3002a065c7a693b71efe40f413480911f0e01bc21a86bd1e7502467bf80fb2076051404981190ede1e1c0b78341025500d604987670f1650b42948170802b00542a2903c802b100450481931f86024426984d1097a053c0cb8f4d206a08242c68f4d012603cc2009039022600d4008827501b602fc00a876707d61dcc81f836b07660894813806f27ea3faa01ad039044e081473887f1020e4ec4813903f200a46bc1888bba802b00d47a680930406012406081790ece00543a98143204e08ac113821d207e094c3d9900481ef40dc24f903c8123053c09a81931f8604f4784809101fe3dfc7c380f7032e0d647a680d70381082621f844307ba40e20e0c01f03b614b4293855a827b0094136903c825705c400f852703b50296813820f04123faa036c543000500ce09f84c7206e40fc1f58033008a04ac80981c1075a1fe43f987ef0ffe02944a185770af2167c21f9005027a01b20e0c045207e40dc263813f0256404c27283eb006607043ff881309de554c2d2874101ba0e347ec41c18256404c1f58033014a250c2bb85790b2a165c21f9005259604f69f380d71e9904ae1f5803301be08543a7874125961fd43ff83ad0b2a0292021c0f308fe508c784844d2072132c02280fd02561e0409e9027087e113481c84cb01fa04ac3c087f7128640dc3c187b10f861954a1180d1206a0c4c0e08343207e085c1f58043078a0f2c802839b0aee086416741c19e12004406f8213054504f61b58105207e004410a9030826f04dc09e8077204e088c138403d81c63aa412b824d04be3fac25f92670ad609bc1548283207e00f46f99005206e40e40e0948d25fe4d0a193cf4d0503508c3138429049a12fc1409266836306c417fc0d9207a4f347a64249a07a000c21a8f3a8413409c75482090426085c8029013049240fa167d47b1eb109c610e900501160414008833100de40d413880230be2548215ed42d1e990aee16783048493515412482cf023e0c1a134c5472079045e287811684b7100c22e8076802f00d42a98551002d090632a9318820f0884083422d8aa6154463b41efa7ee4cbc26380a480770fec07a803a83cb086c083417988860072017cc6306ce303a00fc04102f2008c0178aa7003e2bec94e8735084a2be40258a9082f301048fa805c80832a44020802303ca05e4aae8af682f3007c57d8b01005e2a9c418888f0e8a49640bc4041805e2a9c0bc801f15f6182c580866706c218b40f28a91008220c419a8893111e20e43a2804f2a8907960178aa702f2007c57d860b20ee3c6c0f2802305da199c58041e594fa05e400f8afb005e41dc78d81e51d3222148999099141a10940f3857d0e6a2be20f2c17914fa1a9c01790771e362a9c5808cd7152100be0bc801f15f600bc580925514fa1a9c54894a10ae2063e7969094805f4a7492a8179084a1a7c00f8afb152229f4192802f00463ee457c818f0e6a2c020c7c01f15f610940bc869f28c100be1b782a5223a262432c401f80ba007c54887391602123401780230ae2079457c81eb031e1b64357895d09aa1b6c15e822c831f05e4212869f05fe1eec44785910b2a1d148fd818e83cb017400f8a910e722c040178571091a1b3436f88d714fa07bc44887d11056090421292c710ee0792120c5b10db507be02e8a910e722c042b8802315d20bfc29b842522622b2a017c01f0e723a240689094803f01740f784250db23a1c357848d1012236c36d801f13ee4a5c2e18465005d07be39c8dac837b048c11b86271efa099405c81df00ed06e691582ba831f176c55c40cd90561ff435e85610d32158a010c0cd20ee00840c781b90c1a106c0de853715e22a3c0d78aa50e2a0dbc0f7928704b60a9488e957b0afd07be54781af154a08ec1b780230ae2442c21e915b11262bb45758359107218841ab827902ce164487d41bd819a41dc010818f037206f458e41b983722c7a0dec69f0c5e18349af8885101a20e4a3788cb0cae0e9c4138b0a837314dc579418f8042063c0de8509000606e400f8d84837b063c20d86550a12152c0de8268831f008484a40ab8a4a12ca010d29d0e6a02ac83b818f019a0084212852915e10086010817909362be2010c48d0dba183401084e506f2153c2cc86c32a1e216c42b882b03de1b9c34e86a30b122a0c1ae95710481008601083c1064e0de62948aec864f1b0c19340ab8caa063c06680ab0a5a01720c7c41b0caa063a193c60d0b321254a71950e84d311e401e84031df903360668ad5064e1b8c1bc80e7019a420c56a4241a1260aba066c26906f22b5c54580e70792) (ReplayFast.packedGroup 6 0x6ec00d8001006200f40548032807b4944016838d053d00ce96d801b00621af4a118033007217fc0fc9093113d00e608180b68067335496d86270d1a400c11b95211daa227a018c89f283e2834933401b836a508c01884db080228dc0de85ff0036499a018c1bb0152508a016d2510506531a00ec08b09ee06a200dd4230c4e025c140843124a2124c08f8030802b3f2c7fa880f1e2e060c01c806f05ae0bec0cb838b1c65003e27c9296801b020c70d4005801a40ec00286231f42003c7bf80f9027201f43be8771292e0b6408c400d81fe100400a802d000a3e840078f7f001a3f640ae8e1f003640d2006c0151f861004754903d001a3c2401680051f42003c7bf80f9027204643b0876f08361d8c00e95eb0a49006e371840101e6057403b8075040600147d0800f1efe04e4813801b062650c2016cfc3001e3dfc75480c104a10056200800f002a02f40ae80f300ee39cc037401d880238e423a80b31e1210fc15e4015802a12f40078f7f000a386c7d04015801e005420080bd02ba4c74079807700ea01bc7388390802b10040078f7f000a3e8400a931d01e601d49eb8043204d005681e805d29023c240028fa1001e3dfc07c8139002a007481c85270a5a04643b78763285a3d342268ac8803b3f640028fa1001e29047bf40159fb200147d0800f1efe03e42658db92525003e01c8fc3001e1004016400fa07a005401c8fc3001e00f40ca801d0a464e54af58fc1015e239200ac0391f8600f4007903b207a520478484ab01e600147d080150e72507c2df847d2072100c0194015803a00f401c8fc3207a01142559037000a188c0808ea90a4a179c0bb88e5083610cc051843f08ae0cdc00a4045801e00e47e18155007a03ccae4801d24de0b2c29288e50c3a115c03b403d84d2003a01cc0051f4203f400780f3003a00e401e941d080204dc03a8129008a0e4201ec0051f4200f481d4045801e00147d0840100ae079405a40398f061f6c01c903b001e03cc0aa840100ee080c0028fa1026e0074a0e86e300ea409c1968043862640d201cc7810fee1e0c3ed80051f4203f40b1800f01e600740aa84e5027e00e47a68043207a151c311805d1e3e40d40ed806f05ae011403b820306624fbc81340458d7a40d427280050c4640dc00e8fa108060fd481f9039110207bc0248943204e15dc802843f0a620bf43998feb0ae647f46fb4043a07a0fec00780f3000a3e842a3842d008611da01cc0051f4203f400780f302aa024c01c805b01ae036c784901302fa011481b83fb086239ac03b830b005216ac1df4045801e05540be903f0f061f6c3be80051f420114802804920720fd40829027062a5002024c57903dd011600780f302aa00147d080451d521fc410d83f520720e740f7873f0aee06fc0fd828504fe0cbc2da4039812600147d0813f0f021da43be80fd001e03cc0aa80451dba09bc024901302fa40fc9f88feb044201dc1fd83f5206e40e401c839d03de082c39f8577200a06fc0fd4049800a3e8409f8769001e03cc0aa80450b0e40142a4903f07e208549f893e51bde3fac81b8a491e1100f6311807c803b003c00e84492b92123400284db09ba1a341fa861d05d500ee04c95c8803b007481b844920760fb40028fa1027e12f47e180fd00fa1e1440d84ed097a112481d80051f423f0c07e807d0f02136c00e903707da04fc0078155008a3aa429e903d07ea0bac00682031e121d5c6f790131e9a02343d6402d801e572416b8155000a3e84079807706620654813903507223d340f681e520090076255903c801f3f6400e8449001d00562299038801f0e94002862320763e847ec813b1d52017426d903d07ea12ac00690371e120fb406e841e800b003c00a83a50026001402e400f8026001400a8fd9001e4edc74f8f7f035a3f0a009c0151fb240f429f903b0802001429e815309463dfc0a0849f0a36380435781071d523a7c09a86111f8600b408486f300d2503c81f90270eea147c81c400f800a005474f85b6800b00ec036800520723aa41fa80ef06be00ec009800f086a02fc259403b802a3f64009903b0a7e01b40a484bd001e40dc1f684ed10261d8c002903901223c2401d844d1596066411f403b81220af2007c0151fb2004c81d853f00da003c218842d1dc6007a007c00520720e7c2d486b9002a3f64009903b029214fc036856d1e9a003c3cb81ab017a09242558ee2801f01b400a8fd9002640ec29f8f4d01b2001481c84d7097a02443b1882925be030c29d8fc304de1cb41a88fb4800b00547ec80132076052429f806d097a02441e083e909da204c40a87ff22c2250c1e29037001e00ec00288db084900ee7ec841b086210b47848ee30161001625e801320760fa404880151fb2052429f84ed10261ffc1e2839b128640dc1e588190076001407080dd01b2404c784803d1e9900ee101859f014a00ec81f8011280a08347f54013802a3f6475480490026038406e80d920260c9c7844049802a3f640a0858c802703dc26890390092133426984bd01220054754903d0946127c2508f7f017a40dc28d824b128620043ff87710fea1d0408e83ad0406004c16b855d261a3faa07bc4d120720f9c07b410781ba0bfc78440ff8a8640f2048c09100db0054036903c812303fc0488f7f087e00547ec853f207a40ec200833b0412)) (q (ReplayFast.packedGroup 6 0x1dcc08c40f9852e008a067c0f918de313c0678c690a5614dc62d8461186103e607c8c41019e4e04634410586ee001207fc509074903e662780cf18d21ce429a8c6e819f03e462d80cf18de507c9158c310a5a310207cc0cf037231ba067c0f9020e316c082887d152603fc9508c6b019e19d46364105820a041c62d4105952603fc9508c6b0b9220cc62785371862042459f95771822420c636869f02090426114859b18cd04169af88831056221441c860b06da04140838c5b254231ac0e181bb2222319a083c52b189d041654980ff988214bc3db40f980de2a4a067c0cf152503de199833100ed03c69ab89c881df180c1238245063100c601889ac81db169c00f40e381321b8c458836500a503762d582ad0d7503660108ac481af0a341e88022818b01bc04c40c38caa27ca060c01d0021028612180a105160a4a05fc01d016b02d411d80bf06b603aca0d957b275e4954017891d077201d205fd07f016a03ac11d941b005e056c1119255067d02de289845508e902d6017823b0f7a098c0e38356816702cc69685271a4102ce29682e68163058456240af80de1af425c8491091e01bc0ba83770846543412840a988e611c403a40a5abf22a7204ec37f05861b3433c409981322a1453d809d013f14ac00f409d813a29ec04c8a850a6a29e427a8406813b02645428a7b0a56007c04c8a8514f614d453c81bb09ea152a04cc099283e29da04cd22b0e7229fc20a8099076a007a04cd22b0a5a29e2048cac300422c5a046c377066a0adc1cc86bd05661c1437f840126ca077c17540858752381a041c6a31c8101f63508da080f7104c5aa406d8e2a0b4a034c085025901262a18406805f0e4400e8392805714342878076803b007439a838b000a00ac1c68299283e48ac937802f00de1af403482b70d6e00cc0248c7918e6312461c83c3013d01261b3872518120e8c60a402f87160074937922b03b61cd4015838d005e2a54a0f8a8b07861af40348a9920ee2a6c14c82a5056e0abc54b860b070900be00e9077071649bc002802b00790076036806f24aa1adc036806f036a0e2c002802b03760e3401782a505620adc0248367003a306a024d15702fa099c04180490065007600286bd05320d9c1558c150c760074019807d060a482c0e78c112992164429788a10dfd007603d801d0b220272036c02b153a00ac0dd88ba807b2a1c5398365153500d65d58b1c805706ec1c5838d053200d40aa802b00de1af4036803d054a0adc35b811b053e001402b93b7011a48ac049848d09ee096404380910131021e27b848d07f6115c0434099884a24b46df8803009224e42c8807a8123024404c872506ce0ce40b485290e46379204cc1eb20123bb41c1837d12923392049c26b06ce0d8a048c5eb20f23c4c7e3900902d207ac155408da38a4eda036c5d7005500f6015819300de0e2c1c6803c805700d41c5838d0056064cae4803d807a015a015c02b006a05540dd838b1e3e0234152811b00da425482384570a4902361c58ff8810705f4133870480571cd401a815507160e3491593b700ae086c0fe8ef7213a00ac7a0405787420b7a01ac05707160e34002803501060e840c9808d03023edc1888fbe811b0e3401a80830742064c83f838d071600d4177800500ae024439a9077054a0adc0118ecf06fa1e9453a872500d20b8c16e81eb245e3c3a041c03507164c8c046808306ae0264048c2a500db008c2b8806c8107072c041408d87160e34037803d854a0a7a01ac38b000a06d402b80f1071a40ac16e8035043602340c98fa501222c1403795270079024626284cb208a2894821408d806a023402b838b000a0e3481582dd0376010c7e3801f01263e945828099034a0a0c297809081331cd4152909a81270e34815838b000a23d43b787630376007c16e8143032e3d4c0498f690a4e14a429581db018a48ac1378091853e2a1201ac08d00ae0e2c002838d20560b740a18eaf03760b7c8048193032e010c7e38f53003e03ec47a80931ed21dbc3b985270a5214ac8238763006a076c0628f0d245607ac07690950c922c4a046c057071600141c6902b05ba02340f082de811b0e3420e806f07160d6413c93af036a06ec078821b2646330c14181fd0fe20d6c1ab9115079e064c346869914f60b84271918281070a9466140698daa01a402f407d850e1a143468069840a1bfa02dd30907e5015e02b8f83071a0c447bd40579ee6015c1c5838d00d2016c7c1406981e2053c3f8821b00de0a7c1838a270d261a3434c837b07a604b426c405b80b601a2036c37d156101a61c5800500ae064c7b38345071a3dec991835b06063dbc16d8a7480b70a9498440579f063d7c1c6844e809340ac82286e5209101163428e2880873f1c0c08f82807b3c340c58f828073141c08d403398fa0d9c60b403180420582016c6310c562e9200ec5a124b2221441c816680371b041c0840f2a91005624c80152846189c03786bd1d9600c40cf81bb036a006c7e2903303023e0400e926708ae0bac08d833103be49449b280a900710076a118627054a548417e839080373f2c81e8345002a01bc01892db2846189c00d8f39037606d401980d1005a06f40dd872d012e038ca1188e5025e0072019c72d055624b41c1852b181900c60cb8f3880373ce41a28ecb00de005496d94230c4e) (q (ReplayFast.packedGroup 6 0x4954318803303763bb406e800119c631fc6d4823106ce0d3c0b4804709e10006318853d000203743058f29182e32ec29b8ca1020a116402440dd827e05d40a18153046205a423d4033884a00cc09f852b02a500ce0378377000a0d9c671836700de0ddc14c8395005e06dc0da897b0066037424594a081c757b458e409d95c61edc04e941f082102760bc8d8101c632bc1b3809d188d038e037817901c6223c3a2925906e635b2071cd812baa4a1c5bd4025a3fa48ac39b941f03760e9401280e303890096056947d033e0094a4340cda83e05bc299830c8137191430d823701361012052c0a51639019654e801f066a0ddc0a4860f0a9a2bd492c8885226614a456b83f92992073c2e88f4326ca0aec5588693059a3cb401182310c62211c1728b13158a189c0a6405986ee157401a8b1d0292183c35280cd1a71012660381e5192a248c0f28c9502160784024872503be322c4ba81ee8093078432a81df03da04741ed92bd00ca43fc20184db043e48f402484631412016208ec2c903ca04720f0c1f7191d077e0ef8c9103da07846478643056e50aa0f0c1df1922079464a81e1124507ce34f935f2b1e52820efc1df0b5607e40f28c9502161a7c0f987250b5a528464741df83ca3254085869f0d9a2f0c0fb8c8f0c1618b40fc81df248907e60f681e5192a0e0c0fc41f783ee322423081ec83f33cb415541f783ca247c64a41f3aaba16ac2c582aa83df078464840838d72020a0f6c1e5192a320c29b8c8683cb321ca0f8c83245614cc16441e183720ed427f811d0591077e1b48a9e823b178464a41058d9a5284873869d1126203408240eb8a5a2b42059c0b31a6d02ee0b4811c815f508c00981a480531c5c0218ff50e2e03ac05d8029015e077c1fe8ee10422170421d887e83bf1c5c7fa825104c2445c1c4830900dd072e2f6860104c9071e7d69047039601bc35e922b038e04c4021854b091a12d491c83fb039a0e5cb0d81231259073617d93a501ed072e0e380430a96007a0e3c0131c9500b683b802c806741dc01940aba0ee02aa043d077010d00f683b803c812341dc04841c3a0ee27c20e0d0772c0106fe83b905c836341dc72a4085a0ee02120d6d077100506ae83b8e44835341dc2b74197a0ee476a0c8d07718ad063e83b8c48831741dc6514185a0ee34920c0d077163505f683b8d4c82f341dc6bf4175a0ee33820b8d0771b8105be83b8af282c741dc54d4161a0ee2b920aed0771621056e83b8b1682a741dc6d3414fa0ee35720a4d077163d051e83b8c38828b41dc6404143a0ee31f20a0d077175d04fe83b8dec827b41dc69d413ba0ee350a09cd07716dd04de83b8d82826b41dc6bd412fa0ee3522096d0771bd504ae83b8d30823b41dc6d54119a0ee368a085d0771925042683b8d3e820f41dc29240398a1600e2082c4f5000618a491c41039566008456840fb9896149c62c40f98a7e0642071c1530345036e08182d50495036656b8b1307862b9a06bd0450a7e3f6a06ac0f7005d02de2a7863305c9020e41587c92bf23de404140b586ce041204bd61b07760eac19889bf215501e638e871f0cd619b42ec80790699024e2c885a10b56033a045c6312bb101ae30580d480d337c457a40598216152a028c6bd00d5012e29a81da806300c406c89ac8087010c017804b008600740da81b700a20164037933d01ad0166002922b24aa1adc32c805907a2024c06b405991464c240834051808648ac0258051002613dc1fa84da80a300140dd801d036a06dc03b80f7044601bc00f80b504c6508c04b862700a21cac78780e320b90146111801d04da098a025c043002606dc017805100e9010e1c480130baa12640dd801f2456010c815836f02322c7454e832506ee0312021d22b06de063c11a4013803a065c02180130932035a009c059032e0074021828d0026064c0dd81b500d2007c025823504724252034c02f032601bca798059032e0074021828d066a48ac04583d100d1022e0dd81970d7a477ca0592b10bd217bc05b40698126001202cc1bb032e0074021805d051a0164a0f83d12635016602e828d07a203c2021c08b06ee06d406d8013032e064c0dd801d036e01bc03483cd008601dc0f98059212901a603782351e6a01a206dd1fd0e6a48ac07d40a18bea4c9a045c0f92612065c00e81b704c6193c451802e80d3080484a954f07990166099865105c20a4c26884d70486051a021c08b0abe010c4ce9094808718d430080590c9607dc36f83d3014201a409784d880270424037811d01b6065c0db80f700261964939948f09ee123412c4013832e0074084806f032653cc06d81bb00260bb4021412985560bcc5cb4043851a3f1c094800480270a3403794f3008648ac0098fc702530a5c0944043a76e010c0094129855605a41b38b3b171a2e2c0d786ab1711047606d802e809747d40258022823314ac6fa404b8e72507c94e81190e6a047488f85f906b604a42948a8b15a22b3c550804b15a504a65528af1151e2bbc0258aec823b04d41ac81da823314b42938ac8821300740cb80db01f2008c0db8297005e087498481f9020f193c13140f9832e196206dc37700de065c00e81b501b648ac8fe873501f203ee75b813481b700740dd8193032e0e241bb806f00aa00448158fc71ea63e0c84a80db01f6050c21f92df0ece) (ReplayFast.packedGroup 6 0x14b40b84003805e089c01c800302be0ad492a811b00560d2a001c039000600bc93892db1656445a01cc003054a08d48234003854a00bc0018035046a00e40af84f7023500e600e83af01ae0102001c2b505f2123c113927125b62cac001810700f60ec4022815f1449000e00e8039000501f629e83af0f6d0196017804b072d016602180348097012c915805880bf03e4222404b809601661b784990069012e1bb806f070e02648e2836f054a0adc0258023046a26b486e81c2809f0cd41b6802e808f1edc01ac02703b5005e010802703b6005c58e92a1153a0b0c01a823506ee008c19a86d900ca2c2c31085ab03c62364905859106062c4c349869925aa15d42c74035804e076c00b8b1d254255740328b0a802f0ddc0238b0b000a005c3138149006a008ca9081cf071d00d654e86c700420b0c3718377008e2c2c0028017083600d40a4869f0c16234c31880590a3a4bb4492825d1d6a2bd400f829b053a122427584e91bfd011e0a4869f0c16020c0104027808e009c0278b1d00fa2c6402f8377000a005c8368047004e12f40278291163a01f458c808b003e139c0a4860b006a0972045c04f008e01f40138b19163a017c1bb8005002e12f4148906d0a3a0164585405f80be01f602380270292013c58e869f097a0a4401082b700fa118456b808b00462bd4241840b153a2b5c31e823102921c3c161808d26d211ac585832110c9023656b863d162603647fe408b884201f2041d55d00462a7411a82c320da005cad4405f804e011c58c804f163a05240108099037e515c441805f006a1884033c0831539017e02380270292008404c9457110620ac052804f804e011c02f81bb01fd009e04582bf00ce008444d8099004e02342e5825500ce008444d8099066a0ddc1bf86cb0c5a439c449888f10721d14027853524b22baa013c0670042226c04c808d06ee41b4047802701d9023e010889b013241b40338377008e12f432a80270a21019e010808f0046024c54c94530586019c0dd809107021b2c31d90e5111e011c0e1834701320ddc44887d1112620e4118870f00220e641918333063a0c6c09380fd040e07ac0f48b0f036626b4305829d03aa230c46385910b562c1c3528bf10b46241404a90a48127019c0dd80910042023c01183810d9618ec872888f008e070c1a3809906ee224441581af0d3e0e6419186e901260dd44d640918042023c01183810d9618ec872888f008e070c1a380990e8a224c41c8299056e26b430589550b2216ac92c80cf035e2c1a047c0471e5a14e4073407d803e14bc00f804712fd017e4bf801e808f4a7439c941f004a007c075941f008e2b4c2998af0808f03343058025003e1cd4a0f869f0d8a139c023871b110620ac37385990a5a2b3a029c05f00a601f2045c53502dd01f600f949d00d30524295816e80a752740108053004608d4046891b0131014e02981db0c8a3a1cae785c30b8a16c430d8557054e111c03a832b10e5014ea4e806900fa2c2c3078a9d1d0e0084045802300a60cd44bb9259293a16c45898591110a44cc43d91d103e22b5a029c60f004202649ae918900a5022e046885d013101f6a4e8a9d056e008435681d30b724da401186ff12ee2c4c19181bf09c101a602f80678a5e007a02fc0a91919014e04d94cd2b9d008602580671562527402580671562014c00f806b00d21e945558021082a0124144805e80cf01a4033406b80a6007c025823300a606ec00f406980a6007c025806907ca076a034c04b22520f1c558404b80a6007c0478aad009601a4558807d08c22aac316801700d605943fd407d80d2019c558406980a6009400f4061a36e488c03e404b80a60184029801f0096014c00f845900cd014e0eb8053283e2ac2031c3a30e490186555846b003d011e00b8047007a02648368ac90d3e182c57583d91195011e01e8099008e007c34f935f0a522214899801706c2189c8368acd0b420e3c0e795210e6a2252023c0471542018c025c1b91561011e37181b901ce01a400b803d01321b8c28e906d0a6e2a7458586c700b1005e00b802100961954081869f007a02649af88851072232c47394fd1575005ea0f86e3016222ac21f804b0d3e1c240d8803d01320d849af8885110621f43dc913310721f44415908501ba234c5588a9d058602440e48f2d004618c411892e30116214c023864915ea1024172816d02d62fc42a8822d002e2c2c13d827d03c61aec3108cd30532130470b81cb047a018206ec87d0b92507c31686c121ca024679682348097195404886e3283e070a023c033162500f60238365007a1c9439a81ab01ba2a84552852b00821e9c02540dd808e0d9401e87250e6a018c0d54047807a05743718735038500f616b80dd05ae15dc082804703561a8c91781e7141a008c0f5803c820b1a8c30581052b0e5402082c2d701bb0c9401e404782ba03742cc86c10dc618b40b78163008e294c04c8023064a4e3491785370782079c70e830c81bb05742cc86e30d460264023c72d02c6070c52995fa806706bc54a80330d3e20aca8083230b3218b40358361005d00ce2cc885b02cd000603780010282126492a804705550006000941f006605f401284250a52054a019c06f05320ddc1ca80010bae06e4212806f06ee507c021809d0066011e1b38004806714b4650400180de)))) (q (q (ReplayFast.packedGroup 6 0x10940d6869f004e332c6078cb5003200dca5081f30a6e24b43928229193500de0138ccb196a016ca9e4035884a06b41b3851500e24b42013c425035a008e1b380668043017429b81af129608a40398c5c803f074463240179966312c1be8b7e801f005c00f816f001e0524046853502c1007e00b8069001f003c83a8034801f003c03d4017802e008c00f80208047000c010800f00a637d2010c00f0042009c83a8021801e00dc589806d15ea02e40458b0b0a9a183c92c88851076000c01080590126020c2c88023299225640e78ad700b6023a01bc00f01720164001800b0192011400180210aee2c7434f8af50e122c2c87a860f2c4e0164007806b2a42008c54e80372b160b0c28c8804808b003c0508052801f003c00bc0030069003e00b804f002e003c005401f808614ac1d7801e802f000c00580212456005c2dd800b2456005c022809e809f013c38a86d90086019419e848702e641fa034c069003d023627a83b48113002c08685e502020c1a016c0cb1f5213148284025808e009424686dd0e6a47d488f813b005a04e42f48599011a4ff426e83c121960fdc272899b02121ae4044408d824a051c1618eb0804b009409e85270309019e02c8004808f41d4a0f80671a5e48ac04e852d008d019e01284250a4e48ac04e4003a4aa01bc83a80590056000a02cc37706de002a01fc377017e00ba01ec62b022900ce734853f1d8900c606f80e11df1009e03d8034801701bc0628035007a0164915836100ce008c005889d09f2093c36c8237054a3cb4067813111b61abc2d793eb12b600fa005c06f006a00f402c80c506c20084915800b00ce008c11b82a51e5a070c07380311d3218bc43e85c9004e13d4233846d019e372c098807712b6024415c8033092d009e06680648017019c0118f2d0042009c0058053011a007c0e180e703ce036444187c90fa2036c2988a9c81b71a9c1608cd7163a1b1c192831f001a0ba206cc0532506070a033c02104de08d443587e71112225c06c806b00a6070c010826f046a21ac3f3889711121f8407191b72aea019c585405380a600d206cce9902924e8c0b140cf833e07642f3810f107900f6002806f018a00841b280cf00de00d4062922b037e00841b2803d03020f9404f816e819f00d49158053038503361a595bd0ed5014e36c80528197130c7d5400b8842002a029c053001503268c6800a8063195401840c787c2002a026c655009902fe1ba800a81730adc00540b58caa0a3a059c439001502c6aaf800a815319542df40a78caa1eb2052c65521910286162800a81371ce40054099a276002a04bcb5700150256194800a812755cc00540918caa429a047d5e500150236aef800a81174da400540898caa535a041d4cf0015020632a8e1280f74e04005407990be002a03ac643001501b631f800a80d7186c00540618caa194a02dc45b0015015632a85c68083109c08340398a7a3c4201bc70f006d00ae1b780be8017002c0dd80250a7a0ebc3db803506de000e00183948017002c91580388017015492a800b00b600ac2908041016a337a020c0411b7d016e4d6800b8072015424686d909aa002c076802b0082331433d8c5e8017123436c84d509f21abc005802b1b86337c02d88db272e0f049a88c7b0da20b0c58c836702d201e4442887d066a44cc8428bc9069a16442ef857a80b73414005405580de2c6403780ec808314ac005403f8c96010c1e98e5d02460324063934b014228642208133033500e601c941f016500e61ea805c801700fc6c4805507aa01546ac800b0a4200fc6c484e700561a7c62980410072220c415815122f62f942c887351b3201842d58d9280830104015403f8a7a015401f400b8056002c020c06d00d500fe3db8aee8017002c65c805518a601041f1836d066a517c01f93b700b5010694383e28017002c94e807480170d04629800b06fa010203acda518a60b0c02a8d590da6558c01c406b80d632e202ac05500db49541f1405599720154015806b86ce2bba02ac03910fa42145778cb900560d9c02a91f50ed9015665c8c530056369433d8aee807300ac8db92c91b2600e4681404583760ebc01a4041970e42646d240398072011402a804120d6077413b88ae80ab00e402a906d20d647e4112806d0112173c324806a80db41ac8fc822504b50156022906b23f208941dc825b00aa020403a4055877a045a022d06d0072011422c805501960f32035c55900ab01bc01a4045a0d607741de86b9008a147413b84b102b205fa022c0390165010628e80b2807341b401c8715091a47e41de86b900821b649f591f7090e15048c240418072123483591f9044a0ef435c8041096e011434686df0b9e022485a823b221901161de848d0d72010425b80550e2a47e4907806d0496137c04482d1009a160416340418e2a4804246906b23f2089435c84f709f63a5c03b86df00da092c16880e503120b1c07a80b90c921ef48598353014d00e68368039008247e483586b9077a41b402287351d2d011624684b700721c4c36e80da808341b41de86b90db213e49f58607247100e6015806f018a01ac54b889b163100ae08c802b02e206a4294812d283e04ba015c025025a00ac1f2852100860e9427e8501038200ac021809700de056a015c02b025a04d429a81188057507c0978135004a) (ReplayFast.packedGroup 5 0x4b94219804100360044077924e802303cc1fa80a9089619840084017800e00ac00f80070036003402e941d032a064c99a8fad208e415c4728039004e131421f8023218a00c400b810107ea0b82006d41d0326520401d8fad20ae00347c6401b803e001c18b8019003610ac7e58043283a00e4013802520ad006e0038043003e0c5c0cb801900720084083801b005300549db81a48043007c003941d004e00a447280f308ae00c42739057085a10cc0104031803e009c4728007004604dc07d860b06ce01fc01e80f1003a0bac6bb81f50f3d00a67298ec5004b05a427380231abd008600f802711ca01bc35e8007034e00a435f86e1034242e40898155045e008403b82c3035e4eac6b086090d42168401884e7004a04dc6af83670a2e1f72018cfc904ba02ea014c01f004e01bc01480d31f923c5424e805103060012014c6bd09ce00940118481026e092c25b836705ea0012013c09d0a5e202a012c4e7004604dc6af80fb0c162e0c34f81690d8e0b0c4418e4f10cd008e295898e8037041c0144011836e0352004c18b004a04aa003c003000e007c00c800b0046041c20d842d086a08fc7ba830100360bec49d844506aa11a47b6814b02f63f747e783ed041e00240538fdf121600c402580108013002479882950ea61d7ca9d40078016007c00c802300660664003803701ae520405380e9015a009c26d802d010a3bb403280170c1619d407b862d110a115c1fd88390156197442594070532098a003c0330016008c8fe80d1006a041c47284f7000e13ec0de40358332029c26d88e4805f0164017400d898a0032019c033256a002a019c023020e10b401a80370046007c00c8107085a002c35e803325ca10cc2f28649034601940618371172646e201ad3350402008c083800b0d7a007c00c8035290210cc01b803325ca1794022812100ca071491581cd010e0182022c01f00aa02f402f804b1e623f947e8801104e602d201bc0230946016405e4035809a187c2019204804f507c0564023806a007c013806f0d7a008c01b8007030e0404001950c806f000cb168081069100d6725801f00060062013c06f003e3b8c013836d0031009e725801f1dc6001c702402380b23ce200fc059003d00860108367165e221c3c9818d02d230f42978c58804306440a28535031d007e0378335005d006e003962c8033109417681ad0032008c6654019884a00641b392d110fa421440e801b035e0bb40138f51025200d428a801f004222344a580b9045e034404c4019884a1a7c013804923f622143098019091a0bb465a853719360fbc392849b220602dc03a822f017241f4496402785da)) (q (ReplayFast.packedGroup 3 0x540ce812500de047c0e38e270011001602180288003000429e87b7000200141d740098e2e10dc79c4007802a0672002c1bb0003007c003800d000a0d841508389018247f439a941f2456000405283f5048207fc0098057005a0042002c00d003e011c00480048023063c01e8c4280130034a0f801f001a41d400c8011001214b4006922b003e41d400c8529029d00260069075003e0022008c00d20ea0d9c0088c090e6a48ac392830f192d00460068735001a41d41b38062801b00340218006801b001c00d806f003e50740068017020e10b4972801102ee028c00e80591ef9004600f8007283a01bc00b8107085a) (q (ReplayFast.packedGroup 2 0xfc0374003800a00040018059001a025a002c00500b20442001c0010bf21804002800300b2001c79c80b30dd5001e00585ff000217e406382ea800b00140038407000e00142a2807c800f01bc0178001066200140ab8095020d00160028006801b010c000809b015e002602d88e4800f00249db80068013) (ReplayFast.packedGroup 1 0xf0bae0164000800301720e52001c0010376010c04d80090002002c05c80032af601ac02c807901623b94300800705fa0222001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33059 : (runProg 6 (evenMask 217) (s33059,get4 s33059 0) p33059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h104 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7588 u95 95),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z4650,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5414,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2750 117),Z6022,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R Z4796 u78 78),Z1158,Z1158⟩,⟨Z2083,(R Z5508 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z6434 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z4888 u78 78),Z1331,Z1331⟩,⟨Z2275,(R Z5680 u109 109),Z2275,Z2275⟩,⟨(R Z3101 u128 128),(R Z6825 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z658,Z4494,Z658,Z658⟩,⟨Z1568,(R Z5285 u109 109),Z1568,Z1568⟩,⟨Z2645,Z5815,Z2645,Z2645⟩,⟨Z3427,(R (R Z7141 u46 46) u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,(R (R Z7687 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z4683,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5446 u91 91) u109 109),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6162,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3963,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R Z4815 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2174 106),Z5539,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2948 57),Z6542,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4306,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1367,(R Z5193 u91 91),Z1367,Z1367⟩,⟨Z2388,Z5721,Z2388,Z2388⟩,⟨(R Z3183 u46 46),Z6899,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4533,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u65 Z1692 65),Z5303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z5832 u109 109),Z2677,Z2677⟩,⟨Z3489,(R (R Z7256 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R (R Z7772 u46 46) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4713,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R Z5475 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2834 117),Z6242,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4036 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R Z4846 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z5566,Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z6682,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4354 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R Z5217 u91 91),Z1447,Z1447⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5742,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3323,(R Z6978 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5326 u91 91),Z1765,Z1765⟩,⟨Z2707,Z5848,Z2707,Z2707⟩,⟨Z3547,(R Z7353 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3831,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1119 86),(R Z4775 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2064 104),(R Z5491 u91 91),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z6334 u46 46),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4206,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z4872 u78 78),Z1305,Z1305⟩,⟨(R Z2240 u111 111),Z5584,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3050 u91 91),Z6734,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z595,Z4406,Z595,Z595⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨Z2581,Z5796,Z2581,Z2581⟩,⟨Z3376,Z7053,Z3376,Z3376⟩⟩,⟨⟨(R u86 Z903 86),(R Z4624 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1815,Z5389,Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z5866,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,(R (R Z7482 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z4658,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z5420 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6054,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,(R (R Z4801 u78 78) u91 91),Z1167,Z1167⟩,⟨(R u57 Z2100 57),Z5525,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z6450,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4270,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z4892 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2280 106),Z5690,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,Z4505,Z666,Z666⟩,⟨(R u96 Z1644 96),(R Z5289 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2660,(R Z5819 u109 109),Z2660,Z2660⟩,⟨Z3443,(R (R Z7157 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R (R Z7701 u46 46) u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1954 104),(R Z5453 u91 91),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2806,Z6174,Z2806,Z2806⟩⟩,⟨⟨Z228,(R Z3984 u78 78),Z228,Z228⟩,⟨(R u86 Z1212 86),(R Z4820 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2178 106),Z5552,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2955 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4326 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1415 u32 32),Z5201,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2403 47),(R Z5725 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3207 u128 128),(R Z6923 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4542,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1724,Z5307,Z1724,Z1724⟩,⟨Z2684,(R Z5836 u109 109),Z2684,Z2684⟩,⟨Z3498,(R (R Z7277 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1103 86),Z4721,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 Z2007 104),(R Z5479 u91 91),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2844 117),(R Z6258 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4040 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 Z1254 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2200 47),Z5570,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3010 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4362 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,(R Z5221 u91 91),Z1470,Z1470⟩,⟨(R u104 Z2498 104),Z5748,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3337,(R (R Z6991 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4605,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5335,Z1789,Z1789⟩,⟨Z2714,Z5852,Z2714,Z2714⟩,⟨Z3566,(R (R Z7391 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3839,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1126 86),(R Z4779 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u104 Z2068 104),(R Z5495 u91 91),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2916 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4220,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1311,(R (R Z4876 u78 78) u109 109),Z1311,Z1311⟩,⟨Z2259,(R Z5655 u109 109),Z2259,Z2259⟩,⟨(R Z3074 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z609,Z4414,Z609,Z609⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨Z2601,Z5800,Z2601,Z2601⟩,⟨Z3386,Z7072,Z3386,Z3386⟩⟩,⟨⟨Z928,(R Z4629 u109 109),Z928,Z928⟩,⟨(R u4 Z1827 4),(R Z5396 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z5870,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3601,(R (R Z7511 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R (R Z7642 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4670,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R Z5425 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,(R (R Z4806 u78 78) u91 91),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5529,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,Z4291,Z436,Z436⟩,⟨Z1346,(R Z4896 u78 78),Z1346,Z1346⟩,⟨Z2285,Z5704,Z2285,Z2285⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4517,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5294,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2666,(R Z5823 u109 109),Z2666,Z2666⟩,⟨Z3455,(R (R Z7201 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7732 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z4698,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1963 104),(R Z5458 u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2810 53),Z6190,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z250,(R Z3994 u78 78),Z250,Z250⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4825 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2183 106),Z5557,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2976 121),Z6602,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4338 u91 91) u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1431 96),Z5206,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2409 47),(R Z5730 u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3233 u64 64),(R (R Z6945 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4550,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u106 Z1743 106),Z5311,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2697,Z5840,Z2697,Z2697⟩,⟨Z3505,Z7297,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R (R Z7826 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1108 86),Z4727,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2016,(R (R Z5483 u91 91) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2848 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4046 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1279 121),(R Z4855 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6716,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4374,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,(R Z5227 u109 109),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5752,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7007 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z879,Z4610,Z879,Z879⟩,⟨Z1796,(R Z5365 u109 109),Z1796,Z1796⟩,⟨Z2718,Z5858,Z2718,Z2718⟩,⟨Z3575,(R (R Z7422 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z4783 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2073 104),(R Z5500 u91 91),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2921 57),Z6374,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4230,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z4880 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2267,Z5662,Z2267,Z2267⟩,⟨Z3087,(R Z6775 u46 46),Z3087,Z3087⟩⟩,⟨⟨(R Z621 u15 15),Z4420,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1530 96),Z5267,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2609,Z5807,Z2609,Z2609⟩,⟨Z3413,(R Z7098 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z941,(R Z4638 u109 109),Z941,Z941⟩,⟨(R u4 Z1838 4),Z5400,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z5958,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3620,(R (R Z7551 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R Z7666 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5429 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),Z6118,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3895 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z4810 u78 78) u91 91),Z1182,Z1182⟩,⟨(R u106 Z2164 106),(R Z5534 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z6514,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4301,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1358,(R Z4900 u78 78),Z1358,Z1358⟩,⟨Z2313,(R Z5717 u109 109),Z2313,Z2313⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4522 u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5298,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2671,(R Z5828 u109 109),Z2671,Z2671⟩,⟨Z3470,(R (R Z7237 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4705,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1968,(R Z5462 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z6226,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4026 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1226 96),(R Z4842 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2187 106),(R Z5562 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6646,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4346 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1436,(R Z5213 u91 91),Z1436,Z1436⟩,⟨(R u47 Z2418 47),Z5735,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z6967 u46 46),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4592 u109 109),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1750,(R Z5320 u91 91),Z1750,Z1750⟩,⟨Z2703,Z5844,Z2703,Z2703⟩,⟨Z3540,(R Z7339 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1115 86),(R (R Z4769 u78 78) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z2058 104),(R (R Z5487 u91 91) u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2881 u64 64),Z6306,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4192,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R (R Z4868 u78 78) u109 109),Z1290,Z1290⟩,⟨(R Z2236 u111 111),Z5580,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3028 121),(R Z6727 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4390 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u95 95),Z5231,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5792 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R (R Z7030 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z891 86),Z4617,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1805,(R Z5382 u109 109),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z5862,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,(R (R Z7452 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z4790 u78 78),Z1151,Z1151⟩,⟨(R u104 Z2079 104),(R Z5504 u91 91),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2928 57),Z6406,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4242,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R Z4884 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2271 106),Z5676,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3094,(R (R Z6792 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z653,(R Z4481 u109 109),Z653,Z653⟩,⟨(R u96 Z1539 96),Z5281,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2623,Z5811,Z2623,Z2623⟩,⟨Z3420,(R Z7124 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R Z964 u91 91),(R Z4644 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),Z5410,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z5978,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3637,(R Z7574 u46 46),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7595,(R u1 Z5 1)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5416,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2751 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z4797 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z5521,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4254 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z4889 u78 78),Z1335,Z1335⟩,⟨Z2276,(R Z5683 u109 109),Z2276,Z2276⟩,⟨Z3102,(R (R Z6828 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z660,Z4498,Z660,Z660⟩,⟨Z1571,(R Z5286 u109 109),Z1571,Z1571⟩,⟨Z2646,Z5816,Z2646,Z2646⟩,⟨Z3428,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7688 u95 95),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4685,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z5447 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2787 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3966,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4817 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2175 106),Z5540,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2950 57),(R Z6553 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4309,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨(R u106 Z2391 106),Z5722,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3204,(R (R Z6900 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4538,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u65 Z1698 65),Z5304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2678,(R Z5833 u109 109),Z2678,Z2678⟩,⟨Z3491,(R (R Z7261 u46 46) u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z4714,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1995 47),(R Z5476 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2835 117),Z6246,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4037 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1248 57),(R Z4847 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2194 47),Z5567,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3001 57),(R (R Z6686 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4358 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1449,(R Z5218 u91 91),Z1449,Z1449⟩,⟨(R u104 Z2491 104),Z5745,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5328,Z1782,Z1782⟩,⟨Z2709,Z5849,Z2709,Z2709⟩,⟨Z3550,(R (R Z7361 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1123 86),(R (R Z4776 u78 78) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 Z2065 104),(R Z5492 u91 91),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2904 104),Z6342,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u68 Z361 68),Z4210,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1307,(R Z4873 u78 78),Z1307,Z1307⟩,⟨(R Z2241 u111 111),Z5585,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3052,Z6738,Z3052,Z3052⟩⟩,⟨⟨Z599,Z4409,Z599,Z599⟩,⟨Z1506,Z5259,Z1506,Z1506⟩,⟨Z2582,Z5797,Z2582,Z2582⟩,⟨Z3382,Z7058,Z3382,Z3382⟩⟩,⟨⟨(R u86 Z908 86),(R Z4625 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1816,(R Z5390 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z5867,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R (R Z7617 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4662,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z5422 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z6058,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,(R (R Z4802 u78 78) u91 91),Z1174,Z1174⟩,⟨(R u57 Z2102 57),Z5526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z6466,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z4893 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2281 106),Z5692,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6852 u46 46) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z669,Z4506,Z669,Z669⟩,⟨(R u96 Z1646 96),(R Z5290 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2661,(R Z5820 u109 109),Z2661,Z2661⟩,⟨Z3445,(R (R Z7166 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4692,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z5455 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2807 53),Z6178,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z237,(R (R Z3989 u78 78) u91 91),Z237,Z237⟩,⟨(R u96 Z1213 96),(R Z4822 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2180 106),Z5554,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),(R (R Z6586 u46 46) u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4327 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1418,Z5202,Z1418,Z1418⟩,⟨(R u47 Z2404 47),(R Z5726 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3208 u128 128),(R Z6928 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4543,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1734 u42 42),Z5308,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2690,(R Z5837 u109 109),Z2690,Z2690⟩,⟨Z3500,(R (R Z7286 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,(R (R Z7802 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1104 86),Z4722,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u104 Z2009 104),(R Z5480 u91 91),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2845 117),Z6266,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4041 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1268 121),(R Z4852 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2207 47),Z5571,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3011 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4365 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z5223,Z1471,Z1471⟩,⟨(R (R Z2503 u111 111) u128 128),Z5749,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3339,Z6999,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4606,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5336,Z1790,Z1790⟩,⟨Z2715,Z5855,Z2715,Z2715⟩,⟨Z3569,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1127 86),(R Z4780 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 Z2070 104),(R Z5496 u91 91),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2917 57),Z6350,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4222 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1312,(R (R Z4877 u78 78) u109 109),Z1312,Z1312⟩,⟨Z2261,Z5658,Z2261,Z2261⟩,⟨(R Z3075 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z618,Z4417,Z618,Z618⟩,⟨(R (R Z1526 u22 22) u32 32),Z5264,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2602,Z5801,Z2602,Z2602⟩,⟨Z3388,(R (R Z7081 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z935,(R Z4633 u109 109),Z935,Z935⟩,⟨(R u4 Z1828 4),Z5397,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z5871,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3603,(R (R Z7530 u64 64) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R (R Z7651 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z4671,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z5426 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),(R (R Z4807 u78 78) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2123 121),Z5530,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,Z4293,Z440,Z440⟩,⟨Z1347,(R Z4897 u78 78),Z1347,Z1347⟩,⟨Z2287,Z5705,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4518,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5295,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2667,(R Z5824 u109 109),Z2667,Z2667⟩,⟨Z3456,(R (R Z7214 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R (R Z7737 u46 46) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z4699,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 Z1964 104),(R Z5459 u91 91),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2817 53),Z6206,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z3996 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1221 86),(R Z4838 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2184 106),Z5558,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2977 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4341 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1432 96),Z5207,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2412 47),(R Z5731 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6957,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4551,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1744,Z5312,Z1744,Z1744⟩,⟨Z2699,Z5841,Z2699,Z2699⟩,⟨Z3506,(R (R Z7306 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3809,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1110 86),Z4729,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2022,(R (R Z5484 u91 91) u109 109),Z2022,Z2022⟩,⟨Z2857,(R (R Z6292 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z330,(R Z4047 u78 78),Z330,Z330⟩,⟨(R u121 Z1280 121),(R Z4856 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5577,Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z6718,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4378,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1479,Z5228,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5789 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z885 u22 22),Z4612,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1799,Z5366,Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z5859,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3577,Z7429,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z4784 u78 78) u91 91),Z1135,Z1135⟩,⟨(R u104 Z2076 104),(R Z5501 u91 91),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2922 57),(R Z6386 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4233,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1319,(R (R Z4881 u78 78) u109 109),Z1319,Z1319⟩,⟨(R Z2268 u42 42),(R Z5672 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3088,(R (R Z6778 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z637 79),Z4469,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1531 86),(R Z5277 u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2610,Z5808,Z2610,Z2610⟩,⟨Z3415,(R (R Z7106 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z944,(R Z4639 u109 109),Z944,Z944⟩,⟨(R u68 Z1848 68),Z5401,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z5962,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3632,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R (R Z7672 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4678,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5430 u91 91),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6122,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3930,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1189,(R (R Z4811 u78 78) u91 91),Z1189,Z1189⟩,⟨(R u106 Z2166 106),Z5535,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2945 121),Z6526,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4302,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1363,(R Z4901 u78 78),Z1363,Z1363⟩,⟨(R Z2320 u46 46),Z5718,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3180 u64 64),Z6888,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4526,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1659,Z5299,Z1659,Z1659⟩,⟨Z2672,(R Z5829 u109 109),Z2672,Z2672⟩,⟨Z3471,Z7238,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4708,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1970,(R Z5463 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2821 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4029 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1228 96),(R Z4843 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2188 106),(R Z5563 u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2981 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4349 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R (R Z5214 u91 91) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 (R Z2426 u15 15) 47),Z5736,(R u47 (R Z2426 u15 15) 47),(R u47 (R Z2426 u15 15) 47)⟩,⟨(R (R Z3263 u95 95) u111 111),Z6969,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4594,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 Z1752 106),(R Z5322 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2704,Z5845,Z2704,Z2704⟩,⟨Z3543,(R (R Z7342 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3828,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1116 86),(R Z4770 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z2059 104),(R Z5488 u91 91),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2882 u40 40),(R Z6314 u95 95),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4194 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R Z4869 u78 78),Z1299,Z1299⟩,⟨(R Z2237 u111 111),Z5581,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z6730 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u95 95),Z5232,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5793 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z895 86),Z4618,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1808,Z5383,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z5863,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R Z4791 u78 78) u109 109),Z1153,Z1153⟩,⟨(R u104 Z2080 104),(R Z5505 u91 91),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2929 57),Z6410,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z4885 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2272 106),Z5677,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3098,Z6798,Z3098,Z3098⟩⟩,⟨⟨Z654,(R Z4482 u109 109),Z654,Z654⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5282,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2634,Z5812,Z2634,Z2634⟩,⟨Z3422,(R (R Z7127 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z966,(R Z4645 u109 109),Z966,Z966⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5411,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2747 117),Z5990,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3639,(R (R Z7577 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R (R Z7596 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z4653,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5417,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R Z4798 u78 78),Z1162,Z1162⟩,⟨(R u57 Z2097 57),Z5523,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z4890 u78 78),Z1336,Z1336⟩,⟨Z2278,(R Z5685 u109 109),Z2278,Z2278⟩,⟨(R Z3103 u128 128),(R Z6835 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z663,Z4501,Z663,Z663⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5287 u109 109),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2649,(R Z5817 u109 109),Z2649,Z2649⟩,⟨Z3430,(R (R Z7151 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7692,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4686,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5449 u91 91),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6168 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3970,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4818 u78 78) u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2176 106),Z5541,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2951 57),Z6562,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,Z4310,Z493,Z493⟩,⟨Z1398,Z5197,Z1398,Z1398⟩,⟨(R (R Z2398 u78 78) u109 109),Z5723,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4540,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨Z2681,(R Z5834 u109 109),Z2681,Z2681⟩,⟨Z3493,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z4717,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2000 u40 40),(R Z5477 u91 91),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2836 117),Z6250,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4038 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u57 Z1250 57),(R Z4848 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2196 47),Z5568,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3002 57),(R (R Z6688 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4359 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z5219 u91 91),Z1450,Z1450⟩,⟨Z2493,Z5746,Z2493,Z2493⟩,⟨Z3331,(R (R Z6981 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z4601,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5332 u109 109),Z1787,Z1787⟩,⟨Z2710,Z5850,Z2710,Z2710⟩,⟨Z3563,(R (R Z7366 u46 46) u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1124 86),(R Z4777 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 Z2066 104),(R Z5493 u91 91),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2907 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4217,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1309,(R Z4874 u78 78),Z1309,Z1309⟩,⟨Z2242,Z5586,Z2242,Z2242⟩,⟨Z3072,Z6740,Z3072,Z3072⟩⟩,⟨⟨Z606,Z4410,Z606,Z606⟩,⟨Z1507,(R Z5260 u109 109),Z1507,Z1507⟩,⟨Z2583,Z5798,Z2583,Z2583⟩,⟨Z3384,(R Z7064 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z914,(R Z4626 u109 109),Z914,Z914⟩,⟨Z1818,(R Z5393 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z5868,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,(R (R Z7488 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4664,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R (R Z5423 u91 91) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6074,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1176 u95 95),(R (R Z4804 u78 78) u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5527,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z6474,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z4894 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2282 106),Z5701,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4509,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1649 96),(R Z5291 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R Z5821 u109 109),Z2663,Z2663⟩,⟨Z3446,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7711 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1018,Z4693,Z1018,Z1018⟩,⟨(R u104 Z1961 104),(R (R Z5456 u91 91) u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2808 53),Z6182,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z243,(R (R Z3992 u78 78) u91 91),Z243,Z243⟩,⟨(R u96 Z1216 96),(R Z4823 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2181 106),Z5555,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2974 121),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z517,(R Z4333 u91 91),Z517,Z517⟩,⟨(R Z1419 u32 32),Z5204,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2406 47),(R Z5728 u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3211,(R (R Z6931 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4545,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1736 u42 42),Z5309,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2693,Z5838,Z2693,Z2693⟩,⟨Z3501,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1105 86),Z4725,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u104 Z2010 104),(R (R Z5481 u91 91) u109 109),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2846 117),Z6286,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4043 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1270 121),(R Z4853 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z5572,Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4366 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z5224,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5750,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R (R Z7000 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4608,Z859,Z859⟩,⟨Z1793,Z5339,Z1793,Z1793⟩,⟨Z2716,Z5856,Z2716,Z2716⟩,⟨Z3570,(R (R Z7397 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1128 86),(R Z4781 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u104 Z2071 104),(R Z5497 u91 91),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2918 57),Z6354,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4226,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,(R (R Z4878 u78 78) u109 109),Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z5659,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3076,Z6764,Z3076,Z3076⟩⟩,⟨⟨Z619,Z4418,Z619,Z619⟩,⟨(R u96 Z1527 96),Z5265,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2607,Z5804,Z2607,Z2607⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩,⟨⟨Z938,(R Z4634 u109 109),Z938,Z938⟩,⟨(R u4 Z1833 4),Z5398,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z5872,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3608,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R (R Z7656 u46 46) u95 95),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),Z4672,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5427 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z6106,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3885,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1180 u95 95),(R (R Z4808 u78 78) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2125 121),Z5531,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z6498 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z452,Z4294,Z452,Z452⟩,⟨Z1349,(R Z4898 u78 78),Z1349,Z1349⟩,⟨Z2293,Z5706,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4520,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5296,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2668,(R Z5826 u109 109),Z2668,Z2668⟩,⟨Z3458,Z7217,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z4701,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 Z1965 104),(R Z5460 u91 91),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2818 53),Z6214,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4020 u78 78) u109 109),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4840 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2185 106),(R Z5559 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6634,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4342 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1433 96),(R Z5210 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 Z2413 47),Z5733,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4589 u109 109),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u106 Z1746 106),(R Z5313 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2700,Z5842,Z2700,Z2700⟩,⟨Z3538,(R Z7323 u95 95),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R (R Z7832 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1113 86),Z4730,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2029 u111 111),(R (R Z5485 u91 91) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2859,Z6298,Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4048 u78 78),Z334,Z334⟩,⟨(R Z1282 u91 91),(R Z4857 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2230,Z5578,Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6719,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4386,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1481,Z5229,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5790 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R (R Z7015 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z887 u22 22),Z4613,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1802,Z5371,Z1802,Z1802⟩,⟨(R u53 Z2722 53),Z5860,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3579,(R (R Z7433 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z4785 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2077 104),(R Z5502 u91 91),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4234,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1320,(R (R Z4882 u78 78) u109 109),Z1320,Z1320⟩,⟨(R u106 Z2269 106),Z5673,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3092,Z6781,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z639 79),Z4470,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u86 Z1535 86),Z5278,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2611,Z5809,Z2611,Z2611⟩,⟨Z3417,(R Z7114 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z950,(R Z4641 u109 109),Z950,Z950⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5402,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2743 117),Z5966,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3633,(R (R Z7566 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7681 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z4681,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5443 u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2784 117),Z6130,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3942 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1192,(R (R Z4812 u78 78) u91 91),Z1192,Z1192⟩,⟨(R u106 Z2169 106),Z5537,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,(R (R Z6530 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z466 u42 42),Z4303,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1364,(R Z4902 u78 78),Z1364,Z1364⟩,⟨(R u106 Z2385 106),Z5719,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6892 u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4529,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u1 Z1663 1),Z5300,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,(R Z5830 u109 109),Z2673,Z2673⟩,⟨Z3472,(R (R Z7247 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4710,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1975,(R (R Z5473 u91 91) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R Z4032 u78 78),Z281,Z281⟩,⟨Z1235,(R Z4844 u78 78),Z1235,Z1235⟩,⟨Z2189,(R Z5564 u109 109),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6652 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4350 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5215 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2454,Z5737,Z2454,Z2454⟩,⟨Z3317,(R (R Z6970 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u96 Z804 96),Z4596,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1755 106),(R Z5323 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2705,Z5846,Z2705,Z2705⟩,⟨Z3545,(R Z7349 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3829,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1117 86),(R Z4772 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u104 Z2060 104),(R Z5489 u91 91),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6322,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4196 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z4870 u78 78),Z1300,Z1300⟩,⟨(R Z2238 u111 111),Z5582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),Z6732,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4402,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5233,Z1498,Z1498⟩,⟨Z2560,(R Z5794 u109 109),Z2560,Z2560⟩,⟨Z3373,(R (R Z7036 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z897 86),Z4619,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1813,Z5386,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z5864,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,(R (R Z7467 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,(R Z4792 u78 78),Z1155,Z1155⟩,⟨(R u104 Z2081 104),(R Z5506 u91 91),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2930 121),Z6422,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R Z4886 u78 78),Z1328,Z1328⟩,⟨Z2273,Z5678,Z2273,Z2273⟩,⟨(R Z3099 u128 128),(R Z6809 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z655,Z4490,Z655,Z655⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨Z2635,Z5813,Z2635,Z2635⟩,⟨Z3424,Z7135,Z3424,Z3424⟩⟩,⟨⟨(R Z967 u91 91),(R Z4646 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z5412,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z5994 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3641,Z7578,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R (R Z7601 u46 46) u95 95),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R Z5419 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6042,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R (R Z4799 u78 78) u91 91),Z1165,Z1165⟩,⟨(R u57 Z2099 57),(R Z5524 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2935 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R Z4891 u78 78),Z1337,Z1337⟩,⟨(R u106 Z2279 106),(R Z5686 u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3104 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z664,Z4502,Z664,Z664⟩,⟨(R u96 Z1643 96),(R Z5288 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2659,(R Z5818 u109 109),Z2659,Z2659⟩,⟨Z3441,Z7156,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7696 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4689,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1952 104),(R Z5452 u91 91),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6170,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z225,(R Z3982 u78 78),Z225,Z225⟩,⟨(R u86 Z1211 86),(R Z4819 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u106 Z2177 106),(R Z5551 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2953 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z503,(R Z4314 u91 91),Z503,Z503⟩,⟨Z1404,(R Z5200 u109 109),Z1404,Z1404⟩,⟨(R u47 Z2402 47),Z5724,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3206 u128 128),Z6919,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z758,Z4541,Z758,Z758⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨Z2683,(R Z5835 u109 109),Z2683,Z2683⟩,⟨Z3495,(R (R Z7271 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2004 104),(R Z5478 u91 91),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2843 117),Z6254,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,(R Z4039 u78 78),Z310,Z310⟩,⟨(R u57 Z1253 57),(R Z4850 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5569,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4361 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,(R Z5220 u91 91),Z1469,Z1469⟩,⟨(R u104 Z2495 104),Z5747,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3335,Z6990,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z5333,Z1788,Z1788⟩,⟨Z2713,Z5851,Z2713,Z2713⟩,⟨Z3564,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1125 86),(R Z4778 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u104 Z2067 104),(R Z5494 u91 91),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2914 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4218,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z4875 u78 78),Z1310,Z1310⟩,⟨Z2248,Z5654,Z2248,Z2248⟩,⟨(R Z3073 u64 64),(R Z6744 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z608,Z4411,Z608,Z608⟩,⟨Z1510,Z5261,Z1510,Z1510⟩,⟨Z2585,Z5799,Z2585,Z2585⟩,⟨Z3385,(R (R Z7067 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z917,(R Z4628 u109 109),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5395 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z5869,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,(R (R Z7500 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R (R Z7632 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4666,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),(R Z5424 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z6086 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5528,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6478 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1343,(R Z4895 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2284 106),Z5702,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6859 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4510,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5292,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2665,(R Z5822 u109 109),Z2665,Z2665⟩,⟨Z3451,(R (R Z7172 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨(R u104 Z1962 104),(R Z5457 u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2809 53),Z6186,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z249 u22 22),(R Z3993 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1217 96),(R Z4824 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2182 106),Z5556,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4334 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1420 u32 32),Z5205,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2407 47),(R Z5729 u109 109),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u47 Z3231 47),Z6934,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4549,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1738 u42 42),Z5310,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,Z5839,Z2694,Z2694⟩,⟨Z3503,(R (R Z7292 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1107 86),Z4726,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z2013 104),(R (R Z5482 u91 91) u109 109),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2847 117),(R (R Z6289 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4045 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1271 121),(R Z4854 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z5574,Z2223,Z2223⟩,⟨(R u57 Z3013 57),(R (R Z6712 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4368 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,Z5226,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5751,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R (R Z7005 u46 46) u95 95),Z3351,Z3351⟩⟩,⟨⟨Z864,Z4609,Z864,Z864⟩,⟨Z1794,Z5364,Z1794,Z1794⟩,⟨Z2717,Z5857,Z2717,Z2717⟩,⟨Z3574,(R (R Z7410 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1129,(R Z4782 u78 78),Z1129,Z1129⟩,⟨(R u104 Z2072 104),(R Z5498 u91 91),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2920 57),(R Z6366 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4228,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1316,(R (R Z4879 u78 78) u109 109),Z1316,Z1316⟩,⟨(R Z2266 u42 42),Z5660,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3086,Z6769,Z3086,Z3086⟩⟩,⟨⟨(R Z620 u15 15),Z4419,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5266,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2608,Z5806,Z2608,Z2608⟩,⟨Z3412,(R (R Z7094 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z940,(R Z4637 u109 109),Z940,Z940⟩,⟨(R u4 Z1834 4),Z5399,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z5954,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3613,Z7550,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z4673,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5428 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),Z6113,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1181 u95 95),(R (R Z4809 u78 78) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2163 106),Z5533,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),Z6506,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4298,Z461,Z461⟩,⟨Z1352,(R Z4899 u78 78),Z1352,Z1352⟩,⟨(R u47 Z2308 47),Z5707,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3158,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z736 79),(R Z4521 u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5297,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2670,(R Z5827 u109 109),Z2670,Z2670⟩,⟨Z3469,(R (R Z7226 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R (R Z7747 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4702,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u104 Z1966 104),(R Z5461 u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2819 53),(R Z6218 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4024 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4841 u78 78) u109 109),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2186 106),(R Z5561 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2979 121),(R Z6638 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z546,(R Z4343 u91 91),Z546,Z546⟩,⟨Z1435,(R Z5211 u91 91),Z1435,Z1435⟩,⟨(R u47 Z2415 47),Z5734,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),Z6961,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4590 u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u106 Z1749 106),(R Z5316 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2701,Z5843,Z2701,Z2701⟩,⟨Z3539,(R (R Z7331 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u86 Z1114 86),(R Z4768 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u104 Z2057 104),(R (R Z5486 u91 91) u109 109),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6302,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z4858 u78 78),Z1288,Z1288⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨(R u121 Z3027 121),(R Z6722 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u95 95),Z5230,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5791 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R (R Z7021 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z888,Z4614,Z888,Z888⟩,⟨Z1803,Z5372,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z5861,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,(R (R Z7443 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R Z4788 u78 78),Z1146,Z1146⟩,⟨(R u104 Z2078 104),(R Z5503 u91 91),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2927 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,Z4238,Z387,Z387⟩,⟨Z1322,(R Z4883 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2270 106),Z5675,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3093,Z6783,Z3093,Z3093⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4478,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5280,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2613,Z5810,Z2613,Z2613⟩,⟨Z3418,(R (R Z7117 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z956,(R Z4642 u109 109),Z956,Z956⟩,⟨(R u68 Z1853 68),Z5407,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z5974,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3635,Z7568,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5445 u91 91),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2785 117),Z6142,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3950,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4814 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2173 106),Z5538,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2947 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4305,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1365,(R Z4903 u78 78),Z1365,Z1365⟩,⟨(R u106 Z2386 106),Z5720,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6897 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4530,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u65 Z1689 65),Z5302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R Z5831 u109 109),Z2675,Z2675⟩,⟨Z3488,(R Z7248 u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3783,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4712,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z5474 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z6238,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4034 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1239 57),(R Z4845 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2191,(R Z5565 u109 109),Z2191,Z2191⟩,⟨Z2999,(R Z6674 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R Z4351 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u91 91),(R Z5216 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2461 47),Z5741,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3319,Z6972,Z3319,Z3319⟩⟩,⟨⟨Z811,Z4597,Z811,Z811⟩,⟨Z1761,(R Z5325 u91 91),Z1761,Z1761⟩,⟨Z2706,Z5847,Z2706,Z2706⟩,⟨Z3546,(R (R Z7352 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3830,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1118 86),(R Z4773 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z2061 104),(R Z5490 u91 91),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6330,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z4871 u78 78),Z1302,Z1302⟩,⟨Z2239,Z5583,Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z6733,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4404,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u95 95),Z5234,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2576,(R Z5795 u109 109),Z2576,Z2576⟩,⟨Z3375,(R (R Z7052 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z901 86),(R Z4622 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1814,Z5387,Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z5865,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,(R (R Z7473 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R Z4795 u78 78),Z1156,Z1156⟩,⟨(R u104 Z2082 104),(R Z5507 u91 91),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2931 121),Z6430,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,(R Z4887 u78 78),Z1329,Z1329⟩,⟨Z2274,Z5679,Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z657,Z4493,Z657,Z657⟩,⟨Z1566,Z5284,Z1566,Z1566⟩,⟨Z2639,Z5814,Z2639,Z2639⟩,⟨Z3425,(R (R Z7136 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R Z968 u91 91),(R Z4647 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),Z5413,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6002,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3642,(R (R Z7587 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33059 ok33059)
