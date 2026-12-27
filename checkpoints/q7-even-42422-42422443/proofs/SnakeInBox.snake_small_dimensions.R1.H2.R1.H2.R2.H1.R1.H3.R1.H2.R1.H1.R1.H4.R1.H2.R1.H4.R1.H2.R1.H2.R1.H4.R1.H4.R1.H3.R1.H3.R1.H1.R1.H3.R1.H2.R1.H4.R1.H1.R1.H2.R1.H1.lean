import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29205 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 9297969756748374245422) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 981902374027870294) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 6936768483318561112078) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 95666572230702) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 1022405085873045518) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 6789122477532624715798) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 14630821978) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 117660227125306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068102) (lf 1022413883576811558) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902529118) (lf 7674728328156437577760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 499745) (lf 95669054717996) (lf 499745) (lf 499745)) (node (lf 68723570810925) (lf 13825409102) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589619408) (lf 6789068428839538032652) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424565) (lf 1153035866164822072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 113261375242286) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1008926170815397978) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140747018584078) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 98964972896308) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416623758) (lf 1022425976996937748) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131109) (lf 6936696432321592819738) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 17046741118) (lf 14429642899) (lf 14429642899)) (node (lf 12819161239) (lf 1008908579166224442) (lf 12819161239) (lf 12819161239)) (node (lf 123159866687640) (lf 1022435875017654328) (lf 123159866687640) (lf 123159866687640)) (node (lf 17249042656) (lf 1153024869706203172) (lf 17249042656) (lf 17249042656))) (node (node (lf 87971266216078) (lf 102266124582956) (lf 87971266216078) (lf 87971266216078)) (node (lf 17114325179) (lf 8486511193479468286030) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 6125039685380314759180) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522881) (lf 8560262131081817030716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 783720902222528556) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 11677925422) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1026943867859796064) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 6936696429023057936404) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 102263507779642) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 981883682867068980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573265) (lf 1022413882771505178) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783959) (lf 1153049058291286042) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 1144034161180262490) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 1022435875822960708) (lf 745549) (lf 745549)) (node (lf 3211535) (lf 7305757426680649449520) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 9298086849239174463532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094042145) (lf 138552827412566) (lf 4094042145) (lf 4094042145)) (node (lf 131407143297191) (lf 1153018271025725452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 1135001673023848492) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 8486529190285791756334) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 1144040757645934694) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 8560081965106489327636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 13825515598) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1135006070466281524) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 7305739403486046912544) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 1135033558861054054) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 8486529206778466173004) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393756520526) (lf 140752723837016) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162407) (lf 972874282844225584) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 8486484153190006341676) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 15301738596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 1153002877996924942) (lf 128108541542600) (lf 128108541542600)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 7896044228741662457902) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 8486511197877514797142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 1135002772535476270) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 7600977391653600460852) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 1022435872199081998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007219) (lf 1153022669743390742) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 15301910628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 126456320278586) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270018969750) (lf 1022420481317765168) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457101795695841518534718) (lf 936836689732173856) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 499725) (lf 8486285994806401679404) (lf 499725) (lf 499725)) (node (lf 139100905971885) (lf 8265105228598277226574) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214162190496) (lf 7674512144379207122956) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326265) (lf 7305766440476973973564) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 8412643134799017001006) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 9298185953719744233562) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 6936651393026784149524) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 1144013270459334708) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 126455917625396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 1153009475872096282) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 981902372551442439) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270038) (lf 1035930176393625658) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1794139) (lf 140754334187576) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 1153018272770555942) (lf 3416479) (lf 3416479))) (node (node (lf 104463940632718) (lf 837764096744439852) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564847) (lf 1035941172046774350) (lf 1564847) (lf 1564847)) (node (lf 8707908163813707907236) (lf 7010483400919983849484) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260741) (lf 1153049060572987452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 927836090298646572) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 8486466139891008454702) (lf 11745452171) (lf 11745452171)) (node (lf 14698537163) (lf 123153356292192) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 7969714097152671875092) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 13690830853) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8486511179185817124916) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1022425977399590938) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023639) (lf 6494001599448057430048) (lf 2023639) (lf 2023639))) (node (node (lf 14563877013) (lf 125353386180708) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 13691191372) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1024097) (lf 140754334285892) (lf 1024097) (lf 1024097)) (node (lf 3326223) (lf 1153024870511509552) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969645944864) (lf 126458467762266) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1908841) (lf 1153024868095590412) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 972886377472131142) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 918829990421299246) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 1035923579323858990) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 138546787582064) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488242360368) (lf 828743701605318676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 1008919575289135182) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 7896125300132025040954) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 1044959918857977888) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 8560118000500578123808) (lf 2072701) (lf 2072701))) (node (node (lf 270363) (lf 138547391594608) (lf 270363) (lf 270363)) (node (lf 4094124085) (lf 9298194953222417596492) (lf 4094124085) (lf 4094124085)) (node (lf 6510338129) (lf 140753059471464) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 140749300285488) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 9371927868729675431980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 15435956326) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 1153003977508569102) (lf 128108541313192) (lf 128108541313192)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 7600977388355065577518) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1035945569556414550) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1153025967741452302) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 918833288956182580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8265060178308352278580) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 140754333843470) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 1153024868766679062) (lf 2023603) (lf 2023603))) (node (node (lf 1252013892092182534) (lf 1106032) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308711) (lf 139650460008506) (lf 12819308711) (lf 12819308711)) (node (lf 66526426882073) (lf 1044959919931719728) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445881521099734106302) (lf 1153040262600785952) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805764239) (lf 9371729710346070769708) (lf 10805764239) (lf 10805764239)) (node (lf 138551150149804) (lf 9298122896727891165262) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 5903633720499123699724) (lf 1876195) (lf 1876195)) (node (lf 3473723) (lf 1153029269363392572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9298086850338686091310) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 9371981937213971415130) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 6789095454835348815892) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892722831) (lf 918836587625283642) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688749) (lf 139650057355316) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1022405086409916438) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 1153018271965249562) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 117656670634070) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 9372080998813587701818) (lf 1515577) (lf 1515577)) (node (lf 137453652033690) (lf 140754334220348) (lf 137453652033690) (lf 137453652033690)) (node (lf 3178761) (lf 140748629196838) (lf 3178761) (lf 3178761))) (node (node (lf 794657) (lf 918828889500385324) (lf 794657) (lf 794657)) (node (lf 4228358201) (lf 1135020364117508174) (lf 4228358201) (lf 4228358201)) (node (lf 57731273252903) (lf 720652912501719052) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457359) (lf 140750239809598) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204817) (lf 963864887317676076) (lf 204817) (lf 204817)) (node (lf 26941055131685) (lf 9371909855430677545006) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 9371981942711529554020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718439) (lf 6789140490831622602772) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 112159112495180) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 8486529193584326639668) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1044959918455324698) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 7010555469509138186272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 125353386246244) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 8265105227498765598796) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 1044959921408114758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 8560145030894435418160) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063587) (lf 11543707692) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 7674737324360576057356) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473755) (lf 1153040265822011472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 11678048302) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 1135002771931398190) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 1022398488668962828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958547) (lf 1153024868632461332) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1144027563506122757) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 918836586618650682) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1022424878559035428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664527037) (lf 7969840204539308245024) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093861901) (lf 138546787581957) (lf 4093861901) (lf 4093861901)) (node (lf 8389107771) (lf 1135019264605880396) (lf 8389107771) (lf 8389107771)) (node (lf 53332689952801) (lf 6493893502061884063756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7674701319752812838968) (lf 3522861) (lf 3522861))) (node (node (lf 10847144904496058220550) (lf 1135001672419770412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 983152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 6789122473134578204686) (lf 892971) (lf 892971)) (lf 3506535)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 918829989012013102) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1135024762163953750) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1153030365788028942) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 981883683739484212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 8043708256622689763380) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 1022408384810631188) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1728691) (lf 1153035863883120662) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 1106040) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577405095) (lf 9298122885732774887482) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509769) (lf 1022420481854636088) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249059068) (lf 6936768495413189017636) (lf 17249059068) (lf 17249059068))) (node (node (lf 12819062935) (lf 8264952087519248678956) (lf 12819062935) (lf 12819062935)) (node (lf 8523341871) (lf 981897975981359182) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7969930291925018607676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 123156980039726) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 1135026961187274842) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1153006176934510612) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842263877932630150) (lf 963872583899070522) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 963869284357554228) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 124804636852246) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800679) (lf 855768597904474138) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 119855693889626) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 927853681478058060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305357) (lf 140752723623998) (lf 6510305357) (lf 6510305357)) (node (lf 3293449) (lf 828759094768107568) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 8043708252224643252268) (lf 1335331) (lf 1335331)) (node (lf 4228325409) (lf 125358687682646) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 6936768482219049484300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244369) (lf 7969930296323065118788) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926385196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 9298140893534214635566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1135032458745413732) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 6936768486617095995412) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 1144026464464650316) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 1035926877858742324) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 792721501656055840) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 126452763590758) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 981896877006602316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 140752723771472) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 8560181059691454447664) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436579) (lf 8486466138791496826924) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 15033368672) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 140746884366348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277151) (lf 140751984640088) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138699) (lf 1008901982968873006) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9372080992216517935150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 1022413881831981068) (lf 44535523139655) (lf 44535523139655)) (node (lf 974899) (lf 140747421237268) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 14362001413) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 8265069188806141919290) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 124805576376356) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910140) (lf 7674701306558673305632) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4093911061) (lf 139646433427463) (lf 4093911061) (lf 4093911061)) (node (lf 499757) (lf 123159127523406) (lf 499757) (lf 499757)) (node (lf 141302345441489) (lf 5903624713299868942348) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522863) (lf 1153025970560024632) (lf 3522863) (lf 3522863))) (node (node (lf 15503532199) (lf 98967723868206) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 17046683768) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 1153009475066789902) (lf 811051) (lf 811051)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 7527109347266800336942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 981902374564741206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056429) (lf 7674638246268285353998) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 95666438078510) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 8264979113515059462196) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 1022424877082640398) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056437) (lf 7010483406417541988374) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 15033171973) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 119859250413626) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 1022424878693253158) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529086) (lf 8560172043696106668064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093812749) (lf 7895990184446622285868) (lf 4093812749) (lf 4093812749)) (node (lf 103916399665325) (lf 138552290541646) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709555343520) (lf 6936642381429482881036) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473717) (lf 972878680890736696) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 7896134300734210031662) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 1008926171352268890) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1153049057485979662) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 98964972961844) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 1022431474555158548) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131061) (lf 7305631313796454940698) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 17046683655) (lf 14429642899) (lf 14429642899)) (node (lf 16577257623) (lf 8486529196882861523002) (lf 16577257623) (lf 16577257623)) (node (lf 119311374549144) (lf 124806918553656) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 7674701308757696561188) (lf 3187075) (lf 3187075))) (node (node (lf 104464343318678) (lf 7896044227642150830124) (lf 104464343318678) (lf 104464343318678)) (node (lf 12819325103) (lf 9371954909019137376334) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 6493974566855176880140) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 1153040264479834172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 810742499852582956) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 1026943868396666976) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 7010483405318030360596) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 102263507845178) (lf 5435957263) (lf 5435957263)) (node (lf 97318457409680) (lf 9298140896832749518900) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 1022418280818081818) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 14563877015) (lf 1144037459580928096) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 125358016593996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1024091) (lf 124807723860036) (lf 1024091) (lf 1024091)) (node (lf 3244303) (lf 7674692308155511570480) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 9371873825534146887724) (lf 1351717) (lf 1351717)) (node (lf 3825606689) (lf 139652339056726) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 828739303558807564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490135) (lf 1153049061109858372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187973) (lf 1144008872278605868) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 1026916380069101614) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1135033558257041510) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 1153018271562596372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 13825064967) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1135006070466347060) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 1022431475360464928) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089211) (lf 7674674284960909033504) (lf 2089211) (lf 2089211))) (node (node (lf 2214813717) (lf 1135033558995271782) (lf 2214813717) (lf 2214813717)) (node (lf 499771) (lf 1026932873280389196) (lf 499771) (lf 499771)) (node (lf 12913288357932669026382) (lf 127558583386206) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211559) (lf 8560262124484747264048) (lf 3211559) (lf 3211559))) (node (node (lf 6641602578041397330052) (lf 981879284283686956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 15301804132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542568) (lf 5903633721598635327502) (lf 128108541542568) (lf 128108541542568)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 8043618181331607306286) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 1008923972329013334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 8560117990604973473806) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 1135002772669693998) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 112162266251316) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 124804099981326) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056439) (lf 7305757412386998288406) (lf 2056439) (lf 2056439))) (node (node (lf 98966046916740) (lf 15301927012) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 12483166266) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 1022424879364341808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953151) (lf 8560226086891635212320) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805797015) (lf 783720900679024684) (lf 10805797015) (lf 10805797015)) (node (lf 103916332548268) (lf 8486466157483194499150) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859683) (lf 666609716973174796) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7674701321951836094524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 8486430111093989425198) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 1035947768579670106) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1153003977911222292) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961448974183116652550) (lf 918836583665713157) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 12080513076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 140752723279892) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980549861) (lf 7674638252865355120666) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 981902375571374166) (lf 2214797335) (lf 2214797335)) (node (lf 1107986675349635222) (lf 1035930176930496570) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6376087579) (lf 1022424880169648188) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 9297996777246626889772) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9298194954321929224270) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 7231844329804901122060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 891817186132803646) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 11543814188) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 963865985285799982) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1144037459111116896) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 720657310548230164) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 13691297868) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1008905280094470196) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 1022431474957811738) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528306077785) (lf 7305658338692754096160) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458905) (lf 125352379449349) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 138552156323916) (lf 105016045559979) (lf 105016045559979)) (node (lf 1024077) (lf 1022431477910601798) (lf 1024077) (lf 1024077)) (node (lf 3178773) (lf 7674701315354766327856) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 125355869110316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441184869865881632) (lf 14630649946) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 855760901323079692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 140750776680518) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 927837189676056622) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1035923579860729902) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697860) (lf 139646433427568) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312604388730732592) (lf 1153022669609173012) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 1035941173053407310) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 8043699252721969889338) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 140752723378208) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 1153022670414479392) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812111373) (lf 138547525812336) (lf 1812111373) (lf 1812111373)) (node (lf 68723570860085) (lf 9371981929517390020684) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 140754334580840) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 1153049059767681072) (lf 3375405) (lf 3375405))) (node (node (lf 8412526040113757855876) (lf 1008900882047959084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 15436021862) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108407095464) (lf 6493947546356924235790) (lf 128108407095464) (lf 128108407095464)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 112161863598126) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1035945570093285462) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 7305793436785970806798) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 8486421107193269551156) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 1022399588717477908) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 8560145016600784257046) (lf 2056403) (lf 2056403))) (node (node (lf 10256777027746147745798) (lf 983045) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 8043744288718243676218) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438467608) (lf 140749300326448) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153061709118619838) (lf 140748226543648) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12819112087) (lf 6862999537914772619308) (lf 12819112087) (lf 12819112087)) (node (lf 1564735) (lf 9371909873022863589454) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 5903651734897633214476) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 7969885255928744820796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 9371873826633658515502) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 119854821408858) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 6936669407425293664276) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 927843786880041018) (lf 11745222795) (lf 11745222795)) (node (lf 7583703087) (lf 8043744285419708792884) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 1022424877619511318) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 1153022670011826202) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1135024762902249558) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 113263388508236) (lf 3825639449) (lf 3825639449)) (node (lf 137453651968154) (lf 1022424880303865918) (lf 137453651968154) (lf 137453651968154)) (node (lf 3211529) (lf 6936804530807277813808) (lf 3211529) (lf 3211529))) (node (node (lf 15100813465) (lf 918828890037256236) (lf 15100813465) (lf 15100813465)) (node (lf 4228358193) (lf 1144027563506466894) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798918) (lf 8560009903114404757516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490127) (lf 1153049060707205182) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335889) (lf 1008900883457245228) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 8486484154289517969454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 125352379547748) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7231862348601457147924) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 112158239719431) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 1026919678603984948) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1022407286104293408) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 7305703374689027883040) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644179) (lf 1135032459349426276) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 963882477960216652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001999) (lf 1022435876628267088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 1153025970023153712) (lf 3227927) (lf 3227927))) (node (node (lf 125905424130211) (lf 138550008840236) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 936825694615896076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490139) (lf 1044949469739335760) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 963865986829303854) (lf 1646745) (lf 1646745)) (node (lf 130304812884109) (lf 1144009971320356910) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 1022401787203895308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 855765299369590804) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1144027563976278094) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 9298077849736501100602) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 936838889090973732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606975724) (lf 8560136014899087638560) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221197) (lf 138547391594616) (lf 221197) (lf 221197)) (node (lf 4094074925) (lf 9372081008709192351820) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 7674485122781442850828) (lf 6510288977) (lf 6510288977)) (node (lf 3359023) (lf 7969849224932702535736) (lf 3359023) (lf 3359023))) (node (node (lf 11342766243) (lf 1144008871808729132) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821732469624815622) (lf 16912449648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 7010483402019495477262) (lf 909411) (lf 909411)) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 918829989548884014) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 1135024762164019286) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1153035863346249742) (lf 7584194661) (lf 7584194661))) (node (node (lf 95117487743115) (lf 1008905281503756340) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155279) (lf 8265069185507607035956) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022413882368851988) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9224480056518695862450) (lf 1153049058022850582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253527) (lf 16912523388) (lf 1253527) (lf 1253527)) (node (lf 16577405079) (lf 981886980865081402) (lf 16577405079) (lf 16577405079)) (node (lf 123709622509721) (lf 1022424879901212728) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304291885280) (lf 8560081973902582349860) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12819062927) (lf 810742498443296812) (lf 12819062927) (lf 12819062927)) (node (lf 69823216705583) (lf 981897976518230094) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 693631314737446924) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 936852082894962748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 125356003328046) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 1144034160576233562) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 6051252713483388846100) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1008908580038639674) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 9298122882434240004148) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 1044959918186889238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800663) (lf 1153025968546758682) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 119855828107354) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 9298086866831360507980) (lf 12416622761) (lf 12416622761)) (node (lf 8389402715) (lf 140754334236734) (lf 8389402715) (lf 8389402715)) (node (lf 3326217) (lf 8560118009296671146032) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 8486430109994477797420) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 126458199326806) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 7674638245168773726220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260753) (lf 936856480941473860) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 94566053412869) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 9371927869829187059758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448781) (lf 1144039658134372452) (lf 5436448781) (lf 5436448781)) (node (lf 16040714415) (lf 7010555462912068419604) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 1144026463994478599) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 1035926878395613236) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 1022420480244023328) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 8560081971703559094304) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 126452897808486) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 9298140910026889052236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 140754334384208) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 1153030368069730352) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 963864885774172204) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 138553498501216) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 1153049057351761932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 1153049062452035672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 7600896326860307644468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 1022418279878557708) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 1153049057888632852) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 14362386518) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 8412643141396086767674) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1044959919126413348) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703804) (lf 7969849211738563002400) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 270357) (lf 6641611587432091074604) (lf 270357) (lf 270357)) (node (lf 8389107757) (lf 125358150811726) (lf 8389107757) (lf 8389107757)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7969930289725995352120) (lf 3309873) (lf 3309873))) (node (node (lf 11745419427) (lf 7896017207143898185774) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 139654889193596) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 7674584203072756809742) (lf 614443) (lf 614443)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7600896323561772761134) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9298140915524447191126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 792711606051405838) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 95665565057031) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 9297996781644673400884) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1022425976594284558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 720658410059857942) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 15033475168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 123157785346106) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068054) (lf 1022435873809694758) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544902398014) (lf 891800693458386976) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172045) (lf 8043564137036567134252) (lf 172045) (lf 172045)) (node (lf 139100906021045) (lf 139651802185806) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589619360) (lf 7010429357724455305228) (lf 140752589619360) (lf 140752589619360)) (node (lf 3178809) (lf 1153040264211398712) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 8043708253324154880046) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 9371954915616207143002) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 1135006071070359604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 123157382692916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1022435872601735188) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 7674566195271317061658) (lf 8389566565) (lf 8389566565))) (node (node (lf 1761431) (lf 17046757502) (lf 1761431) (lf 1761431)) (node (lf 855785096216887446) (lf 1026922977138868282) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008925627905540248) (lf 1044959920468590648) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 6789194543922755797030) (lf 3195139) (lf 3195139))) (node (node (lf 104464343318670) (lf 8043618180232095678508) (lf 104464343318670) (lf 104464343318670)) (node (lf 140200551866543) (lf 9371972923417646891086) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 6789122472035066576908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 1044938474623057980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 837764097616855084) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 139649654702126) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 1035951067114553440) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 7305631310497920057364) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 102263642062906) (lf 2214731789) (lf 2214731789)) (node (lf 97318457376912) (lf 9371927873127721943092) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085556881) (lf 1022420479841370138) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 6789140497428692369440) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 1035953267681312868) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 126457528238156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402701) (lf 1044959921273897028) (lf 8389402701) (lf 8389402701)) (node (lf 3260687) (lf 846773493277622320) (lf 3260687) (lf 3260687))) (node (node (lf 55528357404707) (lf 117659287601196) (lf 55528357404707) (lf 55528357404707)) (node (lf 1441185969646010416) (lf 123159932829786) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 8560117989505461846028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178841) (lf 936857580453101638) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 810743599498428462) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 1026916380605972526) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 1144040757646000230) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 6936804515414115024916) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 963883579015348302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579237) (lf 1144013269855305780) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7969822190140798730272) (lf 2056411) (lf 2056411))) (node (node (lf 2214813709) (lf 1144040758115811430) (lf 2214813709) (lf 2214813709)) (node (lf 8389107771) (lf 1035940071998275660) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 17181728862) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1153040263674527792) (lf 3227943) (lf 3227943))) (node (node (lf 8412490009117514285188) (lf 981879284820557868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 138553766936676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 6124994650483552600078) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 837765195719196718) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 9371954913417183887446) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1153022669206519822) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 1144009971790233646) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 7896125296833490157620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 1044959917650018318) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 7969840199041750106134) (lf 2023651) (lf 2023651))) (node (node (lf 98966248267908) (lf 15436128358) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819308723) (lf 12483231802) (lf 12819308723) (lf 12819308723)) (node (lf 1777753) (lf 1022435874480783408) (lf 1777753) (lf 1777753)) (node (lf 141304358887615) (lf 1153035864554209312) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797007) (lf 783720901215895596) (lf 10805797007) (lf 10805797007)) (node (lf 138551150198964) (lf 963883577471844430) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 8559955859918876213260) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 8560145037491505184828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 927837188266770478) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 1035947769116541018) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 5903651739295679725588) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593089371192508422) (lf 918836587491065914) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 12080578612) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 140754333892628) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549813) (lf 7969786158045244817434) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1035945571099918422) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287171734) (lf 102262635364410) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825607806998102042) (lf 124807186989116) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3547567) (lf 1153024869840420902) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 112161729380396) (lf 270361) (lf 270361)) (node (lf 2089151) (lf 9371981930616901648462) (lf 2089151) (lf 2089151)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 1153035866567475262) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 11543085063) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 963865985822670894) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1035953266674679908) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 8560009907512451268628) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 13690830855) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1008905280631341108) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 1022435873004388378) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66527500640313) (lf 6789194540624220913696) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 125353252028516) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 139651667968076) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 1022435875957178438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 7969849220534656024624) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 14630715482) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1153025967607234572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 972891875030270032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 927837189810274350) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 9298194936729743179822) (lf 130304812916909) (lf 130304812916909)) (node (lf 936861435992506508) (lf 1144052852273938544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974965) (lf 7010609506107596963860) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 113258624057422) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 8412634134196832010298) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 140754333990944) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719037) (lf 7010609512704666730528) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4093861909) (lf 139646903238768) (lf 4093861909) (lf 4093861909)) (node (lf 4094124077) (lf 1135019264605814860) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 5460875833932270125068) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 7674692312553558081592) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 9298167914032467279916) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 138553901154406) (lf 47834057990211) (lf 47834057990211)) (node (lf 909421) (lf 6051252710184853962766) (lf 909421) (lf 909421)) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 8265060175009817395246) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9298194958719975735382) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 7674728318260832927758) (lf 1663147) (lf 1663147))) (node (node (lf 3020038157) (lf 12080021511) (lf 3020038157) (lf 3020038157)) (node (lf 105015240155303) (lf 9371864822732938641460) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 1022401787740766228) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 891795195900248086) (lf 1859795) (lf 1859795))) (node (node (lf 1252047977019793414) (lf 1089656) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16577454265) (lf 8412679170193105797178) (lf 16577454265) (lf 16577454265)) (node (lf 103972048137830297584074776) (lf 140752723509296) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1148555360443678910) (lf 1153049058693939232) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819112079) (lf 7527082324569524437036) (lf 12819112079) (lf 12819112079)) (node (lf 4228341807) (lf 8265123242996786741326) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 6493947545257412608012) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 891816086621175868) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1135026961187209306) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 7674539170375017906196) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892706443) (lf 12483338298) (lf 13892706443) (lf 13892706443)) (node (lf 7583703085) (lf 8486466143189543338036) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 1022425977131155478) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147495) (lf 7010609509406131847194) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 7896134317226884448332) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 124807321206846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227913) (lf 7674674293757002055728) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 9371864818334892130348) (lf 15100813457) (lf 15100813457)) (node (lf 4228358177) (lf 119861129461846) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798886) (lf 1153009474932572172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 7674737355146901635140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598033) (lf 1026915281966759980) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 981880383795314734) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 1135032458745348196) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 6494001592850987663380) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 1135019265209892940) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1026919679140855860) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1022408385615937568) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543862660726840) (lf 7674638256163890004000) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6107389979) (lf 1144039658604183652) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 8265123241897275113548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 124808529166416) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 1153029268558086192) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499043) (lf 139649520484396) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 1153035863212032012) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539291) (lf 140751447769168) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 981880385204600878) (lf 1646761) (lf 1646761)) (node (lf 6936768500368374268044) (lf 1135002771931463726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 1022405085738827788) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974947) (lf 1153025968144105492) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1144027563506122759) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 113262180548666) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 936838890701586468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131196) (lf 1153024869437767712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 499739) (lf 138546787581959) (lf 499739) (lf 499739)) (node (lf 499765) (lf 117661569302606) (lf 499765) (lf 499765)) (node (lf 6510288929) (lf 5534689831825006821388) (lf 6510288929) (lf 6510288929)) (node (lf 3408175) (lf 855785090578890808) (lf 3408175) (lf 3408175))) (node (node (lf 11745435815) (lf 1135001672419835948) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 17046683760) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 7674566188674247294990) (lf 909387) (lf 909387)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 9298077843139431333934) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1144031961552978006) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 972855591146553358) (lf 8389533805) (lf 8389533805))) (node (node (lf 112711552835723) (lf 1008905281637974068) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 927840486801653812) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 1022418280415428628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 6493974574551758274586) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 16912539772) (lf 14429659287) (lf 14429659287)) (node (lf 12819259559) (lf 981886981401952314) (lf 12819259559) (lf 12819259559)) (node (lf 123159866687688) (lf 1022425979412856888) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304291885280) (lf 1153018272636338212) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12819030159) (lf 7527109346167288709164) (lf 12819030159) (lf 12819030159)) (node (lf 12819325103) (lf 9298140911126400680014) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 8559982881516640485388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 1153035866433257532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1613957) (lf 95666437472263) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 126455514972206) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 9372081016405773746266) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 6493974571253223391252) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 1008908580172857402) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 8486484157588052852788) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 140754333909014) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 1153035864151556122) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1135026961925505114) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 117661435084876) (lf 12416622745) (lf 12416622745)) (node (lf 794715) (lf 1022425980218163268) (lf 794715) (lf 794715)) (node (lf 3195149) (lf 1153022671488221232) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 927836088755142700) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 14362214486) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777063) (lf 792710506539778060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293521) (lf 8560226106682844512324) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1253511) (lf 94566926450732) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 1008901981559586862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167947789) (lf 9372081021903331885156) (lf 5167947789) (lf 5167947789)) (node (lf 1144045712428351662) (lf 7674638249566820237332) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940557) (lf 1144026464598868044) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 9371981916323250487348) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 1022421579755667488) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 1153018272367902752) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 126452763656294) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 1008918474234003532) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 124809066037336) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 936845485825196080) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 963864886311043116) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 139653010145376) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 5903624714399380570126) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3514795) (lf 140753058463838) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1812062219) (lf 1035923580733145134) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 102266661453876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 1022424876948422668) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 6493947550754970746902) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 927843785873408058) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 140752723410980) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 855771896439357472) (lf 2089087) (lf 2089087))) (node (node (lf 4093911053) (lf 7527055302971760164908) (lf 4093911053) (lf 4093911053)) (node (lf 1024061) (lf 126457662455886) (lf 1024061) (lf 1024061)) (node (lf 141302345441441) (lf 6124985642184786214924) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375413) (lf 936849883871707192) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427555) (lf 8043591159733843034158) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 8265123247394833252438) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1153011674090078222) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))))) (node (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9371927891819419615318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 8560081961807954444302) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 1135002771930857477) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 9371783757939645825076) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1022431474152505358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 1153018271696814102) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 15033491552) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 125356808634426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022418282294476848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 7969930276531855818784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 499733) (lf 8264925065921484406828) (lf 499733) (lf 499733)) (node (lf 139100906021037) (lf 8043744299713359953998) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589553824) (lf 7231790286609372577804) (lf 140752589553824) (lf 140752589553824)) (node (lf 3277113) (lf 140749837156408) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 8265069182209072152622) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 1026940569861783642) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 6789077440436839301140) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 1144013270325116980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 125356405981236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 124804502634516) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 720660609083113498) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 981902372551442437) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270054) (lf 1026922977675739194) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123159866572952) (lf 140752723574840) (lf 123159866572952) (lf 123159866572952)) (node (lf 3293443) (lf 8560081975002093977638) (lf 3293443) (lf 3293443))) (node (node (lf 104464343285902) (lf 837764096207568940) (lf 104464343285902) (lf 104464343285902)) (node (lf 17114325179) (lf 1035941171509903438) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 6936696424625011425292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 140750105591868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 927836090164428844) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 8043744282121173909550) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 1035951067651424352) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 7674566191972782178324) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1135009369605242938) (lf 3288473613) (lf 3288473613)) (node (lf 97318323159184) (lf 8412724202890844700724) (lf 97318323159184) (lf 97318323159184)) (node (lf 1008921229322191048) (lf 1022424877887946778) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 6936714450018637217824) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 125353251962980) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 13691125836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794701) (lf 140752723673156) (lf 794701) (lf 794701)) (node (lf 3293455) (lf 8560136023695180660784) (lf 3293455) (lf 3293455))) (node (node (lf 55528894308389) (lf 119858310889516) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969646010400) (lf 125358956118106) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076870067985174806694) (lf 1153022669072302092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 1153035867104346182) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 837765197128482862) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 9371972905825460846638) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 9372081023002843512934) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510795824) (lf 7010591491709087449108) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 981897977524863054) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 112162668904506) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587207) (lf 124805307940896) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056379) (lf 828750298675085344) (lf 2056379) (lf 2056379))) (node (node (lf 4093911067) (lf 9060679792) (lf 4093911067) (lf 4093911067)) (node (lf 33539064504365) (lf 1035940072535146572) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338137) (lf 17181925470) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 1044931877553291312) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 9298140892434703007788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 139653278580836) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 675618015739559950) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 837765196256067630) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 8486529212276024311894) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1153024868229808142) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 8043699249423435006004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 140752723230734) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023635) (lf 846759199626461206) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1089648) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 138550948364346) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769431) (lf 124806381682736) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061709118619886) (lf 972865486751203360) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12819112091) (lf 9297942734051098345516) (lf 12819112091) (lf 12819112091)) (node (lf 138551150198956) (lf 963883578008715342) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 1153002877862707212) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 1153025970828460092) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 927837188803641390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 6493947549655459119124) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105863934074886) (lf 918836583665713159) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719405) (lf 138550545711156) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1022401787874983958) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547829) (lf 792718203121172506) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 117656804786262) (lf 5972893719) (lf 5972893719)) (node (lf 1107989973884518550) (lf 1135009369001230394) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 137453652033738) (lf 140752723607612) (lf 137453652033738) (lf 137453652033738)) (node (lf 3383707) (lf 1153025969352065062) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 7896125292435443646508) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 1135020364117442638) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 972881979425620030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 139269) (lf 963864887183458348) (lf 139269) (lf 139269)) (node (lf 1417261) (lf 9298122879135705120814) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 9298194966416557129828) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 1153009475469443092) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 112159246647372) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 9298167918430513791028) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229187940496) (lf 124804905287706) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496543863466164312) (lf 6936768493214165762080) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 125352379449351) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 8043744298613848326220) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 124807858077766) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 855780692532379696) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608580) (lf 11543642156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 138553095848026) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 1153029266142167052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440987) (lf 8560262142076933308496) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 11678031918) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 9371981913024715604014) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1144052852273938552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 8560136008302017871892) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 113258758275150) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 918836586081779770) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 1022418281489170468) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224653501) (lf 7674692299359418548256) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 221205) (lf 139647037456496) (lf 221205) (lf 221205)) (node (lf 68723570860077) (lf 1144026463994773580) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 5903597691702104670220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 1153024871048380472) (lf 3457325) (lf 3457325))) (node (node (lf 10846892702916925472774) (lf 1035922480349102124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 139653412798566) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 6493974567954688507918) (lf 893003) (lf 893003)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 8412634127599762243630) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 9371981935014948159574) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 882783598598979598) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5167751181) (lf 963869285364187188) (lf 5167751181) (lf 5167751181)) (node (lf 97318524477583) (lf 113261777895476) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 1022405086275698708) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 936831192174034966) (lf 1859763) (lf 1859763))) (node (node (lf 1252047976952643590) (lf 983047) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416508055) (lf 963872582892437562) (lf 12416508055) (lf 12416508055)) (node (lf 12691900407449987383320) (lf 140754334122032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304359002337) (lf 6789194542823244169252) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10403111055) (lf 98967589650476) (lf 10403111055) (lf 10403111055)) (node (lf 8523341883) (lf 8486484171881704013902) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 6936669403027247153164) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 1153030368875036732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 119858445107246) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1144034160576168026) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 693635712783958036) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892968591) (lf 12483354682) (lf 13892968591) (lf 13892968591)) (node (lf 7583703081) (lf 963869283820683316) (lf 7583703081) (lf 7583703081)) (node (lf 101553310987325458780586000) (lf 1022435872735952918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 1153024869035114522) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 119855828041818) (lf 3825475609) (lf 3825475609)) (node (lf 8120639513) (lf 8043708269816829296716) (lf 8120639513) (lf 8120639513)) (node (lf 1126020317460381850) (lf 1044959920871243838) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260681) (lf 7969822198936891752496) (lf 3260681) (lf 3260681))) (node (node (lf 123156108083344) (lf 113261241024556) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325425) (lf 123159664394326) (lf 4228325425) (lf 4228325425)) (node (lf 108202919607636519910162470) (lf 6789140486433576091660) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211601) (lf 891820484667686980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 1035922481221517356) (lf 598041) (lf 598041)) (node (lf 90671650296583557193433100) (lf 981880384332185646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448837) (lf 1144039658134306916) (lf 5436448837) (lf 5436448837)) (node (lf 17114718415) (lf 6789194534027151147028) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 1144026463994478597) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 1022413883174158368) (lf 6107586579) (lf 6107586579)) (node (lf 13872496542763149099064) (lf 7969786161343779700768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 1144039658738401380) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 981896876469731404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701903) (lf 1044959922079203408) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 891809489551409200) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 8043744281021662281772) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 15033303136) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 1153040261258608652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244383) (lf 1153049061915164752) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7379454317793767374980) (lf 981880385338818606) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 1144009971320422446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 792710506875322380) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1153035863748902932) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1144027564110495822) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 8043708259921224646714) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1022435873675477028) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975676) (lf 7305766425083811184672) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214764557) (lf 139646903238776) (lf 2214764557) (lf 2214764557)) (node (lf 8389107765) (lf 119860592590926) (lf 8389107765) (lf 8389107765)) (node (lf 6510223393) (lf 5682263784414951669772) (lf 6510223393) (lf 6510223393)) (node (lf 3457327) (lf 8560145035292481929272) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 7600869301964008489006) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 16912449656) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 720654012013346830) (lf 909355) (lf 909355)) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 9371864819434403758126) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 9372081014206750490710) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 1026919680013271092) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 9298086853637220974644) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656526) (lf 1022424877485293588) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389599349) (lf 6789122479731647971354) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237139) (lf 17046683653) (lf 1237139) (lf 1237139)) (node (lf 12013854871) (lf 9371927876426256826426) (lf 12013854871) (lf 12013854871)) (node (lf 1008925627905540248) (lf 1022431476971077688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249059040) (lf 8560118002699601379364) (lf 17249059040) (lf 17249059040))) (node (node (lf 855771900466610318) (lf 7600896322462261133356) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1564859) (lf 9371927887421373104206) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280612) (lf 1153006176397639692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 972880879913992252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 122887) (lf 783720902088310828) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 11677859886) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 8486529217773582450784) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 6789122476433113088020) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 97318457409704) (lf 981883682330198068) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709085573321) (lf 1022405086678351898) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 140747823890458) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 1144034161046044762) (lf 10805780631) (lf 10805780631)) (node (lf 101716906541208) (lf 119860458373196) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389353549) (lf 1022431477776384068) (lf 8389353549) (lf 8389353549)) (node (lf 3162383) (lf 7010609521500759752752) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 927836089292013612) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 14362280022) (lf 4094107681) (lf 4094107681)) (node (lf 128108608413863) (lf 8560081960708442816524) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 1153035866970128452) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 94566053412871) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 1008901982096457774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 1135033558256975974) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722695761) (lf 792714904586289172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879587985) (lf 13825064965) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 98964100481076) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1022424878290599968) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 6936804522011184791584) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 126452897874022) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 9371954907919625748556) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418639) (lf 1044959922616074328) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 1153035865627951152) (lf 3309861) (lf 3309861))) (node (node (lf 125906229469349) (lf 9298122878036193493036) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 126459138850916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659625) (lf 6493920524759159963662) (lf 128108608659625) (lf 128108608659625)) (lf 3375461))) (node (node (node (lf 9597722763) (lf 95666438012974) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 7896044232040197341236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 6493974572352735019030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9298086856935755857978) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 140754334023716) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826438225983) (lf 1153025968949411872) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 270349) (lf 7600842279266732589100) (lf 270349) (lf 270349)) (node (lf 4094074925) (lf 13825343566) (lf 4094074925) (lf 4094074925)) (node (lf 141302345375905) (lf 6493920523659648335884) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391797) (lf 8560226100085774745656) (lf 3391797) (lf 3391797))) (node (node (lf 15503515811) (lf 810743597954924590) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 8486484176279750525014) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1153012773601722382) (lf 1958125) (lf 1958125)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p29205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e841e250b98db242e437544f789ee1a6a89fc2cb05dd1f9617787838fca201c3c15135855e44d289ec7770f2144ee123839d05550af60318067057944e601c8037007a36342cd8d86a26f40c43cc513584660a32899c2d9064d44c640387e48e4700fc39151178c8a16ca39ac8130e6a016225cc4b9222e016288dc0592236072a897c2950405448627d81a68f8b1f143a7c81f0e9d2e8e0a59120901b209c406867e972713b4472474d90421d3229dc53b0a7e2d025c4c0e9022515365c4854d0a9e15445c94b8997122e8c2ac8c0c9713156c2ae8b88972b2e542af8bfc973f301c2a98b9ea25b15542ab8b86a2572f3c5ed8539169544a620384a2a24f0e5c1ca8a78a24b0124025832ea2231aa4407c81b101e19fa3bfc8270efd1cfe40f873e8f6f1edc8888c048f6f156c2af8b9c8e7b1edc410873ca2470494195512181be01da88fc04900960caa88ec0e100ed446e3ad8732a233145c39bc0590e6e1f1a88bc73510261ee24abc04705551d76409875c92ab25544ab8076a22b035c03b51139fda0f12888c55d1721443e096813b09e51e561a387950a59443626c83d5080543fe37285330a62182c87f47958f2a1e8c3ea510b8dc61afc3288710a05b0e5c81683448f83206c3e051098fba1eca3fbc63f0ab61aec3fb51078f461e523f7c8070fdd20be417878b0e071b6c38186790685441636d86bb072e1c0a881d0311045440633282ad054543fe3478714a1fb180c2ff83ad1fc143ee03a82c6a1f31b9c37a868906a5422e310908aa0f7163c83d50f78d72191438050f58c1e1a5429a50f387de16ca878c5cb0cc943be7ef90ed84520cfa875c8310f3143a61bd90e7855e0f22855c43f08d53f9e37390e306b23f9c16f82e12155409637386f70df21a2481250e58e6e0162871c6e70c2a092c1268fe4a1c3089c2f450df8b7e179a397c72f0ed51fee31f87008bfb1fec2fe50dd8dee1a1c29750a98d821c3a29bc6e70d320b7c17090a90a6d209637385310d320d6a394c7291049436e2548666a1b30b6484050d782d20f2286ac2470c2d434e3738247074a196438a869106b5434605b849e8f9720c43e547078db61c1a867c4011fc5433641288270f35400e3739002a19709340ad909b873e426a864c6e705b20e7c1aa45218c1a431228ec51d00e61482863c12503450b0e8358772857f0b0c03682bea18b1b9c1d08fe0a1871b9c1d08714a1831b9c0af8ff8a17f1b24092832ea17b1b241974509824a140e284868f0a0542ee2258447005942e683f90b78db61ae432287028b73163c2dc50b58b26194c20086c50b8d42ce1d58710a163088410d85a6a15f164c2cb82028fef3fd438047d38e5e1fdc2fe472b8e561f4a856c8270f9942ae22790a9889a00b2853c24120eb1b9c16c9074a14b1114220802c8997132c3e650a3870e18dc13b50a1856a199284fc7ed106942762ca85970059426e37382d906b5426635d855f0e011ebe40387aea12f18d437c5095894a127a849c825104e2002391c7230e7e02b2848cfeb0ffd423e31f908d8db61c0a845c2b50ccd42262c886ab0c5e169a843c0b7210b091c1d182a6a107091c15350818d920494194507fa0d620ba3bcc6990a151cb639687788fdb206c3f6507d846e0a323fcc7f90bf941ee1f785b8a0f309dc13e907781b60b1283ac39f06a5409e8138708a0e7136436481250a151c0636d8700a0e31294331506f829e0cfa836c23705660a32835c83110451dde4038776a0d31ddc40388368e6f1ff439b40f985ba1a6c07c8328a0cf0f3c202430b8076086c0de81e686030c04344830aa0cb037c0db40a1806e09ac050506389b214c2079c0f501e61a6a830c2d306a5417e16883289fc71b1c7f1505d8072051c03b505b8b26170430b5059837a079282bc04d07a610fc2014f0b843a086c13b4f03a0aa3c0c20b8f0aa0ab107c20d8f00a0a7108c212846aa0a31b9c1208616a09f194c826c43f0c2d412e025821f00ed04160788104a09303c40a38104a08f08f431c84430c2d4116026842900ed3c5678a86611e19410e13582c6a08309c481fc03701411d6e410875aa07b130c03b503b886601da81cc0ef0215403e372900ea06f01ac28f50358cb6128a819c15902ba00b27fdc4d90dca3fec29b844d080940c6418878a89971ca441944c7898e01bc265502f824a06a2816c6790e0540ae1fd802ca0531b6c1cd864d046e1c1c813d00b068d40963038352a0470494282502185a60c222d2c5910b49407e3a988130e854076364869aa0371b942218534a0331b8431a84430df61a1c29a501790760f243d0c72d0f41405616c869aa0270f7401650118dca1364807c4490a5d4036353862b07021baa803c6e705b20d4a3c6c6db200e1cbc41190010f1a1ca441987050e0e19b42f686eaa0030d143399000a01720cc804c8270f19401e36d878b105e0d1433c8704a00b0b2c1a1500385b2091c1a95001868e17c43754fff885e17a27fec73f103e1ed27fdc4491ff3136429b4ff78db6193411987031feb17f441987f9904e1fe27f9c69f0c521baa7f8c6a3066a1b4a7f7c2af0c9a0e641e287031fdb1e647f5c831105d3fa639588389fcf14d434c83589fcb14d426f84e100593f8e2c986550402171a7f0c6c30e293f7e0358071058d178e11b8235131917862f080750bc5) (q (ReplayFast.packedGroup 6 0x1412906c6990a09482e11b828e9fdf108c7f75209847e185a903c7db1069072e0dd81caa40b09a40f252038d5648061f1846aa3c309048fd91e0a3ff1b9c16c901ca3fb052408651fb8d120d627fdc4391ff547e616c91e2a3ef0ef477551f581b2029a8f9c65303fe171a8f8c74d0ea147be3298616a3db181c1ac51eb894e2d4a8f4c2d90651477e10990e48e230b641d091df0e21479e165835f0689479603582c4a3c70e74123835aa3c318dc1c386f48e7b08041974099819212ec39e80988e231b0c1d08710a3bf18341ad51dd86ca209a8edc2370f29476631b86f4a3af070c2cf51d58ca61b1420085c2a3a710d42f551d183921aa42cf51cf86d6201a8e6c64d0e0d472e35686f490171b0c32c880aa3931ad440751c785b6080a8e2c23d04f5470e11e82a6a38308f430b51bf8cb20e9438a51bd83c20c228ddc2d322d241828dcc43d0c9e122288bc6af222d46de8b48358a36b1b1434d51b3897a10fc8c1c653230546c603f802ca35f193453451ad83c2169a8d5c6c50b893fee3278ffaa35317242e251a78d3e2fc239cc7391045469639a8742a34701d48d0c0710a4d467e30a827aa33b134c5de519b8b92169a8ccc06b099d465e0f091958c6616b28c9c63107c546461b08235068d463e32d8616a31b1f6c3c7518b85a61a6a8c4c24120c1461e041903ea30b110c2975183880212628c0c3d107bd45fe35f86510e1d45f6315837b0dd541fe83f86eaa2f70f3c20151798dd6440c1a25177886a170a8bac62f0d561bca8b9c7bb1029437631790dc8b1313042c45171829e149a2f2c22d0bc945be35085cd0da145b611685e8a2b3051c084512f848e0d4a894c4bd0b0d445e0f083028e831c943a050f382261d3c39350dd8d561692859c6050de542a631a86f2a08718d437a502d8cae42a2802c22b0bc9400626c852e9ff708cc2fe449b8c16126a7f7c3cf080d3fa6022916c9fcb1b7c81647958dbe1e523fbc6db0fed2e8e2c891589713006489448318dca3f92413c6d92001208636d8fee903f1af4879481b8dca437240cc04d1ff5204e2c78fe890231b24811480b8dc642ca403c6df200920160208b888ffb163c88b47f5809644ba3f4c22917451f8606d90428b6f163c2db43478dbe0d1a2cec58d0b3916ce2c785b2839b00cc0e641cb8066072a1edc03507b5026601780988227010408941178082045a08ac041022904460208110820700c408140ab807e02aa056c03f015902be01f80ae83e3010c0f841ef808607ba0e7c033039d0fce02283f287e301141f847058db61c122dac58f0b691db6413876c8fbb209c3f0473990621ce23ddc8310fd11ea63fe87a88ecf1ff43b347458ffa1d123d5c7fd0f751e9e3fe87aa8f47204c3d3476590261d923a9c8130ea51dc63d187708f871f743e145fd900e17f23f1c80710091f6e40d88188f03206c3c047c990361f8a3cbc7970f911efe3cb87be8f5b1e5c3d647a58fb61fd23bdc7db0ef51da63ed87688ebf1f6c3af472590421c923b0c8210f491cee40f87608cff204433f4739901619fa02cc73b00b11cce39c80588e631ccc02c47278e620162007c727001d1c96392800ea04f0e6c32686db02aa08dc81347cd9066209c3e6852c86871b7c1a143458dbe0d121a4c6df06913fce36c8ff28e131b6c384452d8dba14b22cfc58d0b3d4586026916089170134245510d809a4432854c6e32151028606d80a0a16316448585067809a419a851c2412145421e32d9086a12f1b8484b50998c9642627fcc6e51ff1418e3729062a0c31b9c830505984364162824c0392091041601c81048407012c1014407809a101a205c04d081510160268404880701342014409809a1022389c6e30e251c4637187108e1f1b8c38747158dc61c527f0c6e31fc1079601d81e48a671b9429945318dca14c21adc6e706b514be372852e8a6b1b9429a46f78dc21bda052c0370149028e01b80a28383165c0e0410b8072042a083c039020d02e602380b88b8f164c2e35039807240e2053c037014d042601c8108821b00e408645a78b22169a2d5c5910b5517162c985c48b87164c2e141e38076078a0f5c03b03d5079e01d81e683d300ec0f443e1807a0f821efc03d07bd0f9601e83e487c700f41f143e7807a0f9a1a9c6e706a50d56373835486af1b9c1ab43598dce0d62806c6d9201916a62c885a88b5b16442d646fb8dc21bea37cc6e10df11bd637086f48de71b8437950f58dca43d2857c04b215d45b60678411097127c64f882b3056a263a4f8ca71055e27c28b5c4070b2a0f5434d51698c220934125869b22cf136c26e802ca2cb184430780912139458e77a8f6f07863d227f4c6450b691ece36d864b090e1c247f487b28917122c8b0c3d30809457e31381c904b1457616c839f217d456e0268502a2b3165c30881e704f1455e7c383c31e25455635c86bb18293cbe70882851e5d454e326864514d944a6012844b225145460a681b6a297452c5a5514f82f605fc6c5514d9b5206147214df39dee37cc23f8ef8a29715045e7482f9fd61f7a3c5c6d9105d1cbe397878aa2931a9431186eb8db21baa3b7c8070edd43ae0d583c68ee743ac3b951479d3a38f40b58da2a0d73fb41e35005846e4012130c2610c2d20be375906b105d1ec640387b0a28b156c380493f8a8624fa8a1c82d2283) (ReplayFast.packedGroup 6 0x5a40bd8c7325e231c2711c17f02e6061465f92f1192d308e611814b00c606da70fc16902f633348248ca4964305a45904e11829e01dc114822504f138360ae8159213937f611281e6972b1bf42a68b949897336466982eb192d312634286370de5311e6758d2707863452621cd4f1aba13b465c4c2394be49ea605c6850de52c86668817b02fe32a463f8acd81e2020484e4a5f80da037c06c8ba28cff01b40db458b9892183c34a858b0a5e308a2c5c38716420e24566835d02aa162c6058593188e164462185cb0bc2334431e868d0d2a19fc3f68a5f1a6e066428583e90b661ae41d68c4a8cff164c623863d0d1a18243c788351fca37f22c5c2cb0dbe164462186a90b26311c34686090b16134c35e867f101e156c3c78dfd9896479c1c987148cff164c62386bd09a6172c31e861b0dba1a142c68637101e19fc40191310b3e070c7068387164205546fe4e0d8c2218dc95182769bfb1f3c3c7852d0bf60d241ae86fa94bf0e4c1ca839714be312c6fcc6591fc137a635586fa9bc3195c7f04c91a26e0f22647c63f0d66423248bc6af235922562148c8e863f010418f8de88e6f1cdc28945a18bfe181c153431f808637fc0228e19063e0c5c70685a1110a387c44a8429122d225635780431bfe011470c8c8f122d16860228e190b42221470f45a1a07237840218dff062e383418f80431bfe22541758dfd0616168448bce230d9a245a647c22121bd25e61e783e28f531ea43e3431f808a386418f8885828613ec27fc4270a450c86224849e863f13fc6fc8e1f008637fc0228e1900923244647832106460c7c18b8e1101f21a6c27e8e0d07aa138c1db8e090e26087406f888522d6102c2128449093e0a641624885808637fc0228e190b7e080471186cd12f20e6444244ff808637fc19083171c220ee470644fd89fa13fc34d52fd837a078a97dc0db207d4be616c86c706514bde16f824b06a54bd60a28108a5e716b411385a4942312cc2578a10a5e30524082459d8d421672977c0d908e14bae0248047035114de0af853725d54bb62218532a5d7057c871835a8a6f1a6429b52e981be4542973c22d02960cfa94ad2951029119e1c28466a5cb0e148e552e382a24b86296872b1072426296fd07f0e01207e2c7881ea5bb195c86152db8e52497a96cd17d2126428277cced51df20edc77152d78f76208a29bc535089e14da96ac4df09c2057c1ad824b049a00b28a2c6bb22894b4e0ff832aa5a343040af861506b54b3e2e986cea59b18dc37d52cb8c6a1bea827c593209d40563739014a593441c41d908ca58f1fac3f68729106a1bac1d8908ca58b172c31e90a0a5870b443648328a583057c86452bfa11a17dc1a152bd8da24aee3ed8802a5730ad412c513f866a44fa95bc4a50a1a160a850c62121414ad63e9876aa567481c846480d866a0b2c40688170da116260da8588a5630fbc7d552af8c7e0e5c91b52ad87de42642af88370f621212955d13707894aa637186c324914a9e1d68714a54b08d41a152a3855a1992948c63f0d66174c948908ca15712f485548278c3a18fc95185430a96281c51b8a1306e2110c375866d072e42344199009104e05442995297a52e20da951c5430a9628dc50992a18886057c299529f8d220d623eec7dd1001489e9138834a53b174c2cf929b0da116762e9859ca5371f7440b51d7a262475a94ccfeb21194a5e3f18664a52b3fac38052938d4e0dac37551ad8c6646b28ddc6e723754a468488662a51f131c26780d70945046601380210232483a946c0f3250947be203840320ae47ba945c43f0cb649ca944c7ad0e914a1e32a82a288eb03a4081446f8bfe182c237446d88ea18142365285828a041a941c6330b4d41361f183df0c624132940c6070c2a11c293fc6af0b5912863d687588937126c250477b8ca21c5215dc7330ef60aea93ec0dd0999479603891e48017044400581eea4f7052c0db52658d864992204c429081149e60a6927124ef01bc0db52758bfe182c23852738c724702938c14d0a4949be3cc83c6a4db19847ee526b80ea01b4266472380fa1c8a934c0ef020d499e06f82c500e206da932c3ad0e25498e06c9150a4c3038c26680750589497e30e86a706ee1baa92ec6c30e2e1c4a3bcc6c9024a1de485f525b8d8e195410085c4a4b30f2c33292578fc61e7a92ac6050c2a09da929c63708cf1ab437d432d88c2119c30b4325865a1a44192525189da044a927c8e10aba2402926c0fb01020d3c0b0524b81f61a6a924c2d10d35491e078810686370c6c187869aa48b16fc2f452438d921412920c7450fb148fe04080a2a47b1d3c402523b85ba00b290cd2190e851c0e7f590310e051e6e3cd879920123fac38152398d2e1a3419552378dbe19d42fe8791106e1c0a33ac6750cf648d68469233a0160d0a918c4490a6940ae8b3920f0a020484815522f8446079a916c22503c948ae87280590eaa1eb4089800d07e148a626c8504a44f1f6c36852258d521a8455652238cf20d0a910c0c1017e3b5290fc14705ee0cfa90ec07d0159486e06680c31bdd48663a981109ca700c401a80331ca5485e36385c6a04f30b46328c1314d62cac35d855b06c6409a90ac64d046e1e2a0f8c1bb03e134166a68d050b62357a3dec75f0f79484e2698bd08ee71dcc1e2521197f21a8c558520fa2ce))) (q (q (ReplayFast.packedGroup 6 0xa5c3aa8cd7177a0ae4872494b8b22164c6078c130ba63042365c1e7071205046fe81c7113a0cc41c3871706ba16442c9817b19de252c4a786cb15b217345928ad319ee315a56ccc6115b233dc594494f8e2e0d742c88c5315be2cb463586a919ed252e0bd8cef02721a54307852f0e2e15941ae8593164606bc4a585cb182631948138b2b185a0e5c1d4855b1a69252e21085910b26252c626894f0ba24462591c17b19de05fc2c885931972173c3658c51164633dc5684cefa35a00e46544cb98ba633ec89c91ac993b186c9484a5f9c3e33920e3c1e7028215941c383890c12183c34a85930b2a1a1431b814b18f6327462487171bfa0cfc40880750452087c2038499038e354c6ae8d5f1a1a34146a6866108fa2e9a0e3c611113a052c19f822904f2165403a8a5f0c1e164490086090c1e16542c9814b067e01d420384991bfa22740518081260232e40e3858b194205bc6644cb99aaa352c6ab84e9194b4c5c611458b88fa12ae2748b74838f16442ca83e51ca6329c6a78cf9026a01140e384ed1972064c0c88d35191611fc57a83971709071e20e8b3d15422ee45ba81c709561cda0f3c1410d0a18dc0f3858b193b15f43794c7b8afe1bca52fc06314bd31065e681551619162e2c581e707121a3434b8c4b188232940b78ccd18e7063c0c583289883164c2c885e11882312c654816f030a334463f826b031e34441db8d36989705140864c418d9a308e2c8859317e22b565f185cb17d5162e0f381410c1e16442c986371a4e15fc2be85e11a3e34942c58ad508d62e8e5a48b450b9a2d0a56acd1f1a42348c34686090c1e1a542c8859507ca0f8c82984711a3a1264280826b08fa13a4683866117192b2609784eb1137044c3e285128b1716442ca845308ae0f9468d41e783ce33641c4817f02f605a463d8c9d0b16330a0f3c1e711360f0c638826b02f6326a0f3c89b03ce05041c485910b2633ac64b818518ea09c41358c4b19ae2b2456d8ad50b962b7a564c5910b261b34672857919c6198456985cd15b1226e0f38141070e0e241ae889b19d61c5c4b38cbf02e631d41358cd715921b348fe8ce4959332fc2c88593076e4c140aa8b2b164e172c5964ac7817a439244dc38902d20f0c0bf889b18e6259e078810a913709ac660858b820a017456641e7a63a0e2498980392359050644d863707122e8c0a08e0d263a33a20a0cba3113605042c583890b22165c2ca8637158e33644b38a5f036e01cc03881e707c633bc5e94ac78b22164c56485cd066a2b1a564c33515912e8e44d81410b160e242c885930c6e308c6fe8ce918822e8a90fc42b2615310644d86370712308c2c58dfd19d205042c88c409bfb16442c9822d0bce01cc19f489b8282162c8d0889a913b16442cb8dfc91374c5498e81410b160e2431b8c7f2636487c6928335113a226c590521f8452487c0bb8ca8a63718442c8859704f237f48b55315a63a06ac0a0858b071200dc8d091aca61f31045d151a18b224684620c5cd0b9e31028d0c5910b262e8e5d18c3e99ef0e5c165817b02d20bc48f38c45a0621df25d1c5d3188905062c88593261e05042188ba32342179a613c49108092e8e1c485910b2e4c3c0a084310a4e01c40f3814f23fa16541f18c270c6e4c4c67b8ba302f63272989cce902f632a25d1c5950b220f8c3078ba308e609ac67b817b0786326a67bc59119be334c625859b154d2e8e5d184ce8283309c987858b071216442cb814100e601d4219842b067e079c0868cf7262a1b349894cdd8146008408441418b2a16441f18c270c6e0e249878ba30b161824308814100ce01c498d850f263a4c543669317262215d466f8cd9209608a4112831319aa335c6698cdd0546166c1418a3aa63b16442c985e0a637309c672838900e2043498cc17b194905060a081b119c9050628785930b22179c98a86cd26264c5c19f814126214c5e2c88593177617345dc53158aea33a2989c57519b1309e31b8389261e2e8c2c585910b26165c2ca8c2322a206dc0398071027e05140f385e707c64c4467b850f17762a845dc85cd184d33de67b8d5ea6231a3434a850499ef16446a08cf71a4232942cd82eb154d4c3e2c583890b22164c2cb8637261e308c4b38a5f22a206dc039807103ce179c30785910b2a0f8c23593112626350467b8d5308ae166c5a153138d9a15cc68f53119aae15cc6af530fa61e15dc2b58d54a61f338c2b48ce6a61b089c13c530b8b2216541f14ba380c601b406e80e317454c2621583e0a60f0884193530599ba183c34a85930a6a2b0461d8c2d163a42dc41983a92012201c52b511f8d1a1a5c88f4acd80722b32981c53d179938364b38a5f186706dc038813f12bf1a3434b85930b2e0ca419583a90405162e31b858b071216442cb895f1846259c52f81b700e205140f385930b2217845f88be3155a2fac2e58c2799f632a41758d2492cf018c03281b692bf257c033803b00720194451833f0362312a4afc591260614f44af89670b9625447068c2692cf30cc4b38e0c92bf164c616895f1c194c0e2c985910bc233a42b58d62a603051c0864e0d9c1a43d297fc42b01ba119426752a3906640241a251ad99d205a40bd8b2119a232a402e810498e305ec0bf8c70a2d734941e18d10a1bf16442ca8fe5885a0f8a677ccef0b36346a711ce2318ea) (ReplayFast.packedGroup 6 0x3f263598fc8a29701f48a5411980ca046233ac64b255917ce2f98674a23b012488e51ad818646b2928c12f24a1328e1038ca2a2df1ad48b745bb885216ea9a6c38526994a460a692908397081c0e5459d8c36167240fc647103d47861c391e0a3e71b1c8f9520584464812910c0c32441486e067921a90271ae44094805825220123fec6b90ff91fd610e87f48fc308a43f0512b80fe44aa9ccc145248d0c7e01f831e92f3108c4bc41e781a2079a9cbc3ad1bc11dee35f877aa32f1abc8cb517b884645ea245c4250915419e2119066a0b300ec82c53958cb602dc155539386be0acc9c953578742401a16bc2d726ad44fe351913e9bf32f5c30d8bd30c42272430e8bdb1bd20e1c5828df917ae18745ed86211392387c552861b17a64e545ee8bd90d460cd46f48387160a0b2c1ae86ab0dc2164430f8b410c3217c41a1878f20621e043cc913f078a070c15682b30b5a28e432c823d24e6118c13c539597ae18745ed861b17a645d437e871ea7270e5495590369bf30e4c1ca8397147237e45ee5391a0620d0a9c7c3ad1fc14e361c491caa7171b0c9255389860e04f41955387a6762f129c2c387214d4b261cb815525920d1a9c1c80b14714e062f685f124694dfe21a8526a6fb110c800537b8d1e14d29bcc22b0bd50bf60a382fca6ef0f7c99a83e28e4f10740678726a6eb0374053522b8862148a17ec2fd24a5000e02284ed2456000c0008c0ea6e701d403782c4a6e301040978734a6df01d403782c6a6db08342cd81bb03994dae2b68481096d4da606d9340a6cf3ff425b53658c1a1854251536381c206da9b0c5ff0c1a09da9afc0e122a14d76232931ea6b7035c05c4d1d845634729acc08f011a185a2ddc5bb091e1012996c0dd26594d5e16a802ca23b04fc88e47a98f520f6a8c5c6e723154d5615a917d2126199a154c2b30cc90a86154860d05414d4e321828ea6a3110c31a852f269f1a1c37d4de98c5e37a29a6d0610d5a4d2e30386faa67f4cfc235534983ae07028c9d19308e14d1e0a28107248e03d429a53458d120ca29a1c0d92683020481f4e739b960614739533b8a7a4cea96ac69925a93f2634f92de8123090c0484e1d9c3a3f3423f8fc8a67f18e481f846c9e33072478c533d831e14ca99dc54317b54c4e20b83cd08fa4c4a28ad0e50f8e145299cc49b1fde4c7c82b8653093d4cde201922f080d492e07e924a8cff01c433f53358c62169a2b0c5690a561582999c1bb03dd4cc62138076a35b01f48d6532f88a612da996c465014509fe3a1921c84eb09d4303827ea657053424947a98f52144a994c14f25f94c9e21783e2a64b10b4291532381b2028a990c0d9207d4c7e1e7842307bd490606184810ad214ac05692410ac54c6e360903aa62f01ec05e80aca62b01fc06880a2a62713bc1f85305862a0c3434d52fd845a0cfa948c4310af6149269ac0f11a6949de009801b00ed49a6008801900ed494e0798106a48b104423e84b6a47b01ac0378526a45f194c2e2515985ee4562900c2f72091020e04180850c2d477e10d92fca35b11fc056514b850a02aa895c0d1207d124e01b80d900ed123624684930c2d446e2188579099d40ee32b8714a06f0d7c1ca8806a04f1a7c3754fe9872e08d43814e1f8712494a2a2c3d107c914ee29d912b178a151459f453b8a7644aa706d14b0a86152c59f4497892a125c30b425f80e201cc922425784ae17c412f4dfd806604bc020842123bd34de01280b89a6b05240834d2180de40da68fc22d044a169a001c7a721ca000c1f84d1d81c640ea68cc03508324392686c07d01550bf617e93009a1309dc13e80db014532ee2768cba9a0f3c2c3fa83289a0b021c84e4d01808e016c15582c499f319846714cf7827a32c2677c5cf17bd32e609480e90221308e2c98cb918452d9e2e58b669973174c657c5cd17d130466088d45082e355a651c2ed0395328691e8726993700ec01b827c9933326468c83c11a0d32661df83c31a11324e2c88597245d31c60a4852698d701cc93b4c61860a0ca409ec13d24d1315e8728c538f0e0ce2626c14501b206da624ccd919b60ef466b41158c6e1a1408a86fa9823107c20d8d3e965b06ec88d4b2b828e491a594c5910b2a0f924a7c021020d252e00c805b01451b2e17d889c83cf01fc05c41c787520aaa0a0c14f084e149a08ac6090c1e18442c885930b2a18dc1c481410aca079c0e38115029e31242bc8dfd15b22b7c19f805f00ce0814114821f1c224c043658405093e0f8c03f846b01451b2e4a5860f0c12126459586cb235a2cb420a894f19c61984594494f808a00c4098894f0196439407484ef181f1d540894b2d82f6335a594c47d0062164c5948cd51a0204c47f446cb8d963382595c5931952328c64d8c990cc23284594c47d0b622e9a4a5cce702f6252c8248ca6964b337c0b18cc6822b1a1431b81150de52c8e65084ed19252b7e036806b067d04560f383890d2a164c2ca811515b220442034ad980e601d419f4a5f82de32fa365c6cb02f64124650494f929e412463880370102297c02480f72139297e0bd8c92929f05ec0b48c95207232ba4a5c169199d1b2e0b48cc8822b0e240f38dfd038e297c34686950a0222742c985970d96334c6748ce119ce00cc1098421008a13a44a585b119aa0c5c188821f040632c40d3812f022a)) (q (ReplayFast.packedGroup 6 0x48e09184dd01fd52e63638326a393163c8e454b78d92448aa5ac68d05b20e7c84d815b224a055c84e54b38d9245a2a58c391219118b611982af0c5950b6238942d08e552be818867aa95b0ea463054ab8c1e1a6aa54c39f0a6d14562108514a94f09041c854a587524e9a2e1c6530b85528e9db93a28cf717e433d834286af0d6c1ab82d30721528620f8734a93f091c562c15f213522a6454839f158952761c19074958b229c29b8ac4a81f12f4a074723896e1c8c3da549b894a4ab2a4cc64f0bf9525e11a82b523224ef49f35495809601342e354938c2a09e23b3c1ef0ece1d52a0dc63d2835524603a8202a91f278c1578a54a91b3fbc24c548b837a080aa44c63d0b9e1ad42da548794f6245c57d548582be51d2a41c3a1231152067f0860b200116a631985a8a8ff0df4813547d81921764717547b8b9e1ad436854798c6216a2a3bc15128eb0b6429050078742401aa39c3ad0ef551c61209356a353163c8d440f381e6042a007c769001d4f0e16d93c2a8df1124299546d88924342a35c15528c551a61d4873ca84b0b44221929d03f64f0c29982a105ea5092a33c163078d51961d49080a8c70e5411b8346a8c304940d0545f89b21a6aa2ec02b07ba4f7295dd2bb2141516e2fd8346a8b3196c2248616a8af02040b0545584020c9aa26c5d328994f4692d93d11fc5514e1de83c31de551469258160a89f01c42f5544d8c42167c3f387c90ee2200c12c944b8bee1992a24c76f04b54a7697693b720651f9631081c90ba64a742cf86790fc9511e25486628fbb1f743315445846a0d848c882b50f2240c43b7879927ce05fc1e451a98d7a203a146c7770fc60a3433281ed2351440631e85d30c3645bc9f4881d03da1f8c880544385a21abc0f09306a8831e4481887770f320a341e2943f83da0cc419352ab846e0acc9558342a3e70b548f9543d8ca21afc2e2543b885a0f7a8f9c23f23e550e6302861504f9506621f94188f2b10f43ca5437856a0f22a1ac24503fa0702a19c03b006e09d2a18c65907563f82a15c49f086e17f222ac4550ccd169e93f942b0b4d50be2168582a85b130c1f1542b885e0f7aa14c4bd284f10fc23851bd8d5e46f2a12c197064918b604b862d04b5508e1cf9188a84318b42fe541f84820b4c1c18358a3130e0c8c4541d887a14b286dc64121b5506e2e78664a83312f424f54178a6214cc34c8f338c2a0d622d2c6af0b4931a61b983351e6531566348c550b9a317aa0ac5d318c54dee1ad860d0c2a4dec38a4521874214841ad54138482426a94ec61b2539504604180a29a133424040827ca81f10fc868540d81b6029aa05c5ff0c1611aa9a5c635215536169a5835893e727cc0bd8d84a813190c3325013848e0e8c1ab45a58c62169480985a6a80f07640165003873a400a8a6c3a3279138be02c87bf096d36164f9816f1d3929ce8a6817b02fe36124f9ce2f02d238f24c8ca73132227caa02c04d07fe00b278cc3731e31500e10f8202a8031a0437d51778a4613fc8bb53ffa3ca43b29fec0dd26814f8682c82a30556088c9f04f598c36172c96287dd23a11eee3dd87fe9c0f381c2418f58a7f70804943536f9fbe4dbc2914a73856a0abc539473d8d8e1cf279bcf37076e0ee476b4c518b9e314279bcf3707763b929fcc049008e069a9fbd31f0b4a4fd621492f2a7e7038c16343d787ae138a9f8c15f104b209430a8532983b30ec5d98559183926461598990a7df06cc0d153ed8d320d3c29a52f3a5e617a42d253eb8a46050c0a78324a00f401c3068fe0a7d31ad431e85cf0b6a45cc36853e78c42096a9f2c46d08e200f485250b1a1623ffe2d38fff0b594c1e2d385ad085e3ffc8b69306a5774aec36753e380e2087c0838306a7c3035416353df816e0692809c1d920254f762d692f303c54f6e35986bb177d434632d90d0a7b30b4c8f1815b02ae42741d1915d21021b240fd82f922ce462a9ebc08101494f5685087d30ffd4f4e2e9861b22621dbc3f1859d04b6116433551d78ba61a8430d913f191e0ab441b91d704ed4f4611684290bd54f3e16881d527854f3610086c724b60c9c2e483310da14f2e2e48664a793091c83053c7856644fa9e2c5d305514f0e12281fb038145e68a4882320623fac352862322f20d1c33c85f721194f0631186a50b3d4efe31382af04b64ef60b283c88553190c15453bb8a6214cc27093b9889e00b29dbc4df089a14ba8f9c1d5038140f636381250802460c28591f309ba42ea262c4c520794ed630d85d322621f8c2ce84570cc54ece34c852ea763174c9d7d227191d4eb635086a517ed4a5e11685eaa27f18fc30d8c8f0ba64a5a622c35f03924a94622913ea7572c2c0aa8bcaa7530dcc157823322bd4e9e32a925b040217248805391904617dc9c853a58482401a9d1cfe324b6100e2148402a1e30acc87853a18c92172c154539f8c9a0acc80b8706a73b190c3268bf4a737189431389aca6d7189430d8b4690371be4302881aa57b4af433250f9804608fc684500d8c6e090487c4381870208cc158900d22be1dc4416507fa0fe42328e7d2932206473a952c2cb06ce4a92677c5d319dd4b261b192c8a36f1b9c8db40038826000a3d4c4190f51340602f8d00a40718d490151698dce45a29aac41d26d54ab630e9354855318741544fe986c23fa2920c07d2481) (ReplayFast.packedGroup 6 0xbe41c18645139618ac7e494ff21022f1c2ad8bb8ab770e7480182f928a956e621482270bd55156344868128a956de1fd850a992346441b082af192156d61f481ed0b7156ce35786ad17c956c615990d6ab5f540c8059462ab5b192c2ae8700a44f1acc913952a946719043218a32995f2f846578bf095ab33bc56a55ab97e62fdc2e98be4ab532dfc5c085d316f5569e41587e30551569635695a329ab2fcc3568bf70d5e2f942e9861b0d0240ec5c186410d3a1a243bd871517da196435a8a430566502495e880306621fb440f94d51781568ead186af0d3a150c5e58bcd178e18741be85d30dd620ac3f182a9286228daad1c6870d0214bc305871498b3173c2e58c58ab43109c203559f81be0b1aacec3350789566e19a86a30da15666224956aab2f143c7f85595856a436aac9c5552b231aec3fd558f87324e7aac6c0b721a240d425f8406ab171acc3805589848a5162ac1c7a105660f22a8ec1250d92196c05b83a913d6069ca8e958303f607d4ac3920f0a12141404683f50d320a9c3f48328ab0f053403b84272b0b10c424d558387521de485f939507f6092491d551d816e196c07080df2a395606159823327cd55fe38b90a8965b008c01381608ecb081c596400b8ea61d94005407b80f602aaabec26b26d155ee0a28104aaf30eec7bc4da59b4a061471f4359814a4f5c1268358a31f091c8c754678386172484442f1a8ce0bc2000c89b00021cdaabbc43b0bf955d684491df0b894c8e2c89322aae70e9c29b462d86f218b2823c6e5208d5176318945ca8b31b94a2c53c787324f1a9aac0c326a9452e060914a8233017408c55418d7655028dac6e5236916e635c85b8a3831b848e054b58c2252d28e8c62723a140361c3900caae310d48b6529b80da17aa8a7c6270b9a474494d916e9b63453c72581851b61203e22186352a6117e63e787d5101e441c2fc8348aadf12942384ad38b9e1734569556d8c5e530aab5c0b7206955a632084af0cc5559e31e8662aacb08dc1a150db8c3e436aab1cbcb17d2244451f890f0ab602dc5de86c5080247542e3849b094610cc11081fd0982112c03b851b205555865ed8551179d54ce26c95330df5557e5e2850f176955761af82eeaab712bc33355598c7e198aaabc6e50b2619548234b6d895e2db244dc12f113555562588484aaa7182c23955518dbe193411b85fca59f1a849674a8989662a22a9ac6e12a69553e225849ea71b18dc9c6554d8cb6470a3c9d10710761e4c39584d30ab61c242fac5f50a59552e2e7881eaa9305544f1554786820e2aaa2c64b1539550e325855d0e1142ce29885330d0e42caaa0c64b0abe1c22a9cc64d2a7154fe7388e4f02ce05f471c923f1b1d54f6915814f0b0948ae2c2922b0b0d54ee0b88db4aa73192c51852b78d9e4adc33143dd8c62429401683dd08d5169e35785a6aa6f4e0483f55358cb647028dac593236954ce3408504aa6354c437951b589b246d2a98c6870a5d54be11b87d2a5cb259c08582e106a941861c290610c0e4b92a10c6df046a10e4a10552d8b9e16caa90c1250d921a1c3449520aa571acc3fd552989964512a93c6ad070a46ea9acd35902c154968058c8ea647164c2f08d688b871b1c2e1478381024c8a179c1c923a21e0c1795523a2ce141a91ac39b0c9a08dc91a552182824202172c59f05ca1b42a8fc0b70cb654768688615054d546e05482aa8fa7193c21c87d2a93310f4a4c55198c1a09eaa8bc13d06494ee69db93b90a5d4afe7f59031257d54562e688128b7319142dc5293a0064bdc10141418a0a05042854c3f8ba630fa0efc6af03be0c1a39cc2cb0e724a4a54dc61b0bf92a4654d8a90a0471b2426c9022a4770b6c91d478d872e1e32a89cfa31f521b347b74acb812e370254dcacb09522a6aa88c0a527ae021429a550f82be418a860cfe90ed50dce19a86b306e53dce79b8f728b4f530c2d347138e421c4a799c15f1e664302a86cfeb0ed5542e3599502aa1300ec01c8308aa0f192c21c9236aa0b1b0438a5503873253ea817c6ad0ded077e0ef81d9040527ae1d4902e930f261c4f582af14b9540606c927a95070d8c54154ff82be478aa7ec7db279953ee326908ca9f30ea49e654f78c6a1c7c37954f58436080aa79c63f0c3a41faa78c3a920bd0dce1b98820a9df1a2416486fb06ba0d0aa76c1a7016e5392a75d09f0b7153a63c78835257d17ce2fc85f2959f0de441049ed8b9a45bc8b988129333069c0d1808701710dde1bb8acf06e627b21bbc37706f626629ecd3d92299539e2168526a9cb141428184db0809538e0f381a0a1ab1b8c32c90d4a9c31b0438954df8dc6196482354dd8e424992a6dc6ad2151529ea53835aa6f70e9c0af937a930f0ad41598986a74b0e1c9d254d9a4ce3bb29e4c3852791535e18182fd061151469ac9450a9ab0eb484054d3a47a4542a68c3a72699533e9cb84cca99b10142815407866a501aa27d37f086a513a8e0c637022a4702a04c2b32811532e1d6832687cf10b41f354c98d820eba95dc63d0b9e1ad495d54c585665312a63c335272553163218666a98700f401d85aca80f0dcc3f245a7a80e169a9e4c3a527910ebe32c83af0e2953061d68125034d45c656c9170a97f110c238434b86962b12a5ec24115895126315917d055e08cca24882aa977163c323843d0bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x21c41c983970a6e2c12438c6ff0a7e242c35986af0d5a2f6c4388a391bf20be434e86890d0e53fc582836520fe45e4325815124622de2438cdf90d3a573237fc6af12164e6c35982f90d3a1a2434385570aaa1bfc3118871201e28845ba864d073241fc1ae83651e662bd2438c6ff2736155c357868929fe21c457a83971fed21c6adf86ae8dff4e6c2ab86af0d5a1a1c8078b828d5f14fc9cd86ad2ac21abcae382f88d5f14fc485939b0d66208c7f595030d5e28e42a88a368d5f14fc9cd86af0aa2156ca908bb68d5f14fc9cd8bc50aaa54845da46258aba2de229fc6ad2b823834adf86af05f21894311890b0d661a7429f95cf0d5e0be4312862312161acc34e864b06fa41fc1c98399072e281c43788710a6d14fe35782f90c4a188cae0890b27361acc34e95c3166614fc5bb46af8c4a242c9cd82f90d5e1a743438ffb193a403c37f83930c461acc96384a5293a174c331880310021f6c39486d107624522a4ecbcb121e2444a8e855b17794b1e32d80b70c461acc868849b07d2013424a81ed112a496ca4e85cd0ffa4b1c4f6549d921a2f24a8e855b177532767fd865b05020be4312862312164e6c359869d0d0e32741b29179217241fc0a8863f2462558a64ecffb12160be4344949d29fe51b42528c9d16155276ae095ca9ff718947fd949d1fee559aa4ec3972acd3fee31295c10d1253fc7fd83970a962b9a7fdc2f90c46242c359869d1fee2bd432595ba9fef0be4311890b0d661a741b294f88c4b242c9cd86b30d5a1a243128ff71706192c2ae855f179e2f04a7f8b0f072e42341d481250e7a20d4ae28bec9fef1ab4312891d1236242c9cd82f90d123fdc5e7855b2a3a2f027fbd4ff28da2c3c2528397193a2fca312c90b0d661ab45219503106e0be4ae08b4b0c4a4e6c36d858d0d123fdc5c18ffb0aba10e42af8bcf2aa22f0458783831e653fde48586b30d5a290ca818833201220dc1cc95c116961a1c7fb8bcf246205440af8b0f06c6518a7fbc6ad1486193417c862512161acc36d858d08763fdcaa887f913a62c3c118949cab83242c9cd82f90d5a1a1c8c295c1179e15745c1940f14864f1c5f955c38c961574ae18a36ab9f2884ae6c64d2b870e64add55c18d0e4614ae192cf2b820e642a18a36ab830be4311890b0d665702ae1c2f90c46242c359869d281e570c1b2839729f3452483f90b91052192c5be87db29f1570e3439185281e559e1d4939b0d121a0489295670aba157c4808b0327b22ed2ab3cb7715ea23842ad93d916e94e6e9cd95c305f2559c48595cd0c7e192c967940f16fd570e485956705f2570c32595cd8c460df47e4501b82be406aae4c7e3077a1992ae1d5672b8615245bc55c3aace1ab4343900f267615245e254f98d3a1a24a7c556792160be435786ad0d3a1a2434095ab17e654ac91393c7106e0cc452187ef0752570c193539baace242c35986db05f21ab434486872b92572ca7f815f283e48c4a9c8701106e3fee2c68b4b14864e6c4e98ffb17055726ae6890b2ace1acc17c858d0d5a1a743448b4b161e2f3c312843b072e1c1441b88352aa21f6cae455cd9216559c35982f90d5a1a1cae683970e0a20dc41987ef2012573c918815106c6518c1a38a430462570c1d49394ab9f242c3598705106a1f6c41b956712161acc17c858d0d5a1a743448b4b1706189421c95512b93290c1d495c9279a2fb2ae6c6ad161e559e17c95672b8f0df48a45567ab96573417c890b2ace1acc343882910461f6c7f590f70e021c145848393201e1acc34e8689279a571aae6c90b0d661a2434394ff02be48c4ae688231fd61c04a81864b144157360af82f922920d7486455cb8d5a3832ab3c6b306ca559aae4d0f72b8a20d2ae3c64b0c9a2812ae2c7db0fda242c17c86890d025454a1f916eaacf45244118feb2acd570e0f682012a2a2fb2967c63f0c9a28fa903c6b32a56481c9675567872e1c128e6c399239917de1cb85f6a447152c5a445f78e0e1c142fb9222892b185424a82aaa9330ab41535215846e526248cc6870d02142a485d56712162fc45e6863f1232485458695c32a1e4f6aae1c2f90d5a2fdc31195c18d3a56ea90ac91912160be43568bf70c461a741b29215217229049e88bea9233242c1c99567179a245448c8537072e2c32adfc687201d54861d49520ab7b07b491755b3a81e3832ab3c6ad0a862fda161c63f0e0d0a3e11b836505664524161828ea9fb172c40f54558b96559a9e8c6af27a1242e4858bf8a7a30ea49e8945497bf0acc32186d90c3616341b28395046e45244158823105a1ddc3f185fd20621e8483e920b298a5024a3183c507920834061847b0baa487409b91a492170be43568681075e2fdc5f88a4112162c341d395a492170d948a4882b075a1f8c3bd93a117d50be63578be30d5e0be45e385432b650be635794fd160e2f7c17c8a3b12162424ab98be707321abc17c8a3b2b661a74359864d2b770df483f54fd97be1abc17c8a3b2b661a74a7e8be707360dc490a54fd875a5692881c36528c6440c8134bdf8d5e2f7cad942f98d5e0be45f383ab2b4916d641487db10561fbc35a869d0d121a042da943f0da10be61d486af2b660be45efc61d17c10be6ad986af05f22c1c1b283970d661a743449027217220a4a7e8bde85f31abcad986892b76400c1ce8bdf06ba) (ReplayFast.packedGroup 6 0x1b2416c839f224a46ec1ae918921b20cc40f68773102627424fad15d0e7a0be436482d9073e44948dd835d2312549c9ec90d9066207b45218773102627d2880c53d146d42164e4877314713d665588bef13aa2fd47ac8be693db2f4429e8bdc8497478c125820292c3529c1aa4857805607fc202473d873e0b649688901073e018c8ae90d9043e1cf41639183200601948ae839f21b2087c1c1833e8e7b0e7c16c91ff006e00f4968873d12ca383239ec125073e0b648c1873d10ae01a486c86c9210a25840c6957129d925962ff955292c304941cf82d923061cf400b8069210e10148ff8247299200ec01e90d9066245740f686c90a161a1c2d589ed12124eb44b0854312e5258688085d312ca1abc4b049ed97e225b44ac89ed128d56ee2368e0ca3ff0e7c8c1900300ca457486c821f070a0cfa8c1c39f21b20cc400a915d043e080c3bd8065067e46248c147738c9a0e6415787732269460e490884b122a21bc3598ace90af018c00a915d073e436410f82d9024a478c1ad82030346185442b927a93a70abc15a887e90af068c0318011035202e420091830af6140a409c39f21b20cc48ae81ed102647fc30494b5271e215c4314813902656e41cf90d9066245740f689d50ef649744e689cf13a61a7c9f44813909656ec359839f21b20cc48ae81ed0d920b6489294b32136056c8b381fb03fe06f440995031301204e41b87ef139a15044f68813135a272c2e49334ab770e7c16c92d1138d215e2c98591296a21544f68856ab73272416c839f25a214f44e3501da4764072adac6810d0e23baad2c4bd09353f1e70d84831f8d38867ea8fcb08fe3882ad1c657087e128a28fc06100ba147aac5c4390ce955ce6ea8ebd02d639daab3c64b2b1552be02e80610a454eee86894af2ad51abe34f861d0c7e1acc35793bb07620ecc95e53bb8d5e1a7c30e863f0d66323c9d795c9106d1abe30e869f0d5e409a8e0c65504020b7c8e0539fa76e40cc9dd45b5856616d4a62507186ea06c49cf482586f618ac1cc94fb055e08cc83888370ede096e0bf825a86974b040af834b10494ad60af90b2a1f318cc0eb90f898ef31dc95a48ef8092013428548ed91de23b40165563897a11b2ab0cb0b27e20e7c58550ab8c7242aaa9bc3e512f212f4a14912b093554163148b46a66301349984ff99ff2182ca82551b83da546a9d4cadf24f54a961cb92a48e5f40dc39793a8a353134c8d4490b83aa242aa97c36f046a0e6ca90c64d0f151e4e35d8792a9f30abc7a951fb8c6e0e1c12091fb0df5535e193819906555076269941ca9ab1e04a7453b38c164ecc19354af884a101a83dc6bd20f552ae37294ab0a69237e26f84e10c0a237aa4ec44b016a128aa2dc3970ab61aec269836302aa14b43c9945a9537163454d5483875a53829eac62127a9517e36f86eb1056208ca579214a723164c2c885e6a46708d41b783970f171e2c9c8867324654e46846866d0f1546f6ab595b5272943a630e86ea8bef1cac41c87d5220e17da16fc5c70b8a0f4c201424b85be092c1ad50718c9a43a483887990cda4a623e5c201272917d67f587cb09a6156c2fa9144a0f7191c83d519b8dde466c3324b2b8706507c16991bd1656445a9c0c081005919f632683990e1119de372945e8ce319f433b867106ca0e5c9c0953727221baa9f1c44326794f160d18087034d2cc61b1837d16614e6e3638653292a08041d480b728da51a4150811b1a39495e17c803b00720c1a5cfc54d173d2f7e17c94d69217076435648df889e110c2d346ada0b2171cadc85c48d07086c9f145b5a4ae0f2229bc61b0ba64e6a1d5c7e327890be617c86ad0c461a0c485853716160eaca3f453797be242c35682f90c460d9481383ab1796242c29b86ad06ca0be4311902710460eaca1888df0b1a1a1c8c28b47246228fa1d5c82b0fc62f7c48586ad11be0be431185370d0e4f1429f85b5075628da2dad185288d0eae48586ad10561f8c17c85d30c46237c3208665055a42845ef8537138e0eac11e85b527f62f225efc5430d59237e341853711be238e9cb8af491bf1ab429b82f90d024e5c46f88e3075e2dfc5ef8a20a88f50c450953d18b1a48c43ff853e8d5b1ab429b83ad29a94e6e15986432579248e33e852c8d071ab434185371246246c48e9572a0e345f486690e88d0741c434191bf8a862f2a838c6ad17e61a0e29b890b05f21634356861b0ba61a0c3218923179e1b74a4189d304664f5421e93971705248e29b83a12b451a0e34185370d5a290c1d295a48d0714dc3408543237e28da29bc5370d5a2fec48582f906fa452441587e30d062754a238a4517ea4b149e88bee8d0714dc3568bfb0d061d962a18bd08d07093c17c90710a6e1ab45fd890b06fa45244159131278220a43ed87e30fde4e6c5a686231246247c17186850d06511c522928b208e555c5c28bf50c762fbc332866322de522415c84ad066e1d92a23c37d229220ac3f193c517e914fe320853ea73714dc356854b17f54b1e2148404a4631b7ca9751798b3e0944332428f8c862f7c01f828ea0e3242c17c85d30a6e2fd27fdcf550b363c727fbd10314893cce92d8b08993b41c4868487186ca0e5c83f46ff948e157c51246af8c7e1acc415882910461f8c3ed8feb0cca1b441db8c8e8a7f174ca2345378a7e1abc37f8907120a)) (q (ReplayFast.packedGroup 6 0x4a48d2914a84a716442cb824f04a648b467845e58bca1e260c28c7c8bcb1f842cb8591240a33c40578d030ec61d6c6958ca3049e4bec040816d198d087e69f85910b2e033c06180c91a16320c63e9093240a43646958cf1049e328a057c3b31a7e087c85780af019e030c685829719050ece20685e4815f02bc18b8cb30252401401890e50eaa32e2057c21f215e0a042c8859722861d543a283b31a160a5c641807b015e31f423b847f240a34f46788789042635121d9c3111a6616441078cf106160bd41d98d2a8ec71d448a187628bcb16442c985e5182142162c885930cc217846a247639a061d8c34686090b22165c84283130e2a351c98e8d45041a45940f781bb19e208940f281150e314596699868d0c121c541cc81c4a10b1d448424d4189ca164c2ca84eb09de3504ad08d3ca2870c5c842ccb91965401602180411a060c5c6594c9983da0cc48424ba58b22164c2068ba5200a35125d2c40d193210545d28d3c99271a5c3429115060a324a880d31d1a8a1b346a0857d1a8d436603f92faa12701fc0505017841607ba693c3c319bd349680b90b69a2b17342e58bf098cb011c02582aa92af199484990e88c23319402586090c220e8c4ab8c649a2346946864c658d2e3192683c0390b2e165404380f1005933f60ce80fe8133198404c4cab9956338267dc14b20c932ae66a85b119d1326620d84211a81319663291e2991b0bdc9804c6582ae056c84e4c0b8c02302a619d27b1865316e63a8cd704a6334a628c18b065d31261108202988f11941f0437b86f651225d2c5930b2a13ec2034a6f97de17345fc49c3a28645223c2c68d0d2e164c2cb83290fea48e22dcc63d0c822eb20e2c59117ce2fe45fa87850e3204542dc81c50662164c30d86a10b6e2fbc31e86b5257907162c885930bc207124afc63d25b11e5e2c88595264d1e262c98595258d07165fa81c50f0b4c8c2dcc593189107165fa85b90b2629bc62381c51a2216de15a89d4838b16e44ea871f0b720afc140859317ea257c4e18a6f188e34946af813b19f608442b281c9038a2e9463283390c7a4b143c2878910061cec3cb87ed03de145c20985b6974b164c5f78bf512be16e43428a6f0d1a1a5c2c88593258a200c3f694891eb207b49c44a6f8b222f9a4e1c71f0b722fd4304860f0b2214342be857918b6314424f89c314de2e946ab8d63090232324e1c6090c1e127c2c98c471aae358c6468481175a270c5d986a12575316e2c98cf918b6311c8b54c5b94de45aa628cc99057d31265378c478ba6172c6324a6f8b22164c6288c5a94cf2f0c5c2855917a116e608a895f223e2fd438c8d690b72299c07780391a4e29bc62390d919d609ac1dc8d39033a06648b24c478316064c0c88d3922ca0ec41358d2e94df349c6238d1503260edc69c4a678d1a1a5c2c885930b2e0ca491c87f51a2a0acc1d48a670b9629ba2dcc6970d0a0c1c2c885931ad233f46938cab05d616e24afc68d0d2e16444af830b0656047c2cb859112be07a41858c931a0e09c48428c489a0f00ec88f859112be1a3434b830b06560c9c683819d22c9341e34b868d29ad257e01d911f0d1a1a5c2c885970d0a4404182895f044648140f28d0701de460c8b294ad0d1a1a5c2c985970406535a8c1c0d519320b12683c68d0c221a5c30085930b2e341a64cc68d0d2e0a6c14b832692bf3264842821b12bd32668808c49993231228aec68d0d2a15f42805101a20244562c8859704ce088c0f25101a2024454623908512bf42bc30486110752257c0c882a6a10b1a3434b9084a22b086c346869706560c9c0c98c46a2030bfc34686970b22165c38c811503ca416411183270656064ca6b83a9132227ca67ccce919f2335a86ccd2f1a4e0efc6754d079a0e48e2842c32703260caa682c60f0b2218042ca842b15bb11c41f24ad799be31f40b28cc693eb03dc68249eda47a204e21884cc8b732b9456b85cd15b914de29b8ea902e636d229bc16902fe367a1adc35b1c9e05fc6c7435b82f627d2126c4312229092e87b909f0b7105068ae839f21b2049436482d9224a1cf429b814f0496056c0ab89ed029601cc0a081a70a065394248858284970e7c86c8147029e1cf48ae821f0d920b64892812506b6092c091824d13d905061cf82d925a205043b9d3870a924cec5e74141a2ba1cf40ad86c905b20e7c892814122ce07ec86c821f024a14dc0a7815713da4a4c1ae8813066207b496893a52b721dcc880908482831b24092839f028243624fac1851b6927b636481ff280a548a409c39f21b214dc0a78073024a1b2440992dd29c9204e1cf82d925a227b229bc73d296a45741cf90d9043e0cc436482d9224a4b4419f82f927b246eca9382f5231652cc84d815b22ce07fc40989f523060be4364853717f643f4983453794862fdc5f286b5275a14dc5f951838d920e7c16c92d122ba436410f833f0e7a44949ec9527296a0be48c591bb2966426c0ad916703fe136c17a918923064b749c7871321fa182c98391ff285a38328ffc1e726820364a605183873e0b6496888130ec927d65f685431791204e8ae873d073e436410f833f05f252d4364918b05b24494a59909b02b6459c0ff918927b20cc40f6812513ea460c520869f10261acc8be882b10521fbc3ed86d30a1a28f42dc83e90a05460e8ae873d05f2) (ReplayFast.packedGroup 6 0x16540378ba483e31e5c05741cb81da226a080c253015e16442ca8c81264e487c674810119a6084c0198047007a338c20f829b21be33940f88cd719f214d406782bb0eba4dc465880ef213a01fc62d831719aa1e240e542bb819e1ee486f8ce50ae612ec229845b262a31d20f8c29b19c6011c01e85970b2a07c40648c7500fe00b407787850536011c2ca8597007a338c0f880c918ea01fc01680ef1962437c67285730576035434686950b2608a482e842319c232ac28384ed0b0630220f8c10105760a6c66a804319d2338c20f8cd3042600cc28087330ed2335467482130b2225e465581f08a03437c672812f19ed0a6e14d8c75030a325a14dcc97053604d4365429b808e00f464b8ce30a02033c66b851705361a5c4fa8a5e8d2f0aec3468697065d145e15d80470b2a165c01e807f005a1a3434a869703ce145c07f819b065d145e304860f0b260484a464501a62a33a40808cd3042600cc671841f0a0243943e387350f72114c86f841f0b22164c6728573097633bc28b45018b22011428046cba1be339229accd919d21b34365410199d214d466c921f0b22165c86f8ce50d9a1b2c6499205222a040463a8cdb02e232fa365ccf917e114d644e86cb05ea336c0c38c96885f33ac057853521be160425585910b2a1d1c21783e1167606da5d2c3e11677183c30080e125dd253e24890668e8f35a44a78723a3422f6229ad21f015d14064bc8ce087cb1da43a34253815e183c34a83e504a632fc59d88e919c6030c29a90df19ca15cc20e850108a61c8c670847f184d1c8e061859320ce11dc391450191d2338c05486090c1e16442ca83e100de108c053849d19c204542804b3b997e05cc63a4253815e094c5d2474980ba06da280c47f0765094e05480af0c12183c2c988e904a6127c833425387ca094a255c07326150ece1d98b3b0a862cda1d9c5410a962e72129c0af11d20ecc5fe90df0956140422982528a031a5434685010d2e1a14a55860f0c1202a424e87491a9635346088ffd26a91d263a48d5309d214ac5c34749818646b43a487bf0ad24912255c6950d1a140430786090152127466684ab1991309e9b391ac97fb333c5fe816f194d2ff666781751a5a353c4748d550822030c1d985910b2a437c6ae857318221d243df84b708a60f842178bfc9823030c90e4bfd9ac635546ae80d9014e028c13580211a1e45643308d230d9a2fc21d9c8e90b2611dc83383b291d316442ca842b188d0f9605480af0c12183c2c983e517fa0204996849f20ce0ecc3468bfd0eb61a542c980af0c12183c0548081265a127c833850b268604546088593015e419c86f88e89823182430780a9093e1a542978b870a862e425fec0af174b34149854b958af64d7a592d12d17290ece1d98d5508fe353a4a7cd591aca15b46b048e9988623a427484eb196923a66a684ef196d0f964a780a9015e18243078ce7192e2c9424f8ce30902164c8338c97164a338c673860f0d2a14bc0c2856918ea0f94a17930a8eb701243ad43e58d1a1a541f288e90a161d6e07b875a964b16442ca842b07c211940c28c74929f02bc0788763a61601cc08343e58d1a18245ca92a703890ece24084831a95094e2ca80af0b220f92057c3b3015e327c3b1894f01e2331c0b4825319bd253e0578c9f250a337c59280af193e4a144a78cde8ec71d8c66f894f0ec6337c592c169198d1d8e300860f08d602bc64f934727324a147068cc700420454052876295af1a3434a8049009a141a566c0472361253e0578c9f030205fc6958c7d2402447c56647e1886231c23c4c2e320711e1e2a3854916b517964a7903e87670ecc66385e50ec705cc63e45e59a860ecc663852b0c1e1a5429780af193e00e434686010b26165c2ca85e5008e01fc8959315005a045423580ef196635043b1850b084a309a3b1cbfd0a9230122f2c0af193e04f41d980af193e31340d043b38c1e1a542978d43015e327c346860901e204041d98c7d159a0204024804d11de058465984a3218635042a6892a876702bc64f939902fe337a19cc14526c504060238d06815f02bc68d81011a16349c1d9833918fa0364307860104a630421d9c33918fa03646194339815e05ac663817719be1a3434b8c7282031e240578d1b006e036c19c8c991a06012c10e81010f0a179409f8d3f00ee094c635433999be2c940bc957d1a55040606d83b3015e346c0808c9319e20bac3b181330062164c2cb87f51a661e145d290e50f0e0ce41dc8cdf027e44040db43b3808600fc1d94763815e346c08082150422342c6498cf08eb7165c2ca80372701179606180cd1906064466f43b39906340c15dc21d052e42ba057c0af02f6337a057c0af01c2052c0db82538afe351a10fc4310a4d02be3b1875b020200c434a86970b2e16540578d030086087c2f28d0b04121f8466f8131077634cc12982851906011c15d83b3006e01fc67e802c87670aec3f08ad68577179468580af1a0600c402187630eb6087c10487e119be04c41dd8d3304a60a140cd8c8284a734fc84283b30e6a1d0c30786010576093c1298c7d2256320c6868cc708d64f5a3f0c7e10c1e1804608c46b02de0614663923f18f91f8605787e10d1a1a5c06c8c7d02d6314466347e1815e340c2f28d0b04121d8c3ad821f00860ecc018818f198e064c0ca8cb31906))) (q (q (ReplayFast.packedGroup 6 0x17362e682b3121d1736423876706d6019c03485eb113e25b445285cd22fe2562452c039006e22866df81851cc1227e2e98f6a908f0dac38b892086d7211c3b38b23122a1acc4a98837106620ec3b790090f420e641b58947113e229446087970ec608dc42c835d277e464244fc36b122a022c0318067058a211c591803b214621641b9890111410dae48a808b00c6019c16288470ece2c8c1b5803b278e234447590a310aa0dcc480889e91a32c8c48a93c707321acc4a9883b0f4220cc80488370ede211c3b394c7113e1e5c3b188d110a9254ea818b2292030e143b148d186ba525a463c61b073219348789091216d22963598b2311822284448c3691165211e1b5896916460acc423486182d63ac2423c89106d625cc468884710c21acc1b58969164619349e383732a06254c452883705f21f8c2d5484786d625cc03280672866211c4638383114a0cfc19a8f3c91a3022c0318067058916ae01d803d298616ac30c93ca91670b2c91a48478d660d74591864d06d600e401b803b007a0e6c11b92350e061e6ca7d867305920b2c40a8833114a40248cb9257068e254c19883c70da205940b188b28f2f022c031806707120b14a19436b811621bc1b582d9121e23445d287970ec6495c1ae833121d220b41cc82b322811e5e4688ba5121e18fc4238796909f00ec01e9478908f00dc01e949b08d91e5e48788d106d62cec421879725b620ca3cbc90f11a20dac59d86fd1202213cac890990f2e1e1442349018e7a0dae591890f0c3a24041b588b497fb18e401b803b007a2ff2480cb231202224a5fed43908e50dae1b588e8974b1a7435285ad12112cee0458063006e00ec033863904822b76162827891a32c8c1cc854b174a243c30e863f11a21acc647907f10660d7459d8adc974b1a7c48a4b3ba5b6243a591c08b10dd2b361b288e89203243c30e876306ba22d4474c39b046e54821b7c36f0f1522ce2e491391af52266430876710a916b601d803d0c6216b23aec63f0cc91c16123839d27f516a631f90a0811716a44748705122a1a7c359806500c6019c034917d1052208c3ed8feb011654ac87b8b3b0b92227436845a9922a1c14474803b007a212c48786af0b92174c2d489088e0b2454382891b11321d74425489992361d9c45a8acd12111c16382891a91231bf438c470592022ca448a806700ca1c14171833f039200e401b803b066a39440c28db68e0b1c1448a488f8c6a00dc01e8b228e0b22cc3b188910e0a400c447470591d21acc032806300ce01a41cb808b0e0a20cc804919102a240640aa8898916722cc4498385116922ce127954705a2495c19888e9072e019c032806300d2022c35088e90d6622ca59dd25b12b12ca63b389089647110c2394add8ec62242480c91b122a1d9c4848901293e22d4566c6a111d21acc033806500c601a4045889d072e22ce38288350fb61b448b785c9116524062a08900958f227c2e988a094bf254c2e9896893eb010487947cb848e1f2a4a2c58d2221250630c86230c3a530c4a342ed9d8a0bb476f492d816e4d949ca490d8d8248a247dc38f0ec523ae45f8767118d22ce92d890c913b0cc419a88930f130b4492b475d870e1d72045d431011601dc490889d011601dc45987891202156c47d48e7816e196c1d482a70542185410093ba8f1302dc1d480172b321e2420348b3913a02dc045807724d249dc4f5901111652276045807711d6493c0458077002e0ea44968125113a41cc202859311ce496a496c8eb011601dc470855f11f523ae045807711d350c449048e78cee4bf2459c73d02c122763648329064a1a641008853880a142a3cbc8630aaa214a3c4c201272a0a8411e82c68cef1b2417c82d10ced1e1601b803d2ac51d9e355956c8ec70be416895088ebb08f431b8c9a811750c4023804d01161d7447b90350752071a3aec04d2862022c02583a90ef224d42ac8941038e14bc3adc04b00921a64347832e838f012c02386150c160aaa045c04d1fc6012c02380490116071c1d482a1034e4bac15681ab0eba23ac472855b11ce057c3ad88b28ebb06ac2af855d125a24ac0af88b90eb70d8c1cb8d24838f013402580490d92142c34c83a9065d022e026804b008e196c9b281c6811302e401280230112022c82d949108091d1e0ab82e123c51cd606b8425092234dc20246cb805e00fc5634697a3fa0be492945958dc21b9c1c6458b894a160229ac5351f7611fc7db4535890612047da45178a5e3832283c60f0d2a14bc3b945018a862ed2255c0370b2e165456642bb8c1e1804239429b879a0fc20f8c7670221040620a90e4815f02bc86f80af243e02bc2c885950c0204043078adc820302bc14d930b00c216444bc81f1020200f459082bb02d205ec64a42bb8d2a1a343ad8507194a4c640bd8b2285370a6c92382ba885f16442c985d30b9e251215dc29b021a0aec08082f702d210ba15dc10102d204040f880af11d2334466582bb03022fc46628661198202840108762885f0604662429b895602ba129cd5f19763542080c0af085e040414d82528577333415d8cd0853712ac069868d0c1206dc0ca857f0e2a0a6a15dc6cd19850a6e30785910c02165438c811522562b72129c0af04a610bc080829b095606dc59486090b2215fc2be8c871912322ca0c8979190a45742c5429b8b22) (ReplayFast.packedGroup 6 0x181424e45ad870a37a22d5c4ed1c3914d674a847f1d2d138e02680471e1237dc23f8f0488df15cc78443f1a30a4bb4221937d22f64434212842720a611b42c1863926850eae1c78391069e0c1e17c83068703000491d90be86d7371c6ed86cd1bad00460088c390a822dc2008c54b00210d9e3a287a7015a00241f84317825e159c39b42f3a6ea028c1378082857b01bc03685e885130c948e3832884bb00047ef8d1c84b302dc32d913a84ab1acc35c8c2c84871a7c5e641c9806200bc6bc408b82921a5a034c4390c821212033c62104660ac412c406597ce07243548627059608d41b3806523a20bcc3ef87e720621dc41a4816b04b901965f385c90e5e291492d8a6e80c739c40bb8dc8807b00940148160807700e477f83b71dd500e61e19578806f18e4121809d04f1005e0978112802b3b8c6f8847f1dc1004e09a84eb0a261f1440240118a862d62000c3810022022c00a886706ca0a2416892570662220c00b801310f6270c8a4882d0f420f1c06588290fb645bc43e882b22621a7c41e884704aa019c034887f0bd60adc2e9859d0f1250f436886d70e420c4418b86b7027210642b280011d25004e1c080170022022c00a886706ca0a2401d803d24fe465c30c846f114e004c8134017811600544238289007600f400b887b21fa49fa00bc381002a022c144801110ce220c16892570662211c1c98365229220a43ed916f0ef621f200ac015002e2164423878f271d005e00b82890ec60d741c082f912820054008803d108a23044619197204e22fc1d5882a802f0acc1ca838106ca08dc14482f91282004c8a486eb0ce655943c887e3121e242432185aa802b093c008828904aa23ea009c289104620b481887a106860f14164833124ad00461c0836b002224fc1c0836b0022004c2a588d88027004c1b582890022022c44682f9007200ec810838310c60abc15e838104aa0194031803d00ce01a42d6878512aa25b438e86a50c863fec96c401386d60044479801325422362009c36b01160044446864f05120be401c803b20420e0c4318233055e0e0431582bd0db200dc3168097087231da008c01305120b4c36192dd0a6a0e84045801500ce1deca3a8203065e062c00840138e7a0a24169937b0a6a1b0c04582f9007200ec8108383057a00dc009801718f2138c8c5453585120be401c803b20420e0c237c08b13a621d442c40118022018c04580b905120be401c803b20420e0c15e8b2308de05dc7688def05163b22237cddf1caa0a2c72d438184aa246a144c255051214d42e4838111aa213c52f897287030a2446585350b92213c387838110b221542e9885c870314d42e4884f01160e0443f887b0ba6220a1c0c5350b92213c44987d30c861a9c4238037007a497c956882307021294818846f206e431445f47d38e1e14d42e4884f0116018c03382c51126095401d894713a60e4478c4535921e14d444982550ece246a387c08b00c6019c162825516761c3a3b3d5a724bd14d604582890ece224c12a888910fe21ac43486a70c824b6441f8b3b071a2ff2144c76711c2211ca39808b051221fc254806300d21d9c22984c9002202e401b8017007a101429a88430fa6120c22e8dd28fa7022c144887f0952018c3e94843806e11746e847d380d21d9c22984c9002202e4421478f8bfe1e3a144c28904aa152c4b4428980c601a43b384530992211c008808b017200ec254884b19e633d46fd8289075a3c8a144c61f050e0a2486d87d30ffd212e425808b00c600e403382c505663972425c8930116018c03382eb10960b141598f3490970194033833e908700dc01e8e1508ba35ca3b3d397108d1c3e1c694328b9b1b0c1d0913284ab17343b386e90116019403180370076019c03487630bd60b1419f827504aa217444c883f1086216419a82b30ba63cea12ac7670b9a1d8c01d808b00c6019c16289d304aa253478c88a284ab173403380690ece17ac0458063058a1d8c4e9825500ca0cfc6348ac684ab00dc01d8f1b1b7e09547a345cd8b9a0194031870f071206dc43c890501160af401c81b110de212c1ca82af192205444f948798b9a0194031870f036e022c1c482bd070a00dc009801110ce22ec42281b1055e23446d18161012e223c45648758116274c159883e8f13442ca1e83110f111e3e0458063006e00ec033860d15b91c3e3c7801500ce022c48082030e1d1e5e379863707151c3e3cb86c300ce019419f870f0de61a24a65470f8f2e1b0c2ff870e8f1f24043c7879700ce019419f80150116080c36183ad27664e3a3c7c5cd00ca01a447588b50dbe1bbc3cb801500ce022c48082030d860cfc3b38063006e00f448a84cd08da0eb419383250592049443a8237072a21e4a77894d12ba24c449c878f244a46a248ad3970f2d2406a398796913b186c9e848799126243c44e939290eb1734045887910ea14e443448eb80ce019419f87970116005403386c305b20e84193877b0405234601c8037228d229e0458237046a20fa3cbc79706d617344a181b100ca018c0db808b111a00e401b8863057a0abc452ce3d030a368a3cbc36b114a1e5c45348a586d60b8c2e689430362019403181b7007200dc0338977067e0cd46d245358a6a385470b847d1c25227e17c92a88b9b2ca4045886f122a022c0318067058a1732423c36b1241)) (q (ReplayFast.packedGroup 6 0x12c03b41bb8376405a064c0c9018a03346dd40c99b46032476a46698cd237bc05e8da2817f02fc66580c9018635ba665cdad017a37d205fc0c5019a02fc6b941d183a20c1a664cf3507723d2a663c7190e16068a662cf3b07723d42095c1370256389a661c04701a201da61fd2212436380a335c5cf187d08a61118229060d19a606280bf1ae117b633585ed0cd1255e30e869f12ad330615a82b3130932fe159898c99770ad4159897e996f0acc4be4a5d825a38aa50ac2ad22c60f048fb4a119422297450a4cb5818237d2659c2b5139532c6026842300ed2b260768ac89957174c2e589ee994f03040638d6e90830ebc05c4101856a0acc4204045808a0402652c6c305a20c9a3a7c74f1971328e6528ca70aca328a653c5691acd32962b28d5b19471b84371871a993f21f485f4c9b88fe46b4944829a993301140218eca992f325c64c821704123caa64ccc971e4a083479d4c978416086410a8f26992b0864a504c938d5618bc9fa90dc96732fc425984af167132467f193a322f600ac9ee4005850a001234bc41108fa1a5a645c637058d3226644845b08ae373a644cfbf08ba3752643ce21090211f470c4c8580da0a22641c211042a3c72430c8611b8132060b78e4e98fb4d3c80742b785720ada63cc2b5130120f6308883c98ef0be42c986c7249131d61c3909686df08d41b74c738c5654ba000c047000131a6a18871e98cb04b407482e9020531861118267058d316e23280dd085605149969375129601dc01281dd2611314621984cc8e731b6439c48078bee516a33ac39506be201a279c6750cc2246a09cd10f078e04ac09c84f2989b3c0422e8dac988f4f140b04c438c7e5512619cc331b1605bc6cd4c3382e6061471b4c278092012c1924c25a5d606a40d180d300ed3046025822100ed303e32186410c7a28aa604c4c1097e01da5fec6050bfe011c02684a294bb29742548a26974b1a441a94b9f9d623af43308ec080cb2ac44ea80651621211e30385ff18c915362a68846964b49a493b8160908f2c944238c2496e30be416983851b092cee0f3819e890f0b540f24415a0b20c1a1a3c23707360d1a15bc7e30f6212bcab482b7090e121420a8d1086870b2c1af83429653173c3b34b2397be0be4038822524a60c12273c6b70fda1f6c8e485b309ce1b3a1aac1791b690b86170815706a91f2635087c90fb6167c36881c306620c0a590c6f70df21a248f644558c7e08d415a839706c23fa44ae92370ffe115256ec0732331089e113822d060d2b1e9dd83a90c2a220c0fd939492db08044b64a6f872e423480591e694bf191431f91ae946708fc9a449d38452089413a49c38d66154438049778c7e45149da883692e70ad41578a1892b31ae435d86b312b107c62a18bfe80170cc40f694d6800f0b4418140058412002c3a180ab000a001c0f8496d8ca6485c1fe80b707520aac124824511f600b408f946892d305548c8495d846a18fc15a90c127cd25660a08c12928f251c2ae8bee928f51cc4a3895912aa2fb24acc53d28e62f524aac3ad24b9251ea39895512b21564a188a3d17d2187434f8947161205045dd4959a72e51cc5be4955a8e62faa4a3c395128d254e11b83650c860acc30e828d0f2220acab2894d8ce643a24a3c36528bd250e10d948a91cf4f1447d4807879244dc403482f8d8e194ca4a90b5080204940ff949d1126142a24ac6c7040f194ca4a925b1fc6080486783fd0752239c05b9395092a127c11e825c801f010c007820687cb20bc1f281ee92831b74abb493f8c8a451249cc395255524c60eb908888bf00bc01a84390c3e12a422f4921836606d403b491b903e427c84c424d8c721b94221920911a10006000824c8c230004308491580024cc2487c00120392426000939e920b00049cd49018002561a1eec00107b923ee000923a91e7000481948eb80024ee2470c0012951236600094b491ab0004a0245a580021692468c0012539131600084c491970004a1248c3800240f2460c00122390b5e00082d6917f000496a48bb8002347245ac001164122b60008e10914f000481548a3800246da44cc001241d224e0009166911f00048b447e980021fa2446c00121c522260008fe69107000485d487f80024292418c001106121f6000904a90f70004822402d800200b203bc00100ed21e643c854b0a820abc52c48798a9615044f348759e863d0423f8e0090df0d341c64451811e1142435d07b213e5502434c0012a39219e690911a90c7137c26c840a90bb1964328820290b304b40884855890215a425b8ffd262d213e1cc9070851f0e5414747df85f21f7a425c6c7238114fe30d853e908f15945cf4845872a3242421c6dd24291a0e17c86828f13186c3c4483f8d26022a034c4a900d120f6373918e8f0f14f43c342df8c160b7a24ac65b09291aa635086a88537103c14d47cb873a1f2a103c207266520be05f8d0c8fcf18fc519407b817a01ea091c2dd02450c0e17c830286130be4184430585f20c123f2c36d292d1f7e1688c608fa718cca2147c58d461f923c7c6a128991e2631e90f08f0b4c2c82647718c8255523b1c2cb2ab91cf635194068e5f188495c470f8d664eba354c6b32761000e09780028d4b012c6804697825203a42778367181d189e1c290028c331b14a4a459daa5620bc2ce449d8bfe) (ReplayFast.packedGroup 6 0x3bd23cbc797071919a65d5843d185d032e06586689aa705f40bc8d8e9aa335bc6c880051b41353e89e920a9a9b4c3403b40c9819249926a5c45b08ae36aa420c84102f626aa6a3c1811ce1350e0c38ef482ef05dc6e04d41822a492a69ec1870f0a05bc7504d238cc23efa640cd23190205a471c447188da18d48ba847108820f8a69bc16302f23ada699c63904ca185a695c12902663a22693cedd07723cf2653c17b02d205fc6bb40cb8196329a691c17b190332047544d21830a061c6cb4d0582d605b46e44cf79d363a1c3308e98996b19847d94c3f987e32d24c9c37506f2264a50ace7702de3af21dfca1522c63b741df8f3c99d30094ad04ce59b82376c3308dd499ab1a4407f49ab9356398a664cadd0a4926ae73d86611ced0aa64d582a91c8d331e135940c998b10c42674be585664d4a4d5c17b02d238d21abc357071d210678a8edc8f0b05ec0c081691c650a5e14b832481934e5c064470d88da4a0421f842d0f0a0f3c24c4633887e18d423840c98192052428e8d3f0e2e15f49238107027a331c42040c981921c3489586330e1a065c5f2470d8a3a34fc2be80c913564d0438649ab8a3a34dca578d3f0c66050c03b842d01921c5c2be8579198a0c4c0d295bb02be26aa662c51d1a6e18cc06487170afa2f949c7819919de0e441d5885d19492f9628e87170afa0324a3a89ab871e33ba319c51d1a7e15f431948418042210245ad0df0601210642081a0914b11b4012844523251c5677c8cf719910d6616983588e1b0eb40d243c183020f02385c1750312364a36ac36306fa0de44d546bf914a05fc0bd8d7e8c6735149c744878ef60a22180c6010c1e11aa14ac29506090b7e6828ef2852b121c18040c9875a14742bc8d3705be032414a8fe10c1619646879077085a4d8442e93ea876b08fc48442a982de3a92064c0c902920b7c9238d230a39032616f80c9055234fc38542a99a6e34fc16f86e3055210d469e91d32722194435f42a9875a18cc1da851d0ef62b5438b8d37052a1434198906f286251c4168830903860aa45fb8b0f17ca290c5a5889d17050aa638686d5103a44c43f193c1055228ea386c91314822c341478be2876b14743bd8ad50afa032469b82df052a0ed483b865905be0a54064851d0afa1dec56a83b504de34fc37187150d1a50421dac3b5198a335476d4633916a0b7c69f85910dc618cc3869410916b147438b8d3f05be48fc87f8e0c8e174c5432b8d208d7f18cca0842df852a14742bc857d05be11b42168523029233ba16fc51d0e2e0b7c0a492470292041c07a85311c190b7e14a851d0afa33ba14ac2950b2634f414a85930b220b7c2be94af15aa168e45a8ce885bf0a5408a8720852b14742bc87171a7e349c14a826504e648fc2d182df0286148c9c7842d0c16343a2d1c70d0e1621bc17c8d2a85bf0a5428e857d19ca069a14ac51d295e349c2bc8d410c721b5ca14846d085a168c6998d431a7a1afc3bd829505bd350e28e85791a4e52bc6a0846d085a168c13386d708820f8c93a8717122e350c94145a388da1b5c22083e30c724a0437182790b46075c9c5887e9a833504a188d329a831474a578717271e17fc30682791a82383269bc0751a6d351632c870d0cae26626a1c86f0d021c526a0d485121207541c64d278a3a349c691c6c3075a15f481d8d229a7f01bc03585229a7b10d42f48d3780e2148a693c6c30a3a15e4693851d0e2e4a9c30585331c1934ce9b991e50a4534b621683d126ed34ae37187150c2e110c6854d27a4ea4a9a42ec1bd10b9098613682609a4703440d243c182fe05a46cb413182620f0c1e08e649a43553c0514d1d830a36b268dc14f15b21492671c17f1b11334e6698ce29a230acc1ca83631e7d343e04e809f267d342e925834d26b1341e99f80a29a07340c0c0817b1cdd341676786611ddd340e77981871c993406302919e99fb17fca8c4cef99fa33bc0c381891af133f60c0817b02fe360a677cda7030a39025b0c3a7034d04b62e985cf16c104ae095812c998b33bc6624cf787860eec7b846d78c7211c236ac6d50cda1b5a67ac17b02fe3632679c2d1060d33863308d9c8e9f36cc0c28e4c8e971d3c3a54cdf99be0edc1e18efc99bf3d3c1dc8ed8997f0ad465f45b98c7e16e2569c3a123d125ee15a82b312f52b463029492851350c41d6828895232b4c2e98ad08ceb0acc33a43b59df22a447b883b51ed90ba67038f6685cf0ba471d8e3f05ce390262ccce119bd313e62c9415189d33c635390e8999b10d48704867806200d40178d86819315e443340c78192031a548c3b9077e3e2a096cccd1c4a04b471f4a89952212bc5444cef87760f0c7bb4ceba4d64fca064c0cb0191031e06480cf018e36b2673c031006600bc6bd42898d860a22672c6c3272e0346068807f1081010e020804299ab1984a298cd499a7334c7b683c11e69338e76a8ee3077a3bba203c49b088e101a61fc0cb187d335e66b8e46996b32d461f4ce187860eec73341319cb20efc72b412b826204aa66fce5b0772395a66dc20f042a3b1265ac0cf1969336610882191e35335e71e86611c99335676686611dd1334e1df83c31e85010e021803f1bc9333e0208cce85db012c10e807685d30bb417482eb1d8d333e01f8de2826b04cc09a8f848cd719ac5ec4ccd826604c40948e809997))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c342878b0084eb274c13a82fb067d37de43e933683e71a3c34c81f29beb3dcc79b8efb07863d326f8c50f16913796829933881e302040784de3976e2f742ad8bc49b4f369c0b98ea09bbf07540034c0d8d6e30326eccdd92599373e269843d25c115d67b085751db136b66e78dac9bb718d4a5f4dd98d024d126ebcdd71da9335e0c3818119ad375e2b98ed681bb037491f4dd580de4a6a6e9c2f92491374647d92d29b9f159c2b58efa854b07f415246d18d664a543684dbf812625726ddc63f2a5214b26dbd503140d36cea818a0a9b5b3bf42ba8fae9b571c7c37c4da1a79e24226cdc61d0c7e48ca6ccc62b246511be6d5846e8aef36642ba85771f3122260af888888df36842378f0e9b27364c6cd4dab8ace15ac2b48f069b4315d42bb8fcc9b3b1f34aa14d9b9e2615d47ec4d999de215cc7774d978b1a186c3fb4d938ace15ac7884d8997ba37e45828d8917b52bce57f84a715e50b5689580a526ea021424f41d185aa07426c8d38f024a19441444d8d9d7e37640b58e789b170e64835950296af14f42a38b569b1323a451c4d87829e43b26c2cfcb1fba16c47984d7f83ea0c926bec6c929e135e6023804d093535d60ff802c91cf239c1944d738d4e2a926aec1a7069a0682699c3952ac9338629e8bca99bf0e5c1cc8a0c8a77186c95e40b18a7602c49748cdf19c209ac1c491fd29921c7c1ad4d078caa514267cc3fb0059214e2e2885299bf3f7c91e90fb0a4d14ee0588cdf198e33e4a64871d25d214ec693906299f302c4670d1e526e6149a66fd37d0ee50a7614e8f0d0ad63f5214ec5690aee3c4a149c293053a185a65ccfdf2a6a479203dc39900f632e266cc69f15810a1e7978283050e37fa03dd01f00f5331673a8dcd02d63aea430c8611cc50fce06b8cc487730f3420783f2807300e41dc417782ee398a65ac14107150ee679e83b91ea5325e0b58b9e991744ac9a081a88427084c10c8c9706163c5a642c8fb06512416482925a95a71b74a5d49ed8456322a22ac61f08a911d6094847490bb1b0c5694841842a336241fc68f107d204e10d885c851b190c146431780820c5a386c6ab2335179685484c8862732d47d642d7a2ae3da2113c07705ae089a0f9c1f30655087e0418d3281fb1ae453740b18162323405880fd043e034c93d421f843e02c40a7937f0a4e10c4420421f81fa02c40a7872126fe149c8b8843109f6357207ec0b101fa48f493d40fd81fa087c058814f0a4e01d46ba842d247a0c4c040923f1a0e110c3b994db20dd0c4e05881a50626068210fc0fd0162053c9bf8d7519bd03f6058814f043d02c607e906301621dca08ececd026638f2058c0b10bca48f408e45e5a47a454440980fd190113ee1c4912a823b05248fe83890bc902c627d80fd20c614ec058811d18161b84364808a81631c34642811d02924dfc05880fd1ae627b46708cf893db1b84045470da9a6047409e80fd034113ee058811d0292539c236411d81fa0674058881322ea04720ced0630ee50476a278cde816303f40588b950862068c08e85268163204c07e89ed20c613ec058819d198a1c343b944fb81fa27b45ca84fb0341321606991509027534c409490181c21332409c0fd218e0eb438f40fd990a03f40c681971af24c549be924d1a6a44ac132827304e20c1c2ca931526fa44ac40987730de604543408687092e142a409c81312021dca6bcc0fd031a35e2386c70d0c6a124448c86f2920345d4a27884081fb03f49be89011acf48f491f49019a6a321491e915106b503f669a8c85247a240491f934104e609943b986e122ea359c08a86f3289e048407e91510d0221044f6832d091e142a480d23d1afa35e40a6852700c201d448044fb823a13ecac285269afb32143b99175289e34d44f68cde9af33214693cd3506b500ee01d8d271ea5204e06b8812990b35e4043819703361c7c360903b075e1dec64280b89a831b841c38d409af703ec8404d79a9a635d26bbc14d0a4d35d6a60871e9ae71b0438f4d419a8205826b8c1f3112531660bd8c58800b05ec0bf8d751ada00146be4a1185662842691cfc31a463d526b7ca450aaa28d2386d42724ea180c3864d69992e477c66c4d6781024d041c381609a6734cc81f4d63887e4cfa6b0cfd524da3da21f3d175085a11c41f34d4d9706150c5bb4cdf9356061467247dd8fba167a66dccdb1d860844766412d989e152c09645a1875216825b3c399072e280a1ddccdf1e723dd41dd8ee6825b04b45b34c1d983a35342ae855b171d35365cd855f18052d7e84790910eb92d5681c81a296a32d7c5aa855b16a1352e98a90ab225531366a58c4c99c305a40bf8ce11b3134f647d94b893070acc15a89829a3b03946a64ce199c236523c2cd1d1a7a1e140ba8e2c9a3b34f43c28e4099c7338c753816f1c95338e0b4817b1c6d127621f849d08d5329e6538ce31b2606147164ce382e605bc6bc444b99c634747234091889602426aec6bf0e9e19846ae8ce382f6338a6aec6bf0e9e198468e8cd69ab734cc9fe42958c3618844e541eb852a07aa690c16f1a412d9e5b38b6281e303c40b04435886a4bcc2f04c87990e3f1c7104d47871e0e3413883069a87350c6a38e4e9a8705ec6a14d598186033c7044d55a47e068267ac9ab02de2e7a3a7ccf50e9d32ae65589ca999310c4664406380c6) (ReplayFast.packedGroup 6 0x19c49198739138a3684550424b84960b345fd451187de191c35e858f09a6156421e877f0fa21f3c3d887ef0f8212242428771103e13c427a865f095a17449b8884315a61d0c11d80aa859b0b5c1258bf516222fbc1b882cd09ce20ac3f7954b17f1139e1b890e90d3e2fe2166c61d0b721b645d688f511e22ecc35e869f0b9e255c375882b10521fbc3f187db09ce5224331947b0d9e0b3410585110e4e1cec15981ee89973e547c984eb1d150a8e0ec93c28497092c5f9824b05ae0a8c57f8b091c6a2cba151c2d704960a8c3db86290996426448d88330b9e42b43bf8c38899730bc631877f099654aa314cbb1173a325ca9542a385ae092c5c182a31236173c5fb42a39706157c4b18c632a5620cc80487191aca0d8c1cb8fa71f620e3c1d48a6d0cba254c1268b6881ab07ec15180d50555092e16b824b237e16e440b861d0d760dc42a186290abe090c96f46298d762e6c7108b9684970b5c177862916162c243c5855f21320fbc48d8837049617242e787b103da01a4578871907e236123c5cb090d762bf41be8e208c5318a41b885b90c3a1e2c2af8fc9276e102c5f583ef0e323f2a3c5c61d06e21aec3c58e2117011e2e70b8ba88c530dc45bf855f0f1a152c43542d785ae18a45e18bc10f1620362a18c008f171e2c2a18b128f1718741b888e90f16496c2e485430d5e300a3c5c543148d18a65e18bc10c522ef2336c3970c3a23a431f8c8f0f16293411894a48c532c041be863f0c3a23a41cb878b101a08c433690e910561f8ca528a3485af0bbc16b862917f52bde81883950cf648c24a9c4a90c3e0e54a62867b24621ffa314cb110eca2fd430e854b169a0fc49768fe302a23fdc5fc42d785de18a416b8b0e928b0dd47d342d786c60b5c3db85f728b62f3a16bc39706c61c645c1855f1f623e9c1c6838f05ae2d2c4a28bf285af110caab933d2a7a48ac8f282d6928b426441b87e30c3e12a4aac85c9122e56aa2e3c65503fa171a23dc3970fc61ddc11b82b3298a554423d93528c5318a4585861d0c7e0df457a855f1f922c3240bc8170c3a18fc4a288330e520df42a19027163925168a2909915ed205e2a18b1a8c5318a41cb83710d76150c12194f3179518a61cb83710d76205c8d38b7f0c96157c83f878d0c5221ae0a892ed168d205e35d880da94617e23bfc5591c6d17e61b8861d211e23a44198729104d135e26981550ab217e471b42e58fb61a8c30d85d305ca251226ad03916750f96aa592d7204d0d661ca895286931eeca0d42ef86b24e5c1f2400f8b9e1ad42c786df0d460cd4165959b101a4fa440b84d509ae40243bf834905de08ec11c800e87cb0d641f2886a901b1a8c40647958ab21e52435c6c3075e2f645db8bd71bf22de45ea8a392a96173c3f6880328110f961ac83ad07c917be31082b524b10f963bd835886ff39041e54377831a127a1acc35917b9096e41b883310761dbc85687a1079239042f7825a86b30f941bb837f06b218d4233435990d60f941bf8377070a45344c382bf181a0d644e483791b72025c5a88f44981b0e149604633a8060cba1bfcbb717ae30341bb83e510d62a94725863f1c562f148a288370ede27241bf863306fe47e484d8987046205cc9f34e4b954a05444e48e2b06fe2f14319c6210c7e156c26991450bea20cc3b587ff215a14b415a85fb087a199c9f38b79094a024c3194e2b978a15045a04de38ba64742435c377270a0f92226c44f089a21aa606cc0d07c935ce0af86e720364f8c87a868f01e627ca606c15f120e22364468ac490d7071c0164377976e0f941bb94230d761dcc16994ff17b628e441289c886ef2edc5eb8c0d06ee0f943b986bb10d62f6a606c3e5297a1dca435c63f1ae6187483f839327e120267d18e9109d63e9a1f2cb0517ba0f945db8bc51bc60d8c40343e587ca2f723b6c801101240243b687a10fc90f965db8e4d181a1aec5eb871f075237e431f8363072e423469c8837106620ec3b787e320121e843f289c90c6e08f41f293a728b239421f2c397022a411c31d8e1f0dc24a2caab86bb211a20cc80488370f620a045eb8b79154a2f54725891b10d629bc1a183ef041a17ec11c848907ca38aa728cb4116f22f54254958a9c9b30345ec8bd70e3e28e4a638aa5271a536c5eb8b4108aa2722725cbb7120e157c48493b716f2009c723c96d158d39060b4852c8bf30b2c35186df0bf138de0aa941c9c6b173c48d4e2d8566173c4ab4e2b97aa2edc5bc84f31a4930366068bdc9c4f173c3574e218c3a1a7c31f90e925be20ac41487ef0fb61ff270cc39b2a4a0d1a3fec5cf0ffa13a43674c0d97ae2c145ed8bd90c3a18fc6068e178d3e21c270ac26123851ce635387389c270b441974e11887a1f32703c747021130363598c0c8bb717642ed8e2e86ab060c1aa4e039ce23bd40b18eb683ef07dc9434d63872e4a8c3834ce98cfa54343164297a9f6402c1a3417782ee3b7206ac08701aa065c14b80b891cf4fe44734c978996516a420c1851b79083e42082131e3e083c79d431386263d4a610c9ab192e33925aecc210a822d7224ec49d19d2358a700c6e50c0a182c221941099d73a0473f83b71d0515d667584c68853159c2ba425f8852097c6084213842e084a6ffc225064937de03a80711bed37c66f88b3c99d733aca6f92609bf701cc03584cc93a7)) (q (ReplayFast.packedGroup 6 0x40243d087e513f2387c4c0463182a20e6c1a382970f2219e43bb906d001624e22fbc33129ad135e1b184d7072e17dc70f8631191e20dc419883b0ede40243d087e5130118c650d8455131917de1cb8a41191e20d441d87810f420bc44fc44d7873608dc159879b0e060f243ff85f721b6135c5a445f79702135e0b48e18893b337c35985f3052e28b45258a190c964264537883713fe508470f898a88f310f427a43eb872e323c41a883310761e0485687a105e227eca2d89fc85e30e5c35982cb0d460cd41788a6e84130e6c60e8209058640a470f883302aa40243f289e486e31adc26b4355983a28bc5268a570bee38da104c39b183a0b0c814883302aa402481b8ac083e3531c54a4011802207c4587401184124e5c00843219b9205cc75b41659dea37240b28eb6854b0914152424baa7e0d5403140118412004432f82ee802308241778321097a07c41258011224e19b411b8371187a30d45ad86cf191e0acc30f86530d8e11e2125c20905de0c8425e81f108920fac2bf9291224e51bc125934701ba37340c28e7487d708241778321097a1c64a37858501ba349a190c1f105de1ccc0d981b50642082438c873907d63834318858128524c9424e47398366194c36391770b011cce39982ee893b352c24e432185de082419087190b011cb66278c5486430c8439687338e32161a190c4491af2194c36391770642126408d814f016a0ff46e887268e5b51bc9db818d2b42126a393c8f310611b6617693948c530ea405b93f9034a18a40d343eb87d629e45368a4f14b2325c49f43eb8db21c9c63383eb18ba31b43c887e30f111c9e11b915322aa4b2236ccc3d185230d44638c2e8d9f2d6c1ca9155185e30d4338c2b30c3e173c5af4371872a08dc1b1946b06e2307c32686b3259119b652c854114390dc60aa879306e111e6146883686e315045b941f184124e5c0f84283846e0e545f2420782364fba0f8c1f1162207c458581f10412139c23c861d040e2c241be90e9217219b4415837107260a0c3f785b3162d19b62738e2721d2208c7f5882b0fde187431f907f07261124a818a0f28da46f4252823d255a26a2103c4e708f20df410344e78d661aec58b4207a1d2208c7f586c7040e36da23cc69f16190a0e35c861d1056208c1b887ef0fc63fac58b8a092912506c141908e86e31ae431f882b1052208c3f787db1fd61fec8a28b1d0d3e1ff21acc3592a0628221acc6bb228a36ca0f8c20905de1c641ac81f117ea139c41587ef17f20dc41d48479182e19a635a85b288f30ea435b85b317dd0dc6273882d0f4218741b88479148907c60f8940f0752196c05b8371072e383469d8f8f1a72112470a838e8b6718f42e794890b6607b41f4892c86b3082433486c7040e194c36383588cd31b1c1038653292a164c3368a3f18e619a48df824d139d19b61b8861d11d2209c41588230fc63fac33683710c3a23a441388231fd618fc882466986e254144744629807a03dc56345ed8d76294c7108a5683e30dc431481f10bda2ef435c861d11d229220f8c1f10cd22032314c6bb0bda18a21accbf506b22912334c3970d7217e232fc5d12b65191e2a08b4c8c530e5c2a185f9179517b61b88a5f072e42342fc8833147e4024a378151068d17461d4900f0d32138426f875b120a2b1a2a5c36309eb17dc4918d6289ab10f42699541106642b42968e4102a205bc0b98e4309aa36a21f5cb3128d50b5e3bf872b10720e5caa042c9a0f60a2c8dc420984120b5c1648b0e821f0fbcaa587eb0fe242b488487c30a5a122427a81510152043c0d442c987d60b245d78c19186a1dfc3ea9107096250c453844b186c651aa164d43105922e4460d8c05149e19041b194c728d608dc159839515760b441d686c328810b26a3982c914b228c4443851114d90b266078363046e0acc1ca854b0962531c1d686c30ba2552c3f587f320121cb43d08d3320da0f14164943e8ba30e5411b8363173a2a7ca3582d12881152e5d88c3909a605543ca44b1975619a46178a6d09a605542ac91da87d72c3c5e08bf3286251cc60783ad271e18245fb8bed1706290caa594c707de173c15983950fe61fb4557872d1006227c90585ed10c612047d543e58c3e2bdc3ff90da85af082416b8b01177a50c41b89473181e0f945df88f9177623f40f743e5981e2e3c5118e2d17150b5e10482d7161650c41d6938f0ef618ec584837d161a38b450342d784120b5c8df83e5286251cc1f583710d3e43a441687a110561fbc30e85432a96294c23cc3950566435c88143eb86e21a7c874882b0fc618742a18a25172e173ca0443e58a862f3216bc2ef04120b5ca18837128e62fc41d686c317d22dfc51f83ef072a152c5a383f125da3e240a8838f071a440c3e9862317c10b5ea3994310c3a0dc41d686c3059a0b5c1f783e50c3a2904489828f072a2f8c8e79223155a0fc43e9838f1f110b5e30e8beb147a440c0a890fe859b303c5108b7d1c5a2e02125d33d0b09082612582cd178507be2c786d90c3a1a7c2e786b521d2255c41588290fde1f8c3ed94890b66198ca3d86cf04120fac258847902761ccc2fe8769046e08e40f742cd84962f0412582d70599140630e869f0b9e43a44118feb21ee20ac3f187ef0d7216cc23e9558859b14045808bbb177a0dc435c861d11d219142c788ff146a) (ReplayFast.packedGroup 6 0x1aec1b195af147e02dc32d959928da5634ac4842509820a940fe89ed266d134617c8635087e12f49a59429259613ec6f295a488734edc224865b2b324eec02684391211127631785a688f31a549a3883f0b09092e4b3923f04950dfe69f8588849b09345e18bb50c7e51bc0a8837f06e32a849ed8a6e849b093423c82e305f2536c9c6849d0892403ca3793b722ea1bcc34c868f09c205440ae93d70bfe2ff4016837127761ab4a1a449d97a2197c22a8b3e86e30afc1b1837113222d3456589d486e31aecad7837088f3093411c845fa01e206c3438796849b09341bf8bd10c7e1aec1cb908d106e20cc336883a889b1254314437f8892403ca3793b71c3e1a64347815d06c60dfc32d956b277601343938439921650d21bfc4390c7e0dfc3188635285236fc4c04439948a4e74005437f8c7e18c41b8ca1308aa2602126c239201e51bc1b886990d1e503c1b1824c84732f4435d823886e31124807946f0d321a3c4b38363049a196c868953505aa15fc1c58cee849b09341b4cbf91562531c522424d82a218fc35d863114de27e20ecc0b70c0e18142d083a919721b620ebc35b25e214da055c01105de25540558b0b01562c4400880ab03ae2c04269855b068a18d4273863f0dc2451441b88330fde42b457a843d0a5a390458681752a962c240ec8b070d56563c503839b109632420ecc63f228a20dc3f19131106a134c36d82f105ca268470f8a7c83af02ac177801109ce0da431a824d11722c5c58988d126a2008c013837103ae0e2c4d181d90b4a188415a85c916be0e649e18a0886e3110c97693b71172234458a942d278e55f450493c3075209c4465838a849b2bd45819099106a20dc3f187ef2262157c273863f0db609349a8880f116e23440eb838b1342076431082b50e19093622193b70c6a50b458392ed26a255f40ae918509a21f6c30d94fd1612093435085d305ca4adc53e8389264109368c2868f07e2231446885c7141e079c15994c51c0a11fc7ab41d7a30a1a6440793510dda23442cb8635049a075c51990890b7a42c21b4c01101562bd45809099106e1f8c573861f095255642e48b03116e2c34484853f2b2a2c1c49889a0868b150457342f18c421a842e991791b2d0b5e3ce87cf06fd0a8e2d4941b0b923cca055c01105de2554055423b947a2aa4a638bea841308d411b898a81570044177820901560a8c11d8bf50dc22e145e8891f178614441cd8bee859f191c5e8423b854608ec5bf864b07d62f2a151c0ab04120a8c5fa8e1f06c62fe449289d512120ad49e181c303b21e3c5f342a381564edc10486e104762ef45bf855f072e0ea41cd8be908164ac211dc0ab0412387c37093db04760e5c8478837106620ec3b787ef20121e843f289c513a2552c1cd89cc847718fc5c089b71fd20e6c15a86210ffe506c5be41538c960faa055c0ab17ea2dfc5de8aab06d2192c84c8bf1106a20ec3c087a105e102ae055815317862ac45fc8bd1170a0da41b84153815608245e18b85276e48445588bf9066a4e8c24e8bee8157082431f80ab02a608ec1f58bb48477157c35d863f04721dfc3958839072e1c2211cc63f179a2a8c1b1839705964afc3be879905e1054e10480ab0c7e2dd435d836305460d5416b40fd8aba11e2055c63f089a02ac1c5836326a2054c1cb8c8f106e20d4419883b0ede1e0480487a10fca0bc44cb40ab8c7e03f435980ab26a2555c8c292ed06ba1a643478151072e29bc6478837106a20cc3f787db20120d143398239112e2ad4484947b03f617da11cd54b155102ae31f8363072e323c41a883b0f021e841788aa10c7e0d8c1cb8c8f106a1e0441d87a105e220dc3f782810156552c4258a9281fb18fc0a9955725da0fc40a88239157203f46094239872e1aec2af8a6f15b60fbc1d48faa82a70a045a48bbf01570d8c30f83972a0e08e411d84a9087218fc35d855f21321ecc41b803f0f5e117c0558153059e358a226c36317021acc31f8397211e20d441d87810f420bc454b42978c1618541d4829727c20ea49e1844c893b552c1f6d17328f50fae0aa843d0aba152a1f2d2af0cce024c21b956e87373f8c9d183d518ed0b5e31f89b906da08d47f483970f361dac846900b0fc902ae84c88370fc61ec42af86bb095201a486d87b307da0ae43a080aa854718fc15182d706ab325c8a242d795321a8c1cb833510961c3c2e78b96854730744038b9a852f0ea4151844c84130a5c1048a45144228dc16b8a34841308245fa82970412193411b8bf10d664b245e5429784120d549a892ed06ba05445f88bf50d66337c14b8a3e86ab0d541048a3e86ab08245fa83630c9a0e6c11b86df0be62fc4359849d29f622440a888330a6214cc21b87f912222aac9b588df17c108263f383e50412291451b836302aa1f9c1aa86b307d6387c96485fb046a13d42ae897e841308245e882370dbe2e145e1843d0efe1f443ea8a9b220e2f9c6f4835d28d508261b1839b046e1e6c381876b041256c470c466d8ede40243d08e1f0fca271a32fcaa3271a271a26bca130a8228da1f2c7e709ae0f949a8918525da0d7434c868f148a002e0a882b3072a518c3c890310eee1e64836800b07890f9626b8363148a0acc5c283e51699135e3f384d726a24614976835d0d321a3c0a88631072e29043598c8f14de20dc419883b0ede))) (q (q (ReplayFast.packedGroup 6 0x1deca428bf7027230145c88c151832277c36e843d0c82163c2e793d5046650c4527413997e652141d3877b23122fdc0d684d317da18f40d78659048e434c0a88139170506be2e79485074e1dec0d682bf13e22e0c2ac83ef1ece10247ab41ad985e2e7461a89e70c7a173caa587bb2141043e0ae9431021d04e621e8559035a1f44296410f82f2057400883a70ef652140ec8bc1074e1dec2698139021e2ebc5708a7118be10f42ac81fd07de193c2ac843d0fa21f543d887ef0f4212240d7907b050a07c2087c6b709a60e9c3bd8c0f170610f42ac810f17d904e6269877b15c62fc45d88a7512e225d46318375181e10f42ac813903fb51dc296413987de1af42ac843d09a61f443e787d50f621fbc3e087a1035e12143b8907b103e13c409c84ad041a44620eccc39185e2e746028ac3186a1adc2e7954b22e6566a0bcc15d286200440ae8543074e1deca428179148e300c5ff81d9156646244eb869f1802173c4af41d98ef62ffc5948c0082f305e4a428bcb290a0e9c8c4837d03b21dec3208cc103fa089e4ab85cf179107f6a428bcc83b30e9c8c4877b290a28945cd8b971372192434f8b990b9e4b620bcc3a7290a05e41d3877b290a0df45e5861d03b220ac375925f19b107663f78bcd2a962f220bcc77b153228945cd8b9716522e620aec1d917f607645e081d902ba00440bc84d30a521edc113843d25c647e20bcc1d902ba1c64008824d17f614a43db8179149e30641cc82b3073e07420bcc4d30d7605e421e81fd13e20afc12d8a71131e18841bc90991e92344c419883b0fee42b43d082310a5a39040a883c907260d5a12dc4d30d7605e40fe89f1087a0e6433e8833107642b43d0852d1c8205d41e441fd887a4624a0f839302a236720bcca31175e0e6415981fd03a205e44e0424d83b22fec0ec8bc103b205740088a430a521edc6a6843d0d76134c33e8833215a14b40a894b109a610f435d867d106642b429681512825089e2948d4c83b3150c0ae41af87de0b220aec01102ba06ba0bcc383283e3e9c7b4818f23ca3c4c92381791cf107468c482bf1ea506be1a58bce82bb00440ae81ae835b0fbc3d887ef0912546c83d415d802205741a581d106fa508c0ec864b0dce208c7f59099035a300c1cd8bff0a0230020aec15d002206be1a58bd082bb00441a58bb502ba0d2c1be8aa3213220cc3948cf1179505760ae8391258206ba105c39921cd07f61bc84d32a7228c48a2839904660abc12d41d9938e090c8be41d1869635320d7cb8713721aec4129003144906b684c8c032a16291a0aec15d254235320aed4bd1c1901d632a82a6802302ac9cb800f801e2c4417780110156003c0ec81ad00ea0dc4574815d0a822c4a03ac0ab05de00440d6800f03b22c2c1b8815d035e02dc32d8ae705aa26841bc82b5012e37246e0838b05f201d20d7c2bf035e2c2c35d863f13420d6415a88371ed21dbc2ad862d141506be15f8aeb133a25cc2ad8f6882bb0dc4224900f28de4edc22f815d22ea54c434784790a8a4f5c2ff8bfd12122b9c1bf8c8906b612fc0d9818d1242089c2518df703a106b600781af160101d60d6849500ea11320d7c00f1622004417780ab001e076412682f909a207f410581af05461504577420ba01e1a64347843883fb0bbc00880ab001e09340ec84d10d7611dc0fe834504162c6a1a2c6bb0c7e0d6441b876f15ce26843168345141507f612684d103b251bc9eb956128de057480784e1276e0afc26881fd161a26841bc82b5012e36e437788b7140e169c9e38b0683fb2d9c4588af1133a25cc89f849d15d906be15181af106e1f8c2a08af1133a188415a941b03f90a8e58e8b1b134a188415a81af106e1f8c15141af8c7e02dc35d908d072606b424a81af089901d68688075080d082e2ad820b141a2bbc67489a6841718fc1ac88370ede1ddc3f1854116ce22ac4578af1140626744b99135159e0de431082330b52199c105833728fa4f9a126c1d907160934a07865b05aa0d241a28b02869351bca3689670afe33ba126c6bb038907c61ba959c83b307c412681d884ab173c92c424da81e0d120fec495161107c60ec80b7281e174424a83a9163e2c7458d8aeb16120954aa6861f0b660ab41a441d99622387c27381c59616281c5868db714fa0e64159883b06ea0cd48a0400f81564e5c126800f178506be86884072a3e01d603a959e835b12fc260844d03b231ea007c24d038a0bbc05580110dc2003c0d68635087e4d2ca14912b2b4a506482983cf0c1a47ba0d6c2ef002202ac0fe824d001e2fe423b81ad035e1adc2a089b50c420ad424a83a916d6506c3dd85b2835b06b40d7c54116dd06b60aa8541136a236c46b8a1f0c420e54422876d035e06b4a0485db2989003e0fe8bf91c3e003ca07836917e9003e00785411529003e1b181550a822dbc46b81f1143e003c24a8b6a849b0bbc00880ab06aa09321b8d4db0716425a1aac1fd06e20d5427a8635269650a489595a52832194c7f744f589ea15045a944f58d6618fc96482350a8226ba1aac35503f90dc60fe815506aa13d4a078e1f259e0dc227ac1fd06aa2ef470f86b302aa18fc5378541151909361778011015609340fe435586c6156c40342a5826e38ba126cbf10c7e0d545df41fd849a2f2c224900f28de4edc347869502a22fd44888bbd1212) (ReplayFast.packedGroup 6 0x489c27985c90ba6426c4c48cb30c1a1b1caba424b89a63842103d17b08d6111482b806f207d074615f8fdf1c0d06be0d7817f02d236520d7ce9d02e6368a0cbc19702f605a471841979d3e05bc71f40d585de0044087803b06960d749c2839f05b2065c06a81b50366062c17086c717ea2e145e88a6715622fe45e18bef03a210f419a92132a961fb416b40d580220bbc087803b032e055c865839f270a1bb406a912b26d24f5c9fe934108a630fc0358adf020a1c54125820718b206bc0e8803e835f016c036806f1baa17a4a2e81af07b900fe6b48def1c7a3b6c01f8031083e38bc24083ba84972b7c0e881d99d9a05ec72b40d580220bbc087803b032e4e141a5896706a2055c1cf86ef14e60764613815d076e1afc15f82cf0496038c9f2927501a9092e15f82c718c208ac844925b1eb1081e199833715c9076687786bf03a316dc5fa4197a1964e141a5909b032e15fc9909281059d065e9c291f913220afc1cf89f32072067c0f382d482ef116c42a415d9b4a05ec0bf8d8082731bfc2ad855d144500ee08780110076025e1cf934c80770bbc08780110dce025c0ae819700760e7c16c90752192181c37a868106fe092c0d9818b05c100ee1778011021e057404b839f02ee0764373819721960e7c1ae81d1040e055c01d81ab0366062c09c895904b500ee10382bf0dce065c86580a5073e00ec824835a840f0afc3738197219602941cf81d1040e043466288611b1a0e64151855b059105de1cf815d03b2432c16c839f0dce05740cb809704da055c0bb81b50366062c09c82e10d020a1437942e1865e0ca456c887c850b18bc7ac413985b21b1c97c912525fa04e20bbc09702ba1b9c0cb826d12ce025c0ae86e7032e0afc4c890cb014a05da136c2bf1322432c052839f040e043443041ff92e626c20f8c2af13b5065e0f881fe82bb025c1c3900d23c231d40c7837f0495025e9c2815d03fe0e7c86580a5012e41d4864860d0c2a065c9728cee832f15fc1bb4097873e4e143778197210e20f40e38096832f0d749c2815d03fe432c052839f03a20a144ac819706a209b416ac1a32072329a0cbc9590dde0d740ff90cb014a23641cf81d12136065c136c1ab04b7096426b4197857e09b40cb82a30a82096a164c98314950a8e6608a54832f0d741cc8259055e0acc53983c3032e278c900855b1ee90a169c282bf02ba07fc86580a5073e2644151860d0c2a0d44164857f050a1262164cb550d7d0a8e377938502ba07fc86580a511b2426c136857f031a126c142cfef19263d62136c6e70d7e40e49788d5d091a160a0cbc39913b626bc4ec867113b905769c286e70ca607c416a839f21961b1ca4a815d21920b840cb813920924b9c677415d8ca61b1ca4a839f0dce07c416a859303a21bb4377901504da18541a8820724a6057465392fd0afe4be40c8c191093d09b632985930dce426c30b815707ad098675c81731b95096e4b9897c84b3540c41d87a10732362c1e4820b05662fc419a899a849b329c1a68a7283ff18d425e934b284e3fbc89595a483e3194c31a84bd2832413c895928083a3057ca37410f812a4e5c0874095821e00440d68095073e46249f88bfb0e3207440ecc247210e196c352809683a346244f881d1057e0e647b48a4f0ab6296207cc39929f641a489a4097857e1d1c12c81f503f64fcc04b4095835a0bbc0878011012a0e7c8c4871903e20e7c8c493f1057e0df40ff824d0a860e7c8c481d914aa295c43b80f90c7e33042e48956849b0e64a7c41ff86fa150c4f2898513c61a7c359839929e502561778011021e02540d640f98d8e432c46c839f05f21b9c09c815d067a03e204ac39f23121c6404a81f1848e1d1c84382590cb607d40fd86a51fbe302404bc88321a102561cf93f1231211dc4c882bf1ed2150c4c8837d14b630dc4f48c3b0ac6190c34f87d912ae4ab41bd87ab0bb2025c04a84b6835b06b4087801103fe0e7c0f889330e32098460c8abb18360cd41268a4e83e30e7c9f887190d760b641cf896102ae0544865825b0ab617d47d88815073209b412390870cb61f2c35281f084db29c44458a7514020cd4351959b28f6172409c8a6c84b70e7c49e825b04c31f2c0f8425b958630e419a8c3514b209361cc82b31ef24ffc7a941ff835a2fea0f8c39f05b225840ab88d9210e196c8018ac70722111c1369050835b1c64177810f002207c42a181ac832f055c86582d9073e1b1c09c92f9064e16fc08d819703f2302424d41af83fe34f20d6c37d073e0b649f88961035e1aec1268ac1157e06b471089fd0f962af20d7c39f27e2300c60086af0d6606bc2e787cb17fd09361cf93f117961aec0ab839f27e2432c46c837d0dce497c41588290fde1f6c0d6824d0d5e3fc42e4850d0b12096c123908704b2196c80186a5043a0b1c0fd888304c1096e2f68877027109361cf893b14ae091c12c87cb03f630b444191bc83e3043c008854303e222a4353925f049a20a41cf87db27e230c461d833528f509361cf82d921961254363912511c2258452d81570ece172409c41fd9b92061473841f192de238461b41d994aa17b452341af86fa291c0d6c39929e61a9c55141798d3e1bac2a1862b13c5057636390cb0b8648bc09c83f703f2055c08f8c2482731b1c2e1922f07fa35d2087c01102ba05e408783a72312)) (q (ReplayFast.packedGroup 6 0x2aba00ac003035a00542aa8020802b000c0d685650e36000c00a83911289005600181ad00ea52f400a8003035a01d62b28772804315245e0401580060e341ba81ad0362159438e8ef5002a0084a378159031e1e0c0c6818b25ea3e3c6e48e0f1d2201ec7384021800606b41c685650e3a0dd400a8fa70aaa34bc372928b00e90056001838d06ea06b42b2871d002a131c7ce81af0aaa3e9a00ac44300060e341ba81ad03623bd499e85491f1e0e5c587400382120bbc007800300424e148128b21031e00520cfc05b0e910476359833505960e5c95f926e82130474084824a823b04240cf811d021207d208ec11d040d082e1cc820b1fda53ea103c10919c1047635d9593106a1f6cacb93030213047408492a103a10476084811d040e057c2a388dd1119081e9508108823b0474950815f0a8e233c446411d8aaa06c431f9593106e1f8c08e820702be15942a391fb28de2654544908a840f057c2219019203647ec9f6835d0d0e53fcac7897b10ca0afc6b988be823b564c41a87db0aaa1aec42795972542151ca4f8a1a8213042411c811d0a7a301a08ec2390212081c08e81d8840f14f4600411d8472042408e82390212081c29e8b12840f0dd431f8239021206c416583970cea081c21f82591256291ca9a89d712da0ad46928bfe84b315440aa8d62840f06c433a839705960dd431f85650a9a358c3838155106e20cc41d8929124e2e1c80487a106860f1c10383c8849b2b749b14239847204240e8423982122f0c0848aa10aca18d46d5838b02122c042b286351b5604541ae81b10dc22ef433a82390aae35bc9458b74847319d431f839705960b0c6b18837106620ec0a890090f4251bc1a183c707922dd447e88f9040f17c42fd8333056d0426084853d160608e45e54109840e042440781048213081c4078109040e203c12682590a8e2bba12cc6bb2b2620d43ed95970a8e2bc2126c375040e203c35d82cb072e53a43ed95970a8e2d22125c53d17a1091e2a3853d151d081e2b2871e83f70e9c92e41f58a7a2ed20ecc5470a7a2d3a0e8c547167906be0d78b3509662e320d7c4af23d5067e29e8aa282ef36bc0c28e488273129c5b640758a9201d208ec53d156504262a38a8a820b151c5a640759576293c4998b19112201d48aa40e389d213bc74640d58c361f7205cc03d184e058408f8c8480eb18e437283b5209d00ee2698dba8043043c001801106ba00ec9c2802100ea02e48ba93db01aa10f4325855d2b5a20dc41a883322621f8c85680e321521a240828aad154e2aac1788aa0820b4f6c08284d3233a2efc6f18bb8820b1b6c2968e4102a209648f18a3f14820b9451d40e3a7b656b441b87e32262192c21e8541167a2d245a182f1168d03565bf8b81152e2dec19a87c4817345d44e59225136e27444cb864b0aba0cd436885d3139d01d68ba92b5138e2a8c5da8b77179a2f1c1b986a30abe192c19a8a370da2453c2e4803fa4b62f22010c011021e000c8ba938513aa2fd45fc8ab10e7a2f9a001c2ef0022043c9c28003219200540da81b30316063c16c907505c2181ca00401592ce33bc9fe93411a7e160a001c10f05de004401d938506ba1bb4377834b01aa000c0d581b5036600541a6834f268606340c5810500ea0b843588259017200fc0108c1d04da1b1c15091df063242c42f080e3066a2a4445040e395aa3cea05cc2bf0272008203ad385069606d40d9857f002a05441a6834f268606340c5810503561bbc376835d055a0b8436386b104b201d4150804b23be07d418c90b11242103407180b9076e39ca071c5e1183a09b415a82b91956038c19a899681c73dfc6e281771c1502e673481851b8501d614282a2807f567c8778d7e8043210472f401583560d2c1ae9385002a008401f8c1d0d6609648fc8138807f30cc0e88eaf02e636f200ad385002a00868659320802b06cc0da9385002a30cc13691f904b5005681c810900421d1c05c839f0351000e06a8011021e00ec1a59385033e091c1d1800323f20054895936927ae4ff49a0807508a630fc0358adf057a04140ec871518b2047401f40158022043c177803b270a0d2c06a819f000647e44b381510d7e43bc0ae801517e209b4359833518862afc54e8ab704961c0200ac3a321de309c0ae801501c609746d88c610e9e496c60e9089066a2a4200ad36f0b05000e008803b021e4e141a580d5033e0e8c3a382470c221bbc37682ad23f2056c0d7912b27ae4ff49a082a7054230fc103805b00d62b7ca0591df020a316466d824d03f600b41e88d3f202a37d41918ceb000637cc1db8014849b3bdc1db8ee0835f0044087803b270a0d2c06a819f23f2259c156824d076e057456c870522da1d3c0d78db104db09b42ae855b171909b65cc855f180106be15a8db1183a173c4f089471375067e08786ef00220afc136819f069a06bc89593d727fa4d04103806b15be04140ec871518b237bc7688ed3073211fc517833513ed06be15f89670d7d067e13682bf002206bc4f9912b20720e7c0cf426d802209b40a8834d050a0a8c1cc82af13c626f44ed855d09a90a8e09c82a30592373c5164285856632ec4c18cc1197e04e421e956709a61f32136c01104da44ac1cf81a484db329c81c839f2196067c05c806b0219096e4bd82b5056632ec4c18cc1197e1a8c09c843d066a) (ReplayFast.packedGroup 6 0x2fe0e9933481431a6426e820681330f043858da6806700cc03cc06f0e3d00ce03780030aca160c8fe85190a3600cc6778ca71b62112c03c90ed02ba1c643768cb5070e099c01e8b2d19ce02340cc819b025602fc36481cd003222941ef919526f21d3c20f8219013256a446187f500862b5425c4099889611dc24082d70aba02640bd817f1ad902666f68c4d1bba0bac547408da1da0bc400140798006160c0198e2323fa329c677851b0a32159409986e10dda1bbc050819b069a03941c58b2500be01e418a88ad0c1a514203ccca719de0d340cd80e5164a017c1c5824f007a066437780c70d7e112c001815d02560f0c36481cd00f2023445282791a3a0f7c10d874f189a3c0c04c8d508143000c2c191fd006633bc0998ca7024a1b240a093c50399016627c84f68067000c2c191fd00de00cc02c8785198e09ac0508719057e165445a86352256111414981a480b3160c28c851b01b60bb49b4957d247e098c13782690e324b346f486810d0e1a24ada93790382016411c887f0332343c4bc891880b3146401481211fca07a2019c0030b0647f409986e100b21e143768033032e4ca483781250d92431c12c8123044a068418684ab1a9634b434d40338066160c8fe8059078627ca02cc1330006160c28c8081019e2b7c83786c902824d0491f8225007a073402c40cf810200cc09980030b0647f427280cf0332066c0958c3f0d920504a2b803d01f61374891850b04be07346f4832f1a063f9418582131ca604c20e6c6ed1a820e2a098c04119a604c420f8ca0819f020400186c9028202e2019c1330dc2000c2c191fd039a00cc3c286ed0dde033c8379329024a096409182250342352c2558d2d2609033e001858323fa338c3c286e10a3614642b281250342011c895807f262a330c127811504ca09c43648259024611dc8d98497019e35c42854033839a04cc00185830a320204117803315be41bc0a0903f247e089401e8059a59a495490140338006160c8fe8de90332066c6678c3f09ca04ac02c92cd0d021a2448c89790282448ca2b830b04be039c01982e719b63c0c39889f50e9a040c71241e9a696502c235844110a501662c191fd025637a42b293d7268207a422992cb1baa00cc10789191a0625e482a80590f7e334c25d8cd705bd08be0e6808102661b8400186ed069a515c01e838b0036137412541cd8006431c00193f90266160c28d8519010207341178adf028221f401e8380845f0b940d38dd92255073600185830a36146492681cd15be327a0e6d24d2102000a099c06f0e31033e15489f3019e065c10a8453006608bc64c85e10b320f740dc81331c7639140e687bd248904ce0b78133064e3a8a197c18102f638a2193c4111c5d00ce01880331c7506be06b81ae85e3049436488e685874fe409286c905e107ae040923d207d07a60f581e900da008c81f42b985860ae47e7841b1f71097e12f85bf05790b0e20e82c28647224c4538cd500590bc69e282a684b71b2412d41af892206ba172c12500050b5e5c28bf509522d3216ac081054d0b3e0a0800285930da458842c3882e107c7e042b9883210847de42b7842e1452153cb2d113204840b0425d86ea0d8c541825d150d0a8e2c98d0682c73bb475a81631cd90a260a0838c850b049412c81a284bb1544540425b824a48348404259824a0ea4a7140d1822a0342125c115121d01ee1ba807a848f173c2e98a6084731bec6778689040f02041a981608233107439b410b821a042c8fe811883f70d8c4c941af884a1332084cb5716b901be0019397075a0494a6486c100de2664084857d0366043e282869905c101be1d6877b272e0494360806f00da53948378d90821319fc9d48d90802b14747884003802a499400140d1848218dc67e8d010c2d005600a8003021e06c42b281ae802b000c08785650cfe4ea400a83ad03f6062c87f401581a2043c00a824681a3000c0878565275219fc36183ad272e4e3c0fd818b027e034408481b683f70eb424341d99f3e13b474740d181b203440db813f0351005600192650006043c2b281b1002a06be28e846f03f607642b283ad272e50c46d69261035d07ee56f8ad9299d07d62308d5a83b33b9c2b38ee4835f37d41db8428802b043c2b2801500064ea40c7818b0cfe121a00ac003002a499209cc71100210056087801500061b0c1d69397034a034416a410f80060bbc38b810e802b000c1d680030ef6159433f81af002a04e49c741af80062b7c56c939728ea02ac2b28d1b2752133423741ad9cd63acc0b58dc68043008475b4139851204fc0db80d90213038493a40219a0a39c200ac0030042005417781fb0021005600181090362159400a84c7027249e49d481af03b20cd40d68bf083b33df42b38f7a835f2ce42b98569066a3e0a0d6d48528622c3433a8a408273159428e846e8213076400a85650006042493c93a90aca131c2a3853d16ae2cdc5ac84af066a143c7bd4109836204242b284c70a8e14f45ab8b3716b212bc2878f06821303245ab4021821e06c42b28375000600540109485071a04e42a481091632306433a8a4e82731c8440541098aca131c09c8f9b0aa6042457f413995e604e4084cbaf0cea28c2010c787021d00569cb8003800606b42a4801500062fea00ac003035a0054010407b86c60df454240218a92)))) (q (q (q (ReplayFast.packedGroup 6 0x86001806318d60464010412193ea35640ae8f5e823335dc8114021800a018c6258003006604646c694830282049412e94d30042033c3cb4119824a050493180cf01731e5c37b406380060494364810d023200141ad810d0102000c09286c902320504019800502ae02e4090806282af203c6b39022824300cc0868081000604943648119000a050459694570172043c07d84dd0752468c891850b040617046a1923d247e045437080b103ea0a745eb411981e64bc4282410d80060014364810b190103fe0fd802081974c848fa8025215218d49a586ab2a6d02d69fe858680c700cc0028003033202d403193d703d6033c82140b5869a0e2a02cc6890d0e1a0497581a9123203fc05a8059092d01ee2b68f8080e701ec735406b80660014001880f00d6161c85980dd06b501ae81c896723fa0434039806a8087010ca9d8ea88087059c0be8d9e80670b940018289011a04640218003024200cc93392e90746404c97b912f02b6032a090c08d0232000c00280a1014e1e0c040818f26fa058401e801b0d923212019c0050066028208cc11900060a240028d4282330714001404380060a24021407b82de3aca037ce6b1f0a3e0409a8d590231010e0018125037e010c002807b006601bcabd80a183fa06240c38d8e80df001462580a68067000ca8781b50366001462581a500de2e54053818f031a056c0ab93430f064bdc1a980a102421a2434888ef0066142a053c19d02ea061c71c406f8a06013444481a500de063c5d280a6834b09048c3407b837e001403d81a503fa0014abd8320834b06fc00181a5031e1e0c9be8d7b28ad069600281bf189601ec0ceceb702de39c2065c691021d01be281804d00dd010e0218003019606fc0028f6f1e9206740c781a4838b03cc8fe9242837f001402183be833b067400141a5876e3e3a0b6cd3702da3aa2031c0631aa636d40c18e4e8337059c71c41978ada05de3308fda82bb030470d40c7818e3d7a041ce6302f63b72016c2730106023c1e9802c81e71a1c349868f0d2a03ca099c2871ea63ca41458e08818f3d6c7048f5519363ac204ec2eb1e7901be94f806e811b000c364810a80f316fc6244033813a00cc063406f8a0a033c34c88a280d7136428185050d8a206202cc23f0255001603c8003000a01642be902280b30014001950f00de418c4b3806b02660e34376838b2002183c30593b720224df40ae85190a3650ec0bb808d04ce066c8ca937900b105de00280032a1e01bc831896700d604cc1c686ed2002113c30793b709b21b940bb8047121d05de03580050006543c037906312ce04cc1c5900120220e349be815d0af24edca1d851b0a321bb4307860b0c2a181402c84350c32347202cc05920e505760029023000504ce800860520c633bc2be818b2a661c62035c0050006418c800860f0c2a18149be84d900de252ca888e01121201b4035833f0e3204cc68490f90df60c2c0df8681224504ce0378003000a4df438c90010c1e252c9db84d9089e1b94376890e80b3136437284f9110a448402c831d10a5023e13282730c2d00160028c4b011d04c665f8bf0825700b444995b6824335e467c849a821f140c026889881cb0fec05a8497047e0c8a047c08f00f1029e0c7818b01421412047c08f000a06d40d9857d000601bc38c81250d92050440886870d324b2c96682e1014e07ec0c780d79a4238cc0b98d82819f1a0434385048197050403d40c788da21fc687408f811e0d7400281b5036615f42bf800300de139438c86ed05ca140c1f4804d0d920504408838b0d32136c1708393032a0ea406783f50802248410280c7019607b489192e70fd208949bb90ab1ca60ae426b80e5021e05bc62093ab0b9e3982067c005036a0b9400186c9036615f4408869905c20ea40ca84db0282140c026806f0e321bbc376808f06ba15fc27280cf25ce2b643f4887d067e089468f840526ee17141028e530572502c26b80e5021e05bc62093ab01ae174c730410f9d5e3ab46f58eab1cfa030c18b40e581ca0acc9d540e581ca0acc5f840cf836a1b240d9857d10221a6417083a90726050428183e9019d035e5e38155160d033e19581ed0132032e06380bf05922fd2063cb0904762fa205fca5f216e1ae4a754099809a0fe40fc8920811f00140c580030afa063c0da81b30d92043a019c04d263e108c1e78cb120ce0f8c1ee85df017d001603c80050066000c2bc808f01321e1481c810b2622068c0d085030d161b14895931509161cd414f9272811f00cc2bc8003000a01bc047903902164c440d181a10a061a2c36280d7084a124438c894f09161cd426486ef08e60a7c10f408f8066000c0028ca7011e4c5425e8284811f518400140438512000a002c06f0e3e259c00280330af2000c67782cf28ae006c063400592ce165401985790006033c43781990dda1bbc9888503000a123c3648d0a800b000c0198579019e0d340cc8503009a031c1c58425007a4c4443786ef0dda066c1c9859506ba15940a8806f09ca101436282a728a20a8c282808f0c7616ec2e086990e9e010c195833115be13244b2942d26ee347c13384c50d7e032c09380050392048415b8176824303941e38a450f321acc94c40e585662fd435995af0389033e019857900060b3c16140c7807a0374a2b82d5097a130c36281212999) (ReplayFast.packedGroup 6 0x444c6474087810e4d6a0e0c36503dd038e26580e303b106fe0c38002815f02bc2ba41ad815e374a0d2c0af1645067605782f2833702bc18d4189815e20fa0c3c0af0ced022e057808a82fb02bc5ef417b815e43520bbc0af251505d605782fc82db02bc982416b815e13f20b3c0af2519059605791ee82bb02bc44f415b815e0cb20abc0af0c2d053e5958bc6826b0334717412b888e391a091c3ed02431ad431e952c823b0d7c08e403b8ab600ea07cc64d01f10456286842881ff15e407f410f824a35f205cc643017104361b0895c82171a1c69640ff8862179206ec62b06dd02e61ca906c815f037408580b9015e0f6430786950c021a1407f86fb24c649e4239852f0162042207fc10b0a0d037608580b90a0e31ac2c885930cfe179c08a810d01ba09348fa8d5f1aae15cc07f410d817202bc1ec86090b260c0415d927d11824c8489593111711042e08580b9015e0f64180857f021d042e05c85910b26042c08a91f50bc2043405c8c7f030a05cc654939919a103762c8859301ba151c09140b98d1a1a5409080b911de52ba091c5910b262e8a090c5930b22178408685a28173012402680b915ae23fc1298591024210bc611895082432b5c05c804d009216442c9892f1292256c68a825281ff02bc39180ff1681046663482be81ff03fc6ab410fa64604362c8859315aa16442c98cae8217183c34a851681ff116463f40f38aaa155c47240eb85ea09e2072c06100b6133a06ed30f17b1032e00d805d020d02fe82f8007064a1b1ca7a40b980c2017c9c8408d85a2417c0468324816b1b0c82f40a197ba0e5c5824091a3e211d2047c2d1082a3292046c6c729160c1a042c26719f60c1a040ccad02f633b2039c633065101be19292f9040501b67d185731f3901ae701816d0336393a031cbd9168228e45bc8b0517ae22745e940599d8205ac73d40438046078a01ec06d00e2337201bc0b1019100b6021816480431b241954005a0a61012001c021007a052c1988005000600b497e8ad915be43b419f81250282520c43e805f260200dc02c879707161a2434e80cf0de222b485f850d172a183411e8393031e46ac6108bf117ea297c0354059800a0084980802d014100de001800500424c040a0802d071a0282016c003000a00f4010814b25fa43b4092805918160cfc11286e12602036456c887d00be00dc091948302820cc4053879707161a2434e80cf1232099485f850d172a07041c9802d0c7633d403740598006008401e814b21da036456c887d067e017c1128037260200140a0838d014d00de0a080d9031e020491f9341006e00a41c0403d800a00f40eb8003004200f4002805922e22b7c0928063029e146443e90a90d1242fc1d48393212e302c2c384610dc205041b8808f0c761a74a4193011b0e1434198808300de01cc1598a4480e70084198803d0a1a000c002805922e20504a418adf024a018c9be912921521a7484b8c0b0b0e11843708371011e18ec0a7851910fa1a2485f839300de361c9808083075201ac1598a57145e0fac507406f97e22fd4035c6b325661b4a031d3151aa90166002800302820e340468d42807b000c36481250a0a033c002814101e600f43cb8cee806f4df401b8160807b000c01e8081024a1b240a0902300b100f601e8003024a1b2414281230342140c28284ab008e44ac98a86930c72039202ccb2d021d01160bb8fd0807b000c81c80f3248500ce1068044804300cc0028003028200f4010818f21021a2405c4021804200f40da81b300061b24092810b000a00cc2b281410dc2018c23b806f035a02fc0358519172a35e4ab991751816029c1f3892107161e5c3788867040a1a2402c89192246065444a82ed184202d2035c003000a00cc01086c9024a042c01e806300de048c0a08509019e096c282804d07ea01ac0ca8921071602440f9812a80df11dc2b286c9024a1b840658637022a01bc28c8b951af245d405380730de62484132827104d61a2448c8205092e448c4bc8895063e394c05f8a151ab2021405a8e2f08ae348a05ac085016902fe6958a5c810b107c20b8fc280df032c08a863708ee42cc2b281410d92049437084e50a12033c282804d07ea039485491d918f61a648c08921063e331c1389123040a0884729806f0572021405f8b9f135633dc0758120817f02d49d58ebc816b0c7c6ac84b880c7008401e81b50366000c36481250216001401994830282018c05a8519172a45d405383e708e21e5c64486891232420489183e9112a0e4c1d481ed01320bb46108b6f017e2d9205ac00500061b240928021007a140c282869909b6448c04c8405013f10942c04085826a2972035d1d901fd018e00186c9024a00840858123007a0014019948302821b8403185191816029c1c587970d1256d448c908122460ea442b80990cba00b2031c1b529061b2409286e1019e140c12d850521520ea434c8695014647d4891808523b2026432e808e807b000c36481250042042c002814100d6043401e88e70752018c894835b02822cb43649457129648fc06e80fb00da230c101912280c7001400186c902160d6c010800300d605040868b2d007a1b24092800500661b8404080b528ae043c08a80fb09ba146428d91230a1610142e081f924ee036c04f8451011e0efa010c00300c600840c794d304b5)) (q (ReplayFast.packedGroup 6 0x72e02680491e0a3a1478784e3172503ce07982ee82c3000c00d80190282061c0b041c9808e01240d041c7819633ba0cac05d00b6011c024805f00c22d84592417f80ba013402480610a4e140a0bdc5790471053631a809c81ff161402d814d0de62ff407f416b8096012436183ad1c2505961d28164829b0174030814c82cb071c423817a829b56d42914143856621ca09fcfe90ffe16a208ac5ab1f89040e026804702063d5a006c05b00be0a04159800c82271904aad41039c0a11fc7ae40f186fa0d8c59740ef83e2292a06ccc470345031e08a8f610ad63b5a054c2b306ca187436f8643046e0e5406386eb0cde19cc0e48d3301521e443f185fd298a10dc84a40c7846e190c36f882b10461ddc3f1903126a6531433d80a9094a50aa061c047009a35e4ad180e4817704c404140ad8b661fb440180b7015a506c1189498815b163c31e85cf0b661fac3f687f9100610dc64e409d8c7e188415a82351fd20d8408687ff07c9024610a82190cc9020e15f800080ff08cc10740718c4651fa02bc397040d00e621d803a806305ac85e400d858a000600080388013049417740019ed20034743807f00e23d940a680311d6203b40048e09008e034c000891500ee3d7c7ad842d09de3d5498987ad0eb2045a004c0711eca0034743800900ae13942778f5b084e49c202bc0a9006201c47b28057086210b421380c680af003474380311d6201c47b2814d00fe00240418077172a02ec7af8481243a1d0c3a9880500ad020e018800d1d0e3ac40768009009a016c7ad848301061d54048927b1e79020e3a287a7262e46b414d8dc11ebe020c7aa403180620634704809d1ebe12046ac80711eca0034743807f025203a434b8f5b009a109c9958dc124324c5a04ec18f1ea6063470480711eca05340068e8700fe03842188915199601dc7ad8f29054213bc145877910e501c600480708123003442c8e8680ff01fc01c408380124bfa03fc0090cfd015e6388e62802707fc081400d801204fc0db800d03160364430400d81de4a12004c0091d0e04940048e8700263d940068143245500360048e8703163ac4006816f1cc5004e0048e87002604f4731405188663042009c50d0b0a0024743818b0025010e008809520c2000a006c083001300e400685810086398c0a280091d6200347af85651ed205cc6e080d901223d6c213891500ae014427284fe80af03647af84770902382403f93152256079c0ca823d03ee419c8b0933e80a303b42b087d70fb21d4c3d587450226015c028921d096e38242299314812303b4208847d09de15843eb87d90ea61eac06181131c120144997931480870024009c16f1d6100260068f5f00123d540c68e091ab2004c9cc8e6301e206146e087831ed21a5c7ad83f11a9a45d44bc4013802600c69cc8e62802711dc0068f5f031a35640048f550082159468b8031025206146e080d926861e0c021846308d2114c24f95a50c1a108c1e78cb102ca08142728e2f012225e420f81dd1ed63c74116809c801306340068f5f01e2004c20b85651c12356425b87b90f6a1e8c39f83db001202b2078c18d1c1212047b4401388a61164078400d8aca15ec7b48f65025e13ac0098f5508322b24758889b001a1ea4229845d01e31e0c6e040138026398c0b78eb102fe06146e0401381e2004a0bfc4650f05004e7b4857b1eca15947ad84130026398c9cc8f690aca15ec7b28f5b082613ac0e58eb0807300e476e40f1a7324d7475881731b81020e09e8e86807306ac04181691d6206047a49201000605fc6e08039069a03c47b4856b0297061c00840719ed2159c031404382963cf409f8e87029a3d940a28e6300e203647b484eb0122201417587511e3a1d3423a8c6505c63d248208271008508b6116887a849714d46f3424784660ac414641eb861e141209cc13903d508fe2e785cb164d08ee35992a5231a566a048c091100908e6024915a83930e546a78d3280c702840318b0481432f5c0028bdd01422f5c5ec871f0472174c5ed8bd30c5e0722050cbd703fe2a941a08df917b200145ee80a10e3e1acc3578b5f17b60ad49c689c884732f64359869f0dfa0d043748df901420d9443890b91b12192c5ea849516f107265ec86b306820e5c0ff8aa5271a27240e48239147207fc5528341120e00441d4818710d23ec43128bc484731bf41a0822f81f22084110c1ed043f0cc40f940058d864e5c1d68221006e018c582800529ba1aac31782ef271e1dec092860b0a06539482993f680c70504177400597a6088401b8341043e0bbc3619397075a53849c794c90ef60494377860b00c6141428184db000908861d68bd904422f4c2e982ef028253243bd8b05147217841b183951f190886177822102822c12110c6c3075a0bbc00194e129921dec3e98a390232344210fc90317b61c84147938284270e14001420f8c420ad40f7c76f0fc607ba0f5c1eb0129083615a89ac840f0d8408682b5277a46420ffc2e3000507f634f86b329e507ee8048729129a34ca0fcca11130e07fc25389bd055e28b20fac2d102f907ce001800f05a252da0f7c72f03861c320f5c00316e2003a0f4c1e91a2a29a42e98a6a83d329941238a628187030c23f836683c73304a4741d9892a32420ebc973196e07fa0e9c2b318f107360a08bbe83930d748e581fa838b) (ReplayFast.packedGroup 6 0x208451b8037106620ec80487a100ae2f2a050c00b16060e5c03a89c70d660cd462286a30476030ca338bc680eb01c41c4800280e3002c5818071179e37a45e38075138e387c5518bcd066a02845e883970d522f2a050c071179e01d44e386370df21c5c0684075979a2f2c0388bcf014218d459f82b500ea2f440058b03046a0d846f48bc70d421e3c39e93d303862a8c3cf881d000e0cc41e2947b07261dec5e440a180e22f3c6f48bc70df62f3417c873d154501d60388bcf00162c0c5e58455029a2cfa038c00b16060d945e5807117a20e5c0fe8bcc80e301c45e5806980ea28dc321806880eb1ba405540698c3a002c5818395056601a48e7877510022a8c05c866503da172448b943d178e4e845e44071979618740058b0306ca271c15a8d9b17a250c451b82bf0c8601a43ba88010506422c5e68f452482440a034c36503f500de35980a12119002e0018069146e2f340058bd10d66540c4198729006e2f3c4128071029e271a01bcbcd00162f443598069146e540c41b876f00060be407f9385138e18b49658b3e80172f3400182d305f203fc0058bcf00ea2ed4360803726ad002e034800a81ff000c08080fe8207078c0414101979a0e841ae8069146e04041098bce820301d45da931b16ee2f2c3bd864f0566089a034c10117a201a4a648bcf176a01d45e641018dfa000c8a680ff870a2f3c0a080e58a92025203ac0e509ca1ba403a809481e70e846f040e597964e5c5bb80e328e62f22071c61d0d3e552c1f787eb0fda048c394880321d20ef4a0d40d18ee6032ea18800a80d34f24001400b80d2002c0a08b0280172f2c51b8bcd12aa018c034939716ee12bc3608643072a531c55180cb138e18841b085b503560b441d681250016068a065cbcb146e2f34a638aa300d218dc1c482d1271e0eb485f860d10263c2c83c4069979649945e68955176a0324aaf806908ee0012034cbcb146e0acc031806916ed030e165839706be53543b140ab901650c438c403f97a218fc3598719007e2c0c1cb811d211a2a8c419883b1c3e40243d08057138d00fe01f839d20064d349d2835d1546271c19a85ee807f17242e7803e814707b407c8a36814319143258bc9092a2dda03bc2b3000101a625785531f9a49847b0400d801a04aa030c00d1241017e006886880bb003447d405b801a23aa026c00d0989012e00684928093003445d4047801a224a01bc00d111d007600687e88037003403b4009a86251cc002939717060df49cb82cc800b51cca18871700364e5c00c801d057e32ec0028009133e2bf457c8379006d002638b8363001228bc51380378b9e3d9c7a380370ace3d8a004c36300060b4436183ad0c7a08dc1ca800b28823d4487f84b10b9e2e6a002c71700364e5c00e8cbb057e0af46288717003e0af49c78005006e11bc0048d44803f19fc63585e8800b000c16886c3075a0af438b86e302fa00143ef8ccd036249ec6eb401d8032000c3718389003a17840f086c303e900769cb800305c61b8c48b83ad0d864e3c168801d140a2bf4a43823f0d6a186c3c487c91005007600182d1122e18f41b1801f003a28bc5138a291f4a1ad40d8861b0f923bcc401926728aa33f42b692631f41007e1b1800305a20e54688800b1f1a499c930866b02c6022c2bb401d8b92245c0f4401b8e2e000c00d83892862006458483ad272e2e8451581b106c634441ca94d880371c5c00c8b09272e26ec5d0862106da06c415a83ad286204645158d11072a00dc7a685730b690066a688002801b006c006801d008e0134025849b126a0064079800d05de011c026804b093623940cf81dc8033003400182f9008e0134025849b11ca24bc05086e100b6006402f856501560e148a692cb058a050c051887501a20de4428401d81421b84023804d0096126c006805b0032012402f801d11ee000c17c801f0aca02ac0618385229a4b2c07182c501460de40688848803f011c026804b09360034079805d001a0bbc023804d0096126c00f405d801a147a00ec9251222426441b87b1008e0134024804b0abe092c00182f901421b8424d800d00b6006402f801d0aca02ac06183851c3a4b2c8a684ed01460b1403480d1041a040a00ec00d00ba018417785250039030e00694ae8143003409c801b0129007e0cf81b103950076025804d008e012425781150495006e0b58002801b05fc11c80a10afa013402580470936006c00c801d003e321c476800d10da05844f540a1808e01240b081a08097017402d804b036e030c9fc404b8142012c0bd80ff014215ec11c40a18096030c02e805b014206dc9fc40a1800615949a680108097028402585650186017402d804d0092017c030800327f24bac2bd857f03ce140c5928095231205941608101000102864b5804b01864bac0f38543126d012e48e804b0142152445e40a18a920282025c05b00c213349cb805b0186012c023805f0e3a000c8c482c70542000414381011101030e02d80cb01ca018426680c300060be40bf94f705de04e62a4891c819715940e4813900ba016c02f806100060be40f38b25032a0d340e384c9259602540bd80cb1a85071e00c805b009a011cad280a3038d079e2b2805b00c2057c008937d09b2403c26441c9831e04e602680490392079c2b2857b0afe140c09c41e7833e07220eec1b109c5))) (q (q (ReplayFast.packedGroup 6 0xcc0298055009e02f40608dc91e92012401a8f9108561194996801b23ea00f4012891707c100d60368f9d00d605140248fa90a1a1d5c3d2875f0ed21d4407080431d2200d479680411f2e109400d801d04463dbca898f210376166c9b6828101c61772020c5b1022500d6035806d1f3a03840a280431d22010469882ed043a10947cb83cd02261c942d781b904060a64148815b033900ce03e80431d2204bc3aa87450ea203b4035806d1f3a03840a280411a1a0a040288f4900923ea46fe8f210446006c21584251f223e5c01a83cd022600cc39285af1e5a06e4101405180863a44097874500d601b47ce80e1028a01048a58f2d00a23ea421082171bfa34643658f211f22316c6e4406d82463adc0368fa70a560624298800a80db129403680a70b160bba091d39900d503d69cc8eb6814f01ac698928501ea030c625406b9dea3e9c03585650ae215bc7ce87e11f4501ae035814902463bd2035c58500c5010e02180a71dea15ac7d34043824a029c035819924ca010a053c18b027a029a071c24f01c501ae09e806a824f049c33f801a824705a49238eb6823b0f3420783da8233119498a411585f64c02089d251094213b41dc410184520b1a059c90d0316064c7fc405d8caa08047f1804705560ffc059805c8157196c0ab407f98ee496c7f18047092a0f5420140198d460e5c19a870e801f000c70f8019001d00ee229808e801f000c00780ab0b5a272c5f3807f087600ec5dc8be30d660ad4310934d0726323c5af88370b922b543f191d521b62dea01dc03b02a22dc2055c00f020202ac00182f9070a4b2c32340f38ba60ad430d878f03860c0c19883c50f3e1f8ca2593d2815703cc031871710161c5c05540f381e6023a080c00f0226040408a41138c36003c08a86b30ba6044c3ae880300060e1416987c88227045435082ad00fe074c15a81130aba421c4db411593a201fc0018385022a156c0e64115887618fc30d858d0dba400c52082331fea4732089c9770ba6186c2c6863f2a56481c2ce9227106e106409d91310fc62504289859f0cc61d7404887c7096a09444268d188203154430d863f1386174c90388370fc615cc33140ff8d461a8455340f38a72003a072c5650021038e15a808281bf0acc0f440d58c820352068c21b1bfd032e19d81db000d030e36481ac811f023c00140ab83a6020a047c07f00d2387c31a846705f202ac58889a12afe188415a8063011e1e7c3f1811311c5023e03181b113420de415a943707960e4c19882d1194a02d4a18813d0ef6077c04740aba9b61b841b180ab0aca1c5c4ea8bf90022061c3648125001606b40aa84dd018606ac06c83932889030e09282d1056a18844228a45281e043ca34833117de16e412a40ab80c61c7c29e800b088614bc34792ed26fa03240319397075e074c15f80c718d64d0c4808dda80ff01a437e807f01531c7c054407f80d201fc054d4db000501fe034807f03fe02a406180750155030e35985650c7e18d43708621056a027453e82f925960d74008937d0d9206b426e80c3140e4f1ca818233160e083c41b40c385a204941d4810f28d203641988b0903560952055c56513420d8c05589a10aca0044a07937d136e054c00540ab93420e5c64788370eee18fc37e81d313020714110907c815318d40018b0d1c3e02744e8407f8c6a119c001407186ba01fa034cb4701522d340388b4b0156284c0518ae700d226b45a493c706e62d0c2d68a8a80d3028c573807116960e1c120863701522d340558a1307322d1c0348b4323ae2d22034c0a315ce01c40348b4a815701c45a580a315ce189c00140a38152028a038c0a9169a01c4573814101521ba407240a9a4ca02ac38b8b4b169202a459e8b47272e2ccc0719473168902ae05480631be22d1c59e80c9272e2ccc26384af0aa63f32054cb4901562d2c5a380a90c822324466938f0282194457381c1168902ae05580630e2e520a054c0ab00c62ccc8168717169602a40798ae681532d1c32b80a9288d02ae0d88b470aca4e5c59984af098e2d1c5a494c914260acc2b280ab0186002c2a78f5d23ca4dcc00e80df0a4e3df41628fcd0d9a08ac7e940c3968e532450982b30aca1b04a4284d915ce499ca698505072a064c7a540ab968e532450982b30aca3b548f293730a4e11ba051c0711699028631f813e80eb387c001407180ea02842e480a3168a496c0388a1316962b3430e8b46814701d40508b490b9e2d1a038cb4906c601d405085c90d66496c50988b32a062a2c419900900e101d65a486b3072e20d4a7d8075142502865a486b3072e1f6cacd8a8b16921acc5a3908f0d5e20dc5a587e30b52387c4d6407596921acc1cb8835216e42345a2864b092a2cca038c363072e2d1c31f8e1f135a08d43cd820680d316b40014047824a51a201fc49517d100de8f980468017003c038800b071e00dc5e88bcb001e01a45e74037801e2f3c5e5861d00e20d740058b030c7e23a451b80371056208c3f18feb1b320e5c4e390b7047a52945e44037801e2f3c5e5807106ba090c874400f979a032c03a800b00e20e2c0058b0317a201d44e3800f29b62cfc22a8bca801f2f4403a89c700e21acc1ae80a1154600dc198800f041628dc01f8bca801f2f4400581b1001e07cc08780a2806f01c40058b03072e01d44e386b306ba) (ReplayFast.packedGroup 6 0x159483a801115e2061c029400d80ea00344e7804d1bd200340218075072e323c41b91311396174c35082950b3e070c35483310032001c4cb404380ea01346f4800d0d661b6c37089cb052a4f1c2e9800305f24b2c37d85ff05a2025c3e48a07133a200c02183a90a7e2c24056899e809b000c70f800d0dde119c4d080030dde119c70f835d001a1acc2b280670022061caa489e3009a56bc02f898a80cf00ac00186ef08ce387c1ae800d0aca019c1cb8c8f106e1ddc036833103e607b405c898080db074c0e24067872e323c41d87a100061bbc233835d0dc2011e2b280110752030c0c38125021e137419890eb01b1003612786b3005615940238067001a337c0368361041201c484692c910664024952822f14aa052c4ff40718aca193452f864b145a20bc008406d80ce0034359802b0aca281c07c81ed043e2b3a006c067008e2c2c00186e10086019c02386b30aca0e5c006806d174e192c8468833201225a40088187185501b62b2805f0021003611a8361072e000c0338047049e191485b879b106640248c8815100da0ea40068071218e068c136811f052e14ca038c56503560f1c198810f002100361d4865b016e4f7c0d4857f023e00340c8406d872e42dc419900923220544127806d075227ac895826080db0394033c0970005011e0338de90426019c6f48621056a18fc3598047191e2d7c41b85c90b9e01fc03882351e66281a023c0670d5618bc31082b5049e0e4c1cb8399140e01b404480471611022635985cf2836200c3f687db02425224acd83e903da19a43bc8a7b123629fa036c399072e281c1c98621056a1b840218b092836200c3f68565024252241f481ed0ef20042033c2b50c7e1acc00182d100ce01b49e386a10ba644fc06085a901420e4c19883b11006281c3c787ed0fb64f340e18b0919e654540f6951680db019c00182f90c420ad431f86b30dc202240368c8f16be20dc419883b0b9e1f8c80487a12116129402b876f0c422bb40778b092596281c363835d048e5604049927480db093c2b286e107260e5c57680110186061c26e806c8113115404483930732281c02180ef161216a440187ff0fda3fac090948907d207b4496877915f6426458a408988aa188415a86b3191e2d7c41b85c90b9e03bc3f18b09140e565436380f92b7a2bea033c003056a4d341c9806706f20712033c63f00064d341c98c8f106e1f8c845876f056a44fc31382f9070a4b2c198800703860de4033825708b6285a023c04703b101fe310835d03dd01b609280d900da15f42bf81b3036a0cec2818c8b196211b2039c71900561c8202dc69905b603ec02d40498daa0122026c03116fe010632580fc80632fd4015c02b0aca004436183af21fa0eb43bd939700561b8ca408125008215f40da850304b6033c03f803100e6022459681a88083049402090c680570e843bd802b066221742e68717286251d408d8943200e013492383aa809b401c1c1800280570e8402681b3036a51d40c5802b0d860b64170402b809a51d40c6818b022206d4a428717272e0e843bd857f03560be48c482d30202322c08986c3016a4314803807321fa050417a833b24ea0d740158fff081617849cb810917e203dc085872d015605e2089c65921050446a3a93990099042e17483b28213002407b812d05d1021e51f82af139d0136001943102120b4c026938f0222401a026c1090742021c0d3810b0b06521408d804d248e33ca026c71706760134706410b8742462438b877b290a0b4c3718579271e1b0c0ae9007011604441d595710216502c70641118d860bd440994d6810f1c5c1d08109272e021c2c1918922560afca4286e30d864e3c045927501ee1afa084c2d30a4103de43c81d681d718342ff80eb04f5028e2a380a28083010406c40f5830e1472077c5c9047e3cca035c2310dc203bc4d989a9137e18d403585e281df08c4370823504662bc45078afd0c6a01aa076c5550aae288a074c18b017d038e6c980628043008419d833d003503062e9853a817b1c6c36a8012815743341e54049871e004a023c049008e3f8c122824905ba2352053c17302de363a03fc69903d501f64d58ce50306004a03dcf8500f63e1a037c37d002501b609292c3000501ae21f80aa80bb1c6c00940158a1e005202ac00300a3536c028854100d1014617c86f30c0a0144800800a80a340bc1c280e500a1014e2a08b1c80a3014470f805307520afc0008547130d014e02894db1c3e0ea415f81d70001014603194db05f21bcc2ff860500a215946c9829d19920fcc2189121251d014617c86f329b6387c30291f500a6159433f959f00a20002029c56518d6093429784df07be322403440518212151c106404f930603ba006c05f001901261d4805c80870b4403f404185ba009c07b8072807b1c5c16b4035828e09d2019d2f7200601ba00bc68b0d261412009c01300863a4400b874b1ce1004e0218e91002e39c407481290025009617c8002802f01ac07a80431d2203b4035806d1f3a038401280170af610c40938110802f010c7488fa31012005a012c0251f4601ac0368b951f3900963a880251c1e00cc7c88419006a010c748856515923e9a01ac76100da3e740b98dc9262a06bc229811d1f2d00ce0368f9d023205cc6e4402580863a44076806b00da3e74070814500fa)) (q (ReplayFast.packedGroup 6 0x417c17a801d24f62b4407086d70045003e00580050d161a4c0078ca305de049401c400f8d16003433f8c6b008e001400182d101c2230419c927b20be014c0c78020801b011c0058005001a02c4071400d80c6002c0239265001d0026a808052800f0e7c9f88050800b002c003800305a200141848305044a0cf40068047001207846a18c6b003a49ec025929701c201f2003c00305a20014182800700de011c6a140078056159402a812500060b440028309060a089428180470b0a027c0304005800a00ac2b280550d920494009806900060b4402380090196006c003817d067a180c309801700be09f406d891480370014023802b0aca015436481250026000c1688115005e51944a1882f0132161469a82850059004e28181890a150016005800d000a011c031801300ae019402e800f0a1e03240c08f10801f1524007400d80064324853914d02be05040128049020614f4177400580160034303907518d6051433f801b01a641942d083390066011c8328c6b0cfe012c00182d124ca001402d8ddf222e17ac018818f01d100360a28339006604f40064033828a31ac33f804b20ca00d4023800927324322006c003001a1c7c1d680b4801b000c003800b007a4194635867f0096006c1689265000a00cc006818f222e37540184033806602fc8e28008807b07540de800d064900060058001076e0c4a011c02300c500e6058850480632e7c0b88ce4802b00ac035400f8362003c0238bbf00721554789400f83621594023800f002a00c2007c1b1008e18fc359800f00ba00f41cb8eff211a0ea441d95830081003e0d885650029003600683a9073e011c0078a06801b00341d48047009900361d6800d0682002438f806b0ec9003631f839301ba0ea430e8341001a23a44c0403f883a10847eb400f8502003a017c06903e50096015804e801700bc2a18025037e002a012c00b007e2fd40158024807f2ef4023803f02be2b148fc8241057e019a01fcbf1005e0df45858397007e20cc804872923ba3fcc435403f8d764264a8190b716fe00fc51f406580ca000a038c08d01a233ca027c6c3074e013a037c06f29a601c4039c56500c2146402a40718676000a037c02b29a5019e033800080db011c000406b8aca000c0c3805480d3050402a403785f205b4188803680cb061c028403b80ca0acc034803b008e01ba034c0030706011c503806924ca29da034c03b072e150c2fc8a570d76061c5df406783a6021a032c047017500ae0159264809b0134041405f8c06184c13b405d86fa0d8c01e4005800a017202dc0050179015e00280f080ab001404a4053800a351a028c0050ee5013e0028712809b00144f84049800a1c6a023c00500e5010e002838e80830014527403d800a2c6201dc00514e900e60028c6e8063001460f402f800a2fca012c00529b900860538e39030a367a006c0050da900260248005800a002c006853d00c5001600286fd001a1c7c02a4005801a018c0018025001200bc01c80051c3e003433f80210062567c01d943103f100ee2b985691ec100e60068c6b00422402017c00d29a5001600480b3001201d40189485000a028cab04005a4ca0014051802f03a100c697693431bb500be2a989d31f990026001800907120be401c802e8013000c010800d006200ec221937d29b64bb4297851d02b24ff46fd80af0d1e031c08383af009e36c42a9800916fd00ee0068021098d00e6010800d2596131a018c003005f003407a846e804b041400680a88047151c03440218006014400693970e3d0046008801a803306d403080118d060082006c003001a0142007c2bf00ed00360068031001e003401580031c3e2752007c019001e15940088187011e15040054019849e0034007802b071637a4032400f8426003400c802b1bd2008c01d800f1c3e4d34169839317ce01a44ea837901e5003e015800d004600ec6f4801917ce2ac407f800f0ba61cf4a0b89d50c6e090463e8d09170a00f40e180d4804700340184019801a00ac5fc400d8046003400c8bf1000615940088187163a1504047401984260062011c00d17e20064011802500ea2742012c39706ba18fc11a820f0f361e4402b4023872e0064377835d001a2fc431f8039004608d408680a11fd2115404e879b005e1dac4698b6307920f148af85d50bae04dc0628c56804701d4006802313ca217c42d803917e20a541cb801906ba17cc376863f004a423c5af8837106620ec2e48cab0eee1f8c80487a124b6199c1e483c5131a033409b8c95068e11ec13f82828073008c1cb834100321bb41ae8075001a2fc437082b502622794012908f10761e84023838a804b1ae435d89ef13ba46d402d90628047008c006807502622fc415a801906ba05540208039137e503c1064023801a2fc400c835d00ea0a541cb86ef0c7e15940118025087648dc2f18155007300e402089dd00be26fa012c9cb10be216c14a834106ba00940a9806a804b0e5c31f879b0e064abc1e483c50ffe10f404881370cca199c2ea813480470e5c31f8235021a02847f48455013a1e6c957802f0ffe234c5b183c9078a10f484585d50bae031415240198032009496540199bd201d42b286e100320d041b1800300220b440c386c9024a05f40d2905903ca0cac0118b2d02ea029406b4019801a000c17c86fb0c0e) (ReplayFast.packedGroup 4 0x2380010056159402a812500060b4400480c309ba00142818585013e0062002c005000200ac2b28069008601540018009018613740038125002a0b4428c851b0032004406c800b19e600dc04d835a80170004015856500aa000c00480c309ba049403482d10a3200640028043000e09c41ad400980060014000802b0aca01540348043000e0494168801700120c1c02981db00e60d6a004c0010056159402a8125002e000c00280690086001c0378080800f093c09286c909ca0b4417c82e305fe0bdc0099465296e001c00b81490a32041c014802701ce01e49bb8d49197a33fc6948d6b022e08442cd87570ebe073a003c08b02ce1612000c007001a0014021800305a20074042800305a20014006801d0012010c005801b0d8e007c48b806518d649c4031800f0cfe011c932806d00420bd400088c1049a24040bb803b00e2037c1b5818f00b1000603d8c21031e0002010c68f05f233cc568927b033605b418c80eb01c2034c67b91c30266127c6b0804509d603b4528401d8016003400d86c7003e0194635927100c619fc023800500060b8c17f8c8d028a0ce40db9065009601ec6b08ce501a601b46418197008a386c7eb813b007e1b2c3668c528037003c006800305f2059c00182d1000a00340048c6b008e010c010818f0316))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29205 : (runProg 6 (evenMask 217) (s29205,get4 s29205 0) p29205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29205 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),Z5206,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z5792 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z6972,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4240 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z5332,Z1129,Z1129⟩,⟨Z1986,Z6042,Z1986,Z1986⟩,⟨(R u121 Z2930 121),Z7191,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R (R Z4558 u42 42) u106 106),Z440,Z440⟩,⟨Z1335,(R (R Z5542 u42 42) u106 106),Z1335,Z1335⟩,⟨(R Z2236 u111 111),Z6402,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3232 u64 64),Z7462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z5063 u42 42) u106 106),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1518,(R (R (R Z5714 u42 42) u106 106) u124 124),Z1518,Z1518⟩,⟨(R (R Z2501 u110 110) u111 111),Z6737,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3566,(R Z7722 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5258 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R Z5819 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4298 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,(R (R Z5373 u42 42) u106 106),Z1176,Z1176⟩,⟨(R Z2028 u111 111),Z6142,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2948 57),Z7297,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4586 u42 42) u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1384 91),(R Z5569 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6514,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7530 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z5105 u42 42) u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u91 Z1592 91),Z5733,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2601,Z6780,Z2601,Z2601⟩,⟨Z3619,Z7761,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4124,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5274 u42 42) u106 106) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z5839 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z7072,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4406 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R Z5394 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2065,Z6246,Z2065,Z2065⟩,⟨(R u121 Z3037 121),(R Z7397 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4648,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R Z5665 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6610,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3384,Z7645,Z3384,Z3384⟩⟩,⟨⟨Z859,Z5146,Z859,Z859⟩,⟨(R u32 Z1620 32),(R (R Z5759 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2658,(R Z6828 u64 64),Z2658,Z2658⟩,⟨Z3719,Z7810,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4182,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,Z5298,Z1104,Z1104⟩,⟨Z1954,(R Z5865 u120 120),Z1954,Z1954⟩,⟨Z2878,Z7116,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4514 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z5413 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7437,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4702,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1502 32),Z5693,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2423 u15 15),(R Z6686 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3498,(R Z7679 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z908,Z5167,Z908,Z908⟩,⟨Z1761,(R (R (R Z5775 u42 42) u106 106) u120 120),Z1761,Z1761⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6900 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5226,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,Z5797,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4246,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,Z5352,Z1143,Z1143⟩,⟨Z2003,Z6082,Z2003,Z2003⟩,⟨(R u121 Z2934 121),(R Z7247 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4566 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,(R (R Z5546 u42 42) u106 106),Z1339,Z1339⟩,⟨(R Z2240 u111 111),Z6454,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3237,(R Z7476 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z5068,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1544,Z5718,Z1544,Z1544⟩,⟨(R Z2505 u111 111),Z6742,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3587,Z7734,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5262,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5826,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z7043,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4312,Z281,Z281⟩,⟨Z1180,(R (R Z5377 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u57 Z2955 57),(R Z7306 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4591,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1390 91),(R Z5577 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2295,(R Z6532 u64 64),Z2295,Z2295⟩,⟨Z3331,(R Z7577 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5112 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5744 u124 124),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2609,Z6784,Z2609,Z2609⟩,⟨Z3637,(R Z7768 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4148,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5280,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1911 117),(R (R Z5847 u120 120) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2819 53),Z7077,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4473 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5398,Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z6266,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7411,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4680 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1472,Z1472⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6628 u64 64),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3390,(R Z7651 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z882,(R (R Z5150 u42 42) u106 106),Z882,Z882⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5763 u42 42) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2666,(R Z6847 u64 64),Z2666,Z2666⟩,⟨Z3732,(R Z7824 u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4206,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5303 u120 120),Z1114,Z1114⟩,⟨Z1969,(R (R Z5869 u120 120) u124 124),Z1969,Z1969⟩,⟨(R Z2884 u64 64),(R Z7125 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5523,Z1300,Z1300⟩,⟨Z2194,Z6342,Z2194,Z2194⟩,⟨Z3158,Z7442,Z3158,Z3158⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4714 u120 120),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u14 Z1506 14),Z5700,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2456 46),(R Z6710 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3505,(R (R Z7686 u64 64) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z915,Z5171,Z915,Z915⟩,⟨Z1765,(R (R (R Z5779 u42 42) u106 106) u120 120),Z1765,Z1765⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6916 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5247,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5807 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z7008 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z4266,Z225,Z225⟩,⟨Z1156,Z5356,Z1156,Z1156⟩,⟨Z2010,(R Z6100 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R Z7256 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4576 u42 42) u106 106) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z5550 u42 42) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2252,Z6486,Z2252,Z2252⟩,⟨Z3259,(R Z7482 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z736 79),Z5072,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5723,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6749,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3594,(R Z7747 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z5831,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z7057,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4376,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1186,(R (R Z5381 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2040,Z6174,Z2040,Z2040⟩,⟨Z2999,(R Z7342 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),(R Z4610 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5586,Z1394,Z1394⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6568 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3351,(R (R Z7631 u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z5134 u120 120),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1607 32),(R Z5750 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2623,(R Z6790 u111 111),Z2623,Z2623⟩,⟨Z3684,(R (R Z7795 u64 64) u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4156,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1077,Z5284,Z1077,Z1077⟩,⟨Z1919,Z5856,Z1919,Z1919⟩,⟨(R u117 Z2843 117),Z7084,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4502 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5403,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,⟨(R Z3074 u64 64),Z7425,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z599,(R Z4684 u124 124),Z599,Z599⟩,⟨Z1481,Z5673,Z1481,Z1481⟩,⟨Z2404,Z6646,Z2404,Z2404⟩,⟨Z3424,Z7658,Z3424,Z3424⟩⟩,⟨⟨Z892,(R (R (R Z5154 u42 42) u106 106) u124 124),Z892,Z892⟩,⟨(R u65 Z1694 65),(R (R Z5767 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,Z6863,Z2673,Z2673⟩,⟨Z3738,(R Z7836 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4216 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R Z5308 u120 120),Z1119,Z1119⟩,⟨(R Z1974 u110 110),Z5958,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7136 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4549,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R Z5529 u124 124),Z1311,Z1311⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨Z3202,Z7448,Z3202,Z3202⟩⟩,⟨⟨(R u14 Z660 14),(R Z4721 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1510 14),(R Z5705 u124 124),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2463,Z6719,Z2463,Z2463⟩,⟨Z3534,Z7699,Z3534,Z3534⟩⟩,⟨⟨(R Z941 u27 27),(R Z5188 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1787,(R (R (R (R Z5783 u42 42) u106 106) u120 120) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z6935,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5254 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5812 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7021 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z251,Z4282,Z251,Z251⟩,⟨Z1162,Z5365,Z1162,Z1162⟩,⟨(R Z2024 u111 111),Z6118,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7282 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R (R (R Z4580 u42 42) u106 106) u124 124),Z523,Z523⟩,⟨(R u91 Z1376 91),Z5557,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2273,Z6494,Z2273,Z2273⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7502,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z743 79),Z5081,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1562 32),(R Z5728 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,Z6773,Z2560,Z2560⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5270 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R Z5835 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z7067 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z330,Z4388,Z330,Z330⟩,⟨(R u32 Z1202 32),(R Z5387 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2055,(R Z6222 u111 111),Z2055,Z2055⟩,⟨(R u57 Z3010 57),(R Z7367 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4638 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z5660 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2350 46),(R Z6598 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3357,(R Z7640 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z811,Z5140,Z811,Z811⟩,⟨(R u32 Z1612 32),(R (R Z5755 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,Z6819,Z2639,Z2639⟩,⟨Z3691,Z7803,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4174 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,Z5290,Z1098,Z1098⟩,⟨Z1937,(R Z5860 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2847 117),Z7108,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4510,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5408 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7431 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4694 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1498,(R Z5684 u124 124),Z1498,Z1498⟩,⟨Z2412,(R Z6670 u64 64),Z2412,Z2412⟩,⟨Z3430,Z7671,Z3430,Z3430⟩⟩,⟨⟨Z899,Z5160,Z899,Z899⟩,⟨Z1712,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1712,Z1712⟩,⟨Z2683,(R (R Z6882 u64 64) u111 111),Z2683,Z2683⟩,⟨Z3754,(R (R Z7847 u64 64) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z175,Z4226,Z175,Z175⟩,⟨Z1125,Z5312,Z1125,Z1125⟩,⟨Z1978,Z5982,Z1978,Z1978⟩,⟨(R u57 Z2922 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4553 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1327,Z5535,Z1327,Z1327⟩,⟨Z2223,(R Z6390 u111 111),Z2223,Z2223⟩,⟨(R Z3208 u110 110),Z7455,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4727 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5710 u42 42) u106 106),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2497,Z6733,Z2497,Z2497⟩,⟨Z3543,(R Z7704 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z5198 u42 42) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1799,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2732 53),(R Z6945 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,Z5223,Z966,Z966⟩,⟨Z1813,(R Z5793 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2739 117),Z6976,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4242 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,Z5333,Z1134,Z1134⟩,⟨Z1995,Z6070,Z1995,Z1995⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4561 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1336,(R (R Z5543 u42 42) u106 106),Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z6418,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3233 u64 64),Z7466,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z669 14),Z5064,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1531,(R (R Z5715 u42 42) u106 106),Z1531,Z1531⟩,⟨(R (R Z2502 u110 110) u111 111),Z6738,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3568,(R Z7724 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5259,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5820 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z7036 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4302 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,(R (R Z5374 u42 42) u106 106),Z1177,Z1177⟩,⟨(R Z2029 u111 111),Z6146,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2950 57),Z7300,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4587 u42 42) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),Z5572,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6522 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5106,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u79 Z1593 79),Z5737,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2606,Z6781,Z2606,Z2606⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4126,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5275 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z5840 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),Z7073,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4410 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5395,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2067,Z6250,Z2067,Z2067⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7399,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4670,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5666 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z6618 u111 111),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3385,Z7646,Z3385,Z3385⟩⟩,⟨⟨Z864,Z5147,Z864,Z864⟩,⟨(R u32 Z1623 32),(R (R Z5760 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,(R Z6836 u111 111),Z2660,Z2660⟩,⟨Z3722,(R Z7817 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4186,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R Z5299 u120 120),Z1105,Z1105⟩,⟨Z1957,(R Z5866 u124 124),Z1957,Z1957⟩,⟨(R Z2880 u64 64),(R Z7117 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4515 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z5415 u124 124),Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z6326,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7438,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4704,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5695 u124 124),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z2425 u15 15),(R Z6702 u111 111),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3500,Z7680,Z3500,Z3500⟩⟩,⟨⟨Z911,(R Z5168 u120 120),Z911,Z911⟩,⟨(R Z1762 u106 106),(R (R (R Z5776 u42 42) u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6902,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z5227,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R Z5799 u124 124),Z1817,Z1817⟩,⟨(R u117 Z2744 117),Z6990,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4248,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z5353 u42 42) u106 106),Z1146,Z1146⟩,⟨Z2004,(R Z6090 u111 111),Z2004,Z2004⟩,⟨(R u121 Z2935 121),Z7250,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4568 u42 42) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,(R (R (R Z5547 u42 42) u106 106) u120 120),Z1340,Z1340⟩,⟨(R Z2241 u111 111),Z6462,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3244,Z7477,Z3244,Z3244⟩⟩,⟨⟨(R u79 Z732 79),(R Z5069 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5720,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2507,(R Z6745 u111 111),Z2507,Z2507⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z5263,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z5828 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7052 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4373,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,(R (R (R Z5378 u42 42) u106 106) u120 120),Z1181,Z1181⟩,⟨Z2034,(R Z6166 u64 64),Z2034,Z2034⟩,⟨(R u121 Z2977 121),Z7337,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4592,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),(R Z5578 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2299 46),Z6538,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨Z758,Z5113,Z758,Z758⟩,⟨(R u91 Z1597 91),Z5745,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2610,Z6785,Z2610,Z2610⟩,⟨Z3647,(R Z7779 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4150 u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5281 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5851 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z7079 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4474 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5399 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),Z6270,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3066,Z7416,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z589 68),(R Z4681 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R (R Z5670 u42 42) u106 106),Z1475,Z1475⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6630,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨Z885,(R (R Z5151 u42 42) u106 106),Z885,Z885⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R (R Z5764 u42 42) u106 106) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,(R Z6853 u111 111),Z2667,Z2667⟩,⟨Z3733,(R (R Z7831 u64 64) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4210,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5304 u124 124),Z1116,Z1116⟩,⟨(R Z1971 u110 110),(R (R Z5870 u120 120) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2885 u64 64),(R Z7127 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4536,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z5524,Z1302,Z1302⟩,⟨Z2196,(R Z6346 u64 64),Z2196,Z2196⟩,⟨(R Z3180 u64 64),(R Z7443 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4716 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨(R u46 Z2458 46),(R Z6712 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3527,(R Z7687 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z916,(R Z5174 u120 120),Z916,Z916⟩,⟨Z1771,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1771,Z1771⟩,⟨(R (R Z2718 u120 120) u124 124),Z6920,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R (R Z5248 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5808 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7009,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,(R (R Z4274 u42 42) u106 106),Z228,Z228⟩,⟨Z1157,Z5358,Z1157,Z1157⟩,⟨Z2013,Z6102,Z2013,Z2013⟩,⟨(R u121 Z2940 121),Z7263,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4577 u42 42) u106 106) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1373 91),Z5551,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2264 u42 42),(R Z6489 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3260 u111 111),(R (R Z7487 u64 64) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z737 79),Z5074,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1553,Z5724,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6764,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3595,Z7749,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z5267,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R (R Z5832 u120 120) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z7058,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4380,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1191 32),Z5382,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨(R u57 Z3000 57),(R Z7352 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4616,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),(R (R Z5653 u42 42) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6570,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3352,Z7633,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z791 79),(R Z5135 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u32 Z1608 32),(R Z5751 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2634,Z6791,Z2634,Z2634⟩,⟨Z3686,(R Z7796 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4162,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5287,Z1088,Z1088⟩,⟨Z1924,(R (R Z5857 u120 120) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z7087,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4503 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5404 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),Z7427,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z605 14),Z4686,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1495,(R Z5676 u120 120),Z1495,Z1495⟩,⟨Z2406,Z6654,Z2406,Z2406⟩,⟨Z3425,(R Z7659 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z894,(R (R Z5155 u42 42) u106 106),Z894,Z894⟩,⟨(R u65 Z1698 65),(R (R Z5768 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,(R Z6871 u111 111),Z2677,Z2677⟩,⟨Z3739,(R Z7840 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4220,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1122,(R Z5309 u120 120),Z1122,Z1122⟩,⟨(R Z1975 u110 110),Z5966,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7142 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4550,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z5530,Z1313,Z1313⟩,⟨Z2212,Z6377,Z2212,Z2212⟩,⟨(R Z3205 u110 110),Z7451,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4722 u124 124),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1511 32),Z5707,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2465 46),Z6725,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3536,Z7700,Z3536,Z3536⟩⟩,⟨⟨(R u91 Z945 91),(R Z5189 u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1789,(R (R (R Z5784 u42 42) u106 106) u120 120),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6937,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5255 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5814 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7026 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z257,Z4286,Z257,Z257⟩,⟨Z1163,Z5366,Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6122,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2945 121),(R Z7292 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4582 u42 42) u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1377 91),(R Z5562 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2275,Z6502,Z2275,Z2275⟩,⟨(R (R Z3313 u96 96) u124 124),Z7510,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5084 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1568,(R Z5729 u124 124),Z1568,Z1568⟩,⟨Z2576,(R Z6776 u111 111),Z2576,Z2576⟩,⟨Z3615,(R Z7756 u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5271 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z5836 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7068,Z2806,Z2806⟩⟩,⟨⟨Z334,Z4394,Z334,Z334⟩,⟨Z1205,Z5388,Z1205,Z1205⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,⟨(R u57 Z3011 57),(R Z7369 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4640 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1422 91),Z5661,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2351 46),(R Z6600 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z5143,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),(R (R Z5756 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,Z6823,Z2645,Z2645⟩,⟨Z3692,(R Z7805 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4177 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,Z5291,Z1100,Z1100⟩,⟨(R u46 Z1939 46),(R Z5861 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2848 117),Z7109,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4511,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5409 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2123 121),Z6310,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7432,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4696 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨Z2413,(R Z6672 u64 64),Z2413,Z2413⟩,⟨Z3489,(R Z7672 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z901,(R Z5161 u120 120),Z901,Z901⟩,⟨(R Z1734 u42 42),(R (R Z5772 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2684,(R Z6883 u64 64),Z2684,Z2684⟩,⟨Z3756,(R Z7848 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,Z5329,Z1126,Z1126⟩,⟨Z1981,Z5986,Z1981,Z1981⟩,⟨(R u57 Z2927 57),(R Z7172 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4554 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5536,Z1328,Z1328⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,⟨(R Z3209 u110 110),Z7456,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5057,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u32 Z1515 32),(R (R Z5711 u42 42) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2498,Z6734,Z2498,Z2498⟩,⟨Z3550,Z7718,Z3550,Z3550⟩⟩,⟨⟨(R u91 Z954 91),Z5199,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,(R (R Z5788 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z6953,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5224,Z970,Z970⟩,⟨Z1814,Z5794,Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z6979 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4243 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5338,Z1135,Z1135⟩,⟨Z1998,Z6074,Z1998,Z1998⟩,⟨(R u121 Z2932 121),(R Z7199 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4562 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,(R (R Z5544 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2238 u111 111),Z6430,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3234 u64 64),(R Z7471 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z5065,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1533,(R (R Z5716 u42 42) u106 106),Z1533,Z1533⟩,⟨(R (R Z2503 u110 110) u111 111),Z6739,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3581,(R Z7726 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5260,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5822,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4306,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,(R (R Z5375 u42 42) u106 106),Z1178,Z1178⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4588 u42 42) u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1388 91),(R Z5573 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2293 u124 124),Z6526,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5107,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1594,Z5742,Z1594,Z1594⟩,⟨Z2607,Z6782,Z2607,Z2607⟩,⟨Z3633,(R Z7766 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4134,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5276 u42 42) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z5843 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z7075,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4412 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5396,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2071,Z6254,Z2071,Z2071⟩,⟨(R u121 Z3039 121),Z7400,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4676,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,(R (R Z5667 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u46 Z2362 46),Z6622,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3386,(R Z7649 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z871,(R (R Z5148 u42 42) u106 106),Z871,Z871⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5761 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,Z6837,Z2661,Z2661⟩,⟨Z3725,(R Z7820 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4192,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z5300 u124 124),Z1110,Z1110⟩,⟨Z1963,(R Z5867 u124 124),Z1963,Z1963⟩,⟨(R Z2881 u64 64),Z7118,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4520,Z384,Z384⟩,⟨Z1290,(R Z5416 u124 124),Z1290,Z1290⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7439,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4706,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1504 32),(R Z5698 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,(R (R Z6706 u64 64) u111 111),Z2454,Z2454⟩,⟨Z3501,(R Z7681 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z913,(R Z5169 u124 124),Z913,Z913⟩,⟨(R Z1763 u106 106),(R (R Z5777 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2715 u120 120),Z6904,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z5231 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z6991 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4250,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,Z5354,Z1151,Z1151⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨(R u121 Z2936 121),Z7252,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4570 u42 42) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨Z3246,(R Z7478 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z733 79),(R Z5070 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5721 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6746,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,Z7739,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5264 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5829 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7053,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4374,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1182,Z1182⟩,⟨Z2036,(R Z6168 u64 64),Z2036,Z2036⟩,⟨(R u121 Z2979 121),Z7338,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4604,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1392 91),(R (R Z5581 u120 120) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2321,(R Z6558 u111 111),Z2321,Z2321⟩,⟨Z3339,(R Z7596 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z5128 u42 42) u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5746,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3651,(R Z7786 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4151 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5282 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R Z5854 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),Z7080,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4475 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z5400 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),Z6274,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3072,Z7423,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),(R Z4682 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5671 u42 42) u106 106),Z1476,Z1476⟩,⟨Z2402,Z6634,Z2402,Z2402⟩,⟨Z3413,Z7655,Z3413,Z3413⟩⟩,⟨⟨Z887,(R (R Z5152 u42 42) u106 106),Z887,Z887⟩,⟨(R u1 Z1663 1),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z6855 u64 64),Z2668,Z2668⟩,⟨Z3735,(R Z7834 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4212,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,Z5305,Z1117,Z1117⟩,⟨(R Z1972 u110 110),(R Z5871 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2914 57),Z7128,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4538 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5526,Z1305,Z1305⟩,⟨Z2198,(R Z6348 u64 64),Z2198,Z2198⟩,⟨Z3197,Z7444,Z3197,Z3197⟩⟩,⟨⟨(R u14 Z658 14),(R Z4718 u120 120),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1508 14),(R Z5703 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2459,Z6713,Z2459,Z2459⟩,⟨Z3528,Z7691,Z3528,Z3528⟩⟩,⟨⟨Z917,Z5176,Z917,Z917⟩,⟨Z1776,(R (R Z5781 u42 42) u106 106),Z1776,Z1776⟩,⟨(R u53 Z2721 53),Z6932,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5251,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5809,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z7010,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z242 14),(R (R Z4275 u42 42) u106 106),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1160,Z5362,Z1160,Z1160⟩,⟨Z2016,Z6106,Z2016,Z2016⟩,⟨(R u121 Z2942 121),(R Z7275 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4578 u42 42) u106 106) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1374 91),Z5553,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2267,(R Z6490 u64 64),Z2267,Z2267⟩,⟨(R Z3263 u111 111),(R Z7488 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z739 79),Z5076,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1555 32),Z5725,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6767,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R Z7751 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5268 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5833 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z7062,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4382 u42 42) u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u32 Z1197 32),Z5385,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z6206,Z2046,Z2046⟩,⟨(R u57 Z3001 57),Z7353,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),Z5654,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2346 u110 110),(R Z6590 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z793 79),Z5137,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 Z1609 32),(R (R Z5753 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2635,(R Z6792 u64 64),Z2635,Z2635⟩,⟨Z3689,Z7797,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4166,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z5288 u120 120),Z1093,Z1093⟩,⟨Z1928,(R Z5858 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2845 117),Z7095,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4506,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5405 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6298,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3077 u64 64),Z7428,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4690,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1496,Z5680,Z1496,Z1496⟩,⟨Z2407,(R Z6662 u111 111),Z2407,Z2407⟩,⟨Z3427,(R Z7666 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z895,(R (R Z5156 u42 42) u106 106),Z895,Z895⟩,⟨(R u65 Z1700 65),(R (R Z5769 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z6873 u64 64),Z2678,Z2678⟩,⟨Z3741,(R (R Z7841 u64 64) u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4222,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1123,(R Z5310 u124 124),Z1123,Z1123⟩,⟨(R Z1976 u110 110),Z5970,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7144 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4551,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z5532 u42 42) u106 106),Z1325,Z1325⟩,⟨Z2215,Z6379,Z2215,Z2215⟩,⟨Z3206,(R Z7452 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4723 u124 124),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5708 u42 42) u106 106),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 Z2467 46),Z6731,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3538,(R Z7702 u111 111),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z948 91),(R Z5190 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R (R (R Z5785 u42 42) u106 106) u120 120),Z1796,Z1796⟩,⟨(R u53 Z2728 53),Z6940,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5256,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5815 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z7028 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z264,Z4288,Z264,Z264⟩,⟨Z1164,(R Z5369 u120 120),Z1164,Z1164⟩,⟨Z2026,Z6126,Z2026,Z2026⟩,⟨Z2946,Z7295,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4584 u42 42) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u91 Z1378 91),(R Z5563 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6506,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7511 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z748 79),Z5103,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 Z1590 91),Z5730,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,Z6777,Z2581,Z2581⟩,⟨Z3616,(R Z7758 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3907,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5272 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),Z5837,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2807 53),Z7070,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4396,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),Z5392,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2058,(R Z6232 u64 64),Z2058,Z2058⟩,⟨(R u57 Z3013 57),(R Z7387 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4644,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1423 91),(R (R Z5663 u42 42) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6602,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3373,(R Z7642 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),(R Z5144 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R (R (R Z5757 u42 42) u106 106) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2646,(R Z6826 u111 111),Z2646,Z2646⟩,⟨Z3694,Z7806,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4178 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R Z5294 u120 120),Z1101,Z1101⟩,⟨(R u46 Z1942 46),Z5862,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2857 u120 120),Z7112,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4512,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5411,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4698 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1500,(R Z5689 u120 120),Z1500,Z1500⟩,⟨Z2415,(R Z6678 u111 111),Z2415,Z2415⟩,⟨Z3491,(R Z7675 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z903,(R Z5162 u124 124),Z903,Z903⟩,⟨Z1744,(R (R Z5773 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2692,Z6886,Z2692,Z2692⟩,⟨Z3763,(R (R Z7852 u64 64) u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4234,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R Z5330 u42 42) u106 106),Z1127,Z1127⟩,⟨Z1982,Z5998,Z1982,Z1982⟩,⟨(R u57 Z2928 57),Z7176,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4555 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1330,(R Z5539 u124 124),Z1330,Z1330⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨Z3211,(R Z7458 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z666 14),Z5061,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5712 u42 42) u106 106),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2499,Z6735,Z2499,Z2499⟩,⟨Z3563,(R Z7720 u111 111),Z3563,Z3563⟩⟩,⟨⟨Z956,Z5200,Z956,Z956⟩,⟨Z1803,Z5789,Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R Z6958 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z5225 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z5795,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6980,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4245,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,Z5339,Z1137,Z1137⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨(R u121 Z2933 121),(R Z7237 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4564 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,(R (R Z5545 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2239,Z6450,Z2239,Z2239⟩,⟨(R Z3235 u64 64),Z7474,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z5066,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1535,Z5717,Z1535,Z1535⟩,⟨(R (R Z2504 u110 110) u111 111),Z6740,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3585,(R (R Z7731 u64 64) u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5261,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R Z5825 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7042,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4310,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,(R (R Z5376 u42 42) u106 106),Z1179,Z1179⟩,⟨Z2032,(R Z6158 u111 111),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7304 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,Z4589,Z546,Z546⟩,⟨(R u91 Z1389 91),(R Z5574 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6530 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3325,Z7576,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5111 u120 120),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u79 Z1595 79),(R Z5743 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2608,Z6783,Z2608,Z2608⟩,⟨Z3635,(R (R Z7767 u64 64) u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4146,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5277,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R Z5844 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),Z7076,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5397,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2077 u120 120),Z6262,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7401,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4678 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R (R (R Z5668 u42 42) u106 106) u120 120),Z1471,Z1471⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z6626 u64 64),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3388,Z7650,Z3388,Z3388⟩⟩,⟨⟨Z879,(R (R Z5149 u42 42) u106 106),Z879,Z879⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5762 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2665,(R Z6838 u64 64),Z2665,Z2665⟩,⟨Z3729,(R Z7822 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4198,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,Z5302,Z1113,Z1113⟩,⟨Z1966,Z5868,Z1966,Z1966⟩,⟨(R Z2883 u64 64),Z7119,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨Z1299,(R (R Z5522 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2191,(R Z6338 u111 111),Z2191,Z2191⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7441 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4712 u120 120) u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1505,(R Z5699 u124 124),Z1505,Z1505⟩,⟨(R u46 Z2455 46),(R (R Z6708 u64 64) u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3503,(R Z7685 u111 111),Z3503,Z3503⟩⟩,⟨⟨Z914,Z5170,Z914,Z914⟩,⟨(R Z1764 u106 106),(R (R Z5778 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2716 u124 124),(R Z6914 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5232 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5802,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z7000 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,Z5355,Z1153,Z1153⟩,⟨Z2009,(R Z6098 u64 64),Z2009,Z2009⟩,⟨(R u121 Z2937 121),(R Z7254 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R (R Z4574 u42 42) u106 106) u120 120),Z493,Z493⟩,⟨(R u91 Z1370 91),(R (R Z5549 u42 42) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2248,(R Z6482 u111 111),Z2248,Z2248⟩,⟨(R Z3258 u111 111),(R Z7480 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z734 79),Z5071,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5722 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6747 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,(R Z7740 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z5265 u124 124),Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z7056,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4375,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1184 32),(R (R Z5380 u42 42) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R u121 Z2981 121),(R Z7340 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4608 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1393 91),(R Z5584 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6566 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3341,(R Z7604 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5129,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u79 Z1599 79),(R Z5748 u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3675,(R Z7788 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4154,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z5855,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),(R Z7081 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4500 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),Z5401,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u120 120),(R Z6282 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3073 u64 64),Z7424,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4683 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,Z5672,Z1479,Z1479⟩,⟨Z2403,(R Z6642 u111 111),Z2403,Z2403⟩,⟨Z3422,(R Z7657 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z890,(R (R (R Z5153 u42 42) u106 106) u120 120),Z890,Z890⟩,⟨(R u65 Z1689 65),(R (R Z5766 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z6862 u64 64),Z2671,Z2671⟩,⟨Z3737,Z7835,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4214 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5306,Z1118,Z1118⟩,⟨Z1973,(R Z5872 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2916 57),Z7135,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,(R Z5528 u120 120),Z1310,Z1310⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨Z3199,Z7447,Z3199,Z3199⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4720 u120 120),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1509,(R Z5704 u120 120),Z1509,Z1509⟩,⟨Z2461,Z6716,Z2461,Z2461⟩,⟨Z3531,(R Z7696 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z938 u27 27),(R Z5184 u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R (R Z5782 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6934,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5252,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5810,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z7013 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4280,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1161,(R (R Z5363 u42 42) u106 106),Z1161,Z1161⟩,⟨Z2022,Z6110,Z2022,Z2022⟩,⟨(R u121 Z2943 121),(R Z7280 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z4579 u42 42) u106 106) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),(R Z5556 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2268 u42 42),(R Z6492 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3293,Z7501,Z3293,Z3293⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5078 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1557 32),Z5727,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6769,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7753 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5269 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5834 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2788 117),(R Z7065 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4384 u42 42) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 Z1200 32),(R Z5386 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨(R u57 Z3002 57),(R Z7361 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4636 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1413 32),Z5655,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2347 u111 111),Z6594,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3355,Z7638,Z3355,Z3355⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5138 u42 42) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1611 32),(R (R Z5754 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2636,Z6795,Z2636,Z2636⟩,⟨Z3690,(R Z7800 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4170,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1097,(R Z5289 u124 124),Z1097,Z1097⟩,⟨(R u46 Z1935 46),(R Z5859 u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2846 117),Z7107,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4509,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z6302,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3078 u64 64),Z7429,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4692,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1497,(R Z5683 u120 120),Z1497,Z1497⟩,⟨Z2409,Z6666,Z2409,Z2409⟩,⟨Z3428,(R Z7670 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z897,Z5157,Z897,Z897⟩,⟨(R u65 Z1703 65),(R (R (R Z5770 u42 42) u106 106) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,(R Z6877 u64 64),Z2679,Z2679⟩,⟨Z3753,(R Z7842 u64 64),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4224,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1124,(R Z5311 u124 124),Z1124,Z1124⟩,⟨Z1977,Z5981,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z7162 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4552,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z5534,Z1326,Z1326⟩,⟨Z2217,Z6382,Z2217,Z2217⟩,⟨(R Z3207 u110 110),Z7454,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4726 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1513 32),(R (R Z5709 u42 42) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2469 46),Z6732,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3540,Z7703,Z3540,Z3540⟩⟩,⟨⟨Z950,Z5197,Z950,Z950⟩,⟨Z1797,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R Z6943 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5257,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5816,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z270,Z4290,Z270,Z270⟩,⟨Z1175,Z5371,Z1175,Z1175⟩,⟨(R Z2027 u111 111),Z6138,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4585 u42 42) u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1381 91),Z5565,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2290 u106 106),Z6510,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7520,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z752 79),Z5104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5731,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2582,(R Z6778 u64 64),Z2582,Z2582⟩,⟨Z3617,(R Z7760 u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4122,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5273 u42 42) u106 106) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z5838,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),Z7071,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5393 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2061,Z6234,Z2061,Z2061⟩,⟨(R u121 Z3036 121),(R (R Z7396 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4646,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5664 u42 42) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2356 46),Z6606,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3382,Z7643,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z5145 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2649,Z6827,Z2649,Z2649⟩,⟨Z3696,(R Z7807 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4179 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,(R Z5295 u124 124),Z1102,Z1102⟩,⟨Z1947,(R Z5864 u120 120),Z1947,Z1947⟩,⟨Z2871,(R Z7115 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4513 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5412 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7434,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4700 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1501 32),Z5692,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2418,Z6682,Z2418,Z2418⟩,⟨Z3495,(R Z7677 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z905,Z5163,Z905,Z905⟩,⟨(R Z1760 u106 106),(R (R Z5774 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2696,Z6889,Z2696,Z2696⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4238 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,Z5331,Z1128,Z1128⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z7190,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R Z4556 u42 42) u106 106),Z436,Z436⟩,⟨Z1331,Z5540,Z1331,Z1331⟩,⟨Z2235,(R Z6400 u64 64),Z2235,Z2235⟩,⟨Z3231,(R Z7460 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z5062,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u14 Z1517 14),(R (R (R Z5713 u42 42) u106 106) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2500,Z6736,Z2500,Z2500⟩,⟨Z3564,Z7721,Z3564,Z3564⟩⟩,⟨⟨(R u91 Z958 91),(R Z5204 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,Z5791,Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z6970 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29205 ok29205)
