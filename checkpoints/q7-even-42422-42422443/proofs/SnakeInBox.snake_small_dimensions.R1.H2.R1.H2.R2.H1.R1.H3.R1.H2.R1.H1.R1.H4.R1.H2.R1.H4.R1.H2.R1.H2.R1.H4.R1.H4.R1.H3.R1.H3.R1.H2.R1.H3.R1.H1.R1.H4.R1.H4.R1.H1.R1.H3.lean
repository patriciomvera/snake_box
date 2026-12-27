import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s24025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 8043699252721969889338) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 127558583386168) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 127558113624096) (lf 2056439) (lf 2056439))) (node (node (lf 7379454317793767374980) (lf 1144016568994218042) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 1135033558256894030) (lf 16174686383) (lf 16174686383)) (node (lf 12765696389844703002650) (lf 8191029985643268849676) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 122060555403320) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147957909) (lf 1135039056419192944) (lf 12147957909) (lf 12147957909)) (node (lf 1126004372998078634) (lf 137998239006734) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003074083391570215076) (lf 990900779202691086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321)) (node (node (lf 14966513807) (lf 8855274923874838855732) (lf 14966513807) (lf 14966513807)) (node (lf 8486466154191170060422) (lf 6644269088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 990906277297782806) (lf 7584194661) (lf 7584194661)) (lf 3490133))) (node (node (node (lf 1204359) (lf 1035923578652311557) (lf 1204359) (lf 1204359)) (node (lf 11476967565) (lf 9371909862027747311674) (lf 11476967565) (lf 11476967565)) (node (lf 6107619411) (lf 127558583386172) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 1153029267752779812) (lf 2072821) (lf 2072821))) (node (node (lf 1155211) (lf 125353386082382) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 9372026971011221946454) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 1153011673955860492) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 140751984590908) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2214797335) (lf 7527091332868290822190) (lf 2214797335) (lf 2214797335)) (node (lf 17114325175) (lf 1022408384810631188) (lf 17114325175) (lf 17114325175)) (node (lf 9076843046387410583718) (lf 972858889278324756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522863)) (node (node (lf 12013854883) (lf 8486529193584326639668) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 124809468690464) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 140747823611930) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 1351813) (lf 1144013269854748677) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 1035940071326990412) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232775720983) (lf 140752723673156) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023607) (lf 8191246172719034187814) (lf 2023607) (lf 2023607))) (node (node (lf 5435957263) (lf 1135024762163740677) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 9372026978707803340900) (lf 1499191) (lf 1499191)) (node (lf 6376071249) (lf 8559955861018387841038) (lf 6376071249) (lf 6376071249)) (node (lf 3383707) (lf 8191291225207982391364) (lf 3383707) (lf 3383707))) (node (node (lf 1270064574753816586) (lf 918829986730311726) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 97322144410151951708749891) (lf 1022407285433204758) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638241449) (lf 8191246162823429537812) (lf 15638241449) (lf 15638241449)) (lf 3326265)) (node (node (lf 8412526037914533249156) (lf 7896125297933001785398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 124809335046180) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341934) (lf 972874282441244704) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3391851))) (node (node (node (lf 598033) (lf 1144014369366392839) (lf 598033) (lf 598033)) (node (lf 8781505959783715651750) (lf 9298239989218691383372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 1130531063778312272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 114354578489400) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1812127763) (lf 1035953267547095140) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 124803965452300) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876069) (lf 999877188910317582) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 8560289163674697580624) (lf 3178773) (lf 3178773))) (node (node (lf 10403094669) (lf 9371927869829187059758) (lf 10403094669) (lf 10403094669)) (node (lf 8412634141899923931268) (lf 1022408385213284378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 8191102048734865047574) (lf 1958125) (lf 1958125)) (lf 3227975)) (node (node (lf 8486322024707362447494) (lf 9371909859828724056118) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121509793800333) (lf 1022424879364341808) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818463007429755056) (lf 999903577189629984) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 126452897726469) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 9298077849736501100602) (lf 3959808043) (lf 3959808043)) (node (lf 101553901283135817486237712) (lf 124807723647036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 140753058463776) (lf 2056403) (lf 2056403))) (node (node (lf 2885787659) (lf 1035940071326973957) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1144052852273938510) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 738667307118886924) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548161054703836) (lf 140750239547452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10256777027746147745798) (lf 1144046255204073479) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227823600260169882) (lf 124804099670030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 990910674807488526) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941)) (node (node (lf 122056126677134) (lf 8412634130898297126964) (lf 122056126677134) (lf 122056126677134)) (node (lf 4899528773) (lf 138001460477984) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 999920073622405142) (lf 7315693645) (lf 7315693645)) (lf 3490135))) (node (node (node (lf 1335435) (lf 1080959577141149742) (lf 1335435) (lf 1335435)) (node (lf 15906152589) (lf 9371927876426256826426) (lf 15906152589) (lf 15906152589)) (node (lf 14698569923) (lf 1022431477373730878) (lf 14698569923) (lf 14698569923)) (node (lf 16980549813) (lf 8191291207615796346916) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171471) (lf 131948912164871) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 9298185953719744233562) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376054863) (lf 8191147079233580695564) (lf 6376054863) (lf 6376054863)) (node (lf 17249067249) (lf 140753058463804) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825410069) (lf 8855256906177794457646) (lf 3825410069) (lf 3825410069)) (node (lf 12819325111) (lf 1022424877485293588) (lf 12819325111) (lf 12819325111)) (node (lf 57731273498697) (lf 140747420729364) (lf 57731273498697) (lf 57731273498697)) (lf 3309873)) (node (node (lf 55528894275619) (lf 9298239976024551850036) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012101) (lf 17181728800) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 990910675612794906) (lf 7584210991) (lf 7584210991)) (lf 3424613))) (node (node (node (lf 188423) (lf 918834388467810358) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 8486466156383682871372) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151174) (lf 1130525565549002822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1153035864956862502) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 1144031962157006934) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 9372081023002843512934) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520355442768) (lf 8191029986742780477454) (lf 193520355442768) (lf 193520355442768)) (node (lf 3260681) (lf 8191291226307494019142) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 963865983540903982) (lf 1269899) (lf 1269899)) (node (lf 13624729795) (lf 82470016352278) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 8191327227616722354196) (lf 909421) (lf 909421)) (lf 3506491)) (node (node (lf 56628540203047) (lf 963870381587415094) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 91266109374502) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 114354578456608) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375473))) (node (node (node (lf 1253511) (lf 102259816349703) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 1026938369496236110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1130525566756962392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 936856480001851448) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1135032459349426276) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1022424876948422668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304280612) (lf 1153011674090078222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 1044956074325377112) (lf 3293461) (lf 3293461))) (node (node (lf 10335977612) (lf 9298239972726016966702) (lf 10335977612) (lf 10335977612)) (node (lf 1630279) (lf 1022431474957811738) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 120956345843734) (lf 1941675) (lf 1941675)) (lf 3440973)) (node (node (lf 3288670247) (lf 9371927874227233570870) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 124809335144496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 999906875724562464) (lf 958515) (lf 958515)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 819750798753185838) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 1035930175722340410) (lf 1532075) (lf 1532075)) (node (lf 114912656949392) (lf 124808529051708) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 1080976068271767559) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 9298140915524447191126) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029609626) (lf 882782497342226444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902398014) (lf 936857579513495612) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429659287) (lf 1144052852877934716) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705591) (lf 1022425976594284558) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1044956069359321102) (lf 131407277777063) (lf 131407277777063)) (lf 3211559)) (node (node (lf 999903581216882830) (lf 1080962874132250676) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5436416069) (lf 138001997414432) (lf 5436416069) (lf 5436416069)) (node (lf 16175177933) (lf 882790193923620890) (lf 16175177933) (lf 16175177933)) (lf 3473755))) (node (node (node (lf 1597603) (lf 1144009971924451374) (lf 1597603) (lf 1597603)) (node (lf 129754184630412) (lf 8855473085556978401338) (lf 129754184630412) (lf 129754184630412)) (node (lf 5973254165) (lf 140752723623998) (lf 5973254165) (lf 5973254165)) (node (lf 8523800663) (lf 1153043561404153892) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956875) (lf 139646433083397) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025196665124454420) (lf 9371981937213971415130) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 69825364451415) (lf 1153030365653811212) (lf 69825364451415) (lf 69825364451415)) (node (lf 2105585) (lf 990906279982137406) (lf 2105585) (lf 2105585))) (node (node (lf 5973155865) (lf 837765193437495342) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 1130517865612050452) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 936830091722686484) (lf 132506789404901) (lf 132506789404901)) (lf 3408183)) (node (node (lf 88255274414891845003001860) (lf 837769591484006454) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 90166597746724) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 140748494503968) (lf 8523735119) (lf 8523735119)) (lf 3424615))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 8855419052257054507084) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881991) (lf 1130522267685158992) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798361) (lf 1153043561538371622) (lf 16577798361) (lf 16577798361))) (node (node (lf 11879456911) (lf 1035947770123173978) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 1022398488668962828) (lf 105015642841255) (lf 105015642841255)) (node (lf 827491) (lf 738668406630514702) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 140752253927494) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1135002771931119662) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1022431474689376278) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 82467130441750) (lf 909411) (lf 909411)) (lf 3359043)) (node (node (lf 127005338443943) (lf 1080963973643878454) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827885064449117683724) (lf 1022425978204897318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314385) (lf 17180327968) (lf 141303419314385) (lf 141303419314385)) (lf 3482023))) (node (node (node (lf 1384581) (lf 1026922978682372154) (lf 1384581) (lf 1384581)) (node (lf 1369121227842846736) (lf 1144031961552699470) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 729161) (lf 1130531064717836382) (lf 729161) (lf 729161)) (node (lf 2089211) (lf 972891874627551288) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 1080990363332509798) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1022435872064864268) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705812644005) (lf 7674638246268285353998) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 140753059414120) (lf 3277079) (lf 3277079))) (node (node (lf 14765162636) (lf 7527091336166825705524) (lf 14765162636) (lf 14765162636)) (node (lf 98530627489893313900199942) (lf 1044959918455324698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 999881586957058070) (lf 1958059) (lf 1958059)) (lf 3440975)) (node (node (lf 3825541157) (lf 9371972910223507357750) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 6644269112) (lf 43435743043599) (lf 43435743043599)) (node (lf 811091) (lf 140750776483872) (lf 811091) (lf 811091)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 95666571952174) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 8043744288718243676218) (lf 11745452171) (lf 11745452171)) (node (lf 1080978823225868432) (lf 122052435230780) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566517) (lf 936838887815741476) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 1144026464598868044) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 9371972927815693402198) (lf 12550856883) (lf 12550856883)) (node (lf 14832853197) (lf 120955674558476) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106302) (lf 999913472794427452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429905047) (lf 8412526041208705155118) (lf 14429905047) (lf 14429905047)) (node (lf 12819325103) (lf 1044959917650018318) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 747678904554356756) (lf 135805189808295) (lf 135805189808295)) (lf 3326247)) (node (node (lf 11208532131) (lf 8855401024664405458996) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 124809065988128) (lf 7047094345) (lf 7047094345)) (node (lf 1941733) (lf 140747823382554) (lf 1941733) (lf 1941733)) (lf 3375457))) (node (node (node (lf 303109) (lf 981883683873701940) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 9372026955618059157562) (lf 26941189349391) (lf 26941189349391)) (node (lf 1531287650483863572) (lf 124809335308356) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7986667575) (lf 936839987327336486) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1026938371845161046) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 8855473108646722584676) (lf 134152566751380) (lf 134152566751380)) (node (lf 14967070935) (lf 1153043559793541132) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675))) (node (node (lf 118757524684948) (lf 8486340039101441851438) (lf 118757524684948) (lf 118757524684948)) (node (lf 17181425840) (lf 1044959918052671508) (lf 17181425840) (lf 17181425840)) (node (lf 15638257865) (lf 120956211658772) (lf 15638257865) (lf 15638257865)) (lf 3211577)) (node (node (lf 125906229436579) (lf 8855274924974350483510) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 1022425978070679588) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 999890383049900064) (lf 17114734831) (lf 17114734831)) (lf 3228009))) (node (node (node (lf 204807) (lf 1135007170581987382) (lf 204807) (lf 204807)) (node (lf 96218744414351) (lf 9371972922318135263308) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 999913473130086480) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248887001) (lf 990906279042613296) (lf 17248887001) (lf 17248887001))) (node (node (lf 14027202705) (lf 1135026961925505114) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 137998104789004) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876195) (lf 891790796242812942) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 8191327260602071187536) (lf 3211535) (lf 3211535))) (node (node (lf 12550627475) (lf 9298122879135705120814) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 1130525562327777302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 140747554947094) (lf 811051) (lf 811051)) (lf 3293509)) (node (node (lf 127005875364007) (lf 8412679167994082541622) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 1044959919260631078) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464107210014928) (lf 122052099407904) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3473779))) (node (node (node (lf 1646737) (lf 1080966172666970119) (lf 1646737) (lf 1646737)) (node (lf 1450159) (lf 1144034160575987790) (lf 1450159) (lf 1450159)) (node (lf 119311374549144) (lf 7674485122781442850828) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756268) (lf 140751447654456) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220629) (lf 1135033558995271782) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 1044959917515800588) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229124) (lf 140747018305550) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 12819062927) (lf 9297978767246163886132) (lf 12819062927) (lf 12819062927)) (node (lf 127008023060679) (lf 124806381305888) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 1153025968278323222) (lf 2056363) (lf 2056363)) (lf 3342673)) (node (node (lf 7046897705) (lf 9372026953419035902006) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 138002668585016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 120960775290912) (lf 2023669) (lf 2023669)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 100064484048903) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 8412634134196832010298) (lf 15637749925) (lf 15637749925)) (node (lf 7583965263) (lf 104460248924220) (lf 7583965263) (lf 7583965263)) (node (lf 2023651) (lf 17181671456) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 112159246368844) (lf 1138699) (lf 1138699)) (node (lf 1450153) (lf 1144040757645852750) (lf 1450153) (lf 1450153)) (node (lf 12765696389844702937114) (lf 1153003977374351372) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131228) (lf 127558113624120) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810731505810817156) (lf 1135039056553410672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078618) (lf 1022407284896333838) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1153030365788028942) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 14966841495) (lf 9371783757939645825076) (lf 14966841495) (lf 14966841495)) (node (lf 1035945575462789254) (lf 15234203680) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389533805) (lf 8191291199919214952470) (lf 8389533805) (lf 8389533805)) (lf 3408215))) (node (node (node (lf 1335431) (lf 1035923580733145134) (lf 1335431) (lf 1335431)) (node (lf 11879620749) (lf 8486484160886587736122) (lf 11879620749) (lf 11879620749)) (node (lf 14698602707) (lf 17180680252) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 7674737337554715590692) (lf 2007269) (lf 2007269))) (node (node (lf 13758472331) (lf 126450682937349) (lf 13758472331) (lf 13758472331)) (node (lf 6863008549520194945170) (lf 9372081014206750490710) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087639) (lf 990883186882166796) (lf 6376087639) (lf 6376087639)) (node (lf 17249067261) (lf 122060555403324) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410071) (lf 819750794927980590) (lf 3825410071) (lf 3825410071)) (node (lf 1564847) (lf 124804502323220) (lf 1564847) (lf 1564847)) (node (lf 9076870067985174806694) (lf 120956211429396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211569)) (node (node (lf 12013887651) (lf 9371972909123995729972) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 138003608223776) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 7674737332057157451802) (lf 7584211047) (lf 7584211047)) (lf 3514795))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 34637770743823) (lf 1135019264605536332) (lf 34637770743823) (lf 34637770743823)) (node (lf 48934106488855) (lf 1130517868967493702) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 1153030367398641702) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 1135024762768031830) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 9372081021903331885156) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376071201) (lf 1153002877996924942) (lf 6376071201) (lf 6376071201)) (node (lf 3178761) (lf 999920076709412932) (lf 3178761) (lf 3178761))) (node (node (lf 1270064576834265106) (lf 7896125293534955274286) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13356277955) (lf 1022408384944848918) (lf 13356277955) (lf 13356277955)) (node (lf 16175145161) (lf 7969930269934786052116) (lf 16175145161) (lf 16175145161)) (lf 3359035)) (node (node (lf 1368103) (lf 8412634131997808754742) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1044959919126413348) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 120958090608672) (lf 1974385) (lf 1974385)) (lf 3457387))) (node (node (node (lf 598057) (lf 1144014369970962486) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 9372026965513663807564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 140754334384208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999036632) (lf 127550328635448) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 3422740499) (lf 1035953267681312868) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 76972458213388) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 59930430971941) (lf 140747018076174) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195157) (lf 1153043564356943952) (lf 3195157) (lf 3195157))) (node (node (lf 14832328853) (lf 9371972905825460846638) (lf 14832328853) (lf 14832328853)) (node (lf 1026930679425286276) (lf 84669039607834) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 792716001547780118) (lf 1941731) (lf 1941731)) (lf 3293511)) (node (node (lf 8486322024707295297670) (lf 8412697182392592056374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 1022431476434206768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 140750239547424) (lf 974965) (lf 974965)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 131950321729543) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 9371864826031473524794) (lf 3959775243) (lf 3959775243)) (node (lf 132505178579145) (lf 108858295500860) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056371) (lf 7674593222366639472676) (lf 2056371) (lf 2056371))) (node (node (lf 1812062219) (lf 1035940073407561804) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 8412697199984778100822) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 747674506507845644) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 936856480001851452) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546404981246148614) (lf 1144046255808168048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 78071969841166) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 8191327224318187470862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709)) (node (node (lf 122058542629014) (lf 8855355988668131672116) (lf 122058542629014) (lf 122058542629014)) (node (lf 5436416071) (lf 124807723647008) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 1044956069896192022) (lf 8389501005) (lf 8389501005)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1135002772535476270) (lf 1597579) (lf 1597579)) (node (lf 96768433094796) (lf 8486529196882861523002) (lf 96768433094796) (lf 96768433094796)) (node (lf 14698569875) (lf 1022435875420307518) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 1153035864822644772) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961448974183116652550) (lf 131950455947342) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 9371972930014716657754) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604055) (lf 140746884055052) (lf 8523604055) (lf 8523604055)) (node (lf 17249050865) (lf 7674737351848366751806) (lf 17249050865) (lf 17249050865))) (node (node (lf 5972893717) (lf 9297978763947629002798) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 1022425976996937748) (lf 12819325103) (lf 12819325103)) (node (lf 13282128667113555558440) (lf 7674584206371291693076) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326257)) (node (node (lf 55528894308389) (lf 9372026952319524274228) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 17181925408) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 140752253567002) (lf 8523735143) (lf 8523735143)) (lf 3457381))) (node (node (node (lf 319495) (lf 100060793061383) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 8855401037858544992332) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151126) (lf 1044959921408114758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 999920074696146982) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 1026940570734198874) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 9372081028500401651824) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520355442720) (lf 1153003977508569102) (lf 193520355442720) (lf 193520355442720)) (node (lf 3293449) (lf 1153035867104346182) (lf 3293449) (lf 3293449))) (node (node (lf 1532059) (lf 981880382318821422) (lf 1532059) (lf 1532059)) (node (lf 14161600707) (lf 124804636573718) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 999920073488187412) (lf 893027) (lf 893027)) (lf 3522875)) (node (node (lf 88858040197222780681601030) (lf 981884780365332534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 124805710315558) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 118753161838624) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408241))) (node (node (node (lf 1384583) (lf 102263641718842) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 1035945568885194830) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 124809469722718) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1044942872669356088) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 1144039658604183652) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1022425976460066828) (lf 31339772813353) (lf 31339772813353)) (node (lf 107598678076771388835266596) (lf 7674593210272011567118) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 140752254074968) (lf 3162391) (lf 3162391))) (node (node (lf 120956615032972) (lf 9372026949020989390894) (lf 120956615032972) (lf 120956615032972)) (node (lf 47834058006599) (lf 1130517866014703642) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958115) (lf 999881586957025302) (lf 1958115) (lf 1958115)) (lf 3457357)) (node (node (lf 3825541159) (lf 8486529194683838267446) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 1022439173015715888) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 140750642249760) (lf 974947) (lf 974947)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 837765197262700590) (lf 548899) (lf 548899)) (node (lf 1400971) (lf 1080966172667134010) (lf 1400971) (lf 1400971)) (node (lf 1080978823225868432) (lf 138002668585020) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056518695862450) (lf 936838887815708708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476787339) (lf 1135019264605519877) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 9371927891819419615318) (lf 12550840499) (lf 12550840499)) (node (lf 9224362949183415074970) (lf 891789696731185164) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544365527102) (lf 140750776483900) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282159251) (lf 6715425586424339398702) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705583) (lf 1022431474152505358) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 8560289127390813863950) (lf 135805324288167) (lf 135805324288167)) (lf 3227943)) (node (node (lf 158331889188880) (lf 1135006070466002996) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973286981) (lf 114355853721632) (lf 5973286981) (lf 5973286981)) (node (lf 1974509) (lf 972862187813208090) (lf 1974509) (lf 1974509)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 918833288956182580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753781928076) (lf 9298194943326812946490) (lf 129753781928076) (lf 129753781928076)) (node (lf 1531287650886631492) (lf 1022425980218163268) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8523800631) (lf 1153049058962374692) (lf 8523800631) (lf 8523800631))) (node (node (lf 11745239183) (lf 139646903238734) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 9298239996915272777818) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451407) (lf 1153035863212032012) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 8191291221909447508030) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 7896044228741662457902) (lf 10268893333) (lf 10268893333)) (node (lf 17248542897) (lf 1022435872601735188) (lf 17248542897) (lf 17248542897)) (node (lf 15638257893) (lf 120956211626004) (lf 15638257893) (lf 15638257893)) (lf 3424567)) (node (node (lf 10773348927599102173188) (lf 7896044233139708969014) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5302231115) (lf 124805576097828) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 91263223513120) (lf 8523735087) (lf 8523735087)) (lf 3457383))) (node (node (node (lf 1368199) (lf 1080963975053443126) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 9298140910026889052236) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653084887) (lf 120960238510160) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248985321) (lf 1153049059096592422) (lf 17248985321) (lf 17248985321))) (node (node (lf 14026940559) (lf 1080983766396960858) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841239) (lf 1022399588180606988) (lf 105015642841239) (lf 105015642841239)) (node (lf 843875) (lf 792711602964267022) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8560289158177139441734) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 1144009971320078382) (lf 12550627467) (lf 12550627467)) (node (lf 5167980613) (lf 1130517865746268182) (lf 5167980613) (lf 5167980613)) (node (lf 909387) (lf 855766396733489174) (lf 909387) (lf 909387)) (lf 3178821)) (node (node (lf 127005875314855) (lf 1135007169977630774) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 1022431475763118118) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419314353) (lf 114354578489376) (lf 141303419314353) (lf 141303419314353)) (lf 3359091))) (node (node (node (lf 1646725) (lf 1035930175722176517) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795094032) (lf 1035947767908483150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 729113) (lf 140754334498910) (lf 729113) (lf 729113)) (node (lf 2056411) (lf 120960238354488) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 1080990361923141639) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445192728) (lf 124809334849548) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 128108474179749) (lf 936826793187803150) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 1153049062854688862) (lf 3293463) (lf 3293463))) (node (node (lf 10403111055) (lf 7896026217641687826484) (lf 10403111055) (lf 10403111055)) (node (lf 98531217785703672605851654) (lf 124805575901216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 140747555176470) (lf 1859787) (lf 1859787)) (lf 3457359)) (node (node (lf 7046766629) (lf 9298194941127789690934) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 15234203704) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 120960238354464) (lf 811059) (lf 811059)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 963865986695086126) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 8486466146488078221370) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 124809468690492) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 140748494700580) (lf 958565) (lf 958565))) (node (node (lf 1206973497100812292) (lf 117656804573262) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388643) (lf 8855473100950141190230) (lf 12282388643) (lf 12282388643)) (node (lf 16980353243) (lf 999876089398689804) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 140751447654460) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7896026202252887867526) (lf 8855247898978539700270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 124804502126612) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394310) (lf 882786895388737556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359023)) (node (node (lf 11476967587) (lf 9371909858729212428340) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 138003205521440) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 1153011674895384602) (lf 16980484301) (lf 16980484301)) (lf 3408225))) (node (node (node (lf 565253) (lf 1035926877187244037) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 9372080998813587701818) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531287650886516756) (lf 1022439174357893188) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2089207) (lf 1044926379994841126) (lf 2089207) (lf 2089207))) (node (node (lf 1140973581) (lf 1035945568885194757) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 9298194966416557129828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114587355) (lf 1153049057351761932) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 1153049060707205182) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 8855274920576303972398) (lf 1269787) (lf 1269787)) (node (lf 2097328) (lf 1022401787874983958) (lf 2097328) (lf 2097328)) (node (lf 15638257833) (lf 140747420958740) (lf 15638257833) (lf 15638257833)) (lf 3227961)) (node (node (lf 12148088997) (lf 9297996782744185028662) (lf 12148088997) (lf 12148088997)) (node (lf 6107521091) (lf 936838889090973732) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 140748628738080) (lf 17114718439) (lf 17114718439)) (lf 3309929))) (node (node (node (lf 335879) (lf 1135007170716205110) (lf 335879) (lf 335879)) (node (lf 105015105872015) (lf 8855473095452583051340) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913527000) (lf 8191291214212866113584) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1204243) (lf 1144034161046044762) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1022407284762116108) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892579) (lf 936826793187606542) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 999920077514719312) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 9371909855430677545006) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 1044959918186889238) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007691) (lf 8191093041535610290198) (lf 1007691) (lf 1007691)) (lf 3342661)) (node (node (lf 6715398561535624495238) (lf 8486466144289054965814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323589) (lf 140752723427366) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014896) (lf 17180360736) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3506547))) (node (node (node (lf 1384601) (lf 1080966174210916410) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 1135032458745249870) (lf 11879702673) (lf 11879702673)) (node (lf 1794139) (lf 1152999579327774732) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 120960775290936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182836929063844724740) (lf 1144040757645852677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665770) (lf 140754333827084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074085041039229092) (lf 7305793436785970806798) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277083)) (node (node (lf 14966546575) (lf 9371765743541136310324) (lf 14966546575) (lf 14966546575)) (node (lf 127008023044291) (lf 138000520839200) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 8191237156723686408214) (lf 1663147) (lf 1663147)) (lf 3375445)) (node (node (lf 11342766245) (lf 9372080996614564446262) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 124809065988152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 999917870841004064) (lf 2007267) (lf 2007267)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 8926117895) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 8486421110491804434490) (lf 15637815465) (lf 15637815465)) (node (lf 7583965261) (lf 124807320944700) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 1044957166320730144) (lf 2023635) (lf 2023635))) (node (node (lf 1006739467) (lf 1026932874152804428) (lf 1006739467) (lf 1006739467)) (node (lf 1450129) (lf 1135039055815114830) (lf 1450129) (lf 1450129)) (node (lf 12765696388194831515674) (lf 693631310576697356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153060609606975724) (lf 17181671480) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 1144046255204073477) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 1022408384407977998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65427989127239) (lf 990906276760911886) (lf 65427989127239) (lf 65427989127239)) (lf 3178789)) (node (node (lf 14966841487) (lf 918833285265195060) (lf 14966841487) (lf 14966841487)) (node (lf 1035945575395639430) (lf 16844816416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194637) (lf 1153035863883120662) (lf 7584194637) (lf 7584194637)) (lf 3424599))) (node (node (node (lf 1597575) (lf 1080959577006932014) (lf 1597575) (lf 1597575)) (node (lf 15906250917) (lf 8855419042361449857082) (lf 15906250917) (lf 15906250917)) (node (lf 14430134467) (lf 17181925436) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 1153030367264423972) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 126452897726542) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 8486529214475047567450) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 1153012773467504652) (lf 6376087631) (lf 6376087631)) (node (lf 17249067249) (lf 17181671484) (lf 17249067249) (lf 17249067249))) (node (node (lf 5972893719) (lf 7896026214343152943150) (lf 5972893719) (lf 5972893719)) (node (lf 17114325167) (lf 81370504724500) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 999880487445200916) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 8855473082258443518004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 127558583386144) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 990906277566218266) (lf 8523751535) (lf 8523751535)) (lf 3375461))) (node (node (node (lf 1105927) (lf 1144013270459334708) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 1144026463994495052) (lf 34637770711055) (lf 34637770711055)) (node (lf 65427317907527) (lf 1022435875957178438) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783959) (lf 990906278371524646) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 1135024762163740679) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 9298240003512342544486) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376005665) (lf 6124994650483552600078) (lf 6376005665) (lf 6376005665)) (node (lf 3211529) (lf 140752253911108) (lf 3211529) (lf 3211529))) (node (node (lf 1270064576834265098) (lf 9298077843139431333934) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 13624713411) (lf 1022413882503069718) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 990906277163565076) (lf 16175145129) (lf 16175145129)) (lf 3391803)) (node (node (lf 30239724216359) (lf 8855355989767643299894) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 1022413883576811558) (lf 14698504331) (lf 14698504331)) (node (lf 62129856913457) (lf 999895880608120864) (lf 62129856913457) (lf 62129856913457)) (lf 3506539))) (node (node (node (lf 79791760605869320014184452) (lf 918836587491065914) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 9372081008709192351820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 124809335472216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753864818904) (lf 17180360760) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 10134659219) (lf 1080989263820882020) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 124803965485068) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731139018789) (lf 7674584203072756809742) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 1153049061915164752) (lf 3227925) (lf 3227925))) (node (node (lf 14832328845) (lf 8855473078959908634670) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878448541828) (lf 124804905009178) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 8191147084731138834454) (lf 2056429) (lf 2056429)) (lf 3342663)) (node (node (lf 1384489) (lf 8855419040162426601526) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1130517867491098672) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 891820483057057824) (lf 958563) (lf 958563)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 139646903238663) (lf 286731) (lf 286731)) (node (lf 1433771) (lf 963872580610670650) (lf 1433771) (lf 1433771)) (node (lf 132505178579089) (lf 124807857881148) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 1153012775078117412) (lf 1859795) (lf 1859795))) (node (node (lf 9597722763) (lf 1035940073541779532) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 8486484176279750525014) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 792710503452639244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 120959432949820) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238889312262) (lf 1144052852743716988) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 124804099702798) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1153040261392826382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309861)) (node (node (lf 122058542629006) (lf 9298077846437966217268) (lf 122058542629006) (lf 122058542629006)) (node (lf 5973286983) (lf 138001863180320) (lf 5973286983) (lf 5973286983)) (node (lf 16175177957) (lf 140752253534230) (lf 16175177957) (lf 16175177957)) (lf 3391835))) (node (node (node (lf 1335443) (lf 1135002772669693998) (lf 1335443) (lf 1335443)) (node (lf 129754184630436) (lf 8855464078357723643962) (lf 129754184630436) (lf 129754184630436)) (node (lf 981902380672499858) (lf 124809335259198) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1153040262869221412) (lf 2023543) (lf 2023543))) (node (node (lf 9961593089371192508422) (lf 138547391594574) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 8855473103149164445786) (lf 33538661720085) (lf 33538661720085)) (node (lf 8523604047) (lf 140746884087820) (lf 8523604047) (lf 8523604047)) (node (lf 2105597) (lf 1153030369009254462) (lf 2105597) (lf 2105597))) (node (node (lf 3825475609) (lf 9371765740242601426990) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 936830092997951508) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960348811304) (lf 1153011674492731412) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424565)) (node (node (lf 10773132748219717271556) (lf 9372080995515052818484) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 120957285204000) (lf 7449927759) (lf 7449927759)) (lf 3506533))) (node (node (node (lf 581639) (lf 100064618463286) (lf 581639) (lf 581639)) (node (lf 97318524510375) (lf 9298122895628379537484) (lf 97318524510375) (lf 97318524510375)) (node (lf 122610110882003) (lf 972891875365814352) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249001705) (lf 1044956070969933862) (lf 17249001705) (lf 17249001705))) (node (node (lf 5436219409) (lf 1026940570868416602) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 16845135932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520355377184) (lf 693632410088325134) (lf 193520355377184) (lf 193520355377184)) (node (lf 3326217) (lf 8191327255104513048646) (lf 3326217) (lf 3326217))) (node (node (lf 1794203) (lf 1035923578652573742) (lf 1794203) (lf 1794203)) (node (lf 14161633475) (lf 1022424877619511318) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 1153006177068728342) (lf 893003) (lf 893003)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 1026920777310126134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 1022421580158320678) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 14764408864) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441009))) (node (node (node (lf 1646727) (lf 963872583899070522) (lf 1646727) (lf 1646727)) (node (lf 62125695688745) (lf 1080981565829988430) (lf 62125695688745) (lf 62125695688745)) (node (lf 729175) (lf 138003609256030) (lf 729175) (lf 729175)) (node (lf 1007675) (lf 999907975236206648) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1144039658738401380) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813337) (lf 1022431474018287628) (lf 31339772813337) (lf 31339772813337)) (node (lf 130307766132933) (lf 8191102044336818536462) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211543) (lf 1044957174105440350) (lf 3211543) (lf 3211543))) (node (node (lf 14765211796) (lf 9372080992216517935150) (lf 14765211796) (lf 14765211796)) (node (lf 56630687899719) (lf 1022435873004388378) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056431) (lf 1044917583901818902) (lf 2056431) (lf 2056431)) (lf 3490125)) (node (node (lf 7046766631) (lf 8855464076158700388406) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 1044959919931719728) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 120959567183904) (lf 974931) (lf 974931)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918829990421299246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1135009369000886330) (lf 11745452195) (lf 11745452195)) (node (lf 131955422757008) (lf 118753900298300) (lf 131955422757008) (lf 131955422757008)) (node (lf 8389566565) (lf 120957285367844) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624270987) (lf 1135019265209892940) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 8855464093750886432854) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 936825693675978764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 972891874627551292) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642899) (lf 6862999539014284247086) (lf 14429642899) (lf 14429642899)) (node (lf 69823216672815) (lf 1130517865209397262) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 1153043559927758862) (lf 128108608413863) (lf 128108608413863)) (lf 3260711)) (node (node (lf 1335331) (lf 1144013269854961716) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 124808529051680) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 120956614082586) (lf 16980484325) (lf 16980484325)) (lf 3539291))) (node (node (node (lf 106501) (lf 98964972617780) (lf 106501) (lf 106501)) (node (lf 129754184581260) (lf 9371981919621785370682) (lf 129754184581260) (lf 129754184581260)) (node (lf 1531272257321074708) (lf 1022431477776384068) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7986798679) (lf 792724797640802342) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222795) (lf 139647037456462) (lf 11745222795) (lf 11745222795)) (node (lf 99517749035156) (lf 9372026973210245202010) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825364418639) (lf 1153040261258608652) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 1153035866567475262) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 8043618181331607306286) (lf 14563877015) (lf 14563877015)) (node (lf 1556656) (lf 1022439171136667668) (lf 1556656) (lf 1556656)) (node (lf 128108608659657) (lf 140747420925972) (lf 128108608659657) (lf 128108608659657)) (lf 3522871)) (node (node (lf 12148056227) (lf 8412553067204515938358) (lf 12148056227) (lf 12148056227)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 855775192826560544) (lf 7449731119) (lf 7449731119)) (lf 3539303))) (node (node (node (lf 1630343) (lf 1080963973643681799) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 9371927886321861476428) (lf 131403519221927) (lf 131403519221927)) (node (lf 122610110881943) (lf 124809335406672) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985305) (lf 1044931877552980016) (lf 17248985305) (lf 17248985305))) (node (node (lf 11879456909) (lf 1135026961187028997) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 1022401787203895308) (lf 100617327796375) (lf 100617327796375)) (node (lf 811075) (lf 78069083930638) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 1153043563685855302) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 8043744282121173909550) (lf 14698111115) (lf 14698111115)) (node (lf 6778593349) (lf 124809334931478) (lf 6778593349) (lf 6778593349)) (node (lf 909355) (lf 120956345647126) (lf 909355) (lf 909355)) (lf 3195205)) (node (node (lf 127005338427555) (lf 1144014369366589494) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124496039062568972) (lf 124809335062566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789224625) (lf 118753161871392) (lf 132506789224625) (lf 132506789224625)) (lf 3391859))) (node (node (node (lf 1253521) (lf 1035930175722176519) (lf 1253521) (lf 1253521)) (node (lf 1369155862660448272) (lf 1080983764853276750) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14564384969) (lf 639588115048153100) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 999913472794427448) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 1080990363466727526) (lf 14161240211) (lf 14161240211)) (node (lf 1405154423310975000) (lf 1022439170599796748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 130307497435301) (lf 1044913185855307790) (lf 130307497435301) (lf 130307497435301)) (lf 3326231)) (node (node (lf 12819062935) (lf 8486322028001467220020) (lf 12819062935) (lf 12819062935)) (node (lf 98531217821732469624815622) (lf 124805710135328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 7674701301061115166742) (lf 1859755) (lf 1859755)) (lf 3490127)) (node (node (lf 3825606697) (lf 9371981917422762115126) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 124807723647032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 999913472794427424) (lf 679987) (lf 679987)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 981880385338818606) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 8855401027962940342330) (lf 12550758539) (lf 12550758539)) (node (lf 712787) (lf 138003608223804) (lf 712787) (lf 712787)) (node (lf 7852564533) (lf 7674701308757696561188) (lf 7852564533) (lf 7852564533))) (node (node (lf 9887797105876965343236) (lf 119852807864325) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 9371981935014948159574) (lf 12282388627) (lf 12282388627)) (node (lf 16980353229) (lf 1044912086343483404) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 120960775290940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 9371756733043346669614) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 137998641659924) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394278) (lf 891794094777696276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408175)) (node (node (lf 12013838499) (lf 8855419039062914973748) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 15235514400) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 1153012774407028762) (lf 2072813) (lf 2072813)) (lf 3440993))) (node (node (node (lf 1155205) (lf 1035926879268028468) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 963882476215320652) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1130525565414785092) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 140748628918310) (lf 2023655) (lf 2023655))) (node (node (lf 2214731791) (lf 1035945571099918422) (lf 2214731791) (lf 2214731791)) (node (lf 1098977826827436180) (lf 9371981942711529554020) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114587351) (lf 7674512145478718750734) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 9297996778346138517550) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 124804636344342) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 7674728321559367811092) (lf 16175145189) (lf 16175145189)) (lf 3277113)) (node (node (lf 15369314469) (lf 9371783759039157452854) (lf 15369314469) (lf 15369314469)) (node (lf 13758980291) (lf 1022431475628900388) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 882802288551657504) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 204817) (lf 1144014369366392837) (lf 204817) (lf 204817)) (node (lf 131403384938639) (lf 9298194953222417596492) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 1130525566220091472) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 999920075367235632) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1543675923) (lf 1144034161180262490) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 1022408384273760268) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859779) (lf 972855590743441422) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 1044956073788506192) (lf 3293455) (lf 3293455))) (node (node (lf 14698111115) (lf 8855419035764380090414) (lf 14698111115) (lf 14698111115)) (node (lf 125907840344261) (lf 137999044313114) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 1153011674626949142) (lf 614443) (lf 614443)) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 8855401025763917086774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 96763667513392) (lf 114912724033677) (lf 114912724033677)) (node (lf 8892402629997261095088) (lf 972881979022753824) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539315))) (node (node (node (lf 1646745) (lf 1135009369605242938) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 1144039658134208590) (lf 11879702697) (lf 11879702697)) (node (lf 52232909840411) (lf 666609712812425228) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711436586065756220) (lf 999917870841004088) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10268876947) (lf 1144040758115811430) (lf 10268876947) (lf 10268876947)) (node (lf 94905178115550791936065562) (lf 1022399588314824718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8707908163813707907236) (lf 7674728318260832927758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178785)) (node (node (lf 14966841499) (lf 7527109350565335220276) (lf 14966841499) (lf 14966841499)) (node (lf 963880284776317062) (lf 15234170912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023323630321834) (lf 8191246163922941165590) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424597)) (node (node (lf 11879653543) (lf 918836583800078394) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 15235514424) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 140751984590880) (lf 2007251) (lf 2007251)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 117656804573189) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 8855355991966666555450) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 107758783856700) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 140752387293216) (lf 2023603) (lf 2023603))) (node (node (lf 1812045835) (lf 1026932874287022156) (lf 1812045835) (lf 1812045835)) (node (lf 1974449) (lf 1144046255204073550) (lf 1974449) (lf 1974449)) (node (lf 104576584825607806998102042) (lf 1153006176397639692) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606975708) (lf 140752387293240) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10256632912558071889926) (lf 1144046255673950320) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126002723126591642) (lf 1022413881966198798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 1153035863346249742) (lf 57731273252903) (lf 57731273252903)) (lf 3195173)) (node (node (lf 104463940632718) (lf 7896125296833490157620) (lf 104463940632718) (lf 104463940632718)) (node (lf 1646665) (lf 124807320944672) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 990910675344359446) (lf 8389501029) (lf 8389501029)) (lf 3473751))) (node (node (node (lf 1204363) (lf 1080959575597105159) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 9298140900131284402234) (lf 15906250893) (lf 15906250893)) (node (lf 14430134419) (lf 1022424880303865918) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 990906278237306916) (lf 16980549861) (lf 16980549861))) (node (node (lf 1679501) (lf 131950321729614) (lf 1679501) (lf 1679501)) (node (lf 33538930286629) (lf 8855464095949909688410) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523604059) (lf 990888684440387596) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 140752387293244) (lf 2105599) (lf 2105599))) (node (node (lf 2214797333) (lf 8412535048407959912494) (lf 2214797333) (lf 2214797333)) (node (lf 2089151) (lf 124804502355988) (lf 2089151) (lf 2089151)) (node (lf 62129454243941) (lf 1044916484389994516) (lf 62129454243941) (lf 62129454243941)) (lf 3260721)) (node (node (lf 1351717) (lf 9371981916323250487348) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 138004279394336) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 8191291202118238208026) (lf 7584211023) (lf 7584211023)) (lf 3391845))) (node (node (node (lf 122887) (lf 837769595309211702) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 8412679180088710447180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232641372183) (lf 124809335324742) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8191291208715307974694) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1135024762902249558) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 9372026979807314968678) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973352481) (lf 7305586271203111387150) (lf 5973352481) (lf 5973352481)) (node (lf 3227913) (lf 990906280519008326) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 9371864819434403758126) (lf 1269907) (lf 1269907)) (node (lf 14161584323) (lf 124804636540950) (lf 14161584323) (lf 14161584323)) (node (lf 8855486620552901755048) (lf 8191291198819703324692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440955)) (node (node (lf 56628540153895) (lf 9298077847537477845046) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 124805710282790) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 104457765847072) (lf 62129454063665) (lf 62129454063665)) (lf 3285391))) (node (node (node (lf 1187975) (lf 918836587625283642) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715618958) (lf 981902372551442510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 1022439175700070488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 936853181466918968) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 1080989263955099748) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 1022421578413490188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 107598678076773038304280644) (lf 8560027918612425900046) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 999920078051590232) (lf 3277077) (lf 3277077))) (node (node (lf 14832279693) (lf 9371981913024715604014) (lf 14832279693) (lf 14832279693)) (node (lf 1026932878649892996) (lf 1022424877887946778) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 936831191234314262) (lf 1941707) (lf 1941707)) (lf 3375437)) (node (node (lf 2751782949) (lf 9298140897932261146678) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1022435874480783408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 120959432949792) (lf 958547) (lf 958547)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 819750798618968110) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 981886979388588090) (lf 1400995) (lf 1400995)) (node (lf 131955422757064) (lf 114355853721660) (lf 131955422757064) (lf 131955422757064)) (node (lf 1859763) (lf 792723698129174564) (lf 1859763) (lf 1859763))) (node (node (lf 10403029131) (lf 1080976069681348684) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 8855419057754612645974) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 76969572302860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 140750642249788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282175639) (lf 1144052852273938439) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148527) (lf 1022424877082640398) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777095) (lf 999920073085534222) (lf 131407277777095) (lf 131407277777095)) (lf 3162407)) (node (node (lf 122058542596238) (lf 9371864822732938641460) (lf 122058542596238) (lf 122058542596238)) (node (lf 7047028807) (lf 124807857881120) (lf 7047028807) (lf 7047028807)) (node (lf 16980517101) (lf 8560289131788860375062) (lf 16980517101) (lf 16980517101)) (lf 3440987))) (node (node (node (lf 1597587) (lf 1144009971790233646) (lf 1597587) (lf 1597587)) (node (lf 1062946280492531852) (lf 9371972912422530613306) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5973368901) (lf 1044959920871243838) (lf 5973368901) (lf 5973368901)) (node (lf 8523800679) (lf 1044956070835716132) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593105863934074886) (lf 138547525812302) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 9298194960918998990938) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232909938767) (lf 990900779068473356) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249050865) (lf 7969930293024530235454) (lf 17249050865) (lf 17249050865))) (node (node (lf 5972959257) (lf 7527109347266800336942) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 1022431474555158548) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960214593576) (lf 1153012774004375572) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522869)) (node (node (lf 10773348921001831055364) (lf 7527109351664846848054) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 124805576065060) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 999889283538255904) (lf 7449927727) (lf 7449927727)) (lf 3408231))) (node (node (node (lf 1171591) (lf 981884783385329718) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 9371909871923351961676) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441748119) (lf 1022435876628267088) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001689) (lf 140752253665318) (lf 17249001689) (lf 17249001689))) (node (node (lf 9731956877) (lf 1035947767908483077) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 1022395190134030348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193519952724000) (lf 1153006176531857422) (lf 193519952724000) (lf 193519952724000)) (node (lf 3178765) (lf 999920076843630662) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 1080959575597367342) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 1022425977131155478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 747680004065984534) (lf 892971) (lf 892971)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 1035927976699084854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12248998395249496195084) (lf 1022424878693253158) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507191877809) (lf 122052099375136) (lf 132507191877809) (lf 132507191877809)) (lf 3457393))) (node (node (node (lf 1187973) (lf 981886982408585274) (lf 1187973) (lf 1187973)) (node (lf 62125695688721) (lf 1135024762163740750) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401673) (lf 127558584336488) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 140750776483896) (lf 2072827) (lf 2072827))) (node (node (lf 12013723795) (lf 1080990361923141637) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 1130517865075179532) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 130307766132901) (lf 1153012773601722382) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227927) (lf 140752388325470) (lf 3227927) (lf 3227927))) (node (node (lf 14765211788) (lf 6863008549512073887796) (lf 14765211788) (lf 14765211788)) (node (lf 56630687948871) (lf 1130525562596212762) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 140747555143702) (lf 1958091) (lf 1958091)) (lf 3359055)) (node (node (lf 3288670245) (lf 9298185933928534933558) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 140752723509296) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 999907975236206624) (lf 974899) (lf 974899)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 95666437734446) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 1144016568389845050) (lf 12550791339) (lf 12550791339)) (node (lf 131955422724240) (lf 14764761148) (lf 131955422724240) (lf 131955422724240)) (node (lf 1024117) (lf 1044925280483213348) (lf 1024117) (lf 1024117))) (node (node (lf 7453250302387237781643) (lf 1144026464464650316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9298185951520720978006) (lf 12148170899) (lf 12148170899)) (node (lf 139103053766861) (lf 972854491231813644) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445881521099734106334) (lf 120960238354492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 7527082325669036064814) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 124809334865934) (lf 12819325111) (lf 12819325111)) (node (lf 131407143297191) (lf 738671705165398036) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 2617548835) (lf 8043744285419708792884) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 138002668584992) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 999883785980084250) (lf 15906676941) (lf 15906676941)) (lf 3318163))) (node (node (node (lf 172037) (lf 963869285229969460) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 9298239979323086733370) (lf 1433647) (lf 1433647)) (node (lf 1531287650886631444) (lf 1022435875822960708) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 7986798647) (lf 8560081975002093977638) (lf 7986798647) (lf 7986798647))) (node (node (lf 783705509597364358) (lf 981902375571374166) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134152566751396) (lf 9372081016405773746266) (lf 134152566751396) (lf 134152566751396)) (node (lf 140202699612375) (lf 1044956069225103372) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 990910678028714046) (lf 3227907) (lf 3227907))) (node (node (lf 14563877013) (lf 8412553062806469427246) (lf 14563877013) (lf 14563877013)) (node (lf 2097342) (lf 1130525562193559572) (lf 2097342) (lf 2097342)) (node (lf 16175145191) (lf 936830091722719252) (lf 16175145191) (lf 16175145191)) (lf 3178809)) (node (node (lf 15369281699) (lf 8486340043499488362550) (lf 15369281699) (lf 15369281699)) (node (lf 5167996939) (lf 1022424878559035428) (lf 5167996939) (lf 5167996939)) (node (lf 16175194343) (lf 120957419438112) (lf 16175194343) (lf 16175194343)) (lf 3178857))) (node (node (node (lf 139271) (lf 1080963975187660854) (lf 139271) (lf 139271)) (node (lf 105015240155279) (lf 9298185946023162839116) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 138003474939984) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 140749300006960) (lf 16443580633) (lf 16443580633))) (node (node (lf 14026940557) (lf 1135026961187028999) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 124803965255692) (lf 105015642742935) (lf 105015642742935)) (node (lf 811043) (lf 882783596853854222) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 990910679236673616) (lf 3162383) (lf 3162383))) (node (node (lf 14698373275) (lf 8855401021365870575662) (lf 14698373275) (lf 14698373275)) (node (lf 6778626117) (lf 1022439171270885398) (lf 6778626117) (lf 6778626117)) (node (lf 811083) (lf 999881586956828694) (lf 811083) (lf 811083)) (lf 3227973)) (node (node (lf 127005875298467) (lf 8043744286519220420662) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531337228) (lf 1022439172344627238) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419117745) (lf 14764441632) (lf 141303419117745) (lf 141303419117745)) (lf 3424627))) (node (node (node (lf 1384593) (lf 1080966174076698682) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 1135026961187029070) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 6493893502061884063756) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1044949469739221048) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 1135033558256893957) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1130525561656688652) (lf 34638710399003) (lf 34638710399003)) (node (lf 134705543946405) (lf 140747018272782) (lf 134705543946405) (lf 134705543946405)) (lf 3162395)) (node (node (lf 14966546583) (lf 8855256909476329340980) (lf 14966546583) (lf 14966546583)) (node (lf 98531217821735768226848774) (lf 137999849668640) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056395) (lf 8191210135125922136086) (lf 2056395) (lf 2056395)) (lf 3244369)) (node (node (lf 7046832169) (lf 9298239977124063477814) (lf 7046832169) (lf 7046832169)) (node (lf 100948774286038799349235726) (lf 124808529051704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111830139851395718072385586) (lf 140751447654432) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1026916381478387758) (lf 1138823) (lf 1138823)) (node (lf 11879669925) (lf 9298122885732774887482) (lf 11879669925) (lf 11879669925)) (node (lf 745555) (lf 127550328954940) (lf 745555) (lf 745555)) (node (lf 958517) (lf 7674728330355460833316) (lf 958517) (lf 958517))) (node (node (lf 1207006482650996740) (lf 119855827861582) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550824099) (lf 9298239994716249522262) (lf 12550824099) (lf 12550824099)) (node (lf 138553297944780) (lf 140746883858444) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067261) (lf 999917870841004092) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677910037) (lf 6863008546213539004462) (lf 1677910037) (lf 1677910037)) (node (lf 1564855) (lf 1022407285298987028) (lf 1564855) (lf 1564855)) (node (lf 8781695141208057757862) (lf 936830091722489876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457327)) (node (node (lf 11476983971) (lf 9371927873127721943092) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 16846127136) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 140747823579162) (lf 1941709) (lf 1941709)) (lf 3473761))) (node (node (node (lf 1220741) (lf 1080962875541815348) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 981896874993238092) (lf 34637904994319) (lf 34637904994319)) (node (lf 65427317923927) (lf 1044959921273897028) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023639) (lf 7674701309857208188966) (lf 2023639) (lf 2023639))) (node (node (lf 3288473615) (lf 1080981567373705302) (lf 3288473615) (lf 3288473615)) (node (lf 134152566636692) (lf 9298240002412830916708) (lf 134152566636692) (lf 134152566636692)) (node (lf 139652943790294) (lf 8191020979543525720078) (lf 139652943790294) (lf 139652943790294)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707979) (lf 9371783754641110941742) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 137998775877654) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 7674737328758622568468) (lf 15638241481) (lf 15638241481)) (lf 3309881)) (node (node (lf 15369412773) (lf 918834384776822838) (lf 15369412773) (lf 15369412773)) (node (lf 14698520779) (lf 936838890701586468) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 936845484885409824) (lf 17114718383) (lf 17114718383)) (lf 3359083))) (node (node (node (lf 335889) (lf 1144014369836744758) (lf 335889) (lf 335889)) (node (lf 7010555477762724118670) (lf 9371981929517390020684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 1044959922079203408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753999134936) (lf 1044956071641022512) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1812111379) (lf 1035953265466703877) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 1022413881831981068) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1859747) (lf 120955808776206) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 140752254009424) (lf 3326223) (lf 3326223))) (node (node (lf 14698373275) (lf 9298140893534214635566) (lf 14698373275) (lf 14698373275)) (node (lf 918844288368394372) (lf 1022407285701640218) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 7674593214670058078230) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211591)) (node (node (lf 8486322021408760414342) (lf 9298122883533751631926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 124806381404208) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464106941382832) (lf 120959030247456) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3252619))) (node (node (node (lf 1646761) (lf 1135009369739460666) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 1080990361923141710) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844703002698) (lf 1153002877862707212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065690684) (lf 140751984590904) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12147925139) (lf 1144040758250029158) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 124804099473422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003056068993060733092) (lf 8191237152325639897102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553)) (node (node (lf 12819030159) (lf 8486340042399976734772) (lf 12819030159) (lf 12819030159)) (node (lf 1035937878814244998) (lf 16844783648) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1153030366324899862) (lf 1941613) (lf 1941613)) (lf 3473749)) (node (node (lf 15637749927) (lf 7896125300132025040954) (lf 15637749927) (lf 15637749927)) (node (lf 5436465229) (lf 138003608223800) (lf 5436465229) (lf 5436465229)) (node (lf 2007219) (lf 122060555403296) (lf 2007219) (lf 2007219)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p24025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4056339867114cf299c809ca93095229e2533c4ab095a299a7a8c1930da33d443685011862a24f2495c9bb125627ea807c62f0c6e27ea399c7e10e65403630e87d78fc21f5c2fb46d78fc61b5a805c7df0e013fe67fc8ab7151212bc5515009861e27ea803c7e50da13fe680384b11ff1401e54884b514ed4016188892b862624aa801c2870675400636887e50dd93ffe2538a8a919b0d4421948cb919a232c0404a69896212cc5344ffd8e0e1b127fdc6c70fbe1dda384c7df0e113fe62598a6e9fef3c0c30b854d0cf13f7e7ef84930afa10ac21482131feb083c0194f0582963c127f9c2a1053e3e6a3cac74b0e9e1e527f8c6710c8616ec34c4fef8cda0c443d047858fc21e127f6c46d1dd53fae06c80809ee31d3c3a547b38fa21eca3fac66d06223dc23a1c7f50e861a3e334868f0bde0bea7f4cf130fcd3f9e21084a308fd3f963f5879a9fc7055c7e5476f8fee1dba7bbc4d31eed3f8631785ab0d193f7e2b9860d09253f761b785089f2b1e347ca4fdb8b1e1abc3424efd8752020277dc6751df60c1c77e829f05423e7a37bc7e30ded3f6638186c98d92019277dc6750af6086c10e8efa9faf1c0439dc7df0e753f560a58fca8e7f1e5c39f4fd38842112a2ecc5910bb13f462d2868c8f871f0c2af46978b721a5a7e7c6450d2d3e7633a8611053e0a847ce84948d771aec3f44fcd880217327c2c66b076a162c7c24fcb8cea085c18c83048d8319ac3c686c11f293f260a58fba9f8b167c7e24fc784223f1605382308d831e2c34686c10bc61f9c33c4fc38fee1e2a7cac66b090612042a98f948d2719a43494fc18b621a4a54dca9b0edd1e8631986908f1b199c3fa87f90d821aec3f3878d1f811af635e87a09eab01947aa82f49f83120c240854d0bce19e27dfc5a50c661a327dec46d08953eee33a829906520c0a7dcc675065a1a727dbcf610e353ed633a815f1f21119e325811905d11186233860508c13ece2d986690c660c543474fb18cd219e43908faf8cd218bc2d5868e8a1b134c2864fad83fe07ec27d4fab89b6137c0ee47bf8d821efc2af4fa98abe1f9c3fb87be8f271af43c94fa78b163e9625986691f4619e43f386c10f161fd478a4fa389660ee42d886690bc6179c346841508fd3e863f5878c9f3f0f147cec3c300653e6e1e083bd0065105620a878c9f33100c2e64f97880617227bdcf7b0ff53e562f6868c9f27137426f80329f23108c25c84949f1f18c425a868c9f1b1fbc3b5c7d10ed53e2e2e58f898fd21fac3e54f879e021f227c2c7f90d761e343fa86c10fce19e42f3847e9f0716947c0c6690d1d3dfe26c86270b2a13ea7bec64b02320b8a390cf610fe91afe35f87209ef71f843d84f798412091a3e0c7c10abd3dde1b7850c8f0f1ecc3e887869ebb1a547ae82469eeb157c3c887d10f853dce05382329ee30a3c17d4f6f8a9e15742e6823907f13db6104828f05fd3dae20e84489ed3108c32584b9023211a2346c6690d193d9e1fe85c89ecb1e2c3fb87669ec71e2c7b0c7f70fcd1c7e3e8871e9ebf19a4104831304961a547aec71f0fa21ff27adc0e502053d6632086609eaf0bcc0328f558e7a1b263e386c884ab014c288825503b90afe02081fb0332070215ac2b50bfe0afa7a9c05303fa09440ed4f518fca1bfa0a2c423091d050e0a2800b02853d3e061819281d303ac07486129e9b0a4c1804f4b85220b8a77bc6491ded3d261cf84129e7b14541d18f3c9e8f136c28b857c9e8b014c106820f03b93d0e0fe81fb04593d0633a82110af93cf60298f3c9e7f07d41774f3d83be00c41c04f3b873e105a79cc5d108313cde02a83a301011c1e3f287069e6b07ec029819903bd3cce128805303fa0782798c00f000a000403283710d861d763f1875c9e5f19c431d8f2e8d031f9c3404f2f8b7e0c9434c4f2d8cde165431386849e570eb404047478fae1f843a34f2982be269618d89a49e3301d423c415d883a11b4224415b82b605740194f17884619cc24a83c306fd3c4e3fb87429df319a4147863305fe3c343474aad91ea132254dc7f70f31105635d87f8881f103c03c841494ff0ffc1d983d294b73be424a49a58cea3c12478cac711e21f9c360876f0f161fd478989a514b63c5c33984991535269678c8f130cd226947818aad029a29fc2d883ff0d260fe41868ab9815206324d2c3b314fd23c67928ac5158e19a430b88f10cf2162c52d48f1814e167c30b867d0cf2161c55c8f29134a06fc119821111e228c2794c30b14623c9e33a814b06363c12792c6210b3a3c8a788c46d09912a6e0a686691e223c4c247842315353c8e33786ad0d093c8626c84f89e3f1bbc3ef86da9e3b192c3094f1b8232062a78cc4a11e223c5e5568a7f1e2b19a42d883b90d1a17b423f4f11894219a425c8a9b953629fc3188f109e2712b453f4f118b621a3247acf010f311a1e310866f0d5a1a1a478c8f511e219f433c830b0afe161c2c589a51572296c053862509b206fc11982b7057e1404107821301d23c3e1ad80329e1b1fe43a2c7eb0e893c2e14682fa9e130ffc2644f078cd21e2c3c686c10d761f9c3fc86790a921a32782c21106091f063f587c09e0719ac20f847e9e031fdc3fa4eff8d7a1ffa77ec4930c220c1a77dc4931df310a421580329def136c2de81d90a450e161a483849deb12a41d9836f07e9) (q (ReplayFast.packedGroup 6 0x423628d85210ac216f47d6908d03b5424e390867aa03318f42999018a123055c77d508f8f021fc2846c19909f5422e1a1837ca11341541ff90370fe1421e2c4846d0c361074842c35708660f343b5877e9be337dc6f883ed19c5420e0ff81daa1031fc433c507f9f4211fa83ec61720a941ee6fe8df1088635621aec59706ba3c8283cc7d50ff141b61ab906ca0ef0c2c4dc50758c4240c2839c211060d112622487850f1d41c60f686c6a0df085c18047298ac23c82139c6c50e5209ca7b6c5891ed941b67ee8f14a0d706fc15b50699ec619ea3fbcfa10d761fda833c35708da107430d8432a0cb1ad436c427d84fe09f40405063876a1f0a830c4e720bf10cc82ec7810f5941562c586788fb70ffc3ed50378d7a1322818c59b205f12743415021876a11fa80cc6210cb93fde10285469fcf0ee423f4fdf850a0a0c0404fdd88661df43c74f738b163ec27b7c42309193db61ab84e69ebf082417f47718ee21e142244f5d8f2611fa78bc12d1ead3c561da8f029e1700d48174ef98ce63f7a77ac5b51edd296e3348f5c8fef199c7fb47eb8ce6296a3f2c6351fb91f8e2d98f5e8fc3015478b47df89663c523eec3111df11f6e2d68ef48fb3134c82a47d38cea40c23e8c66d1e151f3e02490188a13134c28447c78b2640da3e2c05320411f0e3358fe68f73167c7b947a7861e3db23d0c6690f41139e26884e681f700dc07d41af807206ba0d8c039036106b601c81ac86b300ec1ac409b806a026a04ec0350139027e01a809e82170124085410980920422086c0490219041e02481068157011c05540ad808e02b2057c047015d073602581cc839f012c0e741cb8096072a0d9c03903650dce026837286eb01341ba4371809a0dc21bbc04d06ed1a4633486908a17134c28547a38fd61e9a365c7f70d950d063fb8340802b1f1c00a47158f8e1c52385c7c70e151c9e3e387268d6f1f7c35b47618fbe1ee23abc7df0ead1c4e3ef87128ddf1f7c37746e58fbe1b923a7c7df0ec11cd63a787348e5f1d3c39747898f461e223c0c7a30f011db63d1876c8f7b1f443e147a98fa21f3a396c7e10e591df63f0877c8eb71f843d4474d8e9a1d6a3ddc74d0f791de63a687788ecb1d343b247978f2e1eea394c7970e511c5e3cb87168e1b1e5c38646b58fca1ad23aac7e50ea91be63f286f88d671f8c359470f8fc61c3a2fbc7dd0bed1d463ed85f68d9b1f642fb46cb8fa617da2afc7c50abd0d063a8834080cb1b3403246c58d960192361c6c500c91ae63618064802b1ae400a46b78d6e005235ac6b500291d2e3a5874f10021a527e0c6691f810bee33682fa85ff19b417f42fd8cda0bf233cc6670cf119fe333867e8d2b19a434a44838cd6120a243c66b090d11fe335847e890319ac24044858cd61212274c4d109d113ae26884eaa0a7015482950438ce2410a816c67120593f1e2cf8fc69e0b19d47824fdb8cde3f6a34bc6710d2d3f3e3388fce84ab07f412a4fad89b23eb27adc03f1eb53e3e2d88f8e9f2319cc7c841458ce605127a6c6751e993cf60ff8f3c83b7014c0ed41dd80a607720efc05303bd078e02981e2870301541c0437f80aa0dfa1bec05506f90e0e02a8382870b01541c2469b8ce21a6a34cc6710d311a76338869c83c3014c0f044918ce61242247c673091d0c2633a8308892b19cc24a448d8ce61232249c6730925069626f81a4869f13741a740b7809e02da291c4db0a45046e028811a820700fc08144fb89b213ea27fc4d909fd148626d85208a3f136c28f451d89b6147228dc4db0a35070602081c086c3010c1b0435f80860d7a1b2c04306c90d8e021836286cf010c1b343018cea0c02181c67506050c1633a8304860f19d418344fd89b213f2280c4d90a011a2633786888d0b19bc34246838cde1a0a6a0c0411a8113e62c684f89f57014c7d54f2f8d4e3cba359c6b30029416e04a857c86970e0426e834b0c25109e2128427006541666ed8e9b098e3a8282bc5750ae6025c7c950558b56142a77fc6690b620fe434a87759dfe1dd2829c34906fd196e311853d0cb5414602a8460a09f0ecc1ff83f8a09b12b42558a6e8ccb12b42538a768cc7198c2fc86649a8301ac01181c0997f351c65f83ed1a81412e028805305d14126320810f05c5411e26985af0c6e411a7f2c64120551fa67f287e8a08f072428547438cce1d0a340c6150b0e199c34050458c2a161c33dc6670cf540a626d9028a08718ec81650419c3634ec1558e64a07f0ee4781467d8cce19f2785c2091e1540a629b863d20513d8629b85b70bb51d0e33d8f610e851dce3e88772a07b12c4346503b8546184a819c625206540e63368209061e0bea81bc287046940d601f804105691d1e3a385f6a06700fc020829105751c6e3fb871aa03b40740325031849e095c184502f80ca407404f502d8b721a62815c31f05c140a62db851c8f171e2c3fb8799099140961439024a04f190432e44f989b213e2812c03d008208d23d8c7b10fc21dc227cc6230a7a13e23d5c7d10f5514262d585088d8f1f7c36380649ff73fec0324ffd80ca3ff40d650238f521f843f6502184a20772375c7e30dd5407e3398671203d1f563f587d50bed402e80586ee8dc71f94371501f897e4054624501da00e1b1280dc7290f2e1b7280cc0dd021140563389015202f128c25284a714e1) (ReplayFast.packedGroup 6 0x2aa3d1c4e90f461eba90dcf430f8a0b8c0ef4aed95da131c5784c2b9856131c614521981223e4a90bc357187d2db65b684c716d148562ba9214a34b0144029911e975f107c8d24b2382923e4a58fcb1f175e2fcc1568b22962702f458952158466480c118459d8b3a17ec79152138796031c04f5211855204a407d520f823e0374083520d858a0bba8ffd1ff187e0e4462f520b855a442a904c041007a08ca593c5750c1e136426f85fb046208b48e98b26a40f030c902c0870135480e26c84df22312c9e15c81c0963f480c59382a7163d480e15482ab176548065e582a9164147fe1cc8395186947f60cb8ffca3f7030c0658aeca3bf023405b4c678b8e477a228c3a108a1316e62d8b99174213045ca4c5b98ce313c2618c5a98cf131c2628c6696672ccc2638b2ea3f308f458c51f798aa171c5f451f5a2b21bf28f9c4e5171547c60908108a3df01340248b4ea3db180c30684db09ba0dfc23251eb973a47a662a84c718c9479e26c84df04060702830c58906ae41828f2c4a3084212028f1c4d909ba0d8a8f0c7970d89114626d84dd08a20e028efc23d04e5474e01f91d2a3bb149c8edcbc316720aac60051d981ae10428ebcb7d16e60aac58d51d583fa07728e9c0e7011e3e4a8e8c4d909b6473e03e807b0a8d47363508696a3970eb42ea91c981b2105a8e3c6270d11435e31590d6a38b12ac50c51c38d8a1cfc79f42658ac215a413251c1857e46fe2cc8f20a37b04d422b811a9eb704cc7ad50838a46420c28d51bb8b2e0d6c28051b98b3e08ca8dbc3370bae0cd277dc15709323bea0c8c051009e06428dac15f1f3a057c8d983089f3b18447ce51b38af6086c10e87ea89cf0d5c273509b883e12cc84d51b18c663e028d7c3bf091946b632082e28bc310848d445df8bc215842ef47e589a61f928d5c6211fb546a633c8f631fcd469e3538698a34b1e2c7f351a3851618e436551a1896e1a728cfc7ef0f5217227cec495078a3e728cec42308bd40f6318903ca3370ecc1fa4fb59f6a057c2bd83088e470314138809b200e1c8a8cccf810aaa0bea8cbc6470a351b363de86cca32b1eac3c844e789ce0f348c9c76d0f5946462998660a31f0dbc7c784b50ffa1dcc1fa518d8522184a8c5c5a50b0a10142e451898a4a09ac2e551878332076a8c2c607056d460e0df8599045946063d187caa2ff0eb420b517d9e023e028bdc29701fe0ae28bcc235046206d41098032a2ef18143304f4b8c823d2a8bac61922e70c2c33d4ef18a0e3bc28b8c4232161435e2cc90d69f0f3e1c2e4516f8c2e19e239ad04703921ed439a82cea2db0cbc08d40ef81de03c4328c6570ca2184a8b5c0bd032545a615581aca2cf046c8b2c0f101de184a36fc7650dbd458e2de8260a2c315842b783e4a19f433c2a3515f853e086c183515d81f60bbc39f86e8a2b7141c0e651598dd6041a276c035018e1ae21edc4ed07b60d828abc50f06fd45563b286f49afb01340248d7ca2a716ec34e51518e9a1b528a7c0d9083145360838011039542d624c90b4a29701fc03b84169f17160c7c55149871e1b1a8a3c291222d451632485bd03b21472314c5670af608b2173c6290d110b7e173860705bd450e39f82f0a2830e1c23c513f8f661b3289ec4f306c503ce0798612a277184c89cc19d038144de27881c0a26b188c27d513388ae422a898c2a5020544be21e8478a25b1c24369809aa25711741be51298e1e1c12893c70d0dd144961648197039d44860429120a247401c36c510381f6440c0845121815a1b64803809c8d1f3c04789868ea23f183c30182e4a23b3e0488dcf0d05f5446610081c09f173e2c33c51178c820b82868c4a721a13bf630b867c9603032c0608b009d3f010c77e4e9589e60d9a6eace9f1d2a13146ea51158a923e023a3c7470fa1444e81184e6a22303840834dbf817e02f46df510f811602b2886c0cb0182334a7d7c42708c514263178faf1ef61422885c19703593ffe7ff8a98a21318547d848f58d2623d42665107883a10da882c0fb22071b8c37651018b661a52157c72d055d43ae2c490eaa1ff0ed41ea50fd8b1619fa87dc5ed0aa611fa52dc5b314b50c5e14c8317060143e618587d0a1ef188432f50f58c521a12879c29b03b943c614882b6a1df030c04f491b8616246a876c41f090143ae1ab84eaa1d3262c1ff89908e4b1c9439d82f4a0d718ac83550e78cf21c8434850e58c8e184a871c5970c563c8284bc623212d43862ab847ea1bf1a9c31d869aa1bb023401950db8b7e0c92867c63d0a4525962d9896486330c6486750d98c7e189432f50d7837e13ea86acf7b208d434e323851ca1a31e3434850cf842e3d32866c0a70b3e083413c8230a197152c33c50c98d961f9a863c0cb1fb33f640c94fbd883a3ef2862c6250571430e2bd8230a183154434650bf80ea106285ec29305710c96192869ca17706fc85cc5990a0142de30b90551ec63c5285ac3bf214142ce1088300a1630efc24c84929ff73fec20450af8ff21aec33c50ad8b0e185433c50ab893a1a22854c1b50459429e20f909aa14b0da422f50978c7a425a851c6170c6211b484f84caa0df0c6483750a18b3e029c1f3509b8c2e3c1e3fb8f0708fe1fe484d509f8f361e6435d8f01213b19e42a4868ca137154c34650998a4a0da428d50978a66423284ac7930901))) (q (ReplayFast.packedGroup 6 0xa4408082b8a62f16ec28d45bf874e0d9a192c6450b7e12f4192531587fe12943c58f14a627010c0208500a6230cb4782506d894a40fa3f9c41f20d91cbe39787f2a61f15cc309448f852a123a986d1c70c254b5e20e92d68ab315642f982faa6171acc367518983aa4622984c6410c4a1982983c4e506b145de2fe9176a60b0e6436348cd88d62332981c52506a23c82980c63d0a354ba61ab92e8a5ff17fc3038660a5fb0ecc3de52fb8b6a1ef297cc05300aa148a97bc57b045d4bb6976881ea5eb072c38a86f0a5e701fc0ee52af82ae4aba978c19905c94bbe0cc81dc85270a4c83552ed8b3213f23bbc55307a51d5e3bb875706b14b5e26992d6a07700bc018903aa5d71004942505da0ba13aa974c43921fe03e404c8168a1e318948785193a32643fa3a8c4330f021d42973c4230c250a7614e8032a5cb070c29052e38c921482970c55d05f94b7e0ec82e085cf166c17352dd86a20ff41f152dba30217223cac79509094b661a88438a5af18d43eb41a5852a069296ac5bb0c861472969c3a706bd069610781a4a5a3159c2bd8232a59f010401e822a87930f242e652cd868e0ea41af51b38b0a160452b4fcd8b4e3f3210bc217060918ae8d98f9d060d06e631581b8a5970c242b8857b0d3a181424a42cd89a618dc0e482cc890b107c24252c98c7e118a963c4e50b9512161da8484a58b46042e552c38a6613ee31e851c8373165c79081b909f54b063118533212e13ec27f839d0686165c1af40f5873203d295fc13702054af602a837b00654aee2b78494a573149c564516383b2458a95bc41f090910b6028804f031d0d361a6842c9f5b3eb40ee4f0f8cd6107c3ea41b983723c3a394c7290a350cae10b832b061141fe81e8421096241fc3fc52b58386091a8c2c5f9230942a610790a8a31316f413091890a393e7e053816e8923161c30a84e8891f184414b8f9f09291236246815b091e124421583c50065123621483c309194ace1df80a70b3e0fa20d2c1b503494ac60a592af852641ca07fc3c3078a056c01980ff02d94ab677b9255228944662cf91b9223208c2955c5610bf21a62954c14d09291e8e2c085270f464a92849d0931f014a9e8ba8fe921f14a962939046a15f160c8574b278ac62c9a8aec12922b90d2e02a834aa38b129c8e2516b825a45aa8c7c5b1231d1cd631b8734a0db186c83651b18b4a46c2914c129245149ae060926aa46b030491a523b818248ea918c395246148ae092922aa45f0304917520b83ce482a911c0d12445448605d9120a2b707b48ad516983e245a287bc6ad21ed40663569018868313541a04ff58b2e3fd2398c1350e614a5e101929687b70eb41ed5137840644da91ec3a9247949860ff9260a47f0e9c91f510b83ce442a90ac5632429455e1d191568fcb16b43f2512b873e44aa6dfc0c11b7d4436066910c8fb318bc3ec47cf823e1f3a3e2c1fd0f891e9e33687a6a30f07ec8c351df819e477a8f1c3a723c5454e3219152a17718ac85d528d873e414a857d0af2361471e14b928c9fe73e6c7f9814f060d3fd624e91c682a3029c26c83bf1df20fa42be815102aa0d6c7fa52a39ee21fcc33e52a18c761a5a8ddc62b037e1ee48dd8213041e00cc14b80ff05794a7e1df849909211e563ca82fca23b15242a7911ca53b0a44835529b8a7a1ac431190268e63116408d42cd8faa1cc4166527586be49d41b151518c8e148282dc049024a1b1a127c0d1016e093c82d409f80c6017c04f915106b14a6610c825d20b53a561d48e94a52f13cc0e046d18da23d3a94ac32304bd4a4e1ef8410a52300941b147278e4e1c0a947c63f08d13cae1028f2aa51b0a54019521f8686487a945c0d308214a262c583b507991a5e352869685cf12741734f41a0e63d04943c153029e3e4a942c3b307994a0e7c485cca5030e7c1bf527f8dae1bac05682678016041a12fc2670ae2097a93ec8010d2549ee3f787ab09d549e621184b7091949de2ff82e29db3160c8ba4ecd84121f72685cd0b1db20fb47664f6f89723dba8f0c4bb0d3540b6354902c81eb478429540f381ea03ca93ac59709f50886110857ca4e70cfc925527187d6492a937c197039549b61d08080a4d7022c91a524182424902934c76500c949962e1840ea2cb00bc932464f8caa193c8b2526785560bd211ac6e90e7e0bd2115c22b0ad208d2932c45706f90d4e0428061200e0d4c04e5263a2aa0dd2930c51503bd497e28a925d87460dfa92dc3a906c549661cf837ca4af46fc0e0525587460df28fad1f50325490e92180faa4a70d0c1ce835ea4a30f74208524f874e11e2926c0870139492e1c58370a493041c179873f0de5491e04280bb0159491629e858d0bb53f5e0c98fd705e5490e37186ff0325410e35290429e6f080c79b5149809a45220cec19d054549060248fd8868b0d141b0523f87c20d7a79cc3ad1e7148f62798360a4770fbc056513d875244f291cc245015548de3808192a46b0fb4056523385ae3d4a918c33f0a0e0dca917c08507960272198c3ab08310cbe197833103b548b61a38364a457110c084522981be0aac07d520d83d64832913c3a30a2a414a278c4f1057d3c6603c8f18a44b079c0cb81b0849f024c12780b6a1170e748454f2b81b23caa911c25303ba00a405b522180760e4c364521f874a0f641af521d8116) (q (ReplayFast.packedGroup 6 0x28d425e8a1b0c6212ac34c84c90d361f9c85686a914551dd60fc812d1fb11aa61fe85df8d6214f414385de8d37157c2c78a348d331e6484f8f010c2a1a3451585a10b661ac492282811271157e2af8a328d2f100c2c184c90fd219e22afc63b0cce12f450d83271e5e1a9c86f902d0d3224e48f084a1146216845118a110806160c21083b9273e46a43c887930bca1dcc3d48ef50abd1a0e19390428b1f3c0425e8a1b1f1e284225ec69714662844354863f097a28d4256858f08d61a0c5118f6f140a0ecc1ff8f090f3e1e643b98f0107ea1a341b486331ed226da341c58f08d6284434b8a330c7e12f451a862120da4c547e18a050f32166c9b58a310d5640ba2c7ca110d2e28cc31f84bd146a12b4354858f0846288c83687930ffe1a3431990f7136d163e5088697146618fc25e8a35095a1884354869b14460ee483686830f221e4c3b987ff0d1a18cc4db811908ca0da41fa84030b1d1a6e5088697146612f451a84ad0d5212e47b7933908be28144db836907660ffc31983f50eea1a32341ca110d2e28cc31f84bd146a12b435483b920da1e443c987730ffe1a3431989b7023211941b483f507fe1274502458f9462163c3558682897b12f4439469794221a6c5028697146a31643f38fc31e021f7c9a98a2298b345bc8568583145628c443ac6b1050e3f142b892448d3721d451a8697897a191434b869a90eb28447d38a230972108c25683ff0766162c354863f22de185c3f790890ee611ac85283f490e7473434d47d5894e429a3dfc28b0c3e1f523b7c4a70d261fdc3fc469b897a0c9c5088325127228c4354887510e6100c34d8a05081e16141d9934b14664cd451184a50ede1d9c3cc87c9251229fc26684c91f9a17241ca80c5025e07dc7ec476f8ede19ac2528eb318b20fe412187be8d371a6c2c0858314563fd4519469b897a191434d86a3146628448b787e71f8641b4511849924f13f3e20f84368d531aa451885a50b5228d419289388d5316849d189390b6628d425e86a91f9d4e8e1928a350b622842126c1fd033e09340ed51fd83ce47f28a6c6ef0e2645329d0c08501551dde3bb85c8a6631e4c998539f884212bc7f3539d8922408c8565307872a4c1a9b3c63126cd439633990e4a1db0c7487650eb8c3643aa286c62f0a193db630d8f6ca367160c8d950f78c8243da9cdd2a301a2063a9c8c58927214c5e3219316a7330c9c34c5397829a42c29cac5a715114c4e2ca9312a7270c9c99a539186ae4a120a8d2cf0ce612640a8538f8fde1dac942c3ff250940e63d48f969fd33fa481c4f978b4e3e5a9c6c5a30b914e2e187891ca64719141939322a71341b45445039851e40e29c3c14d0311440e06e9102a70b082417d4fcd8b0a3f320a2c49b02894e0e1a18360a70312fc0c4537f880a16142e65341a6824af29bec5a50b914dee2018a42a6f3100c530519b87fe466a9bbc3fd09914dd63938192a6071fe435d916e87a3172498183d0a5fb162c97e53738cda16cc10487bc9f6b0a3c33684a7083e3ed29b8c40513094dbe2568fc0a6d303247ec5329a6d212cc994536d86460982810c4a720413c262568f08a6d712b420184c8a6d316c42598694a6cf16c425a86948feb0c8c0c54555851e0c4488e867b0aaa1fd29b2c6470b7a147210fc21f044a15f29b1c33b1ea60cda9b0c0e7257d4d7e2db851ea27f134c89f90468ea313441ab8750a6bb06240c5832323bd3b362d98ecca683051c08a818aa657109c7cd934100650f9e05183c107cd424e099811a8feb447484945558fce155478987f4a1cb136c87251978b7a465a8bec5b70c8e14c428d511581fa04e22c6c5b70b191546081807b0381152e88a854b0aa245f433c4151a65605427cfc4991f3d3ee618285711f714d6e2c18678a157166c8555359850e3f1a864c4d1219242b29abc051009e061a157c2af0fd9083613c820ca6ab3c84929908ca6971a8c7f750e58846439284cc3b30b9242641fa5189a0aa1c847c74215842a46222c6c58d269542be2d290aea6a712640a2518384124d22106c20d23053fbe32293229f6b3fbc87087fb0aa21f5a7b7c3bf092e3dba7cec15f09723e747da51158cce1f543eb87f90fda44529a8c41520794386335868d0ff643843fc534f863e3df29a6c29105c149e68d0856f24f14d2e29885daa69316d41d987bea5f70ee497d4339850e0ce212fc28104bd402e805810ca68f07e47ec53458ae208c29a1c611053a0f0c24a5115a22a19e29a0d2bd267f0d6c1a7415582aa0f1424a533d8972053478d532b8ae23f12286c5ab0a194ace189932a82af055c7dd51c383ea470a8b1c49925651f4618587d0a1db083413c91629ec73d8c876533b8b021ef2911c1fd24454ce63258423023212e4231429d85360a7299ad335234105160a68144a66b053499a53378af60f0c1e2920900654cd62b793328d43163c3508682828b12e40a25333884612dc24a42bd808200fc15e51a18c8a4682998c7f120a94cbe259903ea1c31f5c7d090e0a65b12c4853532b8b663e028bed17d0fcd4ca620a8fe6a64f02a412552a3831e062c04880b68fa34a8c3e853259d423a3c2188d3aa64712f434d52cb89760cb40af92ca9f73191425e8fb8a53f12ec37dc14d253d005600a86faa6430e941b3531f813208aa98ed2bd21054c6e96883e8a633) (ReplayFast.packedGroup 6 0x49c0c9446388c6119425083690a191fce2c18fa48a1b3f847bd850c8fcb18bc20a47c19c063b7c2628eee8d57380c77584c71dbd075e01881d706fd0ca60a583288d3f1664299913486530ca414c8119065601bc00b80b7030d0abe157867a8c8b0a7478e45458a86151404045239db6343c1f68ece896f013c0289386892f341c1f98eca87773b8c76a83ed1a290906120806700da12dc43f83bb11024a84291887b10de21ac20b8403094a1a7c77143bb80d201b423c84b710fe09041dd864510de125c3214645848212dc43f83bb094e18fc9658611093a090402980511c96362474082e50592211a321c423235d0eee433824108d6190c43784a70c8a0eec43546459e1221aa321c2410bc3015402885e0896f090402a8051096e21bc2dd85e188464a3a2ddc06900da11e2291c24100ce015403685bb25420b9c43d886b082e100c291886d09520dbc76445238c8a108c96544b7896e129443544b790d6090402a846b07720eec264840310f64a8444085b120fe3e94436858710e245f417384538c5e1f521ddc3b900aa01443cd87991f423c047f387c30fbe106c43688810c8a11a2120c86b048221fc30b83ba84830904250806900da11ac23c84530a4613243cd87991f423c04836886f096e22047f0901905cd148e311840310f614f4355865c87771284235908910ce0904270806900aa014c03685230fce1fc478086bd09961324065840310f614f49af847905ce0eec7f0886f096e2202291c6790b0621d443d424180ce01b412084170a4621fc355852310fe01b403382410b73104420b85910c4240ba291c5b900ce01b4120841710e2014c814852305cd16e643885870c2a12842dc886d0bc212ec43745b9894212dc797886e848321c4321887f0482014c81482e70a461a9430a84a108d6422443385b90a4a1f043d787e510da12dc98a886e8f831aec85645238b0e128444083f1a6063f82120c8710c8621fc2c3866709a2128402a8053009e21ec2d384030fe6220477282e70c7a148429185250cb216f47cb8d071d96392440987cb07e209043e04ee58b0e3f8429390390ff91fce43d840310e201ac03685bb05ce151c29386a71dc9190e35688710c421284034806d08d611e425c886f0fe640c443345bb8b76190c97c45378a6e4c0299ad063144a163c514472f8e5e0ac279bc0411e6d45961d0916523794cce25584a7151d4b2e028805508d11a7645588a7006518ae965869d094218ac18d93328c574b2c0af84a1095a22ac453862aa0cb419405652cb8d3a28e42568a128d3b0c9c34e52c3a5861664299918722693a360a68f908d3b0534250869d1d1a28742548a128d3b057c96586070c221a72999ca391216241c8da532d87de4482936c2c9039d468602a926c8ea3186c3a84e8da66615bc8d04d399d1a34e42188e9c8bd316cc2f4530f83860b7a986c39f07013dde31a8f7687f702a41fd52e78c4a19cc2b983c526191256339930f0929450e268933a9f5313442c38fa920893ce63f3867e87af035c79c43cf87ae15341e7511b814a08aa811d1430fcd1d0e83e902321d517a63a192e70bd2446a973cf810bc61d0a8ccc311236114762c1867a861318cc8cc429f8a4614741a4925484370a7c10d83088907120c24085530bda1a527bbc5ad1eed023e0478032a213161c884474b8ce64b9a2fac5f50bda0c4c3a58f5e8f6314343d883fa9e3712e478d52bb831602440c742bd8c4a0af2809d017202547f6148934e9d5f131475745d9809647f22dcc5b90bb11a7695d869ca637167c98d50838b6e420a8c1c66d2305444e2c3911321594c562c38f2ea39b47347b652eb8fda41f2974c31f066949e68368a869ed30b048c347e1a6723da41d087e0a3c312b449849cb895a272a8e6d02320f946a62538a0ea2873c047d94a1ba2861bca20ad06d082a286a883c313220d464e2d885b31261441e1048a5aa20b0c8c19a50f788da441a853c3130d25429610492faa07f41a481f502d883a40b2840c41f06ae10e2821c0dd023e4412816c46d08653fd61ab919321d53ed617a8f8d8e161cf26c2c58106ae361483e4f878c663ed27b7c63126593d8e2d28692880f101c5194f2f883e46a23f4c40322de1fa47884d859f1a4baa62ccf6322dd28d6293938c9467037c518c127248528ae20f92e88aab18cc2aa4a238b0645ba3abc73b246d0eee20f87ed0fce1df47e184331fce3c0c1c8840907761d5a50dc5b109661a3225ec3b9097928462d385a912a528161ff83b3210d26de78a919521d525fe1d08380927318fc33048738b4a3e1c7e846a9850e3f12350c78d1f2a434434987930bc61524840455f87da361225ec5b120fd0b9e50882e7097a286c2af8a2320c63f0c3cc86988abf0b9c25e8a1b0abe12ec51a8f8f0ffe1a6e35e869987fe12a4788455f85ce0ffc25e8a1b09520f1c2af846d09921e647808f8f146a1a7c950840f1dc5163e25586311fa10b9e2af8a0505ce28d4351907485cf163c50284bd143611b420e87990ef6157c2cd82e708660d4424e86991446128c26483fd07c60ec43e18a110f26100c3ff8a311f1e28d431086a08d33157c24e859b097a286c94f83bf146a0f8c255937685cf157c30f82e712fd157e25e8a1b08da157c51a84bd143618c4255869914623f443ff86bd26d6284234cca330abe)))) (q (q (ReplayFast.packedGroup 6 0x2f490e88fd8dae1f1637e81928d7f014402986be84c7098c18b81130aea158c26d859d11fa09e41168f350f8923f62ba860f12da2474185893f1e3a0c1a3dacc2f06663b8a131c3170c1e17ec15b82630f6920c65a18b5b0a0e2d3a3e2c56b0aea4db23dac5fb0c1e0adc0d385750ac61ebc118860f057a17ec72547af8b3a136426d826b04f20a1c4b1896d12d640642c3902f0f5d098e08984db1e6a15ac2ba804f106209e413147afa58a124239ac4db0b3a2b2418b89670e6a0c8c602473589b6183c83782e711fa23fc2ba85630bf60c2c4d382791d9d0c5e26d84df022608dc0f1873517b60c5c0e484db11fa044c11b8f430f890c5e39a831709b6137c089823703c630c45ed4735862e136c26f8113046e078c26c86ad0e6a07245e683330f5e28bc51d8ee30c2a069c3d190288f5f183c2ba8307178e158c90482310f5e183c2ba83070bf63c8c0b090bc8f5f05849004735862e136c47f88fd0f8a0b9a35fcb4b05922f2a180c5750c1e0ccc1804317a0560c5c3568abc862f40ac18b8209051e136c26f8113046e078c2d781c90e6a411c5ec8bc7179a1ebc3da83330e8a1afc5e28b7505fe092c06480e122d6022c37e86d70dd602b48f8836f1b122f4255ec31709b6136455e8ac90b0e4a9c4d384db09b22af430785fb056e40c60d3939ca0570cec52fc5fb0c06197432f83af09b613641438ff6862f180c2fd85250cba149411b81130c0615cc2ba860f09b2158c26d85fb0d5a1ac4330831720563d0c0e48abd11fa161c95389a7056e0ae48bd81a7026e478c7c9874314be02847e283e507563f7a815c4db09be044c0f18bc7179a07e41998bc516ea2f2c064812d06161d5e3ab82f4a0531ac451c50278d6227e2618c2e7039224fa11dcbdb047630c218bc3171595406626c84db12ce25ac29389629f9f2e3c5ba850717493e2e2c3861524f642b27bdc4db09ba0dfa7a1c86311fe0724418431789b2136c18b42e185c22e923e2c5750c1e1f127a0d38b13053cde4fd897b061626f25f7c6151f1508ee11d8bee9e4715ac2b9860f0ac6260c4228f409e3b20bc41892869dcb07fc0ee4ee38ac615d411641138226345614392e896e3161c9534b278c0617ec33085d10cbd296635885d5067524160fa80c904e921d626d84dd08ae0e023e2d287060d0d86301860f09b6137c17187c5223d0b868f98b728227136426d85fb120a044c1708525204e1ab418bd2b915850b862ce8113121a0c5c60082e1054a4694301860f09b2137c26e8c2105520a9c59c8bc3057e485417280a11dc90c5e17082a523ce3c747ad8b1e85c3180c30784d909b617ec18b836110ea08147fb83af0cbe0ccc68a82e090eb4694438c60f057a3b8a1b0c1130ac617ec79189ac862f044c301860f09b6137c2fd859d135a0ae415b81bb062e09e40ee902a862f044c2ba83171476243461091a50c06183c2b184db09be2fb41188b2716e20bdc617831d03ba25b4172887101ca02347c94113920a0b048d2887514b2044c79b8f4318022ce41b091db178607c48ae80db01be3e4c0a48b7086c315d426c84df09ba480c0e0807f18423f141548361131e485c4d14f43920a21d452c81131e6e469430185750c1e13642b184df09ba3dec7b38f432406070415f807f00f608c417280a10066045c23c4f6789b2136c8144f4390ea2c7a79bc4d909b6010442188eb23ba23f2089c4d909b6044c03980710a8d3c26155915c82273c748d284df09ba3c2408980329e13137426c925b10ea29648f38525120a2c7c2c1857309b2158c26d89a3134e47342d1916f131e1fbc05183e50f523d9a52cc60f0bf60ae243ad1a50c0615d430784d90ac6136c26f85fb007e21d478e80e51eb63e4c15b82030142151c11883af04f2197c0ee833305c121d643a84d90c2e00fc07c91a5120a160c301860d0c1e137c26e85fb1eb211ac8b787ed0efa10dc20f8aab02b642c424a8a590942422453e487590ea180c3078f5b063e0b8a43ac5fb0c1e0adc0d3810122f64694301856b09b240647a190270cbe21d478482031e6e0ebc8674f43807e3e4c07c8677120a3d0c7e790311ef64e72818c4db0cb240c46378c390a4e0d5c52f5031807e180c306860f0bf6058c0b3849f20ae060424a4fcf8c2a24142b9856309b6028c1f48499215a1fbc3f687ab0efa12447bd852708d63f3c5585019a3c64062817c5a90b46259a814c9a30a4e269a80cd1a50bf63d648e88f091d3e080c8784f438c0615d4307856309b6137c171911f063a3d0c0ee4f1d8c06183c171911f063a3c727bdc5fb1eaf14947ac4f1d83fe3eaa784c4d909b601e403b85469dcb03940194d8989b6137492e4d0f89462aaa563d1f718dd24161608575062e28e46878d8909b22b04482890909b62b1c7728bf317062f7c61081f9025a03242948f569dcb3b944d5830b0b3a2b2a772c90b120e3b8e2ba85630bf63b3e1188e4ba2f602847c94d899a1e180c2fd82791b120ccc32e4d8989b6180c30784df23aa0b82687c6030c1e343c170833503fe345613c8faa9a1f13646878ac10aea167456586150a4a158c199822d034e12443ad87ed20aa3f145314d0f89b6136430185fb0676197c1d78ff69103180c2fd866090f703b490c48758c06136426d85fb03fe197c1d7854690e347e45ec486d8756105a433c0c30a1b) (q (ReplayFast.packedGroup 6 0x12540f184e5009e00f47c980db10ba136426d8ae9055a306c5e58c0d14d329a42838aa495d3017402f84d901f61b8437386f70e1648940d88b6117ae0034534814085db08ec04680b9016e095c11b8a5f009e00f47c980db10ba176c111805d00be2d6c5ec8bc3185e15ac59c8ae901f61b8438782ed24dd2ba611191da95bf078c01d84d909b6065c27286b5027e2a922edc3ad0bb52af619f837094bf08ec111808d009e00f47c980db0c1a183c08280f702ce08ec42e805d00be02e45e08bd5032e02dc11b8257185a0b2c496d2f5020d08ee06480cb01721834307823b125a2f8c027808d007a3e4c52f810517d205940b380f694bf2d140c08beb09862f9c5f483ab252527d613c91de92cf136426d896692ff07dc0fa8c0092cf2c9c2a3456b80a215aa496c0c901862b7a43ac04d00962f42438c12d17f5217e0658b128ba3174420b41e383c6136426e925b10bd0c0626c84db060121861528f5a90bf180c2fd91e30cc11f3608f91028f8b051c59147b58e2e1b722edc4d909b617547fb408f80a203b404742b9a246026a139c05100aa1192134c0e10211078e15c8273165200fc2b9857503c60144072817703023e4c04b81671871078e5a681e30bb62d9a0f1c2b904e62ca401f86030c1e039c048814902fa3e4c5878c2700a6412c1348bcf03c60b2c40845db9716176c61c47af809e437238ac12101c247d235fc6eb0f89176e09082731652059c57480c31ea2481a2e5c5d7229d15ae0728f928397048c16481cb05e61c5439e44918302119215ccc3904e62ca415c816715d10ae661d82731652124409b8b8b0186310432c8c3f17ea07e409681930dfa1c04375873b057244c417a4491987630dc2618b8a8123013c048438189b6137498642b984e62ca406d80e5169a15ac8f8427384e62fd407c81f503e22f841aa8bb684e7172c5fa812905722d3406e87cd01f61afc06e8049186a2fd4094803709b6137437086e70dd61b241c391ff071630cc1c0843d02160b041648273179d0ae62e58c3517ea04a401b84910f5e1b9c2ed87b5161e011c361870705722edc15580fb002206b2047c4df09ba00f404742b98b9630d42ed84910f6a2c3c07c860f0bf60ae407c835517c2011c5fa8129006e136415f91e7179e319c61f47b58f5e1b9c0288bf50252217c5db804110f62d9c06f87b501f5217e3d786e70b9630d42ed849117ea04a401b82ab01f6001c0088ffc8f5f172c35f87ae90bb07f41298faa8f5f172c61a849117ea04a401b86030bf61b240268c330f5e0e841d186608f5f00dc2e58c3509222fd409486c9009a3dec6194491870e0e5c1c58491186d172e2e58b6701be2fd409487cd01f61ba439f87af05e9210604380c501351f365fa87b5855230222e5cb8b17ea04a407c85cb0192030c05e8be115d22c3c1aa803d009e05ec43d8b1f18762d342b591028b972fd409485cb03251ebe26c84db03ca07e40fa8c3f17c217541d685468b972fd438087af176e172c15287b48b972fd407c835517c207d4094803709b2136c26f84dd23ce070461f807f2292172a3dacbf501f21ebc5db835517c207d4380873b02520bd23d7c7010e7604a40f892668f47021404d4735855a03ea35fcc350bb7032c5c545cb86fe30ca2d7c0bb274115ae21e84db09ba11042238c3712fe30ca248c87518650d5630785fb0572480a18bc73705dd0c0610285d30a8d072e0f582c90395078e26d84df046e09140f18bce84c70324130d37504e108ee05e80c9160d044e180823b04c60c34089860f09b6137c859826103c63d0418b8c31178e12441aa8bad054e2f2a18bc4d904c608ec186860f216609842d784db0b3a0c3c4b683170ad609ac143896b205e2fba2b5c263060208ec1308113061e0c5c26d84df03c60bb48f38ee2862f09842b585630a4a406414383168b5f28bc187896284c3098c1868301022609842ba856304f208b2134c56b0aea013c029826884c315ac2ba84db1e6a480c13043018aea098c1868f4d06020d54248c263061a0cd21aac1a70b3a08ec13184d909b60a1c3d7830f14760b9c5178a390c2a1e8a18bc6b10bb50c0630785fb056d0bb660082c517b108ee2ce82ed14be08ea176c11304760bb414389f885db08ec180811309b627d4176892d0b5e13644f889fb0b0e09ac30785fb0a4e172c3e687cb0eb61aec2489045034e0adc79b42ed84f208ee11d8113204e044c17684db13ea217443084d913e2180c2fd852718022fb40fa8ba50cc2032478b91e306aa30fa11dc11304c60c3426d84df062e078c11d892c862f098c18681130c0615ac2ba85fb04c209cc32e42638226136c13189f509b227c4815859d13f61ac44fc8527062e40c43da43178226098c81586b110be218c32c91d105da0ccc7958c2b170d0bb6771811310c621c48f341df89b6137c0fe81de812300fc26f84dd0122039c01942bd8b06161c560427389b6137c0ff81de84c70c5c39a8263180a2fcc35f860f0bf609cc5a582ed057a0ae4072817f1f262e0c5868083025a14a605e88fd01550bb61768323123909ce1768bf30226183c26c84db09be17ec02482c902462f2c0ef81e304b63ccc79a81e503fe2c345ef82b7184202fc42089a31ece14a413942ed8226136c26f82ed17960c8c0f142ed97e60bb41648b4b02ea05fc5b28b83161a) (ReplayFast.packedGroup 6 0x3ecc1898849254e40cc41947e98a2e160c2d2840520fa1ec63f787a90b9a1ebe13592ce8a331fe435d8a228653145c02d858f0a32206c194880f1f7e12b440b45198a2e16947d98fc90b0600f402088490a3241f43f787a90b9a09ac11546e98c621ba229bc5b70a6d17a610485e88dd312ac34645178d0e145c3f38f1300b620943748853206620fc39a8fc910ed1cd618990f88dd3016c34388251f661fe435d8517a0fa42b428b46878b26409233fc28b05d1189e7e885dd8e424d6a28cc4051091145e4728385911e188c1c245019a4a351c2638d488937046416f43f78ffa1ea49be439d88ae11e21c2c0410086165c280432b9f9221f212cc04100860962192c405233d0ba6268900c84c3160c33f425d8c2e160c797422f8b0608ba12dc49b0d0d096631190b8845f12a43f4422788da08961b78f6a83af021405d82b92741056630d9060812b076416f40938c961894148874a80b709e496740598b063ec202bc627262500a602980510c221814174400980ae3204014804b1ac235f42cf85930b32016c6c78093073e01646c180091121024e01485990b26167c0238cc91afa4e0c6bd80931b06034c20940939afa012c6b080290b26166402d8d8f0b3e015c64080090796224202bc057008e477c664405b83fe0e8c28a854680b30e7c1ce8d83079635ea02bcd57008e33240258d6104a6359411b805700b2016c1304079873a4e0a014c047199200a40598047199200a406780d100ee012c6b0807903b6461c0cf822e80f30c7c6bb8047199200a40698d8301a201dc03c804b1ac235f40eb81dd0a2e14548a98d8f0bba0024413890906263f2443c4029808e33240258d611afa2d640ac8028801300242e38d64805302dc0158029012602547a392f306fd05660238cc9009635846be8b5916ae0964129825b04ba4a646b28d770afa0ec491383491b1e089411385dd07fa0e7c946837d0a3207440ea914522a60564406934082b335f4192884b100a0c4495e815910d10c960238045009a0fdc2d887730ffa1a343198803010211dc7d742279afa0d241d88045101622a41138325070a4ab40ea915310aa00cc484831110f205660ac82a106550c96023804b009a0de419288f3121216b43d8422790160d24913905306fa07548a29153257a215448483110316056443c42259afa170c2e38f3b1b0500260258d61008e33245ab8b591afa1ba46b582271902011c664800500ae016c896804b1ac235f40048b5916ae1ba41128d711ab60a9c0d646e984a6488c28b824e8dcf45a431bd127245109c611e827089cf1494170c637227d077e2c484e681f703ec76083ed1d7d03ee1f983ef1d79017611d8b3d0dce08ec02e816717390176373823b00ba05945ce405d8dce08ec02e81e306a2183430780f70dd22c6c57f80dd018202fc5ca8b790446176c0ef8b7305c22dd45c182ad01f6449c912470b83c62e642188b1a8e0b48ac5c746e9807a137c26e87ae8dcf08ec37380c516f21c142ed86e911010bb6301860d05da1192374c6e70dd20eac37380c5047602e45bc84170bae2ea2382c6e70dd3031c11d8b948dcf08ec56b42ed873e47b212bc6eb021108ee03081e3018602f411d825723f62b3c2ed885d15f22b745528aeb067e141c1768ad30dce2b5407086e90e0a0dd48aa91f08e0b2a94575843d08862bc41d5813708f11ba612b80c305da2b4c8fd80bd159e08ec42e8add0bb62be45528aeb0a0e183c26d85fb15a20d5457082bb06c22b6c15582c912e91b9e0f18aa515d60cfc048817b15a22bd42238307a4c61f3a176c0c304ae08ec8fd85db15f202f4567885d15ba2a94575850705da013c43d830685db078c26c84db00820bb4470430784ae030c11d80bd159e217456e91fb0bb62be45528aeb0a0e15d430784db15aa2b9418382e705ee05fc57342ed89ca2b6a12bc23b0196017401e822305da217c5de804f011a21746088f9317a6036c373870504ae15ac0bf8735165e30a437482ad0e7e48345fb470584462ef48e9920b165d095e06582ed0476078c1118bbd04ae139462f820510be013c01e808d1f2602e4306860f01ee03f40b38081075e47a2373c0cb05da08ec1118bbd10be21745e9804f007a02347c980db00ba1c1438586e70e6a2d448ac82c917ed1cd6608803d0ad61cd4597425785da032c11d885f10ba2f4c60884d904462ef402e805f0c1e136c2fd8bf7056e0a9c4d092250e0e1ce4177920d039230a412b891885db0bb411d85db11010bb605e82ed154a2c440f1823b0bb62c6426c82231606139426d883115fa077c582850706c22c2416489ea90630eac0f180bd05da2a94588833f0476176c58c82231606139401e80b900a204d404081fd160a141c3e98759260e0f1c8ec47d380c2017c3cb852a83bf0d840ef42ed85da013c01e808d028e3e4a176c04f007a02347c9823b10ba176c11180570172183c26d8a5f016e08dc12b87d305da2a944188a69175a2d7c5dc8bb50a0e0b9c17b8bb29063036c0f185730c1a183c26d8b3b01ee2d045a18b4f1062059c0cb833f22b60b9c2498adf0e212a9626d84dd250129a60f182ed09ca023405c80b70476013c01e8f9310ba180c306860f09b2136c2fd856b0302045424a90db0702044c5528b35164229a45954aa5811a180c05c80b721b6044c30785fb0c1a))) (q (ReplayFast.packedGroup 6 0x45722d6c63506de16b425783b908421dc41fa4017802e1f122b5c0170ad5151600b8544912f005c9734895802e4682448c0171df5191600b8644911f005c995488b802e4c72442c01723690a7600b829c90fb005c7ce487b802e4d0a43cc017257906e600b81b8891b005c246448f802e123a07fc01701fd21de00b8ff290d3005c8dd4865802e471a42fc0172121056e00b815a90b3005c7954855802e45e2213c017084d09f600b827c90a7005c82b484b802e3f7a424c0171df1210e00b8f9a907f005c7c947eb802e1faa019c0170065020600b8080907b07a40fa8e38865b052c1968fb8906f005c1d58fea906b048c083483380fe0f740de836684e302fc13841cb83d6072a418c6152225176601c85d8905f186c98a482b8cd64292413c617207d1f4630a87d0904b0eb44b3429f8ade0a7a2fac5b30be91f8625c87e09047186c840481f8b123fd240dc4ab2145205e06f9210902b0e2455e480f817a4872406c5a51421202e3129318900718948bd42b78c4a0ada004c04900111fa6312913682a3165c0a847d18cce43223d8c6190fa11ebe2b393368d9b19ac97d468986864962343c4a71e0d0d2e28a834a89e3189427842fb8d761d1414691750a9e0bea31dd02320a917de13c91048bcf188434445cb89f2242a2dac84d1d9a20622a3c05500a2108c31f846489ff014c02884fd863a0b7a23ecf15232a3db221dca230e42163a21ac135070b0e841ce42d385a6184a0cbc1970dcd0aee31282ba86ff18947ad437d88424ca2197c41f0c6616941888f0f0bee1b343fc8f710d2a11f417f4329874e44ca12cc12905560bba122c03501761ae20eec0c3019632ca0cdc64b02321192092c2df21e60b8a057c3ab0b9501ce061924c80e300dc01a8c7c80df169c3d487730802426202dc125024639ea02bc1250211010e21d85e70869010611582310336070201fc0171e56197201ec0c107da02ba00ec2c7241d006e30b9069256d00662b085710465005e81a832f0652016c1bf803d00ae006c00c8017003a205200dc041008613fc95584fc802f015c00d807100b60dfc194803d1fe2077401f801680af0dfc194803d1fe21a1c038807304b2151a01fcebb048a394a00cc37f065200f47f88019065e00fc00ec03d06521a1c00e403f9116149c442401780b6005c03780b706fa00fc0208ce719820aac67a403d864e0ca200ec06f007a010c039863b082e458200cc687070a239400d80170032007434e805b104a16d40378073082e015a1c2c32f0d0e0e121bfc6a70651015e021803d065e1a1c44780571202199c02d882506fa1fa42cf887707ca0c2c10483b11f510cbe1978687114e10143d7832f00ae22b41be837f0f961aec405437f865e016c40b8687114e16a402b88ad0b161732197c05b0d0e1ec441284010b4e015c415858b076601bc03983c708260ca41be801b008201c419784a106fe202c3f787730f520fd42e483690a4a200c98b81dd1046141c705437f86fa00fc02080431c3e34f41558e68865f0ca41bf915300b61a1c3d888250802169c02b882b0b160df400d807110161fbc3d485c90a4a0cbc96a480b8b16186433c480380b60104021852509ca4bb21bfc05b0d0e1ec441284010b4e015c415858b06fa18640378073078e104c00b80b7007e006c00e8041008601c40ee837f104603ec401880d07e6351c714880b1c8d203602d86870f62209420085a700ae20ac2c5837d0c3201bc03983c70826005c05b803f0082339465e8ceb10170ab433d8507233d200e02b805b1056162c30c803f008234fc71182ad0cf61fbc3d482590b92139440f47b187fe1a1c3d8837d00de01cc1e38413002e016c05b803f1006202c65e82ab19e5202e3d888030d0e015c480858b06fa1864333806f00e60f1c209880b048620349a487e720a920361be803f165a0ab4607480b8d0e015c480858b06520df4953931110ed200e34380571202162c1be86190cce16d40378073078e104c194801700b602dc0208bbb19ca41543f787e725fa460c1218877065a38723d8c06f00e61a1c1e384130652005c02d80b7008210043d88bbb177e339440183271c39200e2c2823f04863f349a487c88f630df401f87b11a6e0a9c69847b186fa0ab41558e6086530df434380570652016c0378073105e243448388b30b5218642c184170806200c44b87b120a9200e02b8329121a160c02d882f0b5200f4020804326b61fbc3d485cd04d6167c40148058af60f92351c61926b51a1618792a68c7718ec8d3437d8652210c3538687107e0ca4421806f003a01cc3428837064e3fc420b883506fa20f4201836f1d951a1619493231085015e02b863b0d461884342856127311a8e35180578d5a0ca402b825b11b5015e194805720ea225a02bc32900ae23ac4598517a7223d9483640fb81f633f467f83eb19f50cae1dc8f7520d90ca6792803d00824b3c13592d106521a1c48085170b6600f4021825911d20cac2c087c90b9a0ff420288950b3e0f92195c3290d0e240428b85b31e021c6c7d9858f10b2230c1958119063e0c4c9878f788a2f016c1948f2510550ca628b83290c2e16942cf8583007a0104021822b25a209ac1f283fd25064d6a2f4c30b0bd1200e97b83e48fd300f40208211237117a618985e88653145c2c1805b0a320ca43f4881510ca) (q (ReplayFast.packedGroup 6 0x11e41d78e04802701c400981b9034a37b20dcc133070906961fe80130f8201c4072813300a205d40bf8d9519be49ac36d874f037210f427b811b091a0b5c0d292be83730fac072805107fa49c4939833d1bce0e9c1b1835f257e19640dc859707cd004e20480e500e20b6c1bf816302ce4afc0098c9f190a2b5c21a8c9302fe0fac63a926b0db61d3c247927124e60cf464883a71152113c32c8613056649d2247c07102ce004c21a8c9307d60e2c0728133087a12ac27b811b22da11e437d82c105ae29141d78af1191610142968c9c802710240388013091e146c1e5843502fe4cb466c451b886a3792247c0710812004c0b1848f079637ac6c880870a361b3c36b817f246a335a28dc1631b2221041998dbc891f0fac0728071257e059c0b1837f05b604cc028859502fe214c28d848f0e9645b451e84ab1489165624c817f0a3515b62b1857307c9146e1f580710812004c063816315ca0274369874f09ee49cc8908cd689ef0394099843d095645b48094013818e039495f82a502c60dfc16d805123c622a421e844f08ae184c159848f02fe2b9427b83c7265a33641c583eb002513de24f85bf0b2a43d432c8f7e8027027489086d319aa33443a7870903e20dc400981ac8813039403882db07fa19bc2b2856d0aee19cc5d18b9f1756058c24f816716ba0f1c56c83e5010e031c454809d087a115c36986d50cb22e443a78779174e146c1c583eb06ee102428385c716ee2dec16b8f3285b70b6c39842d3974613045cd407185a6059c038439787da49ac36f881480e30e5c2608dfd066601c21cbc0710666381a038c17f05a6058c03884c119ba370464b8d9307de2104891924680e301c4169910d02c637ec64d8dc51b2e33841cb8af5008e210436986c70262373a169cdf9098237fa038cb03006a00ec03884f705a6325c0b38df885a7039401d81e3007222a422c844f257e18945828167173e0b4c6d64b058c4a00ec0f1803500722b641698c8889ef379c0b38c9089eb1894169c2b30c2501c658180371a42348c01d80371a360e9c09a80391a2e2c7403881e307c2494c74a836708f213dc68e8d2709ea116416993551e6a096c2838d18960700dc2608b05160513de27b8366960b00d4582818319352c160c181671bfd2c0e0c18d2495fb2bf458181f703d238ea581cafd1c6a07b472a4afd83d607e40fa8e3695eb1304263818315ea0b5c6e781f103ea36bc6e28af983323d4a57acdcf03d636e2578cc8b03d6323a575c1f926092ba6375922a95cf191c232400d847a0032169c44f05a52b96043808519992b861dd83ef07d6340a56fc53705cd04e6088813895bb0e9420c4449884211249cf4adb8c323dca184cf131e020a3c188830895ab43547d94ad381ae0e9492845d1875a1742204c39908110dce1c4833f07da48bc1b987650da90d160cc825500a60ea4279821f10860d12568d18703fe237a567c46d0b1e12ac5564abd851a0a3c4bd49db8c6618bc31889da92fb25c4147897c954b28842518a2894d303440404a679ba239fc2638e7894bf014402982de94230a2c31990e0937b0da484b49b780a607fc040412582320492170c28b05c1268674793211d350cbe147832e8a2f145c4ca498386ae0f32461c41f118525d65568f6292cf129c255899692cb267c251899a925b186c30f89a2923305cc0b447f5a02e299a3d6c1890fea02da03fc07f00f611e23c0c3570f5a1e04021490d937a0a2c4c149098a921e4c81049078c320c2c2aa4901864e437a44bc3c3112d1ede0ed81ff0cb91db620f83b506ae43ac4db87b70f5a13043b683cc8f6f0d5c82f90ea8a5b141c29687b70eba1c3c1b98013039d23ee03e90be8bbb17742c742e9851a0ba247bc12f1fb123ce090819291df16ac2d2896491d70ea4474c34706c503ae24980eb02052396061871491c3037c78448dfa1e20adc14a81da91b7037490848cf87ba0d7a1e4c5850f520f243de42fb86160bea0a0c0e10281230e2a484a7212922ee25385490d221a4c3c990fa9167166489a48ad806e049c06486b8801b07a48a686db0156002c006892c915304dc927444181c2110408448a38626440234ac6330a921e4c2538669083e11fc2a985570d2a1efc3fc44fd83b2046427e4889873e4a2a1fdc36907f5152632187ff0fe2152479284a71ec63f0454245498ede15248b7483b80f248b42df845e904307ec97742b9a48e021415c481fa5760a72404c3ad08311cae06c91cb06ba105a356c0a725a242822f3c2c90e29166e6578ca30a0e32da24ec03500761272297c53d21ad104e06b841289d703a495f43d58a5e1eec39542938efa4baa12dc3d5119e0a4c12d88f6893b10141e743d5852623dc1ea8889093a166c2f343d5852623dc01a8039103e237c79682930d5a23da149c293114600d401c803b09d60b9c86688890766162c1ea8f8b0ed6237c3f7820d22ea20ea275cfd50527228c01a80390076208427588890b163e2c53f88df0ece1dac3f790550bca18648c1883b05260b9a275c64311de228c27588fb0d4e4c8c11788ba89d7190c4778583114620847d288cf1e520b9c2f484ea8c871ac480144eb9076202443488df0b0e00ec01c861509d61e9478088cf255e0b9c86688a310421264321929f11f5190e18993671f8222ec2508642914f08fc40747c58552) (ReplayFast.packedGroup 6 0x18bc83c8fe09657107c7ee906c96533e8c33e87e71f862c8e78087de934f14cc009497b934e2474823897a96433f0c93c8ab48a8b14f49488544963b28dc18889f6963728dc1898968963310142018a44962b02f438a42618b064a0c1304b138756170c8e44b0f9e3e16ba183c38b060d074e0e982de878b3e441e280b6961b0cfc1c48374960b1d741ba4abd894a2eba515c0e123e121ee0aa887a853b0a74171490d957a2432220c12f088109c62c18f96848b011c122425983e2096212bc1e904e1079e0f39124823f047c12b467583ea19d2467c3a5119d0ef61de933e837b15040de488b8b1228aa1e8c58507a11dde2c28776855f186415748778c8e222a363c57b10ed07be36381ee892f125c5824b098dfa14320a0c08b02812c1666f9121193113a696d84e896033ffc2558d0e854704b40908d68834704843ba419d833a0a8c0d1822c9167049c69941bd837a22ca570cb011d8d125e5828dfe87772b8424b83ba960f07c40f58e0c873b0f640b842d385a60e72582cded07e6337a581c127025a34d2580c3f31a092bfe05e80c318f52bde6e88d59059236ea169c0c905a52bd62cf823087cf04840968d6e86e30f9c1b84af18d4e0c9c19b48059a0a396405f88048397370c6aa8cdf1b6e373411e81ca95df07d47ec4ae59e4a127a56cc53b010120166c08e731c8a34142b4c123001912262b488048783122424f40978782025a534c5630ae60fa207bc60f0c1a03da2e3c0e521250036164800c85af012416b41b9826a06e20f9c3951cd107be2e381ef1c1e07cc72a4965840a123a47ec12d1ea922c62b18575046522761009139057e445a433c5630aea08c240bc567218515862b0934486e70e841c1422983c63f3c57f8b95171e0dcc56b42218452088211cc23903ad1de640b87791a6e0aac70c486590960cd240bc77905520a9c6954815825a3f5a3bcce131a620ab473042d7809a0b5a36ac40326e116562ca87788b8f07bc36a4595824204b46b185c71ad90b1e2ca81f103f238ba162c2c51cce35d41648e3e858b0b1c6b382c51abd0b1e16382cb1c711f3616382cb1b651f0616387148ef304840968d668eeb022c05640f781ee20fa3abc4dd207519be024866e87cf03241f34709858a353a1b8c37107cd1b86090900b03250dc6066837083df07dc0f781f50d8e385a36ac6750d8f470457e467583e207e4708467180763f62337c04b008e33122cace1503e63a0a2bbc7070361159602981fd010114b6023901c8a3710f4845409d83f2027227bc085247510260658408891f013c534439d873a334c05d8c8c891b123424780c7018231d2247cc950176336a246c0c3019602f463c4435809e033c0404409817a341a1f3cdbf221a33c21cec0c3017a31da14bc295052e21941a7c879069d0e162de92f886e302fc66d433d87ba48f216dcedd098e3ba216bc047198d0b4e05f80c518e9095e06e810a815b23f405641b981da046a04ec39b1ea901ce096875680e31bfc43340138b3200263118f20800f19cc33780130372001c00484c3098a02746288b3102ce058c1d08137093e11e45778b6b078e10f422b807316a61b4c07086ef23e1002600381b9002601c4339866f18ba2cdc06584c718d231b41d0813702c60b6c0b38b6f093e11e457b8659078e115c6388bff00e600240968aeb0da5001e0dc800717fe13145fc40078372095c00384c501f219cc338860b182643141548276800f06e40388c5d098e31a40658127006e3074154819324861c040038aeb0cb231c212bc1b9024e004c12b8c5d0196131c634845716b2037460e82a92485095e21e84c3098a314422b8b530f9a0aa460941b9802601c433986710c162e5c5d182d3173e095c0dc80c715b205940b38b5d163a2e148628b7f102e0aa437086eb04ee10f422b87cf167d09de4b3896484af0e8408e8257073a2cfa12bc12316fd06e65d181b9167e115c80a41b9867a0e845cb81b904ae0e6432c8ba684af012413b8b1d02ce058c23c8ad916ba10f427680e104ad09de02480370d721bac23c843d0f9d06e623b901480270dc40098b9f013b131462b401386e206e430086090ce619c43fa8469026a4b2c16b807100262e5c621838507ce10d413b840917f207e404e42778172032406180bd01022f945778277162910d60968bf8881301347ec43e7806e00d4598816715dd0e161c7809d8cb23182009c1b90c021824339867106e21fd42348135259610f416b80710cea13145c883eb070a102419e809d16fe04a458e801302c62e245c28b5d05ee46a450b433d8cb22e9c0fc8b7e813b0fac1c5804d098a3cc436186b907ce401c3ae8405013a49c49398ad9067a48fc5c6440981722c0406380cd01022b645bd827784ee477a1f3c38b009a19cc3378ffb078e127a1c2c6730ce2227425388b086e306e40388ba318ba3124065804d071631b45ff812d0cb231c40fc8fd905b700dc01a8b3702ce2bda16bc1b9070e0e9c1d78475203e40540268ba318ba30f46388bff019600ec3ba41b98c12180422f9015174631742638c68834b15dc2b2866f07ca127a038cc6317561314639401380e2004c0dc817502fe37bc6cb8ce107160fb493586db0e9e069421e837124e60cf46f483a706be37fc0b383c72242326a0d2c1b91bde0394099811b11520b5c6f48db92462))))) (q (q (q (ReplayFast.packedGroup 6 0x377222fc49108bd0fbe57083eb07de34020c7c119063e063a2a0c9b90a8227e227dc53909f51c9e23b847501011c2629980088a7314e456c46d58e1235422e0c20f084d143e28785c08da3130c2608dd28d3f1b5487440418b3e0102337c403099a1e6c3cc8fa11645089631a82248cbb100c567464d9d32131c6ec4601955a3f822d0c313166e4e122cdc3ff26f10646358819086bb188c29f835c82bf0c6c0af457f8c4614fc00983a70cc113a62c084e88af7258455881c913d115b62108b608ad718e433f45698b7a4c022b3c4d3165914ee8028b4c83a3074429d84fa8a830c4c2a045518cda0a3430f87468a830c4449444938a66124c84b451f837e1a7a174c41d05d11446303865e83230c6c19c415f82be0644442406f8b0a01ba24bc6b12489124e8458012891718f43119190885718e414787d6881b228c1b8cf0d06e106860d087b6881710b440f43f7817e15a21eac6070cb90a7652f829c87a32bfc05d8ce285c7078c1a8856c85b7219c27a822a85af07d40fb8e6280eb01f403a42d38bae2b7210ccd451ce60aa474b40978432025a14fc29b235909de14890c4837703642ea8808811b08ec04891d3162e1e8c579400d801a005c0b6816f01422e74632883f0ad608ec8f4812f0326036c5aa83810dfa2ba4623400d9e4a003203ac075082d016e05e80dd055228c2006c00d011a016c5a981bb04ee05b20ddc08d001a05b497485c681d702f41548a32811b00340b7805b16a6035c075808d0f5903ae006805b03110276065871480e7180430582e2801b03ac16d800d01d60274053817100e6016c0dd82778b8e04cc7ad8859261106ee5a8833301b2433495141478da243ba039c0a702e2039c2cf90cd078e3f1440b85610456084c10783e9066a00cc1d2817d02f20c7c0ba835b06860b5c16991870aa21fd48a590cf15fa147c15280730b36125a039ce7d00e637ea04ec40f001b03ac16d82870b260034206840b014e1aa40b887c7102e084c10780e707d200cc8458347077a06ea02dc0eb097d00360a580eb236e05f45ae8a59050e170c00684e121ae016c7408eed1cba37fc773890503ea0e6c1ea405b9ff20a7c13b830b1549003607591b702fa4c840a3817906460c7c0ba83d100b62964143859302e21f1c1188b3f230e083c337800d0aa20a943fa8e811dce3b0c01d809c87a30a1c2e181610fea39746ff80c90e4d0dc61898f5e85b712fc5a9429fa38a3fe41858276845b0e941f44221877e103a0e5c72b081d068e1fb8f6281d73c942fb80ea81ff276c34640eb829a2d040b7816d01fe42d407540ffa3be061c19a80e50266088c5b7810281d705345a086ab16ce2d4c2508b5b061a0ccc18f818301d6188c0d185330a8207842e0816f23be02642cc80ff1091068e5a086ab16ce03ac3118b5303060c7c199830d029a05bc8ef809909422d6c8bb8661092618f42b39135230e03fe2b3885f01fe0a7c1d888ef16ee1ff43fc876b0ee61ea435d89910346288c9bd8b6a83470ec42b3840507a103ae5a086ab16ce08b48bb8525085210ac5a9848b03060c7c199830d029a05bc8ef816d09422d6c42f8673014202940198195041e03ac29c853b0102040411085a10a22068c55d8b7083470dc45a984a105b61a4c8d987fb0ff21df435d81cb100a2dec85681a307fe2622110c57d044215fc16d8b5f16e22c6473982a71c4d0b6e16d8f630ffa1fe43d4918b1f2e27f452182fb13090b6e5bf8fc10f422742075c6730b82473c11080ea853f201458c8b4a845b0534249857b0762159c5a08b5303061aac199830d02de477c5b384a116b6217c33980ff045a069c15f829f152e193416d429f8c7a0a7a54bcb83152e2aee58c8804952f46cc5bb87fd0ff21eac35d916f1576149c54b499191e22e1c4c88adb0616281a4c8c99113161f6c4cc4b87950a29843ed8a9e81d72dbc07546538c2e189a326c64d0ca52e16312918c85b70b6c70046538ca6080c89d4b8396e223c45bb87fb0ff21df435d8b7b215a185c7b9898896ff1fec3fc877d0d7645bc5bdca61153e419c55f4b41968205347cf4b7193562b04565896b16e228e20ddc551020206ea5a0cb67081d02b605e80ac8b372d047768e81013a00d42cd825a813b04c404e4b7791de1a4a006ce5f1d063934688800d1b152d9e5b386b10d552d9e3588b6696df0adc8c28611112e124a5b5ca4d14ba463c52140ffa15203fa5b3ca590cc52aee52e90eb15752d9675b8eb1098e377a54bca7b14ae0ffc53d8a97231e2aea4c4c9890616280a5b0c5a526a2121a174c66d05d12d7e4cd89a3132a28144c742a3880a2b3a02dc2a300b635525aece9d1bae130c7514b5b9d3a375c2638e9696a72d6c5a984c3098a3b5a5adcdf91bfe13046f94b59881a102c0404b57841e00ca5a9cedb098e3b9a5a8ce031dd6130c7774775817a1dd20d1cb511b5234240d18d8696a304bc2638da50eea34125a7c46d1a1515162a48793090d150e2a18544969b25b48048a3a8e4f352c72e8e811bfe143439389048c8f191c8414b4b94c60ffc5434a6983c60d440538a68968b3b5477985071ca12d0606480c319512cfe59f8dc3018a326259fc0c90186329a59dc3ab25152ce60f183950712312a0ddc1bb01012cde7b8927c96633b447788e4e965f15243c9932e903f207c1714b2d8cd2) (q (ReplayFast.packedGroup 6 0x8d6154823511b51446164812122210eb61d689b68a171cc42278228877b131c73e4211898a130c738414f829e052c8af41539972327c2618cb4829f3f1c053859f029e084488c86c7134a4d64142815300660d6c1f2850b0bfa3cec1de450b86b6167c0e583e4829f0a840a7907281f703ec65f84311a1513d607082cb020d13ae11f852889bf33bc1648cca88a307f422844dd80a2414226dc0bd01960fe226cc119012a1f82258c423112e3e4204ec46d0139123609d88c286c33c94526848d130e3c9c4ff8af1149e0d8426c8a4b0b063b642f487ef0fce250c3d48f01147a12b41388fe10a4a12c226ccf2713fe2bc45278d1506c112c68a28a48891b12345788a4e892b1a9c19b448d949a4ac432185f713fe292c4a18361062608242d28a2305220c7c19a87ef1fca09ac38f92b486c30d844e04309a23a0c2479c436186c23c9452643618622185c857855514960c2c2c982870d62261c7b0852f14924424523409d8f261af43c491e50996132404e8fd2852b0a541b04451a30e237a127c019049d112630c830b1db20a3439743df8f6a16ba1ebc21316ad0f0e5128b2914250e063c3822486fb058c0c44361836a0ada1aac31312950d1618993730bd63e0a19fc6230a6616649aa4301904e2912176c5c72189005e00b87f485c7005c27a42d3802e2e12163c01706890aee00b84ea843f005c10f4093802e024a15cc0170c890a5e00b874a849f005c12740f3802e03ca13ac0170c9d03be00b80ee84b3005c32840e9802e03a211dc0170af908a600b861283ff1c847b141ef867e0dd20f6c5e326b500ae015803107861faa0f1cf8d04b1071e0e3850a83a317fc28841c1896215b20adc5b30b4104c6308887a82530364169411381760ae207fc5bd03a103de7c28fd10bc60ed42f6933108fd034630d888a8143184414b409f8c361db2048c4af0891023e0f888e0811b18d41be405d80ce01b420b4017813e0284815801700ce023c050860f00ba0adc111809f2056196400b80530262015459c804500a2013c0ff822880bb028404f902b0cb2005c029813100aa0144404920300ba2ce4098880916fa207c5b9405d80aa2ce40f1803b008a014402e8fd8802f027c81586590142078c01d83510c1e005c09b80d101ee0adc1118201106e47fc0b78091173a31bc5fe8b17011a123409681f90a5903de04f902b014203dc050902b01a2005c04f92030cb2078c1a891ff00763d6c02e8b9d16aa0b1c92040d1813e005c09b902b0cb2028423581e300760d44301860d0c1e136c2fd816302ce04a415b88030402214c41b859d10ba03448ff82e30e4e225424f82ed10ea125402e880906c2128435886a704f2044c47780ff0ffe1af42658fd9026304c40fc81ed178d04c660081eb17b104a600b8167242903de06c808f8bae21b200bc3010142027c815808f015e0f7c00b8168811f02841aa8b1f0c1e027c815865903c60d4430185750ac6136c26f91ff01ee05b40b8808f24362f040948bd500ba176207bc1e306a215cc2b1813107ca02841aa8b1f0c1e0aec81586a70146126407b883f01b604540898967097e2e8459a823b146104c6792809f205619640f1835123fe02841aa8b1f0c06183430784df09ba17ec24f815b092a114443a86b10c1e0aec0f1803b0d3e04c45fb8bbd047607c447e40f78146059407b40a1838229a405041c1814215d42b181c107be08c20e0c0a1014e0b8a050c33b0382028404f833b0cb207bc1528871173a2fa45fe8ac712fe09d4096872483df0e0404f833b0cb2078c1a891ff10e2028401d85fb03de3d6c5ce924116a90e06050833502da05f448241c18d62103a050cf250aea158c050816704610286307809f218a180c30684d909be13742fd849f1dc607046a08867014201fc0ad80f708aa1252180c01702d90bb67ad85c702fe451a0ffc23b10120c02098c60f05762b6204fc881026222cc54b809e826322148f5409f916647ac09888810bf6180c32f81e30076183c385809f104a176c1eb807b03ca07fc1018abb056e3d6c08182ed10be036c1c0879b0d921bc41808b3d0e0a2e62180c67103c5027e44085250bf6180c32f8add0ba60c041d18adb10ea276c0f183510ae6158c1f2892b0262167445881a713222e645ca8b8f018e0f2c909833f1e161b4c04f874f273a11b42cd924a9323276c098823b1ea2296243ac99110ba21d256ec5750ac608c456dc1670e1722042fd86030cbe1c2c1eb81688e17220430790c523ce2c7c385823b166628cc5b64ad9972a475c34f4ad780da019c2084abb84762de40628ad6952f3c9462d83c102ca0b8a52cc1e3240a484c5b449db95da2b5a438c23b172a03345bc479b8f36078a098c13110e22e624c8c04d008e2c42495c1e307220e4c627490598d631542628b9c91672204442cb272296209229dc92b0a7640421ebc3df07ad04c6098812f16f9217e0258049168521261cd905a903f2dd459e805d03c600ec8f786c50e2e3f3c0f3480990122df40918b3c901304840968b46900b048c0968d588feb1894303829122cd1f1e6e382c91b691ede1cf87a187be47623cdc389072631123ccc64b05c91d1e0f881f91c650f4657f83d1193d1cae28a8ee4825304a409688b2825337340948d228da3184423241f3873207ca326cdd50da21932248cde10982) (ReplayFast.packedGroup 6 0x1a0c20b402595ae007a004c009004a00a446e80ad1222038c00480fb003e019c036853d082d03ee02a805322a22cc447f4009844e002442280ad1222007c1fe806700da106448583d90b0645bc3f780fb0f52438c1058525271a23fa004c0ad1222007c1fe806700da186407d820b11fe089c20c890b07b24d6c2c185a30fde1ea42e485250011089e05680fb0052007c113849f07b20022113c53d01f5082e02a805300ba14c49af405d80ba007a07dc02911ba02b448880e391da42b43f38fc320da22d2056c01f00ce01b42dc4029803e019c036841109324d4c012c8c9004316ec7f6401f81f602b4010801f00460094014869c815b02b4014c029067209cc57883970942013c08f805504ba37c4204812103261bf436b86eb04160df418f832301c60b2411340e38242064c37e86eb0e2a1b840838863108e204431880e30819082e1658267247102b60148af1072e1284027811f00a222d42d2825d10d60eec9ab813b015a297c42640ad86221f746bc8de30416048405643bb84ba21ac027811f00a6014418f8323109a20642be8af707ce1dd21cbc06700aa007c0278051077622d412e886b085a1eb418f8323027616d21c2c8b5070a097c40c43858626097443542c386260b0a19cc04f023e0154028838481f703ec0148338870b157c6bf437d9d6a0fb475642c384ba21fa07dc02900aa013c07d84a107764a8445a84a70956180a07dc68301f622d4191802904e6015429b831f1e8509ce027811f00aa014c72183ed1c91089e73c83ed1cdd03ee186802900aa014c027853701f60eec76a8e5104e6229428387fd168a1eac29e88a1044e114c4574227a0ea3db444140fb80aa14dc345830d0052089c83a82730ff203ec25c837d05861a2c07d84b900aa14dc18682730ff21aec7d0806900ce01ac03690ad265e177c465437d913e1fdc45740fb897e126407d42278d16089c8d582c2844f00a4345867706fa0c3402a8537004a01b41af84f9044d0df6027811f00aa009403684bf02fa10f424f835f1b563b4476f83971d8909ce7f08fc11149089e25084b904e6089c45288bd111a28144714273916a232444c8a0511d9089e7f091090ffe221c450869b117103ee034806700da16441df939707c617f430284790a861982014c6a7005209cc358822706fa03ec25c88b5045e232207dc37d005209cc3588677094203ec45a437d84e61ac4014822709420df428c8f63061a05349ab437d84ba128428c85a50b06013c0288f630d1a0c34319818702761b0442784ff06f9089e0128023003e008434e86a71216128402a8053044e23c41c2863d0a4220a4299865911ce18542c38fa511a6151c1f788bf10ae18c418a90e6844f0094011801f00421a7448584a11fc21fec3fc87851f42089c25c932f11a5089e485862f004a008c00f80210d3a128411388be890f21bc4278ecd1039097e029804f04bd0fbe0a685da86fb2374437831310390b9602a80510c0e1b42139cf2505ca1a9c48180291222014c457840306fa12fc46c863f082a2af4319846b10b609cc3088fe486fb244425c8acf118d0b9601486af0d4a0b0e48880550a6e23e431784a10586231c457841509722362161cfe10ff61e142368225115d03ee07d890a84bb0c6c0a5935681f7244412e88dc805300a4193842c80533c942fd80fb005212bc21e806900aa013c036837c80533c9407d80290bf60b0c46484a509ba11ac30b882f16561a5c47683510b950b0e79280fb005217ec16180550fe622fc29b909b0c5e22f2161c0fb1e4a17ec01484b300aa014c02884dd1f46196431f91512596106c3088f0705ca18cc3178850805317ec48882c320da1054463863f0f2618cc96585490052216a161c91109660ee402780511f1e10843fc8fa1090e04ec0c440fb9e4a03ec25b88d881f73c942fd806900aa013c036861707de03ec46e84ad058622dc1bec479169d0b0e02a805300a2137431f8659259645442f1841b0c2223443cc85670bd6213c72082c31cd903ee012806d09320d7c2f080fb095a12a446440fb80da01a423c8055009e01441be80fa8bf722bc45a85fb08a7013c028845311363dbc9c3889e88a7015429b85e1114a114c44f45fb915e22d445586170bf6177425386039136178444f45fb8b4a185c51185dd0fce189c44d8f010c5a18cc34992cb109a00a618680288bd7014c027850719da0fb472345e380aa013c7698d1307da3b821c2c63d0709176e18f93568bb3162c9c7916e8baf169c7cc4523894a3f9a004c59700110fbe1f785228ba705bc9b081708b9f3fa433e45c18b3e08ec10985c08803187c96b42438b4e0ecc20083f883af162c2d88667095a41543f787e70ed61dcc7808a7f209e3f0434681d7048617ac9a445a18b9e15822cec4f10451166e20f83b52109010685a9163074a029c8a591c902a201022bec28f0c6610322bac7910ffa1f7a2b9c63f0d6206f42ef865b08ee2d62051c52508d624e204bc0a3012d15b627988eb05c5047e67b805300a2332c26f856d0ae615d408f8cc28aeb15cc2b6805300a2137c67781eb1996048c2ba816119c6333c50d8a2a8ae715cc674857504460cea2bacce30ada014c02884df19962bfc3704573854e33e22b6c0551a06014466584431a1a01b4034912e823f410c08f4563809641c2296c37f02d1))) (q (ReplayFast.packedGroup 6 0x2a1a00dc587051a0c2c270892d0cf61f9c789801b02761fb4396877d0fde1ea404480a7083e031c0b480f9055e0ac4406809e80374b8400d40c7a19a022204fc581034e0aac115843904d64b1a044cf271e4a027c0448a3b0526027c165841f1e4a022451d812b090a04ec1ab861d087203443b4876b0eb61fbc06390ea82570d5c30e87910f1e1e4c3d5877d0fe243ac21c80c7855a43f204fc0891e4e282a044c1590596187404f84e3027a1f9c0448f2522e62992044c13d0fce1dec3b38159013e139416581ab09c600e4146861d076a0e5c20f90ff104604ac21983cd018e0ab41cd813f0d86401c902809b01121e5209fcf25121d04f61658159013e077c1da8fc309ca06a42718039051a1874268866b083e3c5424286cb027a04fc7928191088a10fc1a0802908661dfc3be876b0fda43fc1cb80c7240a243c98541919e4a0b2c0ac809f03be3f0c242813f027a0a3430e84d10cd6107c3658f15076a13940d484e300720644014843307321dfc3be876b0fda43fc1cb80c7240a243c369874f0d6e0d041f5850506ed06461658159051a027c27184e503be3f0c78a861d09a219ac20f86cb1e4a18b425083b509c211ec23584c1079a1da43b5877d0fde208c1cb80f9055a2a8c41d849f1a71027e0c88209013e17dc4a3409f8322153c04f419183220b2c3d290eb05f90e5e18590fc85fb0c04185868083230b2c0c88f13051a187423d8f2514ca161c185867b05fa1fb409d872d056203e424f816c8323162404f415982b206442c082cb0c3a0e5c3f38f250cf229921cbc15903bf077c1c2c3b91489077e7e181df1e0506460ac819114c50c067928a6483230b2c0ef8f2514ca0c04185819114150c062c3830083bf12945224159883e0b2c30e83b508fa056426081de8257107c1ab8823025610ca165c517131d09ce201862f095a21ca0a2c3ff0fb62a6c264406f80de24ec1de89331e4a24f40a287e7215a41f449b8273125d05160a283bd126618fc1c282cb12690e167e183bb127e4cbc4984145872e0eec49f89150c3e01bc49d83bd126624c48c984ad028a24bc9a98935083e20bc50889372536247a0a2c06f127617641a8835709f224da037c3bd126618fc1dd893f07ae24d41f78915028a4d4c0a6893d125e3e4449886a3070a15bc25687ef0c5e01ba1f7c3d7126a0ef449983e38c7e0b2a1ebc397077624fc2c18fa512610ef61dd893f1e4a24f41de893b1ede24d40a683d720fa3e7c49743d7895618c43f687e70f0a3c040ae8fe106d22b7a1dec3bb127e12ac792893d0c62194a1ddc931077a24d483687930fe21a0c1dd893a877b24c425d92a112764e4c4998f25045e24f21ddca23072f3c9449e43858c2e4784313437186e20ae21bec5f924ed03ce30d905d086503a607480f302d10cfe7ae854880df01bc17343399e8a208411940238046372c6e484c11b9d0bfe074810285cb18f419f42cb829a099a161c135038d0ae62d990a684fb09ac9bf400980121702020c009008109ce0048572829f00240a74267801212c212fc00907ad00ae004802a84bb002427d4241801214e2113c0090e4d0036004800c82630024098421180122192050c0090141071e0048836807f002401f41518012225a08fc009112103ee00482b881c700240a840ad8012223a046c0090f5d0206004887c80db0024434406b80122162034c00910a9019e0048e9e80bb00242134055801209f2029c00910950146004884280670024019404f80120202012c0250f9a1f1a012c6d51aa5008e10883bd1ce900860108eb9098e3aca010c4c31d5d007e83184050f1500260118009004203ec02780510012008400f80e307fa23440128fe080a3002402780211e4a007c07180230d16014447c84bf115e10b4186808c80a3013c7b78008809f0084792801f01c6008c004868b009e014445e88c7116e3f843c6813b270101162c08a348043008c033801f00da104424c84170d620084792801f01c6008c00483fd00ce01540298045009e01440368807117a231c2d5862f082e104444d86b1093212b408f86171fc2427c10584cd1c9e363476887fd08e611c405e85070f661b840e38fd8804b1ffc35e8f108047008c2f0805d004a0154028802308c211ac004801f07fa236425380e30c0223e202ec0230bc2008c004804f00a209740c78189085a04ec1868323090e129c3504025803e019c03682268047007c033806d082e02b4012802302761284004868b00d205340be8241070a052c44f886b00ba01aa120c009004600940568069027612840be825f0296099c12083110626297c408424180a6090440982e5062a119c423426780123f043fc8fa10e8a01ac7ca886e80d7097c004806b05fe081c354406b80a60a242f7846721a2121a034c13b09420024457814d02fa052c46c825f10fe0ee441682c30bea1512011c009003e019c027805100da061c25c830d06460c7c20b80ad004622bc59788d88047007c033806d082e0154011864704ba12e4004806900d6099c319827310de23448848907119614bc41c42738faa0022133c84d109e2144317909a815b1abc05642278c423f6c855841884172ab434640fb8956129c45b40e380ce015403680e280bb3dc440087490f26120a004c0090d620172071c537082d00a62c4859a8013007c033806d0012) (q (ReplayFast.packedGroup 6 0x37c3598b08807b00f45c080b9159a130c60a8c23026a09d408d403d800a2c945c08001180e02e426a84d309a210f408a803d183213142618c0f182a308c8de8c0b009a0e240f7875f0eba1d541ac83c7015e19645ee8c1f03ee22b201ec005164a0004603845502b100165c08001180e02e426985c7087a001460c84550302060c0bb845d182a2c2c6018b6318160e4c05e808b03de1d3c36d921d114e48e411b8bdd179211447ad40058172171c21e80e517020004603803b03222b3426984c50986303c60a8c23182e46f4398844f18163d6c32c8167009a0e240f78bf105c62b8c3ae81ab0cea030c35c4001800a305400081a8800b000460780b9170200f45b18005164a171c22a8076807b0004607806717ba02e426a817701da05d40dc8173183246f4601843d1616302c11f92710dbe00f2002c03717020e9c09a806717ba000460780cd0322012c002808b010e2c2c571843503ca3f641c583291815012e5c08001181e012c585818100ef131460c404b8002303c0338bdd032213142758c190306300a000cb810002305409a80b9159a012c094811a8097012c0338bdd0192000460a80b909a611646118c1707b219642df8655183e0b5c846825b0525012e0008c1508ae1a22000c3a500ee000401b8035164a2b8c09980d7009d00060008c1f0736019c5ee81f71702067c02540019702019c5ee80b9159a02ac0008bc900f6302c078819f03bf07d45f840f1959a134c01b803904b603c45928bb10a2600c42b69296833f013406480b90322135426986c90d721c0c3ae8375087a171c2868b2481e300e401a8bb1067a2b8a03dc34322ae0f6c03d400183d20002055c0f1170101ee9308515033e4a3411d407780ce2f745c0807700f607940558c1f075a2f2400080f1871a012e60583432256012a055c0c903222fc40788761246d0006064819100022c2c0c0804b89863062000c04b09ae134c11e81cd0e1e1c4c35c86db000202aa094c2751845019e0338c1718460f6409441ab826a0b0c03581e50402307c0d58bb080cf2e046078067098e3052077d08b1815019e5c08bf1181e02e45668135074e077c60f820512ca019c58580d515c609ec077811a84f7135421e845508ae306460584f70dbe49c20efc135019602e40c884d709aa07e41cc81df17620804027848f01aa2c2c5718047006a13b404282930d66036c08d41df83f202e401c82930372171c5b18b250c6e06c20d5c03909a613440d582930fa61d8a0acc431182902e60ac8c1503be2c9405c8431180d02e65f880b9179207ac16084d709a6073c388870703be2c940d88bb104ee056460a87190f7603c460f83a909e64a5c01883628363135c26882ab0361077e0ac8c1517e20b0426b84d301722f240f581cf0e321eec0788c1f159a077c6038f5b03c743c4320856c83bf0b0426b84d301722f240e7870f0096056460a819100760e4c35c8c1702ce2e040618ae281e3134c26881f9073614aa05ccbf102b23054160819109a6134405c8c1f03f20e6c29587bb0e820bca05ccbf105ba0b541608acd09ae13440ef80f105ba0b5456685fd03c60abc05c8bdd03be2fc40ac8c1505820644026838d055a303c066827b180e0d1c89e90f117623d6c01c8b250556470a156c159182a0e3402681911702032413d8c07259a0f1c1ee8f0b15c5078e05c8bdd03be2fc40ac8c150582064426a84d3087a116c605804d071a0dd43b1875d0e7e3cfc1528f5b164a22b45c040b98232077c5f882dd05aa0b0456684d709a202e4078c22905a613c47ad8bb1164a0aac0f181b081730b7416a8acd0bfa03c405c82ad055f302c1d1834a817302e460780cb170102e605c810f07590ab60ac8c15071a01340ef8bf103222b3426b84d104f6301c16390f117623d6c01c8b250d860aac2bb427b82b2305402682c10322488439e843105e2218459241df97e22b340ef81f103ea03c45d88bdd0332095408c8239843e02341a641a9981e131c5c04159959a04d40d4815904722f245f8827703be07e40f881f50bfa03c460f8bb117ba0ebc4db82bf03320b1c13d84ef0e123eb211cc15903d62fc20acc1a9164a00dc09a82c10322135c26982391792012c0e7870f170204640ac8b0b017a450435c415982322e0409a8181183213140ac423984722e02149c457181601340c881ab071e49a211cc13503da2fc4160881483db032c0648c0f17ba07f40e341df959a07ac0fc81f11792307c5d882d505ba16720d5c4d509a610f422b8c0b071e0dd20d4c1ab03522e020d5cbf1026a2b340f281eb03f207c45e48c1f17620b747ad83af05c6013c2278f1883533d6c5f881350582064456684d709a60a940d4870f039e2f2416e82d3089e0bbc39d87010326032c0acc15908f106a61528bf105820c5c0c8cb81025a2fc20acc3ab181d053e2d884ad07f104fe2d29394827b1fbc3fe81ed1fa104ae0448790818f12e48ce40898766169c2c2876b0ee61ea43de83d3209e08e42eb401b8c863c9400d8089029e031c51d40d18cd60caa063c01b0112053c20f90ad0fce3f0c2918a16813f1b34543401b81123c94268801b15961604866896d013e20ac544409f9e4a1e449c4401b8112006c866891d013e1fbc856409f8b0e134441589948037161c04484e1125a1344185867b0fde006c866896b1056) (ReplayFast.packedGroup 6 0xe61d5813500723992023c0c3008e32b201cc1f9009a01846ed806515de1d9472b837701b215942838e3c806f309401b8039009634ea038cddb025a3992030c06100c7376c02b8ea7098a130c74d8ea1075604d423c406180c6376c02b8ea7023213142618e9b1d4a3a841d587a100c2246467c40638266376c02b8ea7098a130c74d8ea106fe0eac066803f0675018602b8ea707e64594749405783060cda025ce1b05c63d6a00ac39307360e3400a8e8f1d523a4c1ec8079250206ec2c6840e808f032405e8e5713ea33e200ec0f91cca04b482080471d12007437586fd11e63d3c0648cad0446395a023c237025a011c71e82c903d6453438088f3017a05e467c404784a20cea01ec1991ea60cea00ac38d07263a4c1a18e8e800b012426b84d50282022c00a400180022d240028b2501ba012c60a806300ae1bb426a84d700022d240028b2501ba01dc02486b5007a301c02383a515a62b8c0428c1716160f64945404b800a011c0308b0b009600f4603839d1675018626a84d700022d240028b2501ba01dc024804b15c6021435a86ed0db21acc0308c0b032201c43e7920f0b5e0dac1608237048a07145e49187176207c45f8407180022d240028b2501ba01dc024804b15c6021405d80ae80c300f46038061008d012e01e8c0715a6011a002c03d180e011c1d284d709a201c4055800515c60f7406b8087119e0d9c5d8802f257e435c0d7912900f5001601e8c0700e204dc02383a500022d240c884d1016e012c5ee80d900d6071c2b28201000a2fc460f8bc917621c4438b838f05921c1c3798c0b244a1a24152843d0206036c085404b816e00f460380470096307c1c78c0b00c3487c60b404b815601c409b803d180e011c1d284d709a2018436e804b009e01ec101871117621c1c0d74061816e01840008b49170202e437e88f2809701c405580470096302c0698b0b007a301c09b83a5159a491c2d783f3046e08fc11e8c1918062f2445480cd0cb2113412c865705a2068205cc047007a301c1d280ab00e21c5c03d80d31616021403b80011692012456684d709aa1b5c35985af01b608dc11e92bf1792078c56840b7815601c403b803d180e011c0008b490092064426a84d3016e1d74387800517ba031436287970172307c0258c0b06ea10f445440b98156134c268852a800b01c409b803d180e011c1d280011692134c06c81c70aca080400240b7815601dc0008b490092064435c80c3170102ae0388137008e07940e381df17b901c6023803d180e00045a48c1500c6305c90f8c0b071a01c43b28b810dea28ac067408781ae0e9409b8833009d011e0238077806e00d40558b24808f303c5c08077008e05ec0434047810e303c0008b491616011c59280dd016e02145718165182d021e5b180df010e2b8c06086f9170200045a48c0f019600f460381a90aae17942f88c1707c2059c9298b25181602e421984470ef63f0c789847f02862fc43e0855881bf00045a480e10092135c26a86b501831bfc5c080011692303c06588f2817313542698306816f030401e8c0700022d24024819109ae135435a80af0dda0fb4084851b181502be26b84d520c9018e01e8c070002018c5a4407189aa134c221837480c710f422180ee807b1354268803d00c630541c9843106b22c9405c8063182a305c2188b2500022d24269816316c6038403380711815019e915915500cd01c601e8063182a10c459284d509a20e4c1ac83c7182e00045a4816316c6038401d804909ae22241cf87b716161044571808b01b21acc5ee86cf1081018e5c08bf1182e037c5718063078e06440a34063818602dc6078063164a00ec057838918162224585835300e1037e05b8c0f07561e82057c001169201240c88aef015e2f7205bc03b00022d24024819109a613445f88b810196308c32c8c1f03f203d2031cbf117021354268803d00c6307c1ca8359078e00ec06f8bdd016e303c057c0af1845033631f847880c704dc01d8063019a303c0358bdd17e22e0406fc1f500022d240649240819f058c5b140cd89a2135401e8063016e0d6205ccc0f016f0f2c055cae302ce305a031c06307220e246078c0b0097012c58580d30ba2308a025c13700d62f741d780011692012c4db8bf107ee2f22025c4d709a6035c571804b179208f41ef81cc8097035c57180011692064428a925f06e600c421e92610e560b0411b8b0f021900f63ac87530eaa1c5c36b86ff170200f41c3806300c20e4c1c88395071230546078c1f1816012c5ee850d164a01ec06980d716162b8c2d78237047a2f24041d25f00621caa03dc0011692135c2698137136e2fc49368bc8809700f41ca8c1f0722472c607403d97021d4c3758001169200f460a807b164a04dc04181ed00962f245b1851117e1020e5c087550dfe00044798b4880f72e043aa86ff0a1a2e043ac870d00be03240618bdd15c62fc40d88223176100f601e84311649019e2218b0c8097030c0b08ae2807b00ec3a9874d170200f45b1804782c6305a01ec6eb00022d24024819109ae135451580e1088210f422181070d66306460582c10106022c0438b0b15c6033c05b8185180613d45e482531e7a2f7460f80c903ee0192002cbc917e2079c5d840018002301c01d84d709aa2e040028b25007a30640c0817716162d8c02380bd0116)))) (q (q (ReplayFast.packedGroup 6 0xc0c01f8e7881ab374465580c30dfe401c902809b1b3e02140bc8cf681230ccc6e880d514ce39e4742846b01960c0c0b281850306367c67b80911add035606a8287019f21b406a8333019e198a183cfd923be0772182ca25142620bc51643039d0e13146e841258c960492169c4fd129d07fe202840303210746088818a838f19a431890790b1d03c625680f080cb07441d7806482432b942e940c19446262a05bc1ff14450246090871511e6024437e40078b0e185487881a704ee03e440582910c8234548b7939d0fda1f9c292877d1e024c2487b846b086e106c2f6841f05a619cc0608f831fa20c342509117000e02dc0e392e885fb0a447f2405789a2015a179c7092116425a043c617010e10da150c5e521950986201826081474dac0518f96853b0c9482a4299894e12ac11d418f8232192c0c783fb08d1087610483130b661a3a0b3c3570e860f3c0d3931e811302243cf410b8c46042a017c167140e00bc68a89ae82cf059c5788a0b043a0a0621d8360843b27f40b3861715e2282c9ad87f10d7a1f9c7e1802f135e4cbc500933908d64daa10dc287092d00be5788a0b0c66059c4fe802f1406086c50384f9050e177c24b8ad30b4100be0b38587005e0b9c4fe8af1141612b41f8402f805e087450382810b261ac47b0421d95e2282c0b389fd0c66086e30b84ad0c4d00be5788a0b02ce01bc18a802f140e045e28c91b0805f2bc4505806f062a27f42d886330582059c2db8f810ff21aec85692c31405005e2e390c5002e04d497f4027805e009c08b829c842f086c10b8305060615c410e82a1053221da178c37b15cd01e6454807885db04dc0e3413f9e4a04fa031cf2500c50b8e7928b1a85bb3c9458e42d79e4a3cda16acf2523650b2e7928664858f3c9482642bf9e4a403a158cf2511ad0abe79288d4855b3c9456142ab9e4a27ca149cf25137509ee79289e684eb3c944ef42699e4a257a133cf2512b1096e79288c484b33c9446042579e4a2852129cf2514dd09467928992848b3c9450f423f9e4a289a11dcf25152108de7928aae845b3c944d442059e4a274a101cf2513f507ee7928a8083eb3c944a841ef9e4a25b20f6cf25154507a67928a3a83cf3c9456441e59e4a2a7a0f1cf2513ed077e7928abe83ab3c9454241cd9e4a25a20e2cf25151106ee7928aca83733c9451b41b19e4a29da0d7cf25156d06ae7928ab283533c9456241a19e4a25e20cfcf25135906467928a4283033c94530417b9e4a25120bbcf2514a505ce79289c682db3c944c641679e4a28220accf2514b905267928892828f3c9455441439e4a29ea0a0cf2514ad04ce33984290ead04a614d92f08123032c36b86eb0dee49ac8878269028218e40484127953a256c0e489e08237278425189e8803f11b4251801e8217122c7d641098f061e147d087fb0f86154c3744107840244e207ac3811eed015e20e861b00ad03c620181a2813b163c3ff84210c621694253861f14220272077c3150d2903b62938f6d23020112072c6691e02430436540b5a6ca465c0ea8878812f052405a809681bf0a44324831d25bd00ce019805d069d036e31f826681b3192c14b40d7826e014a069cfb50359033e2ea917e819b142c2e340c5824e1afc90740c1a3fa2a3a00bc01705d902ee06289ef018202ec4f840c181821a0c4f640c5818246ac4f640c1818227c435380c113e20c9c99189cd1fe2276420189eb018a12ec4f1846d0b590316060890113e1030679289ef017703044da89cd0176278c7d387f313864d644f640bb939a03044da8617018a02ec4e140c5895a41548c487e713b23c047e0830d0101030606289c30c2e0302062c0bb13c6129c3fb87f90572433449340c183ae273205dc14d077e1bec24c93532162273425089d90836197430b85b10c6211b44f680870866082c2c892dc81730ff428084c50982348205bc1fb056d02be3178686815710743ed836f08da1dc2045c7ed0ff64272043c77b0efa3c043f6909c80eb170c03a407b956a006c560407982c60032010c3fd0042124202ac055066901de11e880f2036095a038c311051e18cc184406b81ba1f12032c5ff07a9018e29d8b4c80c31e048754037814e00da02bc66d085500263048008802f182c00b404d8cd60cba025c4b30cdd011e26f8cf6807b15fc15f4039844e24e201bc59f00a208b4850401d814e08ac356931b074a014a00ac01d20b20074750803707fa007475080151a764c942188ad31d4a0f644d08f2d078205a201bcea70986376a00ec0371b4200e474d8ddb0196007201bcddb00723a6c06580371ae61c5401b8d731bb6005469d8e9b019639943e08e8905820b2471e8a33007a410201cc015075600e402387a102d1011e01c801502d900e66ed8047003b399401b8d73002a34ec06e8a3111e6410400e86fd0dd6483c16082c9230e38f200acddb00723a940b38cad1d42416400a80c3006a00dc6b98121009239943318aef2396395a01ccea51bb6011c09b80371ae60484024803908f222a41c383af1d1e3aa401d93471cc900e66ed80371ae6058c6d0843d14561bb40b39007240e32b201bc0631bb6015c753803709863a8201bc4571d26113c22c843d1bb6015c753803700e2131474d8ea50756011c01c838f07123aa474783d906ce14f42074039826a00e4754806b0675) (q (ReplayFast.packedGroup 6 0x20410b89e511e2107c057404980323bf43f38f010c6601c47d987d5008e18ac34685b11e52284a023ca251faa2572016c02d1e4e28e2016c0471356006430b8667051a01243f6877d005a2a84200902d11e20d444d3807b158205347cf906714c500b600c804713560c2c00080490fce016c0a6917114c62a1c2fb858b0059016e0248b210fcd012600c804713560c2c77e40478032011c85d806d06a2298c2ec8a86808f4ac451c85f712d6011c55091fd13f20c3c147820900322b0415e84d1215a1fbc3f38f131ebe04ec06d809f1569011e20e92b11472006430b86670bee25ac02389f90c720a3c3e88ac10a3e435c27388f0808f006430b8277253a03e456090f7211e42b201fc01921da002201dc41d234500c619d8003066d00b68c1896a805718c4174401980320c9c0dd830d0075006600c8031037600b401581ab007e0b741718119012a07543f281a8807f006401881bb007700ac0d585490f264cbc0ea40318d4e3fba016c02b035600640a58fc903c63f2c95881cd065a08b407781ba805700649c9814d003212e4016842303aa4d4c0c083ff081e369c01592a9037618fc0af8031063e046420540319bea0ec40f1863305ba3acc77f8323000618a472d918700ee391a016c019272606ec25681d480332bc40dd81e5095618c401681c30bee073400c81e3006206e4883826b25d100c600c8fc903c500b600c81e3005a06ec1908494805b0794016801903c60bf411680310bee073400c81e303ca00ec7e481b8807718c433488a3051a10043fd403183ca18c42fb81cd0032078c0d48649063e4d341168fc90372228c3fd80310bfe00d401d82e903bd00ee29a92e3211646fa01ac31f05be043c108403180323f940f140199e4e0062016c4b503a9006657881bb03ca18e425581b906221a443fd8785003206a4236822503a900663fd8785095606e431c82c100ae05744de81de802b140405c8d430986347a008c14d078a0632006c3b50709002e31882748013246c0374003863e0044312800302ea0024111800d0222014c08a820102d205bc159800b058611641d380cd052e0692008c0030012088c0ba8f5b02d100362e381688017000c19990c521b2171a001c0190012088c1438279066600fc4028201002a0c9c01683d100062eac0068c9f19c600d4042809b0da61b9437788db021a34a421e800b1c12004483d850f24aa0d2410f4011875e035a005c04903f22bac4248df705da37f2001c0490446005447986fd0dfe1bac38790070dc6236c018803b00162bec63f80e7008e1b8441a843d0006004402d8ca50332461c16882d9102a07e465d87e904aa08e4114405b887a07ac0e78fd90a060db41c383831961011e16082c9230e3292005c6ff200e1bf4375809b0016021441a82c1230e011a01dcc870f46333a018c5e70e2a4814018402d803200241118279040200fc1998015005a017c01d80c303ba0c7c0c29187194a0b240358c7f05da054a01dc333001200b402f8179003200fc402800d1b320384924402d82f20064004822304f200fc199802d001a327c6cc80e1240a400441a402d805a321c2f3871500633da4652402d91e61bfc80386fd0dd6026c903800b106a0c7c16491871b3900660048223066600fc4028d591906030c0c986ff200e026c90380851a9a05e4665400d85822be457b4009863600fc1998015006200246ac8db102460a9c0f8800d05de1cdc39c86eb0e0e06b40088834801b0b040694009806200b4143828506660c9c01d80e700b643c40b08103257e4b4400c816300fa1aac006914f1e76192c004846480b700ec01f8031066600b40bc827905060c9c0be80cf025a00546ae8ce91c6202f447986fd0e021cec02d8b071c1a0b24370927f05de12d415282d680b7039c46f92bf02c62d4201dc031005a05e401f8333002a033c6ae8ce900b634b2018c175005b0ccc0168283050a0ad415b810100ca013a016c287050a09e4141803f0666005418f808f0122034c09680cf1aba366c02480e105923834126936303c200c4016850301aa0aa41758d2d02064afc3dc807d1c5a0d7c710803b0726019c8638e251e9238aa06ac31f06664d8c0168031050609e40f0824d01c20a1c142803f002a1ee496083651c4200ec06a805f0e8e28cc4798515048234b437e8e25026e1bac9158e2c81ab0384024812d05ea08d439b873b1a5a1bac3808103257e47c48b588fb1c5a11bc1838ce8819f00fc096831f050e0a141998015054e07c417a87390e761c1c38081ad22163d3c0c9819501964d8c72480cf1949034e00a8d591b622bdc09182a703e24d8c0ca80d281230c7c01f833302fe3d6c0488d991b6234a43738197032a48cc6dd4091802a04b407582a703e20bd439c86e30e0e04740d6819526c5023e18f828704f200fc1998015064e0c3413582d7012205fc7ad808f01aa03ae6cd8ce901d634b2048c31f0666005419382d7050e09e401f830d04d604bc06a8d5d1b36024447291df194103561538977034225bc48985a504120352097cd591b3236c409180e103e2492208ec1ad221600449088d2e811f34a46cc808f1b6103560f8812d05de1ce438381b3221642b47db8246812336c46ae8ce9162a366a01fc3331ba20c7c0488cab018603540c9811d025e2c0c1f38e7f0b8e05d422c81830a5a) (ReplayFast.packedGroup 6 0x2042c180550146250202ac08109fa01ec23a847700a901ee00285831272023c2928f971481017e017830b01350126002802b009202dc040404980920d84015802f000a129c256805f148213f451f894101261ec44c2405f800a185c015805901010126015803f800a10ec040402b805600bc0028087120e0c444c2936f0ff21aec0028085215a3bf401f805f00f60124569807c810f00ac05e802f12e2021c25689be810f0014185815b0bee2482015c00500561894023858322de10ec3f787f106c21ea435e80a3137d00ae0028617005e0c448578046800b00ac0028080805705cc0438047005603440bb869502d9021e0618311005d00ae0158047808e00c2015c17301a205b4067863f018e05640c8926503fe12b47df87fd0f52021c01586610a4a14cc16a8f96810f06442568fbf0ffe1af43fd863f0c6619a431181410cfe12b425c883b010e3b02063c0c70c460b540a0852704e60642063c0cf0c7e05cc01586610a4a2b540bd8fe3005e0c442848369018d033e068816d06c2033c0698158819f18f406786230a6600ac33040cf8b1e1fec068816d02e619a40a0841d0ad50016068816d019e05dc06b80d506c218c42c7846d01a61fec0ac87851ed63ef41b4800481ab033c06a40d7895601941b040cf819e3eec061848c819f03440b6809d06c2107c30f847b15ca129c017828d063e159c0ac84fd02f64994015831316c900ae23580d102da19a4067815901ae0d842558631013a163c20e87fb0f0a3dac2258369000a05cc84b856b028100162c787fb02ee107431884ab0c7a187c0a481571dee00bc0bd828d00560dc40e38141000a14cc97287e281af05b430f85a508ee11d406b8177083e129c5088173063e084206bc065032212b40ff846b0b4a05cc319820a819f11ac2d2862f032207fc06740d580ca05da069c62f09a6187c33484ab013a163c20e81770ff2159c3df828d02e6055c01740d18c4a034429280d302e60a447ac846b01aa037c18e8159222e070c0c881ff095a2af407a817701b20d8206ac62501a214947ac846b1f9200bc0bd8313032207fc256897481a7034429286250bee05ec86b81410a4e056431e866108d63ecc3ff86bd26d60642068c0d105aa035c0b980d502e605ec18a80d281af03440a0861b0b4a43c40d381ff09d1035618c802f0622034e078819081a34a74106851f02e605ec56a8158819f12b410540cd901a172205cc4b90222074419180b8819707cc73b83911cd5031651089e1061e256a061c30d1e09030610480d0817b00bc146897c81730f140c4405586460152055c57905b5027e05d82ab01da05ca04dc5f7122d025630b8a23211e43da048c2ff02d5023e0e18f570fb1022e318846d02123f4a043c42f26d500261438008810b170c06040819a2a002203ec5a1001101ee10d800880ef170c11040718b860cc2035c5c30825019e2e181ca80bf177c004405b8b864cd2024c4f90011011e3588008808312a4055400581c2001201fc989028100a630d8028804f192c013402d884a0bc200cc4a90289002657880190c2e00b4004841d08da12ac40d8631010e427c0458f110f0a032c22580dd007e28c414580c4807f022c33380e50fae1f9c150400980b6011c01f80490972057c00c8041005a0194033805f0bee0022033c01920ee25da02fc0190c2e3ecc18a863b0ff2281c17d898a80b701241f1803f809200640168617007e47f4958805b00be279431985f712ba4acc31d87f914a21aec03690ad154d017e00c802d0c2e129c3fb90b71f0e1fe44e288bb219a150202dc0190c2e28944dc841f0c661a1a01fcf27008e0064016861700b60c2c4ce841f094e1fdc7c380af0ff225dc47882b9007d016e0248019005a185c512841f0d0e129c057863311e226e418f8119066a074c1428305044e122a024c047003200b430b804926662a3c20f86870fee02bc31987f911e2277402d899906163f2450e405b9f92037c50e82b912ad012600c802d0c2e01244ee863300b64abc50e8311051e152c20d939706c2075c536405b808e00644cc830b1e522872024c047003201244cc830b02ae2872024c02d00320a44003906b1529011e00c802d0c2e3bf43f38f010092011c4cc805b255e28742aa821d13ba255c06f88f11fc212b4536405b809201ac023c02d00ce016c0238977005a006477e87e71e02016c02389e51176017c9588540808f006477e87e71e0218cc0388fb30faa011a02fc05b005a0c6403b805f13c901de00c863300e21f545124067803200b430b80770aaa019a03bc4b902be0f8c4c040678972057c03380651371019e00c8efd0fde1dcc3f3821d0972108c0a68e8d26a60ec4033894f13a20c8c26c40678032185c25685b103ae063c4e2405b805a006477e87e71e02016c10e8067095a2ca47f0895d09fa23c2033ca75005a006430b841f015e0b4c478405b9f920f0c00c4049805a006477e87e71e26012402d831f00ce01ac7e4833500f601dc39a83c280f74d3c308831f093607f40e181190c8200b4478812508c609fc1134077803213f44ae8b29129d01ae0168019151e2ca45364067805a012402d80191dfa1f9c0328f29143a08742fb895680cb0c7c99e405b803200b477e87e713ba016c4dc821d0bee24a202fc019005a2ca44e8405b805a006430b831b0296))) (q (q (ReplayFast.packedGroup 6 0x4ec38f9327030d00be015831f0936070c9a78611001e046431f8023014213f411b8fe108c61ffc23590368057003c16581b1004e4334014c00f04f6008c1348063005609ac01481a315aa029c2c082370ac24b0c0a3402b801e09ec3198fd10ffa1ea43b9802304d23bd403185a50bae296c2a6858103920fd40a389bd046d00a600782b1055e008c2d2826f04da25d447a839b11ed009e007827b0c660b2c7e887fb0e661ff43d4877303620abc01185a50cd2001493285851f9a00ac121919b231609ac05480bf06d20e3c29281f7004e09a40318ef5047a1ef42f98b9324820b3a013c023001e0c8c2b4929504ca08dc79a8045226a051a011c00f080606c4202801f0009003e2d2841f094e003c2c186171ede31643b787d522de3e943fb80af02760c3406186330fce1c747e18f030aba009c50682e71362046427e818705be008c05481c300920922013c4a7001e160c8b787e71f863c0c1d887ed0efa1fdc3e580f7000a1f54319862d0b4a1dbc1868c590276107c30b80af1f4a3dbc23d83130052009c067894914d606340c580b303b216f4087825c804f18b430b8119004e126c9a7807306fa061c14f8611219a25340e9802f0162089c22f80831eb100be07d8033119a00b2014c5831392248c4e78215012e03fc02e8029022a061c059822708be0de402780fd027100a60568033016a02ec1a885251061003e25385a5005e01341dc84bd080610542ba804b00522af4317877309b60c4c2398471029e0fd40c985290dfa003c582404d805e129c20f804d06220c4c10281f50116094430f809d051a094c2b384fd03f5013620f847b1212230c002813b009a081418f808b04a202741298119269e433401a8335014e167c0398187020e093a045c31f094e3d2c8fe81050116094a026c0290aae15342ae802f009a1a5430d8251007e050a017c02f04ae3f2495880c3040a1a54128402f894e16941dc8403082a15d40148abd0c661dcc18680c308d60a4c1fa802f06d24d3c308819a805f095c20183b908f60914067802f03821dcc09d8ab9029d002e319800a81573d8c3fe87a90b4a068c26685cd09922b3c0fb839b08e6096412d936880c7030c03140698c7e000c40180a70b3e01a457a8169084a02aa01cc6250072005a017c4a708f616943fe813d005d0286165814d1e360b1a03cc09101421a14051403786b613cc12f87b8803b029c0b88295100600dc01f859f014e01441f488e90c4a040400e805305663f142bc822902de18fc03c410d95e225ea066caf10199031657880c480b72bc402d400d95e2003203ccaf100f1042e578812682132bc408d410395e204fa00dcaf1003503d6578857a80c72bc403140f195e22c62077caf1121903b65788aa481d72bc440640e795e22c02072caf1057d038657882ac81bf2bc451040dd95e229c206dcaf112b50366578899a81af2bc44ea40d595e22a0a069caf112a503465788a16819f2bc425f40c795e2278205ecaf11451028e578899e81432bc44b0409b95e22a4a049caf11561024657889e8811f2bc453c408995e2080a043caf103dd021657881ec81032bc40f4407d95e2079a03dcaf1038901de57881ae80eb2bc40cf406f95e228ba036caf1153101ae5788a7c80c32bc44b1405f95e22aaa02acaf11345010e18e8334801309ac2eb800880830d441ab9163000900d657885f70b3219042bf81bd063e00d49748211050a4124087829b0216089c25f939a807f06fc86b81bd056a14fc080804f00a6446a01ec2c700ca0b2a017c23f207a0912014c41f094e0cfa011cf2700dd007e85a9163074a029c24c8673029a4e5c2fe860511d201d403680908033199c3f787e722863f0c17c92b6802b2bc40f4866d003200540f681c524ca12a4002840508da1a646268088802b2bc400a81e90cda06bc0e284a524ca00142028ae520da314c095401595e200642118e8d09720f8c03b92c90046067c7ad80150552193200ccaf10032007c032846b000a10140d78abd0389007e578801908ea11dc31f8005080a00c432a801f033e00a40908ae500d6315c17f821880532bc400f819f0062195432c80190c7e11ac002840502664b4c8df82ad007e0d5c3bf804324ca39a41548e8a803f2bc401886550cb2006431f90d708d6001420282ad0b7e00fc1ab861b01da00a43bf879f0866079c0d784c908364394250815102aa028200ccaf1005e00c432a865903da001420285851e32007c03881af00fe19040f68005003211e44058137026a067c3bc81290c3e495c1a8902d0efe1dac94281c4803319cc03f8641074e00640cf82bb0ef2495c01e829b1fc900661d083a70c8207b4235800504ee43c407c81a700c20ab439481e70032071201fc76b055a4e440e2402f95e200140e2820303da18e40208a0503ce124c156402b87660ed40d84005800a00ac578830080572bc40028047005600bc1b0822f148900be51187e71f8600141f1803e805700140238f27005e263c2c18055000a0c34191802a807f00fc52240559e4e00bc002898f008e3b643f787a90b060cd413585d7148901261358334807f41b452a402ba54e251a002cf2700560124186800505223df401f8360800b00bc0248313000a017c0028617005e0124189830d0056020428e87ef0fe21ecc3d486bd0502046424d837d000a) (ReplayFast.packedGroup 6 0xc07080150b2e0d74311935300ce100c00681bd014e014c01a833902220b14044400d8002001c03d8f27002a4d4c03b83b9094a100c08180e120da1e443b983f506d200d484b400b8002001c79390cd0029002600080071e4e00548668001000e03847938015066a0c347e280a701c615c4107822b00ee107c18f8001000e038401f80751e4e187c040828d037a021c336862301124b0c03e84d301ca0b3417086cb0aa20aa4292877b25b2495a000c00b063e4ba42fb8285050600040928119269e126c113837d005a18440cd925f1eb10006004800b0bee03ac7e492e904d6000400380df01b2037418582608013002c97480010b06001c8fe80dd14463e24004400b800e3c9c00880d10022002c00783e3000e023c20f8a230fde1ecc2fb803f002601ac06980d7005203ac3f38f130fda1df43d486170b06173c3d38019001a04ec0348169066a03e4080826b050a0a0c22884370b9a090401c84c70049004e00380d701a601ac95280d48023002c00783e3007e17dc51187e71f861fbc3d48583000e41b400482710052017c11585610a4a149c8c390d30125003e005803f14461f9c7e18001000e0374008906d000a007c04d400b8bee3c9c0008583000e003c0158013050a08ac40b85f71e4e160c003863f1d1a002c00d80270c4616640db82310af2084c074805d033a08a2009c5f714461f9c7e18f270002160c0038013003e002c83680170046008406340239e4e288c00385830bee004c00f800b0fce3f0c83680170036009c0de835d009e188c3f787b3044e044449c848b02724454292803701f2043485c81a70891005e00380d0802700ac2fb8a230fde1dac79385830cce001c00284050026005c0134013800a10142fb8a230fde1ea438f876b0002160c003859905ca008c1358817066a08c41868207019a14942e281f700260d442ec83cf25120f3408983b70e46092c07a8e8d021500ae2fb8a230fde1ea43b58f270b06001c04c80a7000a10141e7877706a20d5c2928013004d00a62fb80eb14461fbc3b586170b06001c04c80a7000a03c414e83cf14fe14941a88357002601aa010c02101b5009e02a80bb00de1a1403040218d0a036200bc4d106ae059c4c183cf04d615742a983c88023001c0368d8501b9003e06c80df01b6031495340018002003c0088276801f000495885f70c2e160c00086790fe21af43f68295007e0a9421e8007001e11ac03f8f190062076c32c8017004e008400f83fd0992039c084805701d9009e23585830cf21fc435e87ef0f521dac00280710b7e101424e8023099e09ac064883d0b2a098c0c985a90e020a7439d82f50196158c71c402381d64dfa010c77d052a200c010400f8c2e160c00086790fda1df414a8803001e0ff420280050043029c2cf805107ca0d44816400f8c2e160c00086790fde1ea401f800f002303e404a400f8b06001c15a90c5034e4bfc292939d0b9216a403040018c2e160c33c87ed0efa1fbc3d4876b001e199c0038f2701de025481680f906a2000420e804122c605340028169080a02641e987770aae14943eb80130c7202ea000c0070b0617dc0078f27012a03e430b86790fce3f0c0008005014e05a409d91e50015003e2fb86170b0619e43f787ed0f521df4974826b205a0d4400780eb0b99003e974831f07fa1014002801f014e167c01a8489113a08ca000d0550fce3f0c8318f010cce001c02d80a3012200ec1858000801701e405e4007801610ec011800b004200442c1800f132e00fc545916f0c2e001c3f389d71e02466485780c31431008e00580210022160c00786190bba008c0618a190bd2241c4aa89d704f2010a011c00b0c32177401080110b06003c857805913ae2a347e490ed143217a44aa4021803e002c2c185a5000a008418f8023007e000c18684050016160c8b786170fde42bc3b581670175008e186831b063e0c8c00580110b0645bc21d86170fce42bc78989b3124a1cd44b9401180160044186811700220c34191831f0636008c74683b10016160c8b780b70fde1f9c2568f0113620d14491402380220c7c186800b001e272c05b4021a2de009c3f74011802211d423b82108023002c2c1916f0fde1ea42d28029005e004401080490b99004600780110016160c8b78023005500be005858322de008c008800f094202dc015c02b0fde1ea4005858300120cd2015c355141d00a60058583001e00448b787e71e02185c061814b00b24dbc10b8a728047008c86680048047169401180278f5209f419a402380161fbc83e40118bee05341f184b9031606347ad91df02d1002e01385f70052002c25c802300060a140084023804e0534014800b1f2215bc1d885f700ca018c25c801f000a161401188170c520264052935d230e0f4c05c81150ece09740468f01036e46c404f4029804e007c15180048017009c2fb801f000a16147938023048a099c1898029063e002c95987ff0d7a0b1c05540299e4e091401385f704ce0c4c00f8005029a169419a826b26fe1f24780871b23323d8c7bc82750942070c0989116804f00cc017802b0532003c0d88029004d00ce01790cd004d00be18f800f005608ec2c787fd0f52008c2d28035066a051c13585810b9900ae00785a500563f2418f8119269e126c11f8289038600bc134803d04120c4c15c83710ffa)) (q (ReplayFast.packedGroup 3 0x1dec02b879d0f1e11b415284a30902132c264840721ed002e95880058002001c0048085000601d40058077001a3f2408f8089000a18e41458405083a11b4843855b0ea100360008007001601dc00f80148017001c00d80028013001c000800b0102002403b80030b0213442fb80870206030403d400b800e0004004807700064ac400d40098002001c9a98f290029000e0048001000e038479380150b2e188c005800300fa14cc1798f59162642d401a40038002001c0708f27002a0d740058503070601ec042836f0012000c040862300ce12a42018e911d563b2417b80cf029a368a005c001000e3c9c005807b0012) (ReplayFast.packedGroup 2 0x2380070002000c2c08009010a0014401841d0c3611b40058015001a09dc87880f9034e06d400e80a70b3e03cc02890f709320d443be807707ca1e742519376801b0004003800b002a0224006801f00ed0036002800309a2001c000800b0102186c0048085051e107433686390d96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24025 : (runProg 6 (evenMask 217) (s24025,get4 s24025 0) p24025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h48 h64 h78 h79 h86 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z5524,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R Z6526 u92 92),Z2033,Z2033⟩,⟨(R u121 Z2935 121),(R (R Z7484 u46 46) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4420,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),(R Z5745 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2318 u46 46),Z6761,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3183 u46 46),(R (R Z7727 u46 46) u92 92),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z478 78),Z4714,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1495 u94 94),(R Z6044 u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2611,(R Z7018 u46 46),Z2611,Z2611⟩,Z3471⟩,⟨⟨(R u79 Z749 79),Z5336,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R (R Z6309 u80 80) u94 94),Z1815,Z1815⟩,⟨(R u53 Z2754 53),(R Z7279 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4233,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1108 86),Z5558,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2095 57),(R Z6562 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7545 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4532 u103 103),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1280 121),Z5813,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6805 u64 64),Z2401,Z2401⟩,⟨Z3292,(R (R Z7762 u64 64) u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u4 Z551 4),Z5210,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1586 96),Z6118,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2663,(R Z7077 u80 80),Z2663,Z2663⟩,Z3543⟩,⟨⟨(R u65 Z851 65),Z5403,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z6338 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R (R Z7361 u64 64) u94 94),Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4309,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,(R Z5658 u103 103),Z1141,Z1141⟩,⟨Z2196,(R Z6626 u64 64),Z2196,Z2196⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7615,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z341 4),Z4613,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,Z5859,Z1341,Z1341⟩,⟨(R u48 Z2459 48),Z6899,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3341,Z7805,Z3341,Z3341⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5247 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1680,Z6178,Z1680,Z1680⟩,⟨(R u124 Z2707 124),Z7155,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3587⟩,⟨⟨Z914,Z5445,Z914,Z914⟩,⟨(R u117 Z1907 117),(R Z6386 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u103 103),(R Z7429 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4367,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1177,Z5703,Z1177,Z1177⟩,⟨Z2237,Z6668,Z2237,Z2237⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7691 u92 92) u94 94),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),(R Z5986 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2560,(R Z6943 u80 80),Z2560,Z2560⟩,⟨Z3412,Z7840,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z683 78),Z5291,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1761,Z6242,Z1761,Z1761⟩,⟨(R u117 Z2737 117),Z7224,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3645⟩,⟨⟨Z968,Z5480,Z968,Z968⟩,⟨Z1968,Z6462,Z1968,Z1968⟩,⟨Z2911,(R Z7458 u80 80),Z2911,Z2911⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),Z5530,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2053,(R Z6538 u94 94),Z2053,Z2053⟩,⟨(R u121 Z2940 121),(R (R Z7488 u64 64) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4493,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1235,(R Z5752 u103 103),Z1235,Z1235⟩,⟨Z2325,(R Z6779 u80 80),Z2325,Z2325⟩,⟨(R Z3209 u94 94),(R (R Z7740 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z515 u15 15),Z4719,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1499,(R Z6058 u92 92),Z1499,Z1499⟩,⟨Z2634,(R Z7027 u46 46),Z2634,Z2634⟩,Z3491⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5357,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u4 Z1822 4),(R Z6316 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),(R Z7287 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1121 86),Z5565,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2126 121),Z6578,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2979 121),Z7554,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z281,(R Z4539 u103 103),Z281,Z281⟩,⟨Z1300,Z5826,Z1300,Z1300⟩,⟨(R u48 Z2406 48),Z6826,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u96 Z3299 96),(R (R Z7768 u64 64) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u4 Z560 4),Z5218,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u79 Z1591 79),Z6138,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2669,(R (R Z7081 u64 64) u80 80),Z2669,Z2669⟩,Z3550⟩,⟨⟨Z873,Z5413,Z873,Z873⟩,⟨(R u68 Z1860 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z7388 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4322,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,Z5675,Z1152,Z1152⟩,⟨Z2210,Z6644,Z2210,Z2210⟩,⟨(R u121 Z3040 121),(R Z7622 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4620,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,Z5868,Z1349,Z1349⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6914,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3355,Z7820,Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5259 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u65 Z1698 65),(R Z6193 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),Z7164,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3595⟩,⟨⟨Z935,(R Z5455 u103 103),Z935,Z935⟩,⟨Z1928,(R Z6409 u94 94),Z1928,Z1928⟩,⟨(R Z2880 u64 64),(R (R Z7438 u80 80) u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4379 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,(R Z5719 u103 103),Z1181,Z1181⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7706 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5998,Z1393,Z1393⟩,⟨Z2582,(R Z6958 u64 64),Z2582,Z2582⟩,⟨Z3418,(R Z7844 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5308,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1765,Z6270,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R (R Z7244 u46 46) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3674⟩,⟨⟨(R u4 Z976 4),Z5487,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,(R Z6478 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2918 57),(R Z7465 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5537 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6546 u94 94),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2944 121),Z7510,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4499,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),Z5794,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2345,(R Z6785 u80 80),Z2345,Z2345⟩,⟨(R Z3234 u64 64),(R Z7748 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4732,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1566,Z6074,Z1566,Z1566⟩,⟨Z2646,(R Z7032 u46 46),Z2646,Z2646⟩,Z3500⟩,⟨⟨(R u79 Z757 79),(R Z5369 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1831 4),(R Z6324 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2782 117),(R Z7299 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4252,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5577,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u42 Z2151 42),(R Z6598 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3011 57),(R Z7565 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4549 u103 103),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1313,Z5831,Z1313,Z1313⟩,⟨Z2413,(R Z6868 u64 64),Z2413,Z2413⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7783 u46 46),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5224 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u79 Z1599 79),Z6148,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2693,(R Z7122 u92 92),Z2693,Z2693⟩,Z3574⟩,⟨⟨Z888,(R Z5420 u103 103),Z888,Z888⟩,⟨Z1871,(R Z6361 u94 94),Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R (R Z7410 u64 64) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4352,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5683,Z1160,Z1160⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,⟨(R u124 Z3086 124),(R Z7631 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4632,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1378,Z5958,Z1378,Z1378⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6932 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R (R Z7829 u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z632 78),(R Z5266 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R (R Z7191 u80 80) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3621⟩,⟨⟨Z950,(R Z5460 u103 103),Z950,Z950⟩,⟨Z1947,Z6422,Z1947,Z1947⟩,⟨Z2902,(R (R (R Z7443 u64 64) u80 80) u92 92),Z2902,Z2902⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4400,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5724 u103 103),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u48 (R u42 Z2253 42) 48),Z6704,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7718 u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4694,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u60 60),Z6010,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2601,Z6976,Z2601,Z2601⟩,⟨Z3427,(R (R Z7851 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z5315,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z7254 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3683⟩,⟨⟨(R u4 Z984 4),Z5498,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R (R Z6493 u92 92) u94 94),Z1990,Z1990⟩,⟨(R u57 Z2926 57),(R (R Z7473 u64 64) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),Z5551,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2082 u112 112),(R Z6557 u94 94),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2953 57),(R Z7525 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z228,Z4512,Z228,Z228⟩,⟨(R u121 Z1274 121),Z5806,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u78 Z2383 78),(R (R Z6789 u46 46) u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3259,(R Z7756 u94 94),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z538 79),Z5202,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1581 96),Z6094,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2659,(R Z7069 u80 80),Z2659,Z2659⟩,Z3506⟩,⟨⟨(R u65 Z840 65),Z5386,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z6330 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7306 u64 64) u80 80),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4284,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,Z5583,Z1132,Z1132⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6614 u46 46),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z3015 57),(R Z7582 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z334,Z4600,Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),Z5853,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u79 Z2440 79),(R Z6882 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3323,Z7788,Z3323,Z3323⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5230,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6162,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u124 Z2700 124),(R (R Z7133 u46 46) u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3582⟩,⟨⟨Z899,Z5427,Z899,Z899⟩,⟨(R u53 Z1885 53),Z6374,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R Z7420 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4362,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1167,Z5697,Z1167,Z1167⟩,⟨Z2225,Z6661,Z2225,Z2225⟩,⟨(R u124 Z3095 124),(R Z7674 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4644,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1385,(R Z5972 u80 80),Z1385,Z1385⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6939 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7834,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z637 79),Z5283,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1735,Z6224,Z1735,Z1735⟩,⟨(R u53 Z2732 53),(R (R Z7201 u64 64) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3639⟩,⟨⟨Z961,Z5475,Z961,Z961⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,⟨Z2906,(R (R Z7450 u80 80) u94 94),Z2906,Z2906⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4407,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5731 u103 103),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6725,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7722 u64 64) u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨Z1455,Z6022,Z1455,Z1455⟩,⟨Z2607,(R (R Z7000 u64 64) u94 94),Z2607,Z2607⟩,Z3443⟩,⟨⟨(R u79 Z745 79),Z5325,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z6302 u80 80),Z1799,Z1799⟩,⟨(R u117 Z2750 117),(R Z7264 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3696⟩,⟨⟨(R u4 Z990 4),Z5505,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,(R Z6512 u92 92),Z2001,Z2001⟩,⟨(R u121 Z2930 121),(R (R Z7479 u46 46) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),Z5526,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2038 48),(R Z6533 u94 94),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2936 121),(R (R (R Z7485 u46 46) u64 64) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z175,(R Z4472 u103 103),Z175,Z175⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5746 u103 103),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2319 u46 46),(R Z6763 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3205,(R (R Z7728 u46 46) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R Z490 u106 106),Z4716,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u94 94),Z6046,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2613,(R Z7021 u64 64),Z2613,Z2613⟩,Z3472⟩,⟨⟨(R u79 Z750 79),Z5339,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1816 u103 103),(R (R Z6310 u80 80) u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2755 53),Z7280,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1114 86),Z5561,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2121 121),(R (R Z6565 u64 64) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7546,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4533 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1282,Z5816,Z1282,Z1282⟩,⟨(R u48 Z2402 48),(R Z6814 u46 46),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u96 Z3294 96),(R (R Z7763 u46 46) u94 94),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5211 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z6126 u92 92),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2665,(R (R Z7078 u46 46) u80 80),Z2665,Z2665⟩,Z3546⟩,⟨⟨(R u65 Z854 65),Z5407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z6340 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),Z7377,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,(R Z5661 u103 103),Z1143,Z1143⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z7617 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4614,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1343,Z5862,Z1343,Z1343⟩,⟨(R u48 Z2461 48),(R Z6900 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,(R Z7812 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5249,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z6182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2709 124),Z7158,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3589⟩,⟨⟨Z917,Z5448,Z917,Z917⟩,⟨(R u117 Z1914 117),Z6394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2859,(R (R Z7430 u46 46) u80 80),Z2859,Z2859⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4368,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,Z5704,Z1178,Z1178⟩,⟨Z2238,(R Z6672 u64 64),Z2238,Z2238⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7695 u92 92) u94 94),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u1 Z401 1),Z4676,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1390 u92 92),(R Z5989 u94 94),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2573,(R (R Z6945 u64 64) u80 80),Z2573,Z2573⟩,⟨Z3413,(R Z7841 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z685 78),Z5302,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1762 u106 106),(R Z6253 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7227 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3649⟩,⟨⟨Z969,Z5482,Z969,Z969⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R (R Z7460 u64 64) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3959,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),Z5531,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2068,(R Z6541 u94 94),Z2068,Z2068⟩,⟨(R u121 Z2941 121),Z7495,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4494,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),Z5790,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z6780 u80 80),Z2332,Z2332⟩,⟨Z3211,(R Z7742 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z517,Z4720,Z517,Z517⟩,⟨Z1507,(R Z6061 u94 94),Z1507,Z1507⟩,⟨Z2635,Z7028,Z2635,Z2635⟩,Z3493⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5359,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u4 Z1825 4),(R Z6318 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z7288 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5572,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u121 Z2128 121),Z6582,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2981 121),(R Z7556 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4540 u103 103),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1302,Z5827,Z1302,Z1302⟩,⟨(R u48 Z2407 48),(R (R Z6838 u64 64) u92 92),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u124 Z3301 124),Z7776,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u4 Z561 4),Z5220,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u79 Z1593 79),Z6142,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2690 u60 60),Z7089,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3551⟩,⟨⟨Z879,Z5414,Z879,Z879⟩,⟨(R u68 Z1862 68),(R (R Z6348 u64 64) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4327 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,Z5676,Z1155,Z1155⟩,⟨Z2212,Z6646,Z2212,Z2212⟩,⟨(R u121 Z3041 121),(R Z7627 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4626,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,Z5871,Z1358,Z1358⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6916 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3357,(R Z7822 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5260 u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u65 Z1700 65),(R Z6194 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z7167 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3596⟩,⟨⟨Z938,(R Z5456 u103 103),Z938,Z938⟩,⟨Z1937,(R Z6410 u94 94),Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R (R Z7439 u80 80) u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4380 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R Z5720 u103 103),Z1182,Z1182⟩,⟨Z2242,(R Z6690 u46 46),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7710 u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4690,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,Z6002,Z1396,Z1396⟩,⟨Z2585,Z6965,Z2585,Z2585⟩,⟨Z3422,(R (R Z7845 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5309,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1770,Z6272,Z1770,Z1770⟩,⟨(R u117 Z2742 117),(R Z7245 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3675⟩,⟨⟨(R u4 Z978 4),Z5494,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6482,Z1982,Z1982⟩,⟨(R u57 Z2920 57),(R (R Z7467 u64 64) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4200,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5538 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2079 u103 103),(R Z6548 u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2945 121),(R Z7516 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4505,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),Z5795,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2346,(R Z6786 u80 80),Z2346,Z2346⟩,⟨(R Z3235 u64 64),(R (R Z7753 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),Z5193,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1568,Z6078,Z1568,Z1568⟩,⟨Z2648,Z7034,Z2648,Z2648⟩,Z3501⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5371 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1833 4),(R Z6325 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7302 u80 80),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5579,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6602,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z3012 57),(R Z7566 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4550 u103 103),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1322,Z5833,Z1322,Z1322⟩,⟨Z2415,(R Z6873 u64 64),Z2415,Z2415⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),Z5226,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1641 96),Z6150,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u124 Z2694 124),(R (R Z7124 u46 46) u92 92),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3575⟩,⟨⟨(R Z890 u22 22),Z5422,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1874 53),(R Z6362 u94 94),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R (R Z7412 u80 80) u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4354,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5685,Z1161,Z1161⟩,⟨Z2221,(R Z6657 u46 46),Z2221,Z2221⟩,⟨(R u124 Z3089 124),(R Z7632 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4636,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1379,Z5962,Z1379,Z1379⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6934 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7830,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z633 78),(R Z5267 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u42 Z1723 42),Z6212,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2728 53),(R Z7193 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3632⟩,⟨⟨Z952,(R Z5462 u103 103),Z952,Z952⟩,⟨(R Z1948 u46 46),Z6426,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2903,(R (R Z7447 u80 80) u94 94),Z2903,Z2903⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4401,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R Z5727 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 (R u42 Z2255 42) 48),(R Z6708 u64 64),(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7719 u46 46) u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4695,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6014 u46 46),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2602,(R Z6986 u92 92),Z2602,Z2602⟩,⟨Z3428,(R Z7852 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z742 79),Z5318,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z6294 u80 80),Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3684⟩,⟨⟨(R u4 Z986 4),Z5501,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,(R (R Z6494 u92 92) u94 94),Z1995,Z1995⟩,⟨(R u57 Z2927 57),(R (R Z7475 u46 46) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z5554,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,(R Z6558 u94 94),Z2083,Z2083⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7530 u64 64) u94 94),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4520 u103 103),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1276 121),Z5807,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u78 Z2384 78),(R Z6790 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3260,(R (R Z7758 u64 64) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z543,Z5204,Z543,Z543⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6110 u80 80),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2660,(R Z7074 u80 80),Z2660,Z2660⟩,Z3536⟩,⟨⟨(R u65 Z843 65),Z5389,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z6332 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7319 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4293,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,Z5586,Z1134,Z1134⟩,⟨(R (R u42 Z2162 42) u46 46),Z6618,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7586 u92 92),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4601,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1338 u92 92),Z5855,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u79 Z2443 79),(R Z6883 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,(R Z7796 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z6170,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u124 Z2701 124),(R (R Z7136 u64 64) u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3583⟩,⟨⟨(R u86 Z901 86),Z5429,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1888 53),Z6377,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),(R (R Z7422 u64 64) u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4364,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1172,Z5698,Z1172,Z1172⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨(R u124 Z3099 124),Z7675,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z387,Z4646,Z387,Z387⟩,⟨Z1386,Z5974,Z1386,Z1386⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6940 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7837 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z638 79),Z5284,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1744,Z6226,Z1744,Z1744⟩,⟨(R u53 Z2733 53),Z7212,(R u53 Z2733 53),(R u53 Z2733 53)⟩,Z3641⟩,⟨⟨Z964,Z5476,Z964,Z964⟩,⟨Z1962,(R Z6446 u64 64),Z1962,Z1962⟩,⟨Z2907,(R (R (R Z7452 u64 64) u80 80) u94 94),Z2907,Z2907⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4408,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1211 86),(R Z5741 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2295,(R Z6730 u64 64),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R (R Z7723 u46 46) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4705,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1469,(R Z6028 u64 64),Z1469,Z1469⟩,⟨Z2608,Z7009,Z2608,Z2608⟩,Z3446⟩,⟨⟨(R u79 Z746 79),Z5326,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1805,(R Z6304 u80 80),Z1805,Z1805⟩,⟨(R u117 Z2751 117),Z7269,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3707⟩,⟨⟨(R u68 Z999 68),Z5508,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R Z6514 u92 92),Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R Z7480 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3931 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),Z5527,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u48 Z2044 48),(R Z6534 u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2937 121),(R Z7486 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4490,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5748 u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2320 u46 46),(R Z6764 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3206 u94 94),(R (R (R Z7729 u46 46) u64 64) u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z493,Z4717,Z493,Z493⟩,⟨(R Z1497 u94 94),Z6050,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2621,(R Z7023 u46 46),Z2621,Z2621⟩,Z3488⟩,⟨⟨(R u79 Z751 79),(R Z5352 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1817 u103 103),(R (R Z6312 u80 80) u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7282 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4238,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1115 86),Z5562,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2123 121),(R (R Z6568 u64 64) u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7551 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4536 u103 103),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1288,Z5823,Z1288,Z1288⟩,⟨(R u48 Z2403 48),(R Z6817 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u124 Z3295 124),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z555 4),Z5213,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1588 96),(R Z6129 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2666,(R Z7079 u80 80),Z2666,Z2666⟩,Z3547⟩,⟨⟨Z859,Z5408,Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z6342 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R Z7384 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩⟩,⟨⟨⟨Z88,Z4312,Z88,Z88⟩,⟨Z1146,(R Z5662 u103 103),Z1146,Z1146⟩,⟨Z2206,Z6634,Z2206,Z2206⟩,⟨(R u121 Z3037 121),(R Z7619 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4615,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1346,Z5864,Z1346,Z1346⟩,⟨(R u48 Z2463 48),Z6904,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,(R (R Z7814 u46 46) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5256,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z6186,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2710 124),(R Z7159 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3591⟩,⟨⟨Z922,Z5450,Z922,Z922⟩,⟨(R u117 Z1917 117),Z6402,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2866,(R Z7431 u80 80),Z2866,Z2866⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4374,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z5707,Z1179,Z1179⟩,⟨Z2239,(R Z6674 u46 46),Z2239,Z2239⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R (R Z7696 u64 64) u92 92) u94 94),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4678,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),(R Z5990 u94 94),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2576,Z6953,Z2576,Z2576⟩,⟨Z3415,(R Z7842 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z687 78),Z5303,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1763 u106 106),(R Z6254 u94 94),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2739 117),Z7235,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3651⟩,⟨⟨Z970,Z5484,Z970,Z970⟩,⟨Z1973,Z6472,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7461 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3971,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5533 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2072,(R Z6542 u94 94),Z2072,Z2072⟩,⟨(R u121 Z2942 121),(R Z7500 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4496,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z5791,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z6781 u80 80),Z2342,Z2342⟩,⟨(R Z3232 u64 64),(R (R Z7744 u46 46) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4730,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1553,(R Z6062 u94 94),Z1553,Z1553⟩,⟨Z2639,(R Z7030 u64 64),Z2639,Z2639⟩,Z3495⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5361,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u4 Z1827 4),(R Z6320 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2780 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5573,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z2131 u106 106),(R Z6586 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,(R Z7560 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z303 u15 15),(R Z4546 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1305,Z5828,Z1305,Z1305⟩,⟨(R u48 Z2409 48),(R (R Z6847 u64 64) u94 94),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7781 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z5221,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1595 79),Z6145,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2691 u60 60),(R Z7094 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3566⟩,⟨⟨(R Z885 u22 22),Z5417,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),(R (R Z7407 u46 46) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4328 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,Z5678,Z1156,Z1156⟩,⟨Z2216,Z6653,Z2216,Z2216⟩,⟨(R u124 Z3083 124),(R Z7628 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4628,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,(R Z5914 u94 94),Z1363,Z1363⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6917 u80 80),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3359,Z7824,Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5263 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u65 Z1703 65),Z6202,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z7187 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩,⟨⟨Z940,(R Z5458 u103 103),Z940,Z940⟩,⟨(R Z1945 u46 46),Z6414,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),(R (R (R Z7440 u46 46) u80 80) u92 92),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4388,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1189,(R Z5721 u103 103),Z1189,Z1189⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z6692 u46 46),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7715 u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1397,Z6006,Z1397,Z1397⟩,⟨Z2598,Z6968,Z2598,Z2598⟩,⟨Z3424,(R Z7849 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5312,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1773,Z6274,Z1773,Z1773⟩,⟨(R u117 Z2743 117),(R Z7246 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3677⟩,⟨⟨(R u4 Z980 4),Z5495,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨(R u57 Z2921 57),(R (R Z7470 u46 46) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5540 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6549 u94 94),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),(R (R Z7518 u46 46) u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4506,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),Z5803,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z6787 u80 80),Z2347,Z2347⟩,⟨Z3237,(R Z7754 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z532 79),Z5194,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1571,Z6080,Z1571,Z1571⟩,⟨Z2649,(R Z7035 u64 64),Z2649,Z2649⟩,Z3503⟩,⟨⟨Z811,(R Z5372 u103 103),Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z6326 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),(R (R Z7303 u46 46) u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5580,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6606,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 Z3013 57),(R Z7567 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4552 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5834,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2418,(R Z6877 u64 64),Z2418,Z2418⟩,⟨Z3319,(R Z7786 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),Z5227,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z6158,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2695,(R (R Z7127 u64 64) u92 92),Z2695,Z2695⟩,Z3579⟩,⟨⟨(R u86 Z895 86),Z5425,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z7414 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4355,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,Z5686,Z1162,Z1162⟩,⟨Z2222,(R Z6658 u46 46),Z2222,Z2222⟩,⟨(R u124 Z3090 124),(R Z7641 u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4641,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1381,Z5966,Z1381,Z1381⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6935 u80 80) u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,(R Z7831 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z634 78),Z5277,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u42 Z1726 42),(R Z6218 u46 46),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2729 53),(R (R Z7198 u46 46) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3633⟩,⟨⟨Z956,(R Z5463 u103 103),Z956,Z956⟩,⟨(R Z1949 u46 46),(R Z6434 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2904,(R (R Z7448 u80 80) u94 94),Z2904,Z2904⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4403,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5728 u103 103),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u124 Z2276 124),(R Z6716 u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7720 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6018,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2605,(R Z6990 u92 92),Z2605,Z2605⟩,Z3430⟩,⟨⟨(R u79 Z743 79),Z5322,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R Z6298 u80 80),Z1789,Z1789⟩,⟨(R u117 Z2748 117),Z7259,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3686⟩,⟨⟨(R u4 Z987 4),Z5502,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,(R Z6502 u92 92),Z1998,Z1998⟩,⟨(R u57 Z2928 57),(R Z7476 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z5555,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6560 u94 94),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2955 57),Z7533,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4521 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1277 121),Z5810,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u78 Z2394 78),(R Z6791 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3263,(R (R Z7759 u46 46) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z546,Z5207,Z546,Z546⟩,⟨(R u96 Z1584 96),(R Z6112 u80 80),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2661,(R Z7075 u80 80),Z2661,Z2661⟩,Z3538⟩,⟨⟨(R u65 Z845 65),Z5393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R (R Z6334 u46 46) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7331 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4294,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5654 u103 103),Z1135,Z1135⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7596 u64 64) u94 94),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4604,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1339 u94 94),Z5856,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u79 Z2446 79),Z6895,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩,⟨⟨Z618,Z5233,Z618,Z618⟩,⟨Z1659,(R Z6174 u80 80),Z1659,Z1659⟩,⟨(R u124 Z2703 124),Z7146,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3585⟩,⟨⟨(R u86 Z903 86),Z5430,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1903 117),Z6378,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R Z7426 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4365,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1174,Z5700,Z1174,Z1174⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7682 u46 46),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5978,Z1387,Z1387⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6941 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,(R Z7838 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z640 79),Z5288,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1750,(R Z6236 u80 80),Z1750,Z1750⟩,⟨(R u53 Z2735 53),(R Z7214 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3642⟩,⟨⟨Z966,Z5477,Z966,Z966⟩,⟨Z1963,(R Z6453 u94 94),Z1963,Z1963⟩,⟨Z2908,(R Z7456 u80 80),Z2908,Z2908⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4414,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),(R Z5742 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2310,(R Z6733 u80 80),Z2310,Z2310⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7724 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4706,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1472,Z6034,Z1472,Z1472⟩,⟨Z2609,Z7010,Z2609,Z2609⟩,Z3469⟩,⟨⟨(R u79 Z747 79),Z5328,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u103 103),(R (R Z6306 u80 80) u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2752 117),Z7275,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3710⟩,⟨⟨(R u68 Z1002 68),(R Z5521 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R (R Z6518 u46 46) u92 92),Z2030,Z2030⟩,⟨(R u121 Z2933 121),(R (R Z7482 u64 64) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5528,Z1023,Z1023⟩,⟨(R u48 Z2050 48),(R Z6537 u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2938 121),(R (R Z7487 u64 64) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4492,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5749 u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2321,(R Z6778 u64 64),Z2321,Z2321⟩,⟨(R Z3207 u94 94),(R (R Z7731 u64 64) u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z514 u15 15),Z4718,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1498 u94 94),Z6054,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,(R Z7026 u64 64),Z2623,Z2623⟩,Z3489⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5354,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1818,(R Z6314 u80 80),Z1818,Z1818⟩,⟨(R u53 Z2758 53),(R Z7283 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4239,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1118 86),Z5564,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2125 121),Z6570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R Z7553 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4538 u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1299,Z5824,Z1299,Z1299⟩,⟨(R u48 Z2404 48),(R Z6825 u46 46),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7767 u64 64) u94 94),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z5216,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z6130 u94 94),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2667,(R Z7080 u80 80),Z2667,Z2667⟩,Z3548⟩,⟨⟨Z864,Z5411,Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z6344 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),Z7385,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4316,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,Z5674,Z1151,Z1151⟩,⟨Z2207,(R Z6638 u46 46),Z2207,Z2207⟩,⟨(R u121 Z3039 121),Z7620,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4616,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,Z5865,Z1347,Z1347⟩,⟨(R u48 Z2472 48),Z6910,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3353,(R Z7819 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5257,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u65 Z1694 65),(R Z6190 u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2715,Z7160,Z2715,Z2715⟩,Z3593⟩,⟨⟨Z926,Z5452,Z926,Z926⟩,⟨Z1924,(R Z6406 u92 92),Z1924,Z1924⟩,⟨Z2878,(R (R Z7435 u80 80) u92 92),Z2878,Z2878⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4376,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1180,(R Z5717 u103 103),Z1180,Z1180⟩,⟨Z2240,Z6678,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7699 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u92 92),Z5994,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2581,Z6957,Z2581,Z2581⟩,⟨Z3417,(R Z7843 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z696 78),Z5306,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1764 u106 106),Z6262,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),(R Z7242 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3671⟩,⟨⟨(R u4 Z973 4),Z5486,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,Z6474,Z1974,Z1974⟩,⟨(R u57 Z2917 57),(R (R Z7464 u46 46) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4194,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5534 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6545 u94 94),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),(R Z7501 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4498,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),Z5792,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R (R Z6782 u80 80) u92 92),Z2344,Z2344⟩,⟨(R Z3233 u64 64),(R (R Z7747 u64 64) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),Z4731,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1564,Z6070,Z1564,Z1564⟩,⟨Z2645,(R Z7031 u46 46),Z2645,Z2645⟩,Z3498⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5362,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u4 Z1828 4),(R Z6322 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2781 117),Z7290,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1125 86),Z5576,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u42 Z2138 42),Z6594,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3010 57),(R Z7562 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4548 u103 103),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1311,Z5830,Z1311,Z1311⟩,⟨Z2412,(R Z6865 u46 46),Z2412,Z2412⟩,⟨(R u96 Z3305 96),Z7782,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u4 Z564 4),Z5223,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u79 Z1598 79),Z6146,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2692 u60 60),(R Z7106 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3570⟩,⟨⟨(R Z887 u22 22),Z5419,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1864 68),(R Z6358 u92 92),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z7408 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4340,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5679,Z1158,Z1158⟩,⟨Z2219,Z6654,Z2219,Z2219⟩,⟨(R u124 Z3084 124),(R (R Z7629 u46 46) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4629,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,Z5954,Z1367,Z1367⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6931 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3372,(R Z7827 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z631 78),(R Z5264 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z6206,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7189 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩,⟨⟨Z941,(R Z5459 u103 103),Z941,Z941⟩,⟨(R Z1946 u46 46),Z6418,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2895,(R (R Z7441 u80 80) u92 92),Z2895,Z2895⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4392,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1192,(R Z5723 u103 103),Z1192,Z1192⟩,⟨(R u48 Z2247 48),(R Z6694 u46 46),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7717 u64 64) u92 92),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4693,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1415 u32 32),Z6008,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2599,(R Z6970 u64 64),Z2599,Z2599⟩,⟨Z3425,(R (R Z7850 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5313,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1782,Z6284,Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R (R Z7247 u64 64) u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3680⟩,⟨⟨(R u4 Z982 4),Z5497,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,(R Z6490 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2922 57),(R Z7471 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5541 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z6553 u46 46) u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7520 u92 92),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z225,Z4510,Z225,Z225⟩,⟨(R u121 Z1271 121),Z5805,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2382,(R Z6788 u80 80),Z2382,Z2382⟩,⟨Z3258,(R (R Z7755 u46 46) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z535,Z5196,Z535,Z535⟩,⟨(R u96 Z1580 96),(R Z6086 u46 46),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2658,(R Z7068 u80 80),Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z5382,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z6328 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),(R Z7304 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4278,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z5582,Z1129,Z1129⟩,⟨(R (R u42 Z2159 42) u46 46),Z6610,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z3014 57),Z7576,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4592,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5837,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2439,(R Z6879 u46 46),Z2439,Z2439⟩,⟨Z3321,(R Z7787 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z587 68),Z5229,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z6160,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u124 Z2697 124),(R Z7131 u94 94),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3581⟩,⟨⟨(R u86 Z897 86),Z5426,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1881 53),Z6370,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2833 117),(R (R Z7419 u46 46) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4356,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1163,Z5696,Z1163,Z1163⟩,⟨Z2224,(R Z6660 u46 46),Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R (R Z7651 u64 64) u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4643,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1384,(R Z5970 u80 80),Z1384,Z1384⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6938 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z7833 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z635 78),Z5281,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u42 Z1729 42),Z6222,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2731 53),(R Z7199 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3635⟩,⟨⟨Z958,Z5473,Z958,Z958⟩,⟨(R Z1950 u46 46),Z6438,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2905,(R (R (R Z7449 u46 46) u80 80) u94 94),Z2905,Z2905⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4406,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1209 86),(R Z5730 u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u124 Z2278 124),Z6719,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,(R Z7721 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z436,Z4701,Z436,Z436⟩,⟨Z1450,Z6020,Z1450,Z1450⟩,⟨Z2606,(R (R Z6991 u64 64) u92 92),Z2606,Z2606⟩,Z3441⟩,⟨⟨(R u79 Z744 79),Z5323,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1790,(R Z6300 u80 80),Z1790,Z1790⟩,⟨(R u117 Z2749 117),Z7262,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3691⟩,⟨⟨(R u4 Z989 4),Z5504,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1999,(R Z6510 u92 92),Z1999,Z1999⟩,⟨(R u57 Z2929 57),(R (R Z7478 u64 64) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4230,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1103 86),Z5557,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6561 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7540,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4524 u103 103),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1279 121),Z5812,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6792 u64 64) u80 80),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u124 Z3291 124),(R Z7760 u94 94),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z548 4),Z5208,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z6114,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2662,(R Z7076 u80 80),Z2662,Z2662⟩,Z3540⟩,⟨⟨(R u65 Z849 65),Z5396,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R (R Z6336 u46 46) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7352 u64 64) u92 92),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4298,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R Z5655 u103 103),Z1137,Z1137⟩,⟨Z2195,Z6622,Z2195,Z2195⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7599,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z340 4),Z4608,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5858,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6898,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3339,Z7800,Z3339,Z3339⟩⟩,⟨⟨Z619,Z5234,Z619,Z619⟩,⟨(R u1 Z1663 1),(R Z6176 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z7152,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3586⟩,⟨⟨(R u86 Z908 86),(R Z5443 u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1905 117),Z6379,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z7428 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4366,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1176,Z5701,Z1176,Z1176⟩,⟨Z2236,Z6666,Z2236,Z2236⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7683 u46 46),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4673,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),Z5982,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6942 u46 46) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,(R (R Z7839 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z641 79),Z5290,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1760 u106 106),Z6238,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),Z7221,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3644⟩,⟨⟨Z967,Z5479,Z967,Z967⟩,⟨Z1965,(R Z6454 u94 94),Z1965,Z1965⟩,⟨Z2910,(R (R Z7457 u46 46) u80 80),Z2910,Z2910⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4416,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),(R Z5743 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2316 u46 46),(R Z6747 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7726 u64 64) u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4708,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,(R Z6042 u80 80),Z1473,Z1473⟩,⟨Z2610,Z7013,Z2610,Z2610⟩,Z3470⟩,⟨⟨(R u79 Z748 79),Z5335,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u103 103),(R (R Z6308 u80 80) u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,(R Z7277 u64 64),Z2753,Z2753⟩,Z3712⟩,⟨⟨(R u68 Z1006 68),Z5523,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2032 48),(R Z6524 u92 92),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2934 121),(R (R Z7483 u46 46) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24025 ok24025)
