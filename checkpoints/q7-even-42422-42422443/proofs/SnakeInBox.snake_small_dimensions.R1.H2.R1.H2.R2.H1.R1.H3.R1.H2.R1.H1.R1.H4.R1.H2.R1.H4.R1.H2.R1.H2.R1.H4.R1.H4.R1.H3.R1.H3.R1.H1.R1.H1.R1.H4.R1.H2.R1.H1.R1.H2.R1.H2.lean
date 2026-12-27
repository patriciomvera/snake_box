import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s18462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351037157404) (lf 90117) (lf 90117)) (node (lf 103915728511147) (lf 8117360110635189665818) (lf 103915728511147) (lf 103915728511147)) (lf 12691792317210438467608) (lf 3424597)) (node (node (lf 10403045515) (lf 95665028513838) (lf 10403045515) (lf 10403045515)) (node (lf 103366442524820) (lf 7969930293024530235454) (lf 103366442524820) (lf 103366442524820)) (lf 62129454243881) (lf 113258757996572)) (node (node (lf 1677910037) (lf 6845890646) (lf 1677910037) (lf 1677910037)) (lf 13356277955) (lf 2105561) (lf 8926314550)) (node (node (lf 794649) (lf 675618015739559950) (lf 794649) (lf 794649)) (lf 100344827939109294114897932) (lf 3162395) (lf 94564442800156))) (node (node (node (lf 1335443) (lf 8456634396) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 846773498109362214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 68725718556749) (lf 3506533)) (node (node (lf 6420178585566483398790) (lf 98964503003188) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622761) (lf 140750776680518) (lf 12416622761) (lf 12416622761)) (lf 1941707) (lf 8455946245)) (node (node (lf 1269787) (lf 138546921832560) (lf 1269787) (lf 1269787)) (lf 56630151012419) (lf 1711436586065756252) (lf 113256140750853)) (node (node (lf 8412526040113757855876) (lf 1153035863346249742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 936862535504150670) (lf 3375405) (lf 95665967710236))) (node (node (node (lf 1171591) (lf 1026907583170740254) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 7231979457584931782704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825364353055) (lf 3252619)) (node (node (lf 11879456909) (lf 927843784262795322) (lf 11879456909) (lf 11879456909)) (lf 139100905971885) (lf 16980484325) (lf 954857687928700972)) (node (node (lf 1946329101) (lf 675616916227932172) (lf 1946329101) (lf 1946329101)) (lf 5436416069) (lf 2105596) (lf 8926314592)) (node (node (lf 7046766629) (lf 8117360107336654782484) (lf 7046766629) (lf 7046766629)) (lf 14027440272) (lf 3359035) (lf 102259682131996))) (node (node (node (lf 1646725) (lf 94564845879340) (lf 1646725) (lf 1646725)) (node (lf 97318457376912) (lf 8560280143281303289912) (lf 97318457376912) (lf 97318457376912)) (lf 107598678076773038304280612) (lf 3539327)) (node (node (lf 117110136283283) (lf 138546787385420) (lf 117110136283283) (lf 117110136283283)) (lf 34638576082975) (lf 62129454063665) (lf 98964972421172)) (node (node (lf 52228882882575) (lf 1153025967607234572) (lf 52228882882575) (lf 52228882882575)) (lf 1663051) (lf 3260685) (lf 86866519113756)) (node (node (lf 3959775243) (lf 140747421237268) (lf 3959775243) (lf 3959775243)) (lf 120960776315076) (lf 3162439) (lf 8456339484)))) (node (node (node (node (lf 286731) (lf 8456421404) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 1153035864151556122) (lf 103915728511117) (lf 103915728511117)) (lf 119311240331416) (lf 3227993)) (node (node (lf 81000833945388945089052676) (lf 95665968119854) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 972881979425620030) (lf 31339772698647) (lf 31339772698647)) (lf 909421) (lf 5771591687)) (node (node (lf 204821) (lf 138546787516502) (lf 204821) (lf 204821)) (lf 55531042086981) (lf 1777849) (lf 954865384510095418)) (node (node (lf 11208532131) (lf 1153012773601722382) (lf 11208532131) (lf 11208532131)) (lf 52232238784583) (lf 3178785) (lf 94566456066076))) (node (node (node (lf 106501) (lf 810734800788160542) (lf 106501) (lf 106501)) (node (lf 25841409253391) (lf 140748629196838) (lf 25841409253391) (lf 25841409253391)) (lf 12839492374438441746460) (lf 3359083)) (node (node (lf 1140973581) (lf 6443073590) (lf 1140973581) (lf 1140973581)) (node (lf 34638576050203) (lf 1153042464845299792) (lf 34638576050203) (lf 34638576050203)) (lf 130857723052202) (lf 86870344515614)) (node (node (lf 10404098780955983101962) (lf 990906273875329104) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 98531217785703672605851654) (lf 141304224653501) (lf 113258758389838)) (node (node (lf 56628540203047) (lf 140747018584078) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3457327) (lf 98962489376796))) (node (node (node (lf 335889) (lf 86869875097630) (lf 335889) (lf 335889)) (node (lf 8781505959233624260750) (lf 1153030368069730352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510338137) (lf 3375485)) (node (node (lf 1543675923) (lf 1026922976333529146) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 1957999) (lf 94566926385196)) (node (node (lf 2080595991) (lf 6493992581253686394892) (lf 2080595991) (lf 2080595991)) (lf 7047094345) (lf 3449251) (lf 8926511200)) (node (node (lf 11342766245) (lf 103364025892884) (lf 11342766245) (lf 11342766245)) (lf 5704933395) (lf 3506491) (lf 102261426962460))) (node (node (node (lf 1384601) (lf 94566456623148) (lf 1384601) (lf 1384601)) (node (lf 3959873587) (lf 140750240579646) (lf 3959873587) (lf 3959873587)) (lf 129757943210180) (lf 94567060045852)) (node (node (lf 954862087049461892) (lf 1135020364117229646) (lf 954862087049461892) (lf 954862087049461892)) (lf 69823216607263) (lf 958563) (lf 98964972683316)) (node (node (lf 105014031999119) (lf 1153035863212032012) (lf 105014031999119) (lf 105014031999119)) (lf 1663115) (lf 3244303) (lf 86867861291036)) (node (node (lf 11745452195) (lf 846773497035620374) (lf 11745452195) (lf 11745452195)) (lf 52232775721043) (lf 3375437) (lf 1026933971449659420)))) (node (node (node (node (lf 1204357) (lf 138546787385372) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 7010555471708161441828) (lf 130304812884133) (lf 130304812884133)) (lf 14765605018) (lf 3318163)) (node (node (lf 94567463469188) (lf 98962489573428) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437260579116744491030) (lf 1153042464039993412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 892971) (lf 125353386082332)) (node (node (lf 729113) (lf 1135032458745249888) (lf 729113) (lf 729113)) (lf 954873085387358340) (lf 15638143161) (lf 1135009369605242938)) (node (node (lf 55528894341157) (lf 828740403070435342) (lf 55528894341157) (lf 55528894341157)) (lf 52232104501263) (lf 3326241) (lf 95662612267036))) (node (node (node (lf 1155205) (lf 86867861667870) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 882808892869345328) (lf 105015240155307) (lf 105015240155307)) (lf 69825498701911) (lf 3375473)) (node (node (lf 139277) (lf 6845890614) (lf 139277) (lf 139277)) (node (lf 105016045559963) (lf 1153049062452035672) (lf 105016045559963) (lf 105016045559963)) (lf 7584194637) (lf 86870479077406)) (node (node (lf 10671579275) (lf 639588119208902668) (lf 10671579275) (lf 10671579275)) (lf 109964519030918) (lf 140754468831420) (lf 6443155461)) (node (node (lf 783718705347707014) (lf 6493947549655459119124) (lf 783718705347707014) (lf 783718705347707014)) (lf 62128917192783) (lf 3391797) (lf 98964502642716))) (node (node (node (lf 1106053) (lf 837764095133827116) (lf 1106053) (lf 1106053)) (node (lf 7583703087) (lf 140749300285488) (lf 7583703087) (lf 7583703087)) (lf 6510288977) (lf 3473789)) (node (node (lf 10403094675) (lf 102263037886522) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 7584210991) (lf 837765197128482862)) (node (node (lf 2080563215) (lf 1153018271025725452) (lf 2080563215) (lf 2080563215)) (lf 14564270279) (lf 3178761) (lf 8926396518)) (node (node (lf 12416589993) (lf 8117450179329202356244) (lf 12416589993) (lf 12416589993)) (lf 48933972254741) (lf 3408193) (lf 113254932774940))) (node (node (node (lf 1138699) (lf 95665967775790) (lf 1138699) (lf 1138699)) (node (lf 11363446580124630417428) (lf 114361826525264) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 57731273252903) (lf 8925921308)) (node (node (lf 47832447049751) (lf 1135020364117311566) (lf 47832447049751) (lf 47832447049751)) (lf 12819218590) (lf 811059) (lf 1135006071070359604)) (node (node (lf 104464276209806) (lf 140746884366348) (lf 104464276209806) (lf 104464276209806)) (lf 44535388872717) (lf 3277077) (lf 1134993975837704220)) (node (node (lf 26941055131661) (lf 140750106050582) (lf 26941055131661) (lf 26941055131661)) (lf 52232641372183) (lf 3490125) (lf 113258154016796)))) (node (node (node (node (lf 1335431) (lf 7517028380) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 7231952429390097743908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332555767885) (lf 3490145)) (node (node (lf 81605370651179753903570950) (lf 98963563397172) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825655849) (lf 8117504250012521594950) (lf 3825655849) (lf 3825655849)) (lf 811051) (lf 8926396444)) (node (node (lf 14563877015) (lf 8456552544) (lf 14563877015) (lf 14563877015)) (lf 47834058006599) (lf 1007675) (lf 8926396492)) (node (node (lf 125906229502117) (lf 891790797853736974) (lf 125906229502117) (lf 125906229502117)) (lf 114912858300559) (lf 3162407) (lf 1026916379263352860))) (node (node (node (lf 122887) (lf 927828392173748254) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 990895283926433840) (lf 131403519221903) (lf 131403519221903)) (lf 69825498701855) (lf 3359091)) (node (node (lf 663569) (lf 8456634422) (lf 663569) (lf 663569)) (lf 104466155389082) (lf 7315693613) (lf 810742499852582956)) (node (node (lf 1946378253) (lf 8117234002149041668108) (lf 1946378253) (lf 1946378253)) (lf 4899528773) (lf 1720444884832075838) (lf 138547391594582)) (node (node (lf 3288670247) (lf 6493992585651732906004) (lf 3288670247) (lf 3288670247)) (lf 101553901350691461298454544) (lf 3408183) (lf 6845546524))) (node (node (node (lf 1646727) (lf 954857685445673004) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 1153025970560024632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 811075) (lf 3408255)) (node (node (lf 46732801187861) (lf 6443155532) (lf 46732801187861) (lf 46732801187861)) (lf 8523341871) (lf 8523735119) (lf 95666437881902)) (node (node (lf 6375596047) (lf 882808890453426188) (lf 6375596047) (lf 6375596047)) (lf 15638012101) (lf 3293449) (lf 783713199668314140)) (node (node (lf 3959791659) (lf 1153035863748902932) (lf 3959791659) (lf 3959791659)) (lf 121510599237829) (lf 3490115) (lf 125351037075484))) (node (node (node (lf 9597722763) (lf 95663954690094) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 140752253845596) (lf 103916265447573) (lf 103916265447573)) (lf 1908841) (lf 102263641554972)) (node (node (lf 711652314142883974) (lf 116555749523540) (lf 711652314142883974) (lf 711652314142883974)) (lf 175926021652528) (lf 8389566517) (lf 116557158711350)) (node (node (lf 253977) (lf 5682272792713718054926) (lf 253977) (lf 253977)) (lf 100344237589254090412032012) (lf 3227927) (lf 94563100622876)) (node (node (lf 90673421184014633310388236) (lf 936831192174034966) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53332287348821) (lf 3490127) (lf 116555749425180))))) (node (node (node (node (node (lf 155653) (lf 6845808668) (lf 155653) (lf 155653)) (node (lf 103915460059301) (lf 1153018271965249562) (lf 103915460059301) (lf 103915460059301)) (lf 12691792317210304249880) (lf 3473749)) (node (node (lf 1155085) (lf 1026916379263762478) (lf 1155085) (lf 1155085)) (node (lf 101167217803412) (lf 8117504245614475083838) (lf 101167217803412) (lf 101167217803412)) (lf 62129454227529) (lf 116557158711324)) (node (node (lf 204823) (lf 7516979286) (lf 204823) (lf 204823)) (lf 111063963566275) (lf 2105529) (lf 8926396470)) (node (node (lf 10625756948515482959888) (lf 1153003977508569102) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 1695823) (lf 3195163) (lf 1026915279751708700))) (node (node (node (lf 1597587) (lf 138546921832476) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1153018272770555942) (lf 1433647) (lf 1433647)) (lf 51132995575837) (lf 3424615)) (node (node (lf 7600770206283894702214) (lf 98964503134260) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622745) (lf 972891875030270032) (lf 12416622745) (lf 12416622745)) (lf 1941675) (lf 8926511132)) (node (node (lf 32437539397651) (lf 103365904982064) (lf 32437539397651) (lf 32437539397651)) (lf 56630687883331) (lf 1711436586065690716) (lf 113258623926350)) (node (node (lf 1368103) (lf 972855591146553358) (lf 1368103) (lf 1368103)) (lf 1071971074416656526) (lf 3391789) (lf 98961147199516))) (node (node (node (lf 1237127) (lf 86868264484894) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 1153025970023153712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12913153249393488019486) (lf 3449251)) (node (node (lf 14026940557) (lf 927843785336537146) (lf 14026940557) (lf 14026940557)) (lf 103916332548268) (lf 15906676909) (lf 94566926254124)) (node (node (lf 6241361941) (lf 7674539165976971395084) (lf 6241361941) (lf 6241361941)) (lf 5973286981) (lf 3162371) (lf 7516979205)) (node (node (lf 3825606697) (lf 1153018271562596372) (lf 3825606697) (lf 3825606697)) (lf 114912791167120) (lf 3391803) (lf 927843783054671900))) (node (node (node (lf 1253521) (lf 94565516967980) (lf 1253521) (lf 1253521)) (node (lf 97318323159184) (lf 140749837156408) (lf 97318323159184) (lf 97318323159184)) (lf 107598678076771388835266596) (lf 86863432089605)) (node (node (lf 810731505810817156) (lf 8456503372) (lf 810731505810817156) (lf 810731505810817156)) (lf 69823216705583) (lf 13577312605488510992464) (lf 837768495663366196)) (node (node (lf 87421577519247) (lf 8117450174931155845132) (lf 87421577519247) (lf 87421577519247)) (lf 5302231115) (lf 3326221) (lf 927828389891653660)) (node (node (lf 11745468587) (lf 1153049057888632852) (lf 11745468587) (lf 11745468587)) (lf 120960776315028) (lf 3211591) (lf 954876376337989660)))) (node (node (node (node (lf 286739) (lf 125351037239324) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 140747823890458) (lf 130304812916909) (lf 130304812916909)) (lf 14832722075) (lf 3277145)) (node (node (lf 774698310208405636) (lf 95665968250926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1153040264614051902) (lf 34638307581975) (lf 34638307581975)) (lf 893027) (lf 6442680327)) (node (node (lf 3825410069) (lf 8456634454) (lf 3825410069) (lf 3825410069)) (lf 97926090784102505085681668) (lf 17248887001) (lf 102263507648570)) (node (node (lf 11476967587) (lf 846773496498749454) (lf 11476967587) (lf 11476967587)) (lf 44535523106831) (lf 3211553) (lf 810743593928343580))) (node (node (node (lf 172037) (lf 86867861487646) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 846777896827027504) (lf 34637770711055) (lf 34637770711055)) (lf 16980353237) (lf 3391851)) (node (node (lf 139279) (lf 113256140750902) (lf 139279) (lf 139279)) (node (lf 11585104751532957909034) (lf 140751447769168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1941613) (lf 86870478913566)) (node (node (lf 10404224882845128286226) (lf 990906275485941840) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 98531217821735768226848774) (lf 141304224522429) (lf 1026937272199315540)) (node (node (lf 88858040197222780681601030) (lf 7674521155976508391444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53331750412365) (lf 3244337) (lf 98962892029980))) (node (node (node (lf 598033) (lf 86869875228702) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 1153035865627951152) (lf 1450033) (lf 1450033)) (lf 6510338129) (lf 3391869)) (node (node (lf 1812111379) (lf 102261427273786) (lf 1812111379) (lf 1812111379)) (lf 4228341815) (lf 7584211047) (lf 1135001673023848492)) (node (node (lf 2080595983) (lf 846773496364531724) (lf 2080595983) (lf 2080595983)) (lf 7047159881) (lf 3514795) (lf 9060728928)) (node (node (lf 12416524455) (lf 140750106034196) (lf 12416524455) (lf 12416524455)) (lf 1744981) (lf 3522875) (lf 102262098051100))) (node (node (node (lf 1646745) (lf 810743596881182766) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 140750643232836) (lf 1482805) (lf 1482805)) (lf 129757943210148) (lf 95666571690012)) (node (node (lf 954862087250813060) (lf 1026933971449806926) (lf 954862087250813060) (lf 954862087250813060)) (lf 105015911243935) (lf 958547) (lf 98964972765236)) (node (node (lf 855771350710796430) (lf 1153040261258608652) (lf 855771350710796430) (lf 855771350710796430)) (lf 44535388921869) (lf 3178773) (lf 1026907583170199580)) (node (node (lf 12550791339) (lf 1153018271696814102) (lf 12550791339) (lf 12550791339)) (lf 52232775721031) (lf 3391821) (lf 113256543404060)))) (node (node (node (node (lf 1335429) (lf 8456503324) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 7231916400593078714404) (lf 130303739076749) (lf 130303739076749)) (lf 14765605018) (lf 3342687)) (node (node (lf 94567664820356) (lf 98963563315252) (lf 94567664820356) (lf 94567664820356)) (node (lf 1515577) (lf 140750642462788) (lf 1515577) (lf 1515577)) (lf 909411) (lf 6845333509)) (node (node (lf 5973155865) (lf 125352782102624) (lf 5973155865) (lf 5973155865)) (lf 1026930679425286276) (lf 140753059381432) (lf 116557158711372)) (node (node (lf 88255274378863047984037892) (lf 103363623239694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 100949364644900102929465414) (lf 3178789) (lf 954858784151683100))) (node (node (node (lf 1220741) (lf 86868935409694) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 891816092124102704) (lf 97318524510351) (lf 97318524510351)) (lf 53332690001951) (lf 3408241)) (node (node (lf 3288473613) (lf 7516979254) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 140752253075548) (lf 105015911211163) (lf 105015911211163)) (lf 7584194605) (lf 1134993976442454046)) (node (node (lf 12550660251) (lf 5682263784414951669772) (lf 12550660251) (lf 12550660251)) (lf 113263121064070) (lf 140754468700348) (lf 8926265430)) (node (node (lf 92370185240710) (lf 7674539170375017906196) (lf 92370185240710) (lf 92370185240710)) (lf 62127843418185) (lf 3424565) (lf 102258474139676))) (node (node (node (lf 1187975) (lf 94564443062316) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 1153049059767681072) (lf 7583703085) (lf 7583703085)) (lf 12986944728738600517712) (lf 3539325)) (node (node (lf 10403111059) (lf 113256140750924) (lf 10403111059) (lf 10403111059)) (lf 4228309039) (lf 8523735143) (lf 95666437718062)) (node (node (lf 4228112407) (lf 7231952416195958210572) (lf 4228112407) (lf 4228112407)) (lf 15638012103) (lf 3211529) (lf 138547391594608)) (node (node (lf 15637881001) (lf 8560172037099036901396) (lf 15637881001) (lf 15637881001)) (lf 51132995510293) (lf 3473729) (lf 116553870311452))) (node (node (node (lf 1006739467) (lf 837765194645454894) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530148) (lf 140751448539216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 13208364209916567371846) (lf 3624108039)) (node (node (lf 84022336846697872777953286) (lf 113258154164302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 516153) (lf 13651140117477859147826) (lf 102263507337270)) (node (node (lf 104464276177038) (lf 1153049057351761932) (lf 104464276177038) (lf 104464276177038)) (lf 51132727140365) (lf 3326229) (lf 86869874556956)) (node (node (lf 26941055082509) (lf 855766398881218582) (lf 26941055082509) (lf 26941055082509)) (lf 12617996333166656897046) (lf 3359055) (lf 116554004594716)))) (node (node (node (node (lf 1204363) (lf 138546787434524) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 140750106165284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 68725987057741) (lf 3514795)) (node (node (lf 81605370723245044590043142) (lf 98962892390452) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3825655833) (lf 1153035867104346182) (lf 3825655833) (lf 3825655833)) (lf 614443) (lf 9060614172)) (node (node (lf 12416393365) (lf 138546787516512) (lf 12416393365) (lf 12416393365)) (lf 56630151028807) (lf 2072701) (lf 138547391594572)) (node (node (lf 6641602578041397330052) (lf 1153030365788028942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912858267791) (lf 3227943) (lf 95664357097500))) (node (node (node (lf 188423) (lf 954849988864278558) (lf 188423) (lf 188423)) (node (lf 105015105904807) (lf 103365904941104) (lf 105015105904807) (lf 105015105904807)) (lf 69825364418639) (lf 3391859)) (node (node (lf 9731956877) (lf 927843783054819386) (lf 9731956877) (lf 9731956877)) (lf 103916399665325) (lf 8389501005) (lf 94566925910060)) (node (node (lf 6241361947) (lf 666609716973174796) (lf 6241361947) (lf 6241361947)) (lf 5436416071) (lf 1720444884831944766) (lf 125353251864672)) (node (node (lf 3825541159) (lf 6789140490831622602772) (lf 3825541159) (lf 3825541159)) (lf 14027440328) (lf 3424567) (lf 7516635164))) (node (node (node (lf 1187973) (lf 94564443144236) (lf 1187973) (lf 1187973)) (node (lf 97318457409704) (lf 8117450199120411656248) (lf 97318457409704) (lf 97318457409704)) (lf 1876069) (lf 3441023)) (node (node (lf 83417800140907063963435012) (lf 125351037239372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8523341855) (lf 8523735087) (lf 1026916381478387758)) (node (node (lf 6375858207) (lf 103363489021964) (lf 6375858207) (lf 6375858207)) (lf 14564335817) (lf 3178765) (lf 810734797835190300)) (node (node (lf 3020251147) (lf 990873288190951444) (lf 3020251147) (lf 3020251147)) (lf 121510599237781) (lf 3195205) (lf 6845726748))) (node (node (node (lf 10403029131) (lf 927837187193028654) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 17181409374) (lf 101716973625493) (lf 101716973625493)) (lf 62129454243941) (lf 8926101532)) (node (node (lf 83573018345606) (lf 116556689047636) (lf 83573018345606) (lf 83573018345606)) (lf 1597507) (lf 7852564565) (lf 8926183478)) (node (node (lf 253969) (lf 6789077437138304417806) (lf 253969) (lf 253969)) (lf 100344827885064449117683724) (lf 3277079) (lf 927836086473162780)) (node (node (lf 11068532859376786292748) (lf 1153040261929697302) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 53332287348761) (lf 3244369) (lf 1135023662652096540))))) (node (node (node (node (node (lf 548869) (lf 7516897308) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 1153022670011826202) (lf 95119232770189) (lf 95119232770189)) (lf 14564368585) (lf 3424599)) (node (node (lf 42334217805837) (lf 95665028595758) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366241058964) (lf 936853182406590526) (lf 103366241058964) (lf 103366241058964)) (lf 13282128667113555558440) (lf 116553869918215)) (node (node (lf 3825410071) (lf 138546787385430) (lf 3825410071) (lf 3825410071)) (lf 1613893) (lf 1908953) (lf 138547391594550)) (node (node (lf 1335331) (lf 7010456380421731205134) (lf 1335331) (lf 1335331)) (lf 52232238784587) (lf 3244315) (lf 94564845453340))) (node (node (node (lf 1597603) (lf 774706003769131038) (lf 1597603) (lf 1597603)) (node (lf 26941189349391) (lf 936839988267057190) (lf 26941189349391) (lf 26941189349391)) (lf 68725718556701) (lf 3457383)) (node (node (lf 7600842263877932630150) (lf 102261024309302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716906541208) (lf 1153040265822011472) (lf 101716906541208) (lf 101716906541208)) (lf 1958091) (lf 8455946247)) (node (node (lf 32437539397643) (lf 140749300326448) (lf 32437539397643) (lf 32437539397643)) (lf 56630687948871) (lf 14020088513050675347548) (lf 113258758144078)) (node (node (lf 56628540153895) (lf 1153040261392826382) (lf 56628540153895) (lf 56628540153895)) (lf 1071971074416623758) (lf 3440941) (lf 927840484519739420))) (node (node (node (lf 1368199) (lf 86868935573534) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 7674728336952530599984) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6510338141) (lf 3187075)) (node (node (lf 14027202705) (lf 954865382027067450) (lf 14027202705) (lf 14027202705)) (lf 138551150198964) (lf 16980484269) (lf 1026915281966759980)) (node (node (lf 6241361933) (lf 8117261023746805940236) (lf 6241361933) (lf 6241361933)) (lf 7047028805) (lf 3293443) (lf 7516979207)) (node (node (lf 7046832169) (lf 8560117993903508357140) (lf 7046832169) (lf 7046832169)) (lf 14027391120) (lf 3440955) (lf 102260353220636))) (node (node (node (lf 1384593) (lf 1135001672419639340) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 882809993186279486) (lf 3691421747) (lf 3691421747)) (lf 130307766132901) (lf 86870478536732)) (node (node (lf 954846693886673028) (lf 954876377143345230) (lf 954846693886673028) (lf 954846693886673028)) (lf 69823216672815) (lf 13577312605488510992432) (lf 98964972601396)) (node (node (lf 105014032031895) (lf 1153029266142167052) (lf 105014032031895) (lf 105014032031895)) (lf 1695947) (lf 3162383) (lf 954849988058529820)) (node (node (lf 11611234467) (lf 7010456384819777716246) (lf 11611234467) (lf 11611234467)) (lf 118761551593620) (lf 3227975) (lf 113255469662236)))) (node (node (node (node (lf 548883) (lf 6845890588) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 1153049058291286042) (lf 130304007577741) (lf 130304007577741)) (lf 1802442) (lf 3342681)) (node (node (lf 79174300680324) (lf 98962489393204) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437260579666835947558) (lf 140750239809598) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1007725) (lf 9060483100)) (node (node (lf 5972893717) (lf 125351171489888) (lf 5972893717) (lf 5972893717)) (lf 97926681079912863791333380) (lf 17248886969) (lf 1026922978548154426)) (node (node (lf 93469629776035) (lf 7674638246268285353998) (lf 93469629776035) (lf 93469629776035)) (lf 61029271347279) (lf 3244321) (lf 95661135872028))) (node (node (node (lf 303109) (lf 837756398552432670) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 1153022671488221232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 16913244372) (lf 3457387)) (node (node (lf 3288473615) (lf 6443155510) (lf 3288473615) (lf 3288473615)) (node (lf 11585104751532957909018) (lf 1153042465382170712) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7584194661) (lf 927828393717252126)) (node (node (lf 10404224882845128286218) (lf 114357464449104) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 113812943986883) (lf 139104127525053) (lf 116557158940756)) (node (node (lf 88859811084653856798556166) (lf 7969669061156398088212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 62127843434573) (lf 3309873) (lf 98963563118620))) (node (node (node (lf 598041) (lf 783720899605282860) (lf 598041) (lf 598041)) (node (lf 3288719405) (lf 1153040263674527792) (lf 3288719405) (lf 3288719405)) (lf 6510321753) (lf 3416479)) (node (node (lf 1812127763) (lf 102262098362426) (lf 1812127763) (lf 1812127763)) (lf 4228341807) (lf 8523751535) (lf 810743599364210734)) (node (node (lf 4228112411) (lf 7674638245168773726220) (lf 4228112411) (lf 4228112411)) (lf 13490512069) (lf 3547567) (lf 125353251962980)) (node (node (lf 11879653541) (lf 8117423157731438084116) (lf 11879653541) (lf 11879653541)) (lf 51132995625029) (lf 3350935) (lf 1135009369000722460))) (node (node (node (lf 1646761) (lf 837765192095285294) (lf 1646761) (lf 1646761)) (node (lf 31339638579237) (lf 140750777450566) (lf 31339638579237) (lf 31339638579237)) (lf 127558718357668) (lf 98964972404764)) (node (node (lf 1237015) (lf 113256543551566) (lf 1237015) (lf 1237015)) (lf 12819316910) (lf 958515) (lf 1026919680013271092)) (node (node (lf 87421510402190) (lf 990868890144440332) (lf 87421510402190) (lf 87421510402190)) (lf 42336231399437) (lf 3195157) (lf 86868263944220)) (node (node (lf 12550758539) (lf 828744801116946454) (lf 12550758539) (lf 12550758539)) (lf 52232775720983) (lf 3440973) (lf 113257214492700)))) (node (node (node (node (lf 1138823) (lf 1135032458745249820) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 8117360116132747804708) (lf 130304812884109) (lf 130304812884109)) (lf 1654938) (lf 3375457)) (node (node (lf 1171471) (lf 927840485727911988) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1153049061109858372) (lf 3825655861) (lf 3825655861)) (lf 909387) (lf 8926314524)) (node (node (lf 10268893333) (lf 7517028448) (lf 10268893333) (lf 10268893333)) (lf 8412670170696942895236) (lf 1024123) (lf 8926265420)) (node (node (lf 88255274414891845003001860) (lf 140750105985038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100949364644900102929465358) (lf 3195173) (lf 95663283355676))) (node (node (node (lf 1351813) (lf 1134993975838081054) (lf 1351813) (lf 1351813)) (node (lf 105015240155279) (lf 936852088397889584) (lf 105015240155279) (lf 105015240155279)) (lf 69825498701903) (lf 3457393)) (node (node (lf 5435957261) (lf 138546787385398) (lf 5435957261) (lf 5435957261)) (node (lf 104466222637226) (lf 140753058463838) (lf 104466222637226) (lf 104466222637226)) (lf 8389501029) (lf 86870479323166)) (node (node (lf 837756402512576650) (lf 7010429357724455305228) (lf 837756402512576650) (lf 837756402512576650)) (lf 113263053914246) (lf 139104060407996) (lf 6443155463)) (node (node (lf 1384489) (lf 8117261028144852451348) (lf 1384489) (lf 1384489)) (lf 62128917192781) (lf 3473717) (lf 5771804700))) (node (node (node (lf 1253511) (lf 94565516804140) (lf 1253511) (lf 1253511)) (node (lf 7583703081) (lf 936852088934760504) (lf 7583703081) (lf 7583703081)) (lf 827491) (lf 3359103)) (node (node (lf 1220629) (lf 113258154016844) (lf 1220629) (lf 1220629)) (lf 4228309023) (lf 7449927759) (lf 954858787440328750)) (node (node (lf 6375596055) (lf 7674674273965792755724) (lf 6375596055) (lf 6375596055)) (lf 14027399365) (lf 3227913) (lf 9060728944)) (node (node (lf 1400875) (lf 1153029266679037972) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632900) (lf 3522881) (lf 5771984924))) (node (node (node (lf 1812045835) (lf 837765196658720814) (lf 1812045835) (lf 1812045835)) (node (lf 11363716797751741530132) (lf 118759873036376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 13208364209916567371814) (lf 9060139036)) (node (node (lf 84023517438318590189256710) (lf 116554675699796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 516145) (lf 8389566565) (lf 8926101558)) (node (node (lf 253981) (lf 7674512145478718750734) (lf 253981) (lf 253981)) (lf 51132458639373) (lf 3162391) (lf 783720896249823260)) (node (node (lf 11068262641749675245580) (lf 891795195900248086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12617996332616565440534) (lf 3408207) (lf 116554675683356)))) (node (node (node (node (lf 1335435) (lf 8456552476) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1153040262869221412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53332555702301) (lf 3424613)) (node (node (lf 113810124972175) (lf 98963563479092) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 972886377472131142) (lf 3825639465) (lf 3825639465)) (lf 109412288176133264657432618) (lf 138547391594524)) (node (node (lf 14563877013) (lf 8456634464) (lf 14563877013) (lf 14563877013)) (lf 56630687899719) (lf 14020088513050675347548) (lf 9060728908)) (node (node (lf 8412490009117514285188) (lf 8117504219226196017166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 131405666967695) (lf 3260711) (lf 95665028186140))) (node (node (node (lf 319495) (lf 86867861749790) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 1044938479454978096) (lf 105015105872015) (lf 105015105872015)) (lf 52232641437727) (lf 3424627)) (node (node (lf 11879456911) (lf 102261024456762) (lf 11879456911) (lf 11879456911)) (lf 139100906021045) (lf 8389500973) (lf 837764097616855084)) (node (node (lf 15944730714125) (lf 1153002877862707212) (lf 15944730714125) (lf 15944730714125)) (lf 5973286983) (lf 14093884496544365527102) (lf 125353386082400)) (node (node (lf 7046766631) (lf 8560027921910960783380) (lf 7046766631) (lf 7046766631)) (lf 114912791167120) (lf 3227961) (lf 138546787041308))) (node (node (node (lf 1253509) (lf 94565516886060) (lf 1253509) (lf 1253509)) (node (lf 797232803100295312) (lf 8560172056890246201400) (lf 797232803100295312) (lf 797232803100295312)) (lf 57731139018789) (lf 3473791)) (node (node (lf 83418980732527781374738436) (lf 6845890636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34638576148527) (lf 7449731119) (lf 95666438012974)) (node (node (lf 17044242358287) (lf 140750105968652) (lf 17044242358287) (lf 17044242358287)) (lf 15638077641) (lf 3195149) (lf 86865042718748)) (node (node (lf 3959808043) (lf 8560280123490093989908) (lf 3959808043) (lf 3959808043)) (lf 119311307415701) (lf 3227973) (lf 7516815388))) (node (node (node (lf 11476770955) (lf 954858784957300782) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 140753059151976) (lf 103915996881045) (lf 103915996881045)) (lf 57731273498697) (lf 113254932381701)) (node (node (lf 86871620378758) (lf 116556689178708) (lf 86871620378758) (lf 86871620378758)) (lf 4765294659) (lf 7852564533) (lf 8926265398)) (node (node (lf 794655) (lf 846759202847375374) (lf 794655) (lf 794655)) (lf 100344827939109294114947084) (lf 3293463) (lf 954857684640038940)) (node (node (lf 11068532857727317475340) (lf 140747555454998) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 103971162662587912732344344) (lf 3260753) (lf 116556688949276))))) (node (node (node (node (node (lf 155659) (lf 138546787303452) (lf 155659) (lf 155659)) (node (lf 103915460059277) (lf 140750106083354) (lf 103915460059277) (lf 103915460059277)) (lf 14564368537) (lf 3178841)) (node (node (lf 80999653353768227677749252) (lf 1135002771931267118) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 1153035866567475262) (lf 34638441930775) (lf 34638441930775)) (lf 128108407095464) (lf 5771591685)) (node (node (lf 5972893719) (lf 8456503382) (lf 5972893719) (lf 5972893719)) (lf 46734412161093) (lf 1908921) (lf 102263507484730)) (node (node (lf 2617548835) (lf 693632414249074702) (lf 2617548835) (lf 2617548835)) (lf 44535523139599) (lf 3277083) (lf 94565516541980))) (node (node (node (lf 7158066364012550996100) (lf 783713203023888414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1153040263003439142) (lf 26941189316623) (lf 26941189316623)) (lf 68725718491165) (lf 3260777)) (node (node (lf 1187857) (lf 102263037575222) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 990906273539784784) (lf 1531963) (lf 1531963)) (lf 1663147) (lf 9060728860)) (node (node (lf 85231410240267290920763402) (lf 140749300523056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 98530627489893313900199942) (lf 141304224653533) (lf 1135020364721520718)) (node (node (lf 56628540137507) (lf 990869989656068110) (lf 56628540137507) (lf 56628540137507)) (lf 1071970524325265550) (lf 3457325) (lf 98961818288156))) (node (node (node (lf 1630343) (lf 1134993975838244894) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 1153029268558086192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332690018385) (lf 3219847)) (node (node (lf 1204243) (lf 102261024538682) (lf 1204243) (lf 1204243)) (lf 138551150198956) (lf 138554371768492) (lf 94566926303276)) (node (node (lf 1302559) (lf 693631314737446924) (lf 1302559) (lf 1302559)) (lf 5973352521) (lf 3416479) (lf 138547391594592)) (node (node (lf 7046897705) (lf 1153022669609173012) (lf 7046897705) (lf 7046897705)) (lf 5839167571) (lf 3473723) (lf 102261024309276))) (node (node (node (lf 1646737) (lf 94566456492076) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 936853188714823742) (lf 3959857203) (lf 3959857203)) (lf 128108474179749) (lf 94566925828124)) (node (node (lf 7822230218758660702340) (lf 113256140816462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 69823216672799) (lf 13577312605488510795824) (lf 954862085975212084)) (node (node (lf 105014032031887) (lf 1153030365653811212) (lf 105014032031887) (lf 105014032031887)) (lf 1663171) (lf 3211535) (lf 86867190202396)) (node (node (lf 12550774955) (lf 693636812295585814) (lf 12550774955) (lf 12550774955)) (lf 120960574849172) (lf 3260743) (lf 113256140750876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7516979228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 846773497975144484) (lf 103915460010125) (lf 103915460010125)) (lf 1802394) (lf 3342685)) (node (node (lf 774698310208405636) (lf 837768493180338228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437260579666835947542) (lf 1153035866970128452) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 893003) (lf 125353251864604)) (node (node (lf 466969) (lf 125351842578528) (lf 466969) (lf 466969)) (lf 97926681115941660810297348) (lf 17248755897) (lf 102263507779642)) (node (node (lf 1351717) (lf 1153018271159943182) (lf 1351717) (lf 1351717)) (lf 52232238784527) (lf 3277089) (lf 837765192095219740))) (node (node (node (lf 565253) (lf 927828389892030494) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169870) (lf 855787295105073200) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53332690001999) (lf 3285391)) (node (node (lf 5435957263) (lf 7516897334) (lf 5435957263) (lf 5435957263)) (node (lf 11585104751532957843482) (lf 140751984640088) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8389533805) (lf 86870344859678)) (node (node (lf 10671579283) (lf 7674485122781442850828) (lf 10671579283) (lf 10671579283)) (lf 927851487757353094) (lf 140754468831452) (lf 1135023663256404052)) (node (node (lf 88859811120682653817520134) (lf 675621314274443284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 53331750412361) (lf 3375413) (lf 1135006070465789980))) (node (node (node (lf 79791760605869320014184452) (lf 94564442882092) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 1153042462697816112) (lf 62125695688749) (lf 62125695688749)) (lf 6510321745) (lf 3441021)) (node (node (lf 10134659219) (lf 1135009369001033786) (lf 10134659219) (lf 10134659219)) (lf 4228341791) (lf 7584211023) (lf 95666437537838)) (node (node (lf 6375596059) (lf 8117360102938608271372) (lf 6375596059) (lf 6375596059)) (lf 14027399367) (lf 3383707) (lf 1135032459349426276)) (node (node (lf 12416524453) (lf 1153025968144105492) (lf 12416524453) (lf 12416524453)) (lf 46734814781461) (lf 3375425) (lf 102263037575196))) (node (node (node (lf 7379454317793767374980) (lf 95663954509870) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 972891881338503248) (lf 31339638464533) (lf 31339638464533)) (lf 129757741613220) (lf 98965106622492)) (node (node (lf 47832447000599) (lf 113257214640206) (lf 47832447000599) (lf 47832447000599)) (lf 12819316894) (lf 811091) (lf 98964972896308)) (node (node (lf 104464276209814) (lf 1153042460281896972) (lf 104464276209814) (lf 104464276209814)) (lf 51132727140421) (lf 3227925) (lf 86868935032860)) (node (node (lf 1417261) (lf 103364160110614) (lf 1417261) (lf 1417261)) (lf 48934106488855) (lf 3457357) (lf 1135020364117164060)))) (node (node (node (node (lf 1204359) (lf 125352782102556) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1153018272636338212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810525) (lf 3473761)) (node (node (lf 81604190059559036492267526) (lf 98962489655348) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772813353) (lf 7969930297422576746566) (lf 31339772813353) (lf 31339772813353)) (lf 909355) (lf 9060532252)) (node (node (lf 12416393367) (lf 138546787434592) (lf 12416393367) (lf 12416393367)) (lf 1026937276696404100) (lf 1040507) (lf 9060483148)) (node (node (lf 99517413499043) (lf 855762000834707470) (lf 99517413499043) (lf 99517413499043)) (lf 100949364644899552838074382) (lf 3227941) (lf 95663954444316))) (node (node (node (lf 1613957) (lf 927828391100006430) (lf 1613957) (lf 1613957)) (node (lf 131404458762415) (lf 972880885416919088) (lf 131404458762415) (lf 131404458762415)) (lf 53332689936415) (lf 3482023)) (node (node (lf 401425) (lf 8456503350) (lf 401425) (lf 401425)) (lf 103366643761306) (lf 7315693645) (lf 783720902088310828)) (node (node (lf 1946378261) (lf 7674512144379207122956) (lf 1946378261) (lf 1946378261)) (lf 1646665) (lf 1720444884832075870) (lf 9060483158)) (node (node (lf 2751782949) (lf 693635712783958036) (lf 2751782949) (lf 2751782949)) (lf 101553310987325458780586000) (lf 3522869) (lf 6442893340))) (node (node (node (lf 1384583) (lf 927836087681400876) (lf 1384583) (lf 1384583)) (node (lf 7583703057) (lf 140750106329144) (lf 7583703057) (lf 7583703057)) (lf 843875) (lf 3383707)) (node (node (lf 46732801155093) (lf 116554675683404) (lf 46732801155093) (lf 46732801155093)) (lf 8523341879) (lf 7449927727) (lf 95666437799982)) (node (node (lf 4228112399) (lf 855787292689154060) (lf 4228112399) (lf 4228112399)) (lf 14564270277) (lf 3260681) (lf 774706000279355420)) (node (node (lf 3154485291) (lf 1153030366190682132) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632852) (lf 3547567) (lf 6443073564))) (node (node (node (lf 1812062219) (lf 927837185985052718) (lf 1812062219) (lf 1812062219)) (node (lf 103916265447589) (lf 140751985410136) (lf 103916265447589) (lf 103916265447589)) (lf 13208364209366475784230) (lf 102263507337244)) (node (node (lf 84023517546408279848181766) (lf 116555078434900) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 466993) (lf 8389566549) (lf 113258623778870)) (node (node (lf 6509813789) (lf 666610816484802574) (lf 6509813789) (lf 6509813789)) (lf 100344827939109294114947140) (lf 3211543) (lf 810742494416699420)) (node (node (lf 11068532859376786292772) (lf 8117504223624242528278) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1777753) (lf 3457359) (lf 116555078336540)))) (node (node (node (node (lf 1597579) (lf 138546787516444) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 140748494979108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 68725987057693) (lf 3457381)) (node (node (lf 113811198828687) (lf 1135006070466150452) (lf 113811198828687) (lf 113811198828687)) (node (lf 11511025036863824265240) (lf 990900775981645894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1958125) (lf 138547525812252)) (node (node (lf 14564139161) (lf 138546921832544) (lf 14564139161) (lf 14564139161)) (lf 47834057990211) (lf 1711436586065756268) (lf 113258623844430)) (node (node (lf 8412526037914533249156) (lf 936826794127523854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1071971074416656582) (lf 3309863) (lf 1135002771930857500))) (node (node (node (lf 581639) (lf 86868935491614) (lf 581639) (lf 581639)) (node (lf 131404458746023) (lf 140750106263600) (lf 131404458746023) (lf 131404458746023)) (lf 69825364418591) (lf 3539315)) (node (node (lf 14026940559) (lf 102262098198586) (lf 14026940559) (lf 14026940559)) (lf 139100906021037) (lf 7315497005) (lf 94566926090284)) (node (node (lf 51129237069837) (lf 7674521151578461880332) (lf 51129237069837) (lf 51129237069837)) (lf 7047028807) (lf 14093884496544365527102) (lf 6845890565)) (node (node (lf 3825541157) (lf 846773496901402644) (lf 3825541157) (lf 3825541157)) (lf 114912791167120) (lf 3277113) (lf 8456159260))) (node (node (node (lf 1384581) (lf 1026915279752134700) (lf 1384581) (lf 1384581)) (node (lf 97318457409680) (lf 1153040264211398712) (lf 97318457409680) (lf 97318457409680)) (lf 107598678076773038304280644) (lf 3506559)) (node (node (lf 117108257235091) (lf 7516979276) (lf 117108257235091) (lf 117108257235091)) (lf 69823216705591) (lf 16040714415) (lf 1135002772535476270)) (node (node (lf 52231030431771) (lf 8117423153333391573004) (lf 52231030431771) (lf 52231030431771)) (lf 15638143177) (lf 3244301) (lf 837756396002066460)) (node (node (lf 3959775267) (lf 1153042460818767892) (lf 3959775267) (lf 3959775267)) (lf 121510330671253) (lf 3342661) (lf 138546787221532))) (node (node (node (lf 13624254603) (lf 95663954772014) (lf 13624254603) (lf 13624254603)) (node (lf 103366442524836) (lf 1153030369009254462) (lf 103366442524836) (lf 103366442524836)) (lf 62129454243913) (lf 113254932381703)) (node (node (lf 86871553228934) (lf 125351037239382) (lf 86871553228934) (lf 86871553228934)) (lf 97322144410151951708749891) (lf 7852433461) (lf 125353251864630)) (node (node (lf 794653) (lf 7010438366023221690382) (lf 794653) (lf 794653)) (lf 100344827939107644646129676) (lf 3326231) (lf 94563771711516)) (node (node (lf 11068532859376786243596) (lf 846773497304055834) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12691760790363645214744) (lf 3342673) (lf 6443155484))))))
set_option maxRecDepth 524288 in
private def p18462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ea23ac45708e9168e32685a28bd719342f5459d8c5e16722b0c62f0ac117f631786268bcf18bc2fe45e58c5e179a2eec6410bb9166e320859a8af319042bc456f8c8215ba2ebc6410bc916de2eb85b685ff186c17f45f18c3617c224ec6370939183631b86348b67190c2d946018c8618022ffc6430c3917362e686128bbf173430745db8b9a177a2ecc5cd0c1916b62e685fe8b3f18442d645998c22167a2c1c6470bb5156632385828a8719142a145538c8a1662279c63f09e50bfe2ec82fe809f156402745518aa6013a2a2c551009d003e2a2800e86ff0c2425b84fb06fe020c10f818f08c50aae28c82aa855b146415645258a2a1492291c5150a45118622a846088c7115423141fd897e07f2589c1e7162503fe02180fe961f13645874aef80662bba578c03315e1023e061808e836301140d841b3808a06ca198c04706610cd60238334865f011c1974333808e0cca0cec035033902460188090811b00c404640e580660392071c03301c5029602080a481d300cc07440fb808603ea07ec04301f9028602080a08147010405140938062024a073c03301cd03e602180f881d700cc075419b806a066a0d0c0350341067e01a819e862700dc1894311806e0c4218ac03706290c5e01b8316959b145456645438a86003a5bdca2114560a244f44abd94ae0bdc51f45f989a611d229fc51709b20e5429f8abd0bf12de625c819103ed2dde1b183ab07292dd617b8a6291d32dd421a843111d12dd6478843b120927364e682f7140b280c09c8950939b271c09b8a0492bf257c0a089cc928b04dc0a0894493b7047c152496d92da050c0a2893a92db276c0a0896c96e72dcc0ba817d10212dce423817f0ee12dc622b84d7035211d257bc51515ed2dbe38384210e112db627a84b50a3f145428f4b6b85ae0b443794b1785b62c5a2d3c6370b4d2da616b86ba96cf12d427a8b1696cb00cc01a828496c71aa40ba867096c3077459945218a2a1482565c1dd1595080610084a895ef147c32acaf70ca917de31b85f696bf194c2a682f8962f145458b851e96bb068c1204b5b82ea1aca2d2c1910b492d660ec8b328b4b13f422a84b9049a075c23081f70c3a190c2d24b5784ca0a541464b558b52171a2a4c54909e52d4e56c85ce95bb106456e4b51806600dc1f283e707ee105c229461f8c6e187a5a7c4d308e515563208555009d16462ff81830b9a16425a6c61d0c86193a5a5c6070aeb19142ba463b8c9a18ec2794b4783062d1c2bc456d8c8e15b22aec0c901e904b6096855c8b77190c2dd463d8c8618f427945b18c9a16c2304c6410c112d262c485658c8a15925a3c6410b192d16323855c8e7b1cec39e806e9687013c0c985950aa52d062018557809e155c30545978c82165a59fc0bf00dd2b0656082f8967b12f42914b3b885614ba302c6430c092ce6062806e8b97175c2e546258c6e189257cc51905be2be259bc24d045d195632a8b02966b2b643244b338a320b2c57c4b31818a0f1403682628caf12cc58045f38cae17ca57dc45715f52cbe2698536965b0c942394b2b86b201ba594cb23056d2c9e2c485818c8a1602592c557009d2c8e25384128b7b0a7c2c686410b7918b62668536893b18b424e4b2181e227f2325c5150a75151e2a3864a963f0eb42734b19813e0e8a30ccb190c0914f628b853c8a97152c30c40ff81a603fa58ec3f907e5097e099841484b7097c032825a963712ec28e453989b6145c17285389633190c32d451d8a2e147458bcaff158b145c269853888ef115c23b4629958a14da2a7c54f0c52127258ac49d0c92195c3144b13857e131410c4b1184a61392311c6230cb52c3e21d8536961b19442f7c6370bdd2c2e25983ad06c602141be4b098c9619343194b07957e18c2582c4cd1607145c29c4b0184a6139a4e7c4c108d525864e7814112c12bfe57b86548c47190c3114afd83ae093c116462b8c56127257dc32508ed2be613482aa8a6f145c29b4af78cae19222d4c6370b512bd602785bf0aaf18bc2ab4af38ada04b6323858a825704b4003812a842700cc08d806e811f00c4109808e95d7011457541cb808a072c0374af181a2038a577c0d10236038a576c06700ca014c575c1b3004a0cc2574c2b10269022e018808a8b2b191c2ca4013808a004a573c1c9008a06240d940138366004c03745e18c8a17820fec19103f92b96260853085cf145c173853e8c73122c29285ed8c9217062a785c10c720aac24c84f28917122c24884f30556152631e86430b8903a606780e883fb108c18484fb010a1154231861d0a9216942f681fd09360dfa571c06308110e9e26f83a6826304bc098802695b3195c2e043c195b2114a1ddc3bb00ce0f02570c17f1031255e532895706e2299a0fec4bf03f90f5e06c83d695bf02540b8416f82de08d40b64add87f2114a56dc5790c8215a22eac1d9055d15362a685d495b32afc30a4ad78a4612441554ad586ca1032569c36508292b3627c84bd0a3d170e28b8acd0a9e192456385c30a8e196429d4ac7855a13b45634ad18cb22b3e32685c2959b145c32a853a83fb02140fe4acb84ce0aaa564c3ab08a52b1e15784910a3d2b1624e86590c5719343154ac3849a136c16c82f90a722b062e78abf8cae195255ec54b0cbd2aee215840c957310bc1b1832507252ade031806904c5) (ReplayFast.packedGroup 6 0x319603b809698c7086410f80c101192ef63ff880d0fce0c945de4c45988a202a5dec813101620346228bbc98c30f6c62a4c5f8202317606480f298b72c942b880dc98b300d4018821e98af02c403a808698ab045406780e4931302fc4c44c53802a014c046407980f202921fec0f516960ff2628c12d0305313e00d808c989b040c07a4c4b85da05aa624c66d0cde01ba075c11b01d5311e1aa8c42987f0b4461f4c45901a11ec4074c4381860f1261fc2d71149262603c808c930700ec4c489828aaf155c1fe4aeb898611a24c4c03d131200fc4cd8c3f0366008457580fa9883046407d4c3f807e266c03680690662008c07d4aeb80d601a45754c3d819e045407d4c3b8312066a578c11d15e130d661a82b6987304cc61bc2b9186b129c20a462186121882619c021033d097e12f879c986319143c84b2d88ae2cb212fc25f0f4130be3068b109833151c5f74c09969e2c2458844838382120a1b0c11701f9097e3cb84cd183214dc32c854718121e7c32e860d0bde30bc3c883b50962139c12582530eea13140f3821d0a6a020c20b837d06c205f412f8758985f0afc3ba82530966139c1da879095fb10ac29a4a9395262bf45574c2d8b9619845814c2b82662b4a612c2d71605308623d84cb16213076581849705552f1612981f6962312cc58845b7978a09942db462188be0ddc2f886208f331e643cb4c1b864a2c3c21d865d0bee0e4a3ccc7990f412d4e5a982f88f3330843cf8791184a1e643ce83b51836133427e878b09f61e4c25b865d0cb2183456784e70856307426282530ee93096612878b09fe1e4c610879f09821e4460d865d0cb21e743068acf099a12c41da84e704a61dd42158535057e1e3c1688ac3185304842074c2598421e7c260879118361974612860d0eea066423584790f3a309e26684b1076a138a612c65d0c1a1e4425f879d04a613341da84e6984707641554c21983619642a38c090f39306e3ce84cd1835307629a8c1d057a0b043c781d90ee9307e23c824b09c930762768535057a1e3c16882aa983714dc60cc4310f29303e23c8b0304a6303c32e4c17981230542138878982b12bc2914c138332130c10c4c09981212bc20d8522982311ec22f4c0f8c1a1392604c4af1811303609982f0981330242914c0b960e14da604c41f0f212e4e2618b9295c32c1c271491595c22452603c22b0355301603c8c03817602322c8c0b90b220eda600c029016a15122cfc14101b90e96065813701b90e861d083a4809f013c2cf8258914f0b6416682d3114d164e2288aae890700f40168187168606b42a985930a8a120c0c945db8616176c2b14bff818a0f125fec3c514952fee06183c2801703cc00581aa956b138455a4b43805a11fc23d8b4290ef0ec41da887697f301b403283c297ef11ec1864bf594a2112c5254bf3867e15525f8c06d04c12fbe25784f90a3d2fb6262853497d70404064816101ba02642b78568862b119c18a4be9819203725f3c02306212f960e481b097c70f740724be181a203925efc07b01192f76039809901122f6e5a2856697b3036c5da80f497af0f6c0724bd5819a04a407a85790b092f4e09485810ab52f4655f8b02979f14645e6849d0cba2c0a5e6c4f117972c0c5e4cad105552f1e061808c978b0994595c29504e529d601b8b2a94df29d42258a6e9787152430e4bc1819a03ca5dfc077013117362e6857e977b2b14311861a97770774117463f869a18fa5dccaff0a452ede06d8bb58ada15da5d9c5b304e92ec62d98baf89fe2ea614a826501b209d216ac2d517512eb60e08b2488c712dc23145618ac215c25d3cb25174d2eae26d8884975303c44614ba78c160ffa5d2c4c5057e14c207cc0d301f1230e14a8265051d22fe46183ab117d2e8e26285309743078c10e424583c609125cfc1e30951215625d885488c70c242314b9d82fa05d44074b9b8a4a2bfc29d4b998976237a5cbc4f90a492e5608a80f8972706642354b91835208b242ac4bd10a92dc63118b708c83115c31e44dd89ba19025c7c5550ad12c7607883c716392e36253821c971709a41564b89823203f22dbc5b709e52e1e03183c4842308442544b8583322e0e261846e97030ac41774b7f8cb2151c2924b7d896a13d42924b7583ce0ad255dcabb09422cea5a7c4bd0a3d186630c83f2967b0c0419746038a3e2cd415643d5896e0fe427d83c708320c241ea83770bde180a57ec3d113c12b5e27b86449597130423440a181020282563c0d3048f045c07c41e9848a091c0f481b29587099c1564ab996ea29424a2c3651575193620d86478976148a322c41b0c8712ec292462f875618ba320c1d709390e8625283a08c7f0c0419845438a86151231cc5150c71123628a8ad68917123424546378a2a2b1a31ac517158518be26a8ab88bf3115c2fc46278286251230ec5191595157601d855c8c37115c5a745d58a321752309c515167918462688afc8c1f01ec57442af8a320aba22fc45508bd036e01580da88e7115c2394193805a064a0cac02d03290c36017830c861700bc185430f805e0c3a043c029010d0226014808881eb00ec07a40f7807603da079c03b01e5025e01c8096813300e404c409b8072026a0d6c03d035906be01e81ae835700f40d540dd80560372194c03f06510c9e01f8326865700fc195453b8a2e)) (q (ReplayFast.packedGroup 6 0x15142c0812881472efc1c1832e811f0d7405380d313fe028c51e808f146e042c4df8221146a0a1c65f8a30850f114406989ff026e031c65e845101a627fc09b802b195e31b41a68a3317e616346444221937e029c06989ff026e0d740518a3d011e28dc1a5810b195e031c01183ff06aa0884011803f00720a1c51943ff86ba028c51e808f146e0d2c08589bf195e031c51883d118b60f94342435d811e28dc4df802306ba0f4451880b913b50d76053810b137e031c1ff835d01b90ffe0518a3d011e28dc1a5810b0ae6176420140a7814628f40478a37021626fc06389e9014e288451883d1196e0d2c1ff4a21814e27a40518a3d011e28dc08589bf018e32dc51080dd0ad615d464c855c94430d2c6368cb7007600ac6578355146a02e42288b250c1610021ffc3ff01b9276e51a8355194d15fe2388a208443329c62d40a793d200ec051808f146e042c4df80a714660fbc51e8a370696006c0a08cb10441029e4f480a3147a023c51b834b021626fc65780a7069e0d3451a8a3107a232dc01d802b1476111c2ab80b517c508860158caf0036008c09b8141195a27fc4a58a350442329c2288556814f27a40538c9913b5029e011832f0076028c51e808f146e0d2c08589bf005632bc00d857b0afe2c942ec80a714760fb45158a350736262c0548caa94570d2c223840093b727a40478a370216031c285ccb701e90816592858f0305023e0478a3306a206c60118330811f042c0518a3d137e00ac657850b146a0d6c04789e901a604644ff8c8d014e02fc5f9898b0ad232a45df83911475023e00d89bf0a1628d4656835b0216031c00b8011004232644ed80a7016206c4055806f129603cc4c5811f0aee28ac2b680db04d609bc507808f033608141cc8cbb86b60ef24edc50b146a326400d89bf195a028c51e833f007e042c0158caf018e15142ba89da995b05045e3894a93b7276c0794c878a0228fa4edc03f195e028c51e833f021626fc0158b250ae2031c06d826b052a276c515450b807e32bc0518a3d067e042c4df80b9018e008c643806b00c632b4518850b0286320c51c4cad937e00ac01f80a3147a0cfc657810b017215442c1801b1959321e4df802b007e028c51e833f195e042c05c85510b06006c6438c8d06ae28c4656c2fd195a0c3401f8caf014628f419f810b137e00ac05c8b250ae2031c00d802108b61174507819f04d6036c0a08caa990f019c6434c9982aa28ea64bc2a51579322665d8182990f00fc65780a3147a0cfc08589bf0172031c64489e906ba321a644c9bf0216028c51e833f017200fc0158caf0a8a15d464480ed004214240d98b7a991332bc06380f3193232225f1c0af192d142e62d83cb0621042e4df810d021628dc2848a2a814726fc08489bf0046142c64e8ccb1462331466080a3137e32bc0638cc917c6311c51a4cc999923312665c9bf0146031c06e8571198a33046578c691993029c6274cc5937e33140868c9c998b252c0588cc50146031c4df8cc1195e008c62d8337193a0cf42cf4cc7888a28ea662c9bf0046142e1e5850b146e0f445188cc386b20c42285c5110a15300663f8a3a814726fc0518c0098db008c65340a3804604dc4ff80d313d2028c6538c9c980326fc00d835d13d204dc0a089ff1296141451b822118020d1c5e38a349803040401d802b195e2c943058403996a100a110c0a717bd085e10b84a304410d76069813713fd028e1af8a37021a0d64518835314660bf41ae8a35066e019c063801b07de30042f0857518da07fc1c1838b014533060108cc0992f325c4a54cc1807a288265fc0b9026e042406383d108a232f65798cbb829e28ea64ec505146d167e1988a32850f262c1cd832e809701cc0a0804b168a15b404483070b3d028e0a380a2836303b400b80110042029c037811f14562dec14381b10156327265cc3f11475142e2858abc9803040401d8caf00360d7451a8c01196331bc4a54caf995e32c45154adb95b603ca1ffc5730bb20ffa657c1b50042141c6574cb787da28ea65ac449147532660a08c99129532ce09e8ca0996306d401081bb1441327664e898a995f28f40de8a208147028c4c54cad86e232ae046894a944306cc5104ca982a2052c4f480d313fd329e1e583d1062228c2652c301069a0c42651c3570811328603a808898db0cec1934b47820605245a380f498bb04046368c5c993f01cc0548098993b08f45174c9b86a20cba64cc151192f30144c54c9581a603ea649c383073628cc17e83f1064d32460678c40991f03445eb4bf3807e2fca646c011002e01ba2edc00d000e0dd42ed808899170dd40444c8980760404643cc5b190b0f2c2044c8387b20c42640c35d078931fe0aa8c4c874b04241d24aef84f22bba03ec07d00fe12a263ec38f02b2026218ac359062930ee11580968393072461d4c7b8716026263cc15d177d316e0158c5a97c700ac086834718b502860b380a0873b03445f140f9823203e21ccc399073a12a263bc35b078931d6166861c98e70b445e84c7185ae0a545608b0284730b045f64233846608e42544c6f80ce02320ffc3ef01e907d60fa849103fd2eb6016810700760d2c5d64bd7823a2f5a571c06715c506560db8187032931b65da80dc98d717945928005064d2bce0c18af301b931a601783431649319e1aa83df0621) (ReplayFast.packedGroup 6 0x2eea308c1a90c21038603a80b102720382608c0cb01b52ede5db80f2980717ec2ee830c971f0d245c7400f8b32003a600c36508212fe61d6835c97d30d9458c42af859a07741574be785962e2a5f2c4d50a9d2f762678bdc97c7137c1b284a897bb0eb42714b5396a628aa4c9c1991326007c63149ef88f22e4a0f2c357062106360f2818c842f00d4018821686d70dac27349ed803e008c09a4993970a330c5c9497d810a12fc0fd497b92f627bc0ac897c92f705540a889928bcb17944f6815912f52f560f382bb056d2f3615d8b74963f133c58f407d80fa0232500cc6300f6087a4ffc3d3138926c606080928b6316c417c45d18ba2050c4d849c189a2139215ac2eb0569257e4a5813913fd24d64af8143028a24d24d8c13b136117464e08137140116c62d885d096ff010c020817296bf12cc0fd464b85b610fc3254b1989be2c625a3c2d716090ae60f582eb05712d0e4ae8a07167b01ec0484b2d9622153c3184af388f2139215ac1eb05690d860998c3481fb0d8407e811505012b6e55f8ad9092f2c0c24b8b3295470da40134a9d86ce10320c6c197031928f6266825318e128e612681d716f128ce28f864915b20b44599849715ed28ae1338c22944312045a1459f895e167a4f4c4af15ed0cd60ab83348097042402549db82122bca1a9c03f18d50a1e257835282bb057414340a7819a029a4dfc0cf1729268e26c8c1a8927124c5e6419f815e067a4c8c0af18f5262e0578c7c88b302a45ee42ff88b20bfa1cec11d0739260e09c8c5691d313545964855895e21522aec1010ab91e3e12f878e8d0b00e44c14079817601e21a6c34d1679092626f809f0491198e16f8c2d15f117960a88155132117661288b5f17dd167e5bf8b028aff0b345a98c7489230b042984489891212445e54573837a11740c9c1870325142e25083a288cf044c2aa40018002000c09440c381862f7a201c3d9194906260c48be487ff02fc1de435d86c60dda1a9c253169e2c242734335815615a416c809a850f31e40668ada845f13441174221898214d2109c4ad182107fe474891e8217268c551838b1539031e09485810ad5028e0648c5c811f04045f44005811e28cc002806d0361023e047833d067e084a047c005007e028c04789e900d203f2051c0a3011e27a406789bf0056034c4ff800500d201b465780c7028e28ec09b81ff164a316c2c783cb030611242048a368147023c4f480cf0215023e0478c87146d023e65b803b195e031c0118103011e27fc06889bf0056028c51a80b904422c942bd8c008147023c4ff80d1137e031c64c8c4d01462fe400240a38206006c65680c70aee15b406e83cb0af61794015803b000a01b465780230146262c0558311164a28c41a18345042728dc2828a3c81470e6c519821314620ce40514213800a01b45f3408f811e07fe058894b000a019462740a3992628ea047c1ff146a00ec08180c7029231342bd808f0146262c2bb856d000a32bc5a38213146200bc592833914660e6c5fc42138426331c51c4213800a01b40118c67062226fc1e583a483ff00ec08180c7029231342bd808f000a01b4657802301722d1c228844f146e28e406f8c831461037e01783411649023e00280650036023a051c00500ca006c06f808f827232aa002c08f01a2033c4ff89e90292040c0028a350426262c03b80a3146e0a1c061894b027207fc5198cb917a907fe19a81b081bf01dc081814917a9028e19a8213131602ac0028a35011e033c4f4810301a227fc0a4803b195e008c06f8a3303fe28e46338a31005e0d0c051854483ff02ac0818149004604ec22681830b12028e2b280a281bf084c4c580ab000a28d404780cf13d2040c06889ff029200ec65780c703fe0cf42bd8b2518d200a4518894b0186037a19ac213131602ac0028a35011e033c4f4810301a227fc0a4803b195e031c1a7835b06aa28cc51b8a3103fe31a42bd4213800a28d405f8213180a252a109c08f000a28d41438a37019e27a408180d113fe05240588139042632d40c14287802e004408e835b00dd084e06f8a31005e023c06789e9020600ec657858d0b1e15546348337146e047464640df800a28d4047802306aa323406f831081c331440444005811e033c4f480d113fe32bc063801b00460884053894b1806084c00280e1147a008c04782210172033c4f480d113fe0524010898b050e28cc0cf838b0ad2175c2bf8328850f084c0178a31011e033c4f480d113fe0524011834d06220f7c51c813b02da198a109c023011e088405c80cf13d2040c06889ff029200ec65785450aca084c519828713162efc1c18334850f023c06789e9020600ec0118221017232bc2a282131466031c06889ff014e252c00b801101760a1c51b811d062b0d440374287818e32bc04780d113fe033c4f480230442040c01d80b90a8a05242ba850a8427023c06789e9018e040c06889ff029215d465c80f4833f01dc63d40e18046023c11080b9019e27a408180d113fe052401d8caf018e03842a28575042628cc0ff8c9c81c3023c0108023005e00b45188a0f062a119c070819e84270d4c0638caf011e03444ff80cf13d2008c11080a7129602e40818149002e00842b2857501e606cc1978b7b0706084c63c80bb1315088619b833b0b3d029e09c8075005202e408181490076))) (q (q (ReplayFast.packedGroup 6 0x30ce3868cdb0e212f6e37f8cdb0e092f6615f8a7496f30aec5b2472380e602a45508a588a9f11542a785a116f11c7e5ec871f08621c8a5ecc43508761cca28ec4af0a3929d60f184c518b10c2e53a8b8504c5039e036806b06160c341e5845b1866039a06fc0af01bd188625b86208b3b16740794ba986762c925cec33f1649028605e80a096af15445a28b3f827232823fbc1370196316a3f1c7f30fee0c943f14b378296067a553c10117b12a8e0808cde88cf0cf42334aa197b6021a11ac44f028a1f5a075c3db01d5028611a80a09537032c54d4a9f8172060a54dc10901b528ae0dd8289035521b616b886c943f242c65b49a7827604dc29249a180d601b41524899922611ec48e411b8236226213cc52b0a8103ae13c80ea924333f448c427384ce09ca485c17d02fe1dca484c143028a24f247ec35b167d22e650f8a5103e625c2457c2d904a2290a451caa908962aca285c49f0a15193e12682530db914963278524913309e41524893826a0074551488b954e269c1c58a9e910326841c88a9a90d32aac550838b135118e61b189a2873f0d441ad839e874f2c6431c83a690bb0d446208023065d21560eb8b3690970b5c5ab483f897a0b64654824d03ae197432c85a70a8e07ec0a285228b6328ac42a85b1107e2424218891a907f212c61a8133107d212e15f82bd107e04cc425843108762b4c477484b90ba22646568881115e136c1268c708b63248448585b11126212a2d8c821026630e46648c3505920bac47e82bf057a22e444588691146093427f82950b622ea258dc72d09ee1c6458d875090ab21545ce883f986e20fc21c8902986f10c421f8844973b212c0be891c912710cc48e485590aa20840bf891c90ab28ac48a8133081e105c61a8c3705922b1432c85470a42148c27c84bb10aa0aec4494b55973a2112515c8cd02fe1f2a18ac0470629135e1688a2a85bb135c16e4b1589b62d5231cc34f066113c621f853c89df0f1c27944e988aa12d458a8b6c891f1924291438189de13a4278863886f30e042478378969b190c5a684629793105c56a4b9589ea28ca5bdc2d116ab2bdc58184ed17912bee16f8b048a3f12bc28f45c98cbe172424b42dd85ba2d840d48b55045900160028b9516f5135626a8afa9a0b0d9c1814b97884e12ec5cb45d985a61762681c03500660a0a540c44b150134062588c6c99ff291c22e8a1699fb05fc40e4cfb85a22bda67cc2e50b3d33de20b8b7c99eb0b6c16b875c85d30ba4172875c985f30bc32e4af985ae14ea2a4c51704d2152457c4b0d895a10841848b0d0c8533ce266853c99e311ec4744b0d961a2fe2677c47b099511de01f803d08ed33b65838b0287ab0eac1b183d499d70d441984b1f84a22c7a570c4cd15c218b22b0c561011d33a627a8b4e99cf0d941d34add875610bc56e48cb886218b21ebc4ff07ad1f263e4817f11953396213852299c7099427f863a99c3151c2914bed85b61f3a005c5790b36002a52cc073012d0f4652689c307a2291a17ac2bf17d9038e17a8a58812302440498b3d1362006c03180e30ba107b60488b3d03da0ada661c61708a5273e0c78479139d155e2158238843b330c10e43fd84ae120a001c3fd0006155a66fc0c918b52cd659a8b5899bb13dc653446389f6118a321c4f70c85336e2608c6a99b3018c1de43a7813e0e9a66bc4cf0762138a265c4cb09c53356182847915952f660648bd899a707741554b1f89622c7a221c44318fd33465c98910999f0ec42734c4d876a12c42734c1f899a138a1fec10707f90a4601e803b0521304e2718c4d06f50da65c98c1f1825065e10c821d032e009c1b4807b08250c4e18983e6892313142484ccd86961552665c121199310ac2074ac9886a2b22663c4d9087614f2655c26905be32aa662c1e30485330e6028242973f137c5cf4cc1860a0d72127c4210b3d07e6258824f06d607e25d9c4cd09b223ba327cbb30c9d32fe0ec866283fb07f44334aff95fe2c3a212c4250b3f13342cf4bcb85c6136c0ee8bca997b12cc258885295472a74551840c983b2afc56c8c1c97cb115c5f2447789a611da65cc8e111e20eb448d45cd8b9a2242321c4210c8532de40981751091170e16885c286d3129c1b3836918b2009a2e6c89d075a2252221c5cd088532d663985a099630c244054b9183ae09345c841fd91c6244c40981fd114132be16b87b698fb31f4431824d110932b609982b889e7145c2794cab891228ca631c519159e318a654c4db16053226644883c93d313344f44ca7884a148224cc5c5093113ce24984f30c7a172c24cc65b1839124e24c8492993b0b644394c9982b22652649ca7714d60f444e54c8d859a22225f8c06717e1277e4ef814112dd32260ba87fe990f29ec4ca816113e1318e631863a91930c244644c7d84a609444264bb7819204045db4b75857e2dd25cfc4c5173d270612889c098f70d5c18b4c79898211ba636c25109a2139a635c037006a11ba190c3210a8531a60eb824d12f917b61d4837c891714541658269091617b428f4c67821e0382631c49909e20aaa62ec24b0435315e1a4820498a30d242aa4c4f86120d721d1c4df0745313623c830508d12cd659a8b4e95eb2bd414f4b8f977e043c5c74c2d83b2094c2ea813916bd308e253821a8b3b06ac2ce857a9837094426882af0296) (ReplayFast.packedGroup 6 0x4c0088b7907ca1a8c27b8c37051e1c3c5198702851f004400986a316f22dac1f280d981b21924124cabf1609036627b851e81af004400982c114e9004606b801307ca1a8c00884fb09ee2f6c06c8c330e921d4c681829304d903663518bdb05ae32fc56d84cd0c62131c3a64051997e1c0a008c6a301ae00440098b650492014434e87490cee32fc269869480a3035c0098d0300220364028426d85ae094c5608b4680a3035c009805d00b601440188035006e017c38d83e7010a1d3c3a9846d0616094c286895081b31a8c1f280131a060a4c5b28011049209b466d87490e1a0364383426d85ae07642498cbf16b209a40ba854909b217142e584ef079216ec330828f0a7605fc221424987ca2f6c38286710dea0366018803706120214211896312c900465a7864901b200443798cad16c5004656c8abf0d46017400882d10baa31cc29d8121029e136435486f701f6027c0b640d9969e192455f86a305ae2cd44f485b10a75004e2db801301af199c0bf86c28027004c13685b707ca11bc351805d006600c402f82a508b6092432e865b0cb2187c2d985bb159e035c38286e117b229d433886f30a5603641688ac3027224f206bc3e509f61a8c16b80d70de22f64371826909de1ba206bc6a3095a13341f284fb08aa145c1118031006a00dc13282951096338c13a83cf01ae286422f8953090602cc638445b87ca00cc37787530e060a5453a86990a5603644e342498d4613345a3870517b21bcc1688b02802709b420b83e508de13ec351805d00b6017c03084b516fa194432486250c1a2afc22d81e3090e13345a387010026147458b8b2f08f60b243548c1f08e609241c486f6890f1a8c38182d715b616c45cd445b88de16dc136841716fa192455f86a30d922d1c35d426d84da116c136846f07ca00cc01b83090842274424386ef01b21a62243c3e504da190c3248abf006600dc2378309084227445a686a300ba017c5a382a50dc209bc52d445b8d461b9438c8bef0c922afc5a386f4879b1334272426d88de116c02f8061090e09b434a817f0e8109b602e805b00be01841368c4902fe1baa136c5f90d460f9423784fb006609b43a98711095a11ec168826709e612642ff845f079e0f344ee426d8d46134c2db83e508de13ec22a805d006200d402f82a504da11ec364870303c61314684821a84db0f943518517006600d401b86bf13ba26f44e989c5079a0a54136863d0de60b4424c46bf87ca00dc06c86bf052a19c235fca6107a629722fcc5b708de0f9402e8033006e017c15382a50d7e2f6462d85f90d751afe01980370ea61c142fcc47b052a29844ff8a5c8b6f17e423781910d7e0f9427d84550d46145c02e8033006a00dc02f82a50e060a542db89bb079e2862362cabf0b5d1afe0f783e500b600cc01a803700be094c1318a171426283c4dc83d304f228522fcc1ef08de016c02f82630dde094c37286ef07ca016c01b806106121bac1e283b5148911be1f286a3006a00dc23786ed19b611b434186f10dde11e435c84f7099a3022237c6a3006200d423785f90d8a1d340f184cd0d7e1d3c262821b049631c437f46bf8d4632dc5f745f987ca13fc3518cdb0d061cbc35f86c70d9610845b4851c88df1a8c23785f919b61d4c51e87048bf31cec0bf868e898f1a8c01a803719b611b43a984790d6511be01a8037159a1944312860d0bf2131c23745f98d461d3451e86fe898f146c0f783e50d4600d401b84c70bf211b421084790d661c622fcc4a3093e146c0f783e507961a8c02d8035006e017c13184c708da11e43598b1b0ea20b245ae85f88d6713345884683806a00dc5c143e787ca1c6c18486cb006200dc34e808512b20b1c6568b5a87cb0f9c359868318b20f92341c0370d4600d437f8bdb0df611b423c86f50e0630dc2668cfd0cba183427183b50df90f9635983e70d061d3401b8033006a11b428283e48d0700d401b868315461d3c5c186ca95471a8c0198037095e2d1c3a3c6590a8e337c29146838d461d1c5a384b30d46133401a80370cba196430685470c26094c34184e708f2113c236873a8e8f12cc2668035006e1d3c23682d7181d1cbe01a80370e9a11bc26186c88e5700ec55146b387ce1a8c01a80370df21cac396846d08de11e426186c10d0713345888b07168d125e213868287cf125c01980370e5e0f9c359841716fa316438246b38d661c9c20b8b7d18b21d1a393c03700660f9a359c6a31656328432f854b19d231643518033006e0f9c5a883e5082e0ea41fb871b0d3a2b240bb872717d21aca674c033006e2df466fc41707cd32863518d07165710c438f8c5915aa33dc39c464589ea1912397c6a30df2337c37c84970cb619642d98acf0e5e1b046868d0b0e111cbe5958ce90e5d2cae5ac8ca10322099427e8b2a9a1b2f645b6872e9a171a8c018803516b21b040f1872d099a12b45ca872f14ea1314160821b0dce34261258c709a0f2be435146af886210fc357470b98561c2a24bc649157e1a8c24b86fb0e0633f646586fc892f192456c8abf0d4633f416f849699fb1a8c3248abf05ae14ec58285b099bf2d1c3964ca18dce32845b24cb78c922afc5a386fe99431b9c15e870892c714ac4b14c5b8e1e2f643644c59806600dc21583e6986f12ac25a84af18d61d323a4c2bd16c91a8e351817f0e91)) (q (ReplayFast.packedGroup 6 0x104a28fc267055514763c1817f10bd145620d84428a27195466e448f8e3a1d541da874a86d713340ec825305a231cc1708bcf0c620daa221c2d704d2110c244848e89d313fc13384ee89cb07645bd44cb80d62e1a1ffcb8512250e1e25883b50995002e25f8b0080130b445818ad11585001e0dc800b0ad2025c00380090b39026e1c7809a87030d3c1cd83fe85c307642668253196a2d7a117c4ed0a3d08b61c081dd0a2a12bc26882510a46194432486530b52183424e8ad90a9a08bc1168c6d13820abc17082f9015e0e1c0de8b8e89b312bc5dc88ca89ab048456944d385a22c0c32c8acf0a8e1484276848c898f094c014802d03e912e6014802f06c612c41d6837a85cf23a43118b0e81e310fc078861905cd12de149851285cf10fc17344b58e7e05fc34944ab8986079c15d8bd503322802008c01111f90c560088314892f004444941978022065a098c0110261072e00881ca804f0044013406f802201ba249c95d03e6286a243c4d50c46331a1f2c01106b62ce21a3c03f07c900de1a38036861f05641874467807e119a11ac3730469121628a84e888e712dc62740e3875a038a06fc03901bd11be25a8b9488bf0b7c2e440db8202036a22ec137153500d61a8803488b702a452c41f9893607e2170c2e1183511562618992888f12cc5e2444385ae2b6a212c4b117f10f9e4c5844b1692085a06dc0c901b50f9605c8ba887bb0dc40b04037888e00da1e7c2f314ad0ce615f822085bb010402383a105ba1c7439486b50e960eac1f2841d0d4d0b7619c83cf086a0f7416e86ab083a19921f2c04100860f921e7c3cf06710f964fb815113390f760be8338879f05f435643398e4a1ac422082dd08820104187899f0e2e0dcc6298930861f011c0218151061727d41c589f885bb011c020888a851f04741ed840884bb01dc0a780c6801f00f400781ac849f00a45ab40f5829203d210dc2fd06720c3a10bc159030506c61ee811d1945064606981650c1d05860588b3e81c70d8c267839280c3018448f841d1045018620d84271025017e4e5814112b9017617b80e280b7212441582df105901461da83ad118100de08683ed02c210045a5855c806b06c462040338a5e1314161403183ba0b72008c6a300b6017c12e8cdb00ba0184008868f02fe1cf2008c21b0022077416c84db17a218c43318051095a0a3c63640118436014412882d90022016c02f826104ba136c1278035006e00c43a4830b18661af417686f31422290429c845d185d00c610d805104a2004402d805f04c2097426d80350062085c58983cf084900c6018821b00a2094426d86b918e21aea018c0510966086c0eb82510022016c02f826109b6145c0188035006e00cc507894b1462248c1f2819108ba2cb41b686e487cb09740288cdb049e1bb451e8bda8067086c028825105b2004402d805f04c2097466d824f006600c421283e518660f9c34744258436014412882d90022016c02f826104ba00cc01886e30cda0f9e1f389c312a222bc09e82b114050f9e01980310a5624d415885d087cb0144259821b03ae094416c801100b6017c130825d09b6145c0188035006e169451c81910a9e33fc2d08949142614ac55f836d142a1c542228cf280a3004402d805f04c2097466d821b09b6145c0188035006e1d34028870f0e922c4c37786c903ae12e40c8864f1292284c2a7836d0e31014610d805107a61bba028c25d0436136c18580510d91097612e801100b600d402f83e504c2150450b43e5849e1d4c128821a84bb093c3a9821b04a2150412787530436004402d8033006a00dc02f826105b2270c1f286f104ba09bc36582f90d06174c3a7860d095a33fc1e643e58062004402d805f04c2254401989c30436093c3a988af006a0bb414282b10d3a04f4501425d8a82093c3a9821b09b6145c008805b006200dc02f81ef03ae12cc0c8825d0e9e291c4a8892507ca18cc38d836d0c550f9601a803718d611b42558af287a7099c5e543cf98e21bca10dc21b0022093c36f86dd099a0c2c35b83d3057a0f3a1e9cb6504350f3e3678cbf0da10c2e008805b00be0b0413082168437004436e8011049e1b7c10d8c590da9086e00886cd049e1b7c66d86db00b600cc01a803700be098410d86b70322094c50b8a13141e26e429583d31429086e008805b00be098412786df099a00c401a84c51626086c36881d50cc61b3a127c3e705b20f941e7830b049e2de46818293084a13dc37c826d0d8110964f4830a849f10941e7824f0842125a127c425049e13e42cf830a884b0f3c185871309ee109433d43e78616004436983cf0daa190c3248abf168e1b3a1f2c3cf061600441f386d30daa1b443218649157e0f921f3c3cf06160f9c3848b6f0de613dc67c43e7861612bc1e4424f879e0c2c37384f7049d0f2617183c887cb2bec36743cf87ca0c2c393841707ce232c00883ce87cf12bc5dc43e58e4e105c18584af17721ccc00886d9061618b4582871f0d5e0b8c38543cf8dae14e437d430b80221b74185872d0e3212ec01980370e061d1c29c43c983ba2c52185c70300221b7427b85390cb2151c6538698835306a4425428f8dfa0ed437a40d788ee1212009c0fb02e500461f286a30a2e00dc0098011170a2de406b828f0e0a1d4c3a78711168e115427d82690cb218ec1e38738851f) (q (ReplayFast.packedGroup 6 0x1bbe3c885230c922afc56c82ad11a22c1446645c98b9204e437746cf918e206446841718d9e05c203fcbdf011a01fc20a46fb8dfe1bec477482f972e2272003c0ad000d206621d88c08fef2474481843b11dd152621585488e2f226448c41c38942129403e41bb8376070c51146c38d861c5a3c8c4af17311e0e0628c808d6f01cc35b46b58d6a25da358c6b112611d564cb815113e51d4e3a9881288030fac19e84008ea71ffc21d87e6892f034424b4751976614da3a6cb49177d17e642985f910c51aee48d89170a7211ec488466d89be19b2251c47b0d75090e25182428e97203c3d48a3d0f6d1d0665f88b2846b08d429a84a108191a3e3e38813101e1f5c1b587808c9704cc59444e584ce318a159c3b5083218f211ac5410e821d2c594813316e6287c5aa8c8914f22ca409984cd024213943b487d705b6192c534865d056618343478781168608d4005468f899a12bc3b482db0c962bdc32e84f509f2183440583690d1d1d2e3a085410e9a29e41518a790e9629e456a83bb14e617fc213813b11b21d3e469843b0b851d36467891f1236204416884cd160629e432c813b159e2f9c45a47478de624723a0c5410e821d1a272c42702ea20c225ec4bd09c91d2e3e38749884e22f2151c06111c501be151806e80d701ac66c4747955a11245594741888a1134557473f995e204a39eca0b02762aca39dc8e3010a219a39cc739136e04e449d4739828204dc4a34539916a245c29c88868e6709a4459472f8082011c1d0472d85d6096a0a5c13502951cae546844b150d1ca60bf87648e4f110c415471f82e60ac40b6471d96b222da38dc8d3061223aa38cc8c911790a861668cd280df0a84037464189f6190238bc833075620e238ac3db13c11c4e09982c68de71bcc38483b111a91c464f0814112e11c3e451844f088a2aaa118c231046e12a2379c3b50e1102be03b80ae8d2702fc63b463b8de6270a2cec6930b3a055431d470d92ca05044ea43e793ae05044b340f5819a03d210bc0ab042d02be05c83e6813702bc04d436b89620daa07ac10301e91abe08486ae836f0d541884193836e064a083c4b11825000e08380028e1713e44d341f9892a07e2127c0b1049d149627c85248e1323cc1d688e282bf290c501815f14a11c1e1678bec84830bac12042f382ca017602e82f314851c1605f8cba89c32a542708a468e07113c54f470197be1be237fcaab156a294237ecb05160e0f32368cc0b09cd125e36884968df70844341c683110221a237cc90913bd02d61588abc816702cc05a8a4a806700cc16246f7895e12c43ef46f580ca325a36ec6f50dba26ca37ac6dd027224da35cc6b9028224fc0a8892e8ddb1bbc0a086ec8d8f290c4f58a230d8e270a379c14112a11bc64b4814113b113862708a8e8dcf04dc50346e38de2294a36cc5c90dc604dc37342f385e628b2313c6270db204ec0a289328de3288c2388a488aff0a542bf46ef92a225cc27089688ddb270c4f184e113b11bae67f8a528dd32c9c09446e7938613844f146e593b204dc50446e38b9204dc4ec46cb8d96270a370c9c3026e280a082c35b15c60f12003c105000d1b7e2278c568dbb04dc0a089428db71b340b946bf80b20154204420b8d861afc1d68836800f0a2400341b3823a2f82012c0250365080610582008db3189c4da813912711b5e0ba884308f6210236ac791076a1e5a369c761076a1da2340c3b10d010c4e54e83128da3005409a462389422e32199c5ff0c460ec43e8421186a20cca101c20304211b3e64a81728d93128461142258d9229520f8c1f1044a1c8a366c11919291b2e08487f68d930bcc53346bf8d8620c231dc15912f1164e2c98a548b6f02dc35f459385ee28d21eec63b11b5055e1b788da82a716dc2c940bd808202f20a6ca0312a20f74523414b829605340ab815312f11b1e14580a28d870ed41d8882e8d83010405d806e8d7f02ac05c898c8d7b113c52546bb899a33b460f46b9935605444ba462b90ee18ac43c46b79542327a35ac15902a226ba358c15112811abe081811113591ab601f8b9c847b08f40c446ab82ca03fa354cc850e551a8e2ae8bb5011d1a7605a85450aaa15942af8c9f0756022234cc3df01c91a5608c831486f3071c628408381060de20a6c9e502a226120a5c14d029605244bf4007844e001a349c14b0292053c4c0468f8d1e20a40bf875a8d1f05f40ba87a88ac31584043437586ea1a3c4b7836f12c91a3e1b8837315210dd6547896906ea2aa21c5c98f07162922341c869071e0e244cd4493892628fa33dc2f714a919de56288188ce30d541e240279a0a009a1bbc4b10c1a17bc1bb8cd509c519b60f184c3095114e65b885388023010400845d785fa175c2ee8bf70651199e0c5819a8cab0d0460183b68ca7032463f464f93461384173463d87f2232c21883c083d3137c0f445218856148459d45f9876a17e205ec0bd00dd18ee23d88dc83d3027c0f445938b262aaa315c885075a21ea311c3b507561fb22ffc80f0fae0eb43f345f9875a215a2e9c95b02822722028c051117e2332028c051117a0ec445d45d1886a2aaa2e4ca031412138450645b78896112455242e385c6323446842e3993a0b8c16f886e896f11e425b45a5838e029a2cfc3d918f516764f38151130d153e03680690811152629a85218942) (ReplayFast.packedGroup 6 0x4c03f8223187e009c4a2842b17660f841f18b03060a035432e865b0cb217dc2dd8acf001e1d143a18903113a24543fb88ef1166135c28f8325090e0b9c63888c309360e5c1c981a501de02b41a4804e801f2c0c32c8acf0cb616ec32e8625128a088c100800f0e621cd445688971202239c3318b8b18e2230c30d81e103be048c12b825502060c6c190400f96061964567865b0b7616cc32e86250cbe003c23b82e708ea186c0c688950e42069c0d2831d0646198c5c58c7111860784091825701de150a007c4b5113622c40e688ed04ce147c638829510960494091849b03be095413a800f09d60c7c17f420196061964567865d0b4e30b432d85bb0b66080439a88ad112e2404134866318e20a5446181df04ae09c40818a2084032c0c32e85f7128a088c1008207112a10ec19280e31121081e665800884032c0c32c8acf0cba169c616865b0b7616cc44d88b104ce0a5442588c318e209c407783fc80ff30fc0b782ed16061964567807f110a21bc5c5894508560eec09d862b150507fe13484ff175e17042d7407f96c218744464013802601fc48382c911a2247c48e88b703fe228448c82690546305437786510c9204842d3862515b22b4c61688f310ce23a423c8b930e2d07fe13484af09f20a54385860280ff004c164807f119a233c2668b030cb2151c3a48c1480ff004c0ff891b122e0b244828b050cb22b3c32e85a7116a30b45f38b3310ca048424d807f15a623c203fc4cd05ce193c03f8c71113d07fe00982c903fe080448a8ac50cb22b3c2a384d50c6d080600982c917661fdc29e86590f22237c2a38ce483ff004c16484af160a19642a38c15082e2b3c2668af709da30a4156407f88f211ec6684013804e1504009890711a2247c45b82cb14d22a3454582c7058a0fac1f48a7f091618fc27a83fe8027150461f8a69151a0b1c1628013040e07fc1b284df013e0804122401380fe082426684af160a2bdc32c84ed159e151c10a80130d9d085631b848d0242084620b840e8413004c3fb42078d7627bc29c418d915a0b9c4554013813e2b4c5f4812f0996004a03fc07f119a0634442407f82de0b8c58186590a8e01fc60b41cd97ce22c20e1c4ff09c906ce37389ca832f1d04431418d8e662f2a0b9c8f1163e238203fc79100fe0f243a4416f899a2eaa05ec0bd105e237a05ecbef182a109c448407f8f22148a03dc885110e21fc444887b15fe305a013c02707ee01ec40987ff101e01fc571854f0fea09841e380bd02de03b434a8ce70ea618643a840bd8fea1334090813303661f1c1eb8811095e13dc67d407f80f6009c2028bff00fe332456988330a82085203fc07b101e204c2668207032d01ee013807b00fe1afc571854f04c2098c0b7811918aa1a5420483e50626339c1af835715d614042168ba304121ce436e83e70e1a0e2438d88e480ff01ec013840519922b4c20a840f047e20645ff854106ce105c1ed81ff0fee1b7464d8709182a0f9c3248389157e2d1c455407b804e140403f8ae30a9e09841318211098a01ec297407f8a0204cc0908027080a2aec5ff881900fe2b5437c839d06ea236447188e10e9e22f203fc027103210145ff8501157604cc20b8c8f07b21bc4388818d17d214240138819157610142038133038605cc0b380bd039a0a0c03f82e3058a255a0e1c407192906360ff87f70d9e1bcc26684d280f7102c11882330db5009e0c6802715c609f403d87f5101e31dc3eb85010386047c288840906ae13845658cb0838720cc55c407b804e2b8c0c6850118ee01ec62a816d0a122b4c2828c05157217243fb407b804e2b8c0c68501082a2b4c0e1873900f614444e643138c4e070c208427d831a009c216840e831b009c0d9812104fa0c4c409880f031a0f5e26682d100122c143d48659159e17543c084910582143c1404313804e06cc571831307ae2f7c38843d7862609f401381b315c62f7c4b6852b0ba50c4e13e802703662b8c2808bdf0df22b8c63b812107ee105c1898be90886240c47c85b111be22141e382af0b8e17142d3860118d2218c24883d71139110e376851117d204cc176805c8627141403d427d804e09f440987f51022203c26684af09ee33ec0c6427d8a82009c108c1b315c610b43804027804e3324108423f8a82282c39e81370e2908462a0802715a60eec1088833042b17fc5554211804e2b4c2a0840f07b60eec3728cb90f22105c2918649157e141436c8915123a1fdc5974027804e081e2808aba804f009c101c813101e13340cbc8111026048409987c70b86134c5e48752831b04cc3e3417385da05ca03fc8e311c222f422188a8804f140455d85010242009c03f8b43028a050453c8c8f139501fe3898027826614042038027031a04bc54e840d0942129c3118c53032e2bc403f418d8a02009c647840700fe1424140407f939605044ae86f500fd009e28082c5004e0e7464780d104fa2e1456a8a9d081a14141dd8c9b0d92310460281730df61a0c16481ff11da23ac5b388f2804f140401386f9041e085420283130a0a11aa013c501004e1c44162840b0a0a1424141820300f6137c17682e312c101ee1dd86ed0fed009e1628207042a1b3403d83d9025e102c6298c05095205cc1768be3047e0634108802690672b4c3a94819818201fa37fca070dce04ec4e583db14f1))))) (q (q (q (ReplayFast.packedGroup 6 0x8043ac82150f1603bc56188c3052a31c41398793024203b4125818f0856251420980790d9108563d087970aae08e43c984170daa18f2100c7950f1e1e84168879703fa19645678b590eea196c30285bb04020b543c985570f1507e624b83e28123229c048413983f204e2048c0910429086e67583a0842b21c41658874824b04940d94211895e307a106c3650745082e5848bdc84131c1c103c2d10ebd080e10689b0815302a435b420188662c720ffc0390d3907f657d867681cf0cdc07341ed868a175a0a8c0c902a2276a0efc5510b06086a0e8c0650789073602c8053078901e603c8c4a834f1b0c0d341c38386107420f8834838720c42138846800f001c4d241a7841621120a1c02b005e2752060c9c30286293a03ec0c100f9000e01d800281230b4404841a5875629bc2248a70832f047c204418d877629ca0b9c17f001d00ce21580330a6505be1d8863c827b04cc2a441398a2e136c0eb8628826328a453189a9000e27f2092c0c300bd048e1688cc701de196208dc2d109d1038e4ae8139140d02f6098841481230b644364085878e146413384ff1785009e14a85d880270b34116400f804e003c009807b857a0d82007c00f0026204c013807b0e961e02013c00f004e1f1c00788130ffe004c40782d1160a19842a68659159e051c042878104a60b841b585d518ce0be2042c80f05a22c1432c8acf0cba183426684c50472155c16084170fae1edc258866316c207543cb836917c6048a028c7e70bfe18e2013c00f0f8e1ea41338813101e133400987ff004e051c1688009160a307409083d3091219642f48acf01de135c28f87f50936251421588330fce0f843eb85ff060a14fc391837a8027003c408880f095e204c0138085002604cc6568bd50a821e5c63e80510f010216042800f0f8e2044409880f099a08442694085801e080a009c00f10221ea4007873f001e13e440989e9101d003e009800f004e238c48e84b10266021403d88670e76094c05e88a10122148447d842303fa22dc2608baf0b6a17bc2d38b0b18d207ec479888903aa2f8a05ec2bd195a07b412d894a812322dc48e886704a61cec09988e311420a5405e841708463004594809111f61d1c1dd894d12aa0f8c0e8811a817b247443382530e7604cc61c8c3504f21cb4048894e810b04cc48e88e3123e0a8c56988f30e8e0eec1b18541010a219c58585ef0ca23052042c91f026624742588bd5114222dc3238a09052a099432885250bde04f41be407f88560f82018c0311605004e007801300fe0af415a813317aa07b412d8c7d12bd01fe009800f054e01fc2d8889d00f6218c04288f911662ebc3628af8810b04cc4a2842b08262ecc3a88b2311be129432e865b0b4e16ec4598c69109631c444281a30496090203fc00f002601ec656800f026602141648b050cba169c3068ad300fd021661c800e80ff32f42668c7d09ce17342fc862b147a31a4454407b82660afc0f382b680a30b6431a84b70df900c61648c388027003c0098133195a2b4c2a0825b18fa0eec03d8a4b197220fc2fc4013801e04cc5698bd500260ae403d401385b232a432e86590c1a151c05e81731235003e01888d1001e231446684cd118e0f1c009885104a612cc4528c3f168e09b432e865b0b52183430284e707521f245c8887317d21b3c4608487064a0a241fa401380622344009800f118e131403f82c1117a02140f18be300a1021646688d1114a2d1c32e860d187e22f425888c510e60bb412889c1145e11e45f88b93062e1c64532407f80622334468800f118a223c4528b470d8a2eba018c07f120e003c009891d11c612c401888670e76076412981fb0b422b6438e403191f6238c211891d098a0214160803103c62f8c22a88f30e8e244c38b836309f61882018c8b7111209440188918810b23ec1e388a10a3222dc16581fe80ff003c009807f010a240c16888d909620dac42d84c503c62f8c47383ad01c60b0422a8901094623fa071c8f505a2225c13388ad17621262042c07f001e004c09280e305a20f1c0b788df10c622cc0cb8423097e021422f8495176617c42f68be882df1334582865d0cb2169c5678c2d109e214c1348b33084613cc0ea849b09f61474260837717c617e2092c07f0a32003c00984c503c62f8c5d98c3f024a08e41608455082e2c0c32e865b024623e44598915121e0f1c1348640824718942f78123078e05bc0c683ad0c7211cc486418d87ba23a446e416f915623ac13484fb09e5049626281e317c62ecc5818659024a03bc09188f8824b226c44885cd0c722252091c8d711ca23dc1d6863881df0f1c0e1407f82de01fc43f81dd0cc622b203fc2e302de1464007801300fe21f4442887910de0f1c1b5826903fe198c42684ef10d6075427d82c108aa220a071c8f911ae0dac42c407f85da0b8c0b78b030cb22b3c32e85a916c20abc09088b304a22b7c5dd400f801e004c4a288c7117a2344028c8c100a218e43e4400f8026003c48e88b700fe155c43381d904a62d642e385a712fa238a03fc013001e009c45b88a1052a09a448e8907128a10ac47983e301aa246403f85c70b8a18942d98cf111d209c44e7891280ff22dc1658ccb1585003e009800f187e25142ab8bb31606197432c85a70bee2b3c0cb8c2d10b630b4430885708760c940718852801f) (ReplayFast.packedGroup 6 0x292c2ba80c30b1218ec0c14003803e29340008a03036a01a40a381cb02ca059c4f58a5102b6263c1f6844917c20f7c05583cb148e0d0c001401f8126055c0008a0302ce263c0558a51003e27ac0498293012e323c4e18147001e153c1e5844b1496030c4a8863b00e6028c5f58295085e2a9a00fc0010d9a280a000c1210002024c0da806500da051c0598685131e043c055801f077a310c1c18951140a327c5288029042e15a42b38445089215545278a4d051e012a00fc0ab021e04840da806900ca01b452580d30072023400f801b07062efc2b485650aaa1624015802f0356270c34c8a46807325445028038803f023400f832e81a70d0406940b380020e045258093036a051c0ca8c0502422814087838112a202cc0148a4b01c21a2c10283b3101d012e20189c3148e032c025400181d6280c5248093052606d4032806d028e00044a88a05039e263c0af8a4b0676029c07489ea839f043c5fe833b007100060008093021e03ac5018a49007e06d4032806d028e310c602808d1496263c2db801b001e0cec0cf84510ad229342aa8bd70a9e0f640a140018182293c049810f01d6280c524803f036a01b40a38c0117f6292c35e833b017206ac10285890b020002075c15b01d629240328bdf12a22944058802913d6024c0da814707e2072c0b3898f0722327c2b4857908ce194c5268c8f1385072e049815785260172075c09305260bca074c16900b9024e0a38a2d01d2057c0498a49149602e40e980eb039e285c016806500da01a40e58a23007a06d40e88a4f01821af41028111021229344e181b1148e1bac236815683a306d40328bdf140607440818111021227ac5268c611385074605c802d007a15142b280f7966e097a049ca2d02be292c05c81d301d203ac0e78a17005a019403680690396288c01e81b5028e03dc59285510b1e16540d58bdf1406024c65283df07961b2a049ca53142e291c2b981ef012506ae52780c10e0506562258a5082bf01b40e840eb94a60d241a28a4b188e291a074ca2d01d603a452840eb8c7628145778a3e81d328b44a880b1039e285c016806500da01a40e58a23007a074c52981b5028e07fc52680e9068a0cfc5238a49060201b4641815a81d3051c0da8a2d03a6294c032806d00d2072c511803d039e285c0168951016207fc52680e901ee0b245928551040a15c42c38b45088a293c0758a0302ca323c4f586a9138503ae4a88a2d00ea260c24980eb1386032c22e8b53024d03de081810913d630f44e140e992a202c40e78a17005a019403680690396288c0c3803d03a6294c0da8147148608ac4c781ab01ee27ac0b18a511406281403a81ff149a09e413a8109138606c452386eb04e6157c2ad85970b0206541358c6101d2293c1e585db02bd09e61a48345067e292c5238a4907360c0464d42758456263c0588a23007a1514102855308960b4c0d78a4b07021b8a0ffc1110696112410240f7828e019403680690396074c0e78a171446254452180b114a6040c14581ff149a2eb42bd80f707da29420ffc10301da290c4a880b103a6294c032806d00d2072c51181cf036a07fc31d86c704e30f2c0cb41ff942e00b401e81b1148e0d1459285510af616540ff857314062bbc24941ab9486254405881cf142e00b4032806d00d2072c5118187007a074c52981b5028e09c44f58103051606ac2a985990a8a15f41a5834518be293452381b1138509c60a381b500ca01b403481cb03a6073c50b8a23030e00b44a88a430456263c0b18a0504e204440848a4d1922270a139c95100ea02c46458c61149d09c60a381b500ca01b403481cb03a6073c50b8a23005a29440588a5304e216340c184490896293463b8a4a84e300f42aa8bf30696292401a8a4c845702c4511803d14a601cc1158c3b0ad2166c60381ad05161b8c4f58035149a0444666410d93860cdc1ad8355069e293452383d11492043417e839107d60c9c2f1856d02e603720afca0302be04a210bc0ab0e9a085a127c1c70d5902be0848137015d086e00789ed0436326a123cca5148d08f66528a48827f02cc09f807506e62f4c044415b949e0914060808102b3003c3b4414581021da209dc0b90156292c008898e81a718fc523409b931e30144a8409780ba2af45c0805d157a0ac4516810f0182293c0408167131e2944055824f0b12159452882ed0446116c04d809712a2292c0388bc68183293c060813b028a28fc501895115de0344069860f00b9034e5278a51088a003a040c08113d6055452840b5838206f450b823d144502060a38a5102b2053c0ad898f1406290c0698247010202d409a4261820604244f589bf1385097e602898e849f111410b4245888a2942120c30b130108fe4b8844912d508ce1b980e0810b01dc06485890b1615942ba85810ada31942ae812701b6021404741ff819a0a2c079403980e600e4058802903fe0812101c44b14f501f6101807c845f08bc007883a845f05d43fa41bf86d606fa116c25310a6094c0bf8778837f133425981d905c2094c2ea844705f2139c0df8349021e093a100c20111b108565678547045e0a82100c17f0fa907f61bb861680f31e5c3cc80790f3e07f43248c3083fb1e3c3d082d1157e2b143cd40798f1a1e3c3d082d104be1e643ce81fd099a196c32c85b30b762b3c5ac87750f2a)) (q (ReplayFast.packedGroup 6 0x212402d882d045e00bc134882a805f21145828659159e19743b48831084613142668c1d179617a441381e317c60aac41b81a7093611cc1bb88408053009411788451092133402d87690a26211a012c8490ed220b4012884703861c9a012c005104a131459d8501085607e46644005908a001441681d910562ccc2e58661003f2d1c4244005800a20ac422825303de096c00085411092209c16c8a3d05e220a415e8a2e800b2124002882b108e21143b48b470cb2151c0e18c14800b21240f588450ed212cc12981ef105609b451e82d7052620a437e82bd0dae11e413f8221056e0a04260846915ce034400283df156e039200ec42b05e9006e26682d1037e2c42008c0cf01f500360298059078a0b72000c00d1496006c000808100390036006801b010200043b0400d801a29340088693131d00460088a03001a2934000801f01f227aa00fc01f12a2003452680111406056c64789c300360204012835b0812065c0358383157a017415880a2804b007c4a88073001a29340088a0302b6323c4e18417075202c400d8081124e24941e583d902a2023c3518561148e15ac25f836d0aca026422d842f09ba330a00fc01b0022280c04080010186292c00ec1950ed1006e0088a03001a293400080810182323c4e1863b0186301451f8a511496263c1c7844b106e0e8407c821b109227ac158820d1486209c19a82e50af2317a008c00d149a04840258011140a1b845eb828f003631ba008c01d0796007c0068a4d032e004400f800d149a1444529808106b60d5c1a88a4b148e29240008769180a1dbc4c7838b076a067c0f68568803f00345268001003e2e244f5401f945a004401c800d149a0004130803b003e0d6c1ab835f06a2292c5238a53149200bc1bc856901ed007e01c8a2d00760044025800d149a00041308081051e270c0158769180a310c4c78a4b004a007c5db815d0af60a741d78b24804b00ac00e83cb0002098414a82991822024c2b84011803a0f2c0068a4d00022544008811d137e27ac0128a2d08120034526833706b60d7c52585a514a50096000800d149a00444df89eb12a2013419b835b06be292c52980a7038206f450b8ae714450046012895100ea04840068a4d0002098404089c3019600dc4f58029009a0cdc1ad8351149629240a680a70abe156c2bc85650b0203cc4c881270022263a026c00d149a09c400e4029806e27ac4e180cb004a291c4a88075005200e400e800104c20204516804d19660c1c032803b019615bc2bc855508ba0a5c079404d8abe01b42bc801e806f00345268001171100964a8801d079600345268357004a02144f54025801a29341ab801d079602042a78197145a013401b8a23004a0c42036c55f0ade0a5422e404d819a01d42bb85590251012e00e80010102293c060876908321d8201cc00d149a02e40588a4b12a20d6c621401d8002020400e80c10ed200741228a4e803b0034526801d010200041ed8729045d007609086e11386032c1d2856b0b02007403a807701350076040812880230a641658a2d148602d42888a52801b0004528800d07da27ac4df80110dc218ec5638a3f03220172008c00114a211240a2400d81022944224883d000301b40078bf50096263c0008011023a047c516805d1386012c4c7816714061b8452883810096263c05f800d13d600040a38a4907e21574553857d0aee09ac1378599168a28fc50b8039039206840cd8667144606ec00e8185051206bc51586e3044611941cc80a4801b012c4c78001028e294404b89c3022a01b409d80111496112c6308a4f001a030405d86c1062a0cdc1ab835f1492291c1c482fd06de19541db85910dd617ec08785dd145a09ec073400d8096263c5288163140605a404b89c300da045400080111496112c6308a4f0276290c0a38951140a08cc1b9813f009a0584006855f0ab6158c0d885dd0b0216b42ef8a4702560edc214830d05520e341c28484812f012c4c78097017202c4525898912a1025e04b804b131e058c5018137021229440b48001028e060c02e84490896045c52680111495025e08480d50096263c52881631406162c2c6856d0c120e941e58097149a0f4422484010479025e025898f14a2000408c8011012d012e025806d0a122af2025c06d0096280c05786cd13d502be52880ed001e012c501806d02b6323c4e18173012a051c225871f1496030c4a880a3015310bc21a88088147327c054856903de15bc161826b01b501b60368a50812f292c225800e81270d1c06f8247149101b65268449001d012e04a812102da30f409089c30dc2032c025825d14a1012e02589eb1386032c08481210dc202ac0a383a5079601b45df85650b1229440c180af0892292c526810d010901b64e1810902421b841d283cb009627ac055814700da060c52880af072211245258a49149a0d3c042c119081101b64e181210dc2032c03b81470dd1012e4e181210dc202ac04a8147124a03b40b582c9010a270c065810902421b8403b80ab028e060c02580658b0a04a2025c9c30212048437081470ade15e41d28c1101ea007c1e583f904d60a545268a2d023e2684204403983de083c4c18950806f0a2400fc1031781000e0b988208003072c00189c30126007c52681130002280c0a3816502ce27ac528898f07da112405580370ca6) (ReplayFast.packedGroup 6 0x20661c87b280fb12cc12986fc80ef0074408407381720e241a9406f81721b7a02cc80900b22012019c03300a501ae02c8bcd00d60bac036c0370ffd01ae02c8bd5181a2f3202cc7ff0f8a016440387b50a2a080202cc4cd0ffe014c306803300b201e202bc7a7008e197402b8807006601e430684cd00b30944626820080af011c60c865880a71974023cb470f6900ce100860d099a0ed432b877f098a18346138479076a12c42fb85ef044600dc0a384cd100633bc4008aeb0c7e339c3f2843506c600cc39181068087106c1da84b1099a1854318864908a6139c2718ad70696044405b81c5174d01061d8843515c100de0be801880531334014402f8fa605fc1174013895e004c10a8633089e31b200cc76d005e1dc400c8649157e1dcc67a8ac4805f1dcc017807909b600dc174853d0cba18343b787610da6340201bc005006e1dca017c0050ee600bc01bc4310ecd00be017875700821d7c01b875b0ee60b4426b85cb0cc233cc3b7402f898a078c021802f0edd010e0028773086a011a017c773099a014c0f18041006e1d6c01782070a7a196c2dd875d05de2d74425402f800a1dcc26680410496081c021802e80a70104264876d09be1d8c3b78773000a10d429b8659159e196c2dd865d0c1a17dc1d880370eb61d7c133875d05be147c42584890936335c2388392808300143b980530eae0afc3ae8cf500ae0ce457284170ede2d1c32e85ef0082129426f8763086a0ec402c83bb0b2614345758305084a1d8202cc4c504620eec542404180a61d5c15f875d006e1d6c13282950ee633d43b78b470cb616ec14681a30cba1834266800503d60104262821c80af1dac3b780370eb613f40298757057e1d743b984c5095a2d1c32e861f00ae01cc0c7846108f61db202bc05316ea1d5a029c773006e1d6c3ae8a3d0edd011e5f18762806f00143b9876f099a00dc03c82510eba2d1c32e80438c1a31343b040378ee61dbc3ae8b47006e1972020c7610496313201bc5ef0c3e00dc3ab81e30472105c16084c50aae2f8c3b284550ec21d8c3b5836306fd00de00287730ec21dbc2668253189a18c455f8b470eb900663b084bb0a46106c002400d801a02f200bc00d00dd005600a8a8908a22a1200ac44915010036006805700c9003601b8019001a00540bb8736802b10f42198724801b014c02c83c3003205dc39b8725001a011c0208043021609041f7830f1331003601b805900a60efc0218041002a00640468147002e00345eb86b900d6123c21c84410e4901ae00c804100861ac40a086b480cb003c002405782fe006202ac4cd0da101161e08536805331cc31886b280331a6c33a805500a6015c02c86a7168e133432d85bb00da312434b81a90cd63424346802900ca1a7c00c84c500d6011402080591742331462184df0d02164a039c1e30432087c11b807c80db01ac014801900ca1a7c02a80170502155c07240298032019434f805500ae0a942818490803301ac032869f00a6005400c80570cd2022c0148ae5033a098c24940298cea1a9c334806b00520b2434d8253096628f437e866f08f2140c032869f00aa005c00c8057050209fc072819d044213041ef846880d701ac036867900520b24032869f00aa014c020804300ae016403b8669058231240398659159e2b0c090816c80ef19d4036867916b2172c33080738cea1a9c5a3869a80db019434f805500a6015c02c82bf057a1a9c33a8669189228f434d406b8052005c00a8ae900861994020859c805300a400b80150082010c5bf814b0cc900a60148c390cc900a602a80530082010c02b80590052312433a82a5052a1792014c06500521a7a032c06b0d4e019433282db002e005402080430eaa167409a82b112f501ae03286650d4e10e4346406580da0194035867480db0104021816c80d71a6c3538b470cb2151c5f7866f159e197430684cd095e014c00a84bd08de19a4599869103aa130c5c9819908f2023462e83cc80cb04cc33c405d899e333a02dcc9914f501461268786809b094403c404b916605fc3dd40399476112451b4037839a1cba019c4cf06c60eb41ca402f8cba14ea014c17d02ea00a200fcb9f0c1a31b403c401d803a05643ff801f0f8e0b3c01487a90f6e0b542dc80ef006608ba014c01f003a1244347401f801e00a43d482bd01fa007a014c01d10261edc5d280290f01007e0ac87ff003a204c21f8b210f6d0076007880d003e1f1c01781eb102600143ff880f099a0b6c278865d0c1a00743eb8051173e2f8c3c084c11842202a017c0051026203c26682db0ffe13c432d85bb005e1ea416a87b6805f1e5c40787d70962001440984cd05b61ffc278865d0c1a270423c85a7087e2034622845709822e4c2358781031e04e200fc0051026203c26682db0ffe13c432e860d0cb2007c3eb84b106d61e042628afd045e03bc3d4802f0f2e270423c8b93188900be40987ff000a203c26682db09e2196400f87d706d61e042628afd045e03bc3d4801d03c62e7c22a8bbc805328f440740258cc61eda00fc52b10261ffc206801d86ca1f9c3eb85ff0c722032002c845000a211c4158769038630543248abf003d00164158005104a00940f388450ed2131415f801d186a28041178831031e21245a3865d0cb6187c2d98463175e20a42558840804b00940148005104a))) (q (q (ReplayFast.packedGroup 6 0x257424086c106be29f200cc04500c229dc0368011003101b653d8147029e03e4503401980c229dc02781830b12160461e86cd0031013e366804e80c304441fb83cb000a29ec61e8c930c7e29b419e83eb0802181c30585e10bce0cac19382fb036e29cc05c83b900e61204188835914f9014e0b189bf180a017a008c119021200444e540199396281c06581b3025201c403a8bc712b900160028053001d001661e8a7b000a112c21b8a73024a0062002ca7b000a053c07f8a0680a70e0c53d844b089229cc53b80530e0a2652022c0b1015601144ae4055818e0372029ca7b07060e4442e8a6c809f1bfc62a81b28093167c1ec8ae50859011e62180e2808b30144ca40438896030c539403d94ae043c01585510ada15142ba811913e2032406d89f114ae043c55e83cf052a29a407980a1190d00b60c3802d037200f40568043090616ac02785970b36064c23e81ac80870704056822709060962018c35b081100963db802500f2203c40984cd008600c43e38077095e2bec65f865d0f0218340f180451016130c5c9847909c62f8c1994045901e204c01887c715f619642a38b6d00ed009601880250f8d010e03b87a909f200c43e3881319561eda018c81300621e0400d880e8063203c03b881300862f3401840439026203c03b80311026203c26682c9160619642a3865d0c1a187c03b84af0956202c27a8b7d101a33bc109836f0fad00960ee881309b60092019c00502fe0062018c0290f51002e019800b003a197c2a586590a8e010c00480310c86201c56e8076808700cc00480310ff600743f9843b0085002e0048333001600c2021c03300620d8c26783330cba19642fb85470726190c3f1400b899e12c441187fd09ee2c34321800b08420a1c40b865108f21e242f78cc115d500ce019800900620ccc0218813008a10bc404404580c201140378808808b0d8c26784b1072633842fa404380660f2c0188333008618e440684b108760154587865d0c1a08440e28363099e17dc1ca80ad07260c6401f85ef097219642a3841b008a191421283fb03bd010e01980310d121a1c3ff8435008e2afc0214033866600c400483bb104615042e88076801712c41058642801300c4005851b00ee02a426783330962012400d801d0cba196c2fb860d0b762ddc58f805d012a01e412580330c721e1411c82f50f561f2400481210826129466281a310961ee2024c51b00ee242c0a3806d0092002c29783330062146c03b880900a61ff41dd8501101201fc1a6844d152e01be192881c80db002c19980310a3601dc40480530ffa0eec0548929125601b430b845307ee01fc1f1834d15320fbc61e89f680db0d8c26784b10bde17dc306849d06fa2ddc0f8805c80a70d8c267841907aa2b740fe88168017105c28d803106c6133c19984b100ee01b41fb806f00a6114c30b85ef0bee18341be8b77001605f4391406f8a3601dc054803080db146c03b83bb0062054c29581a480a7146c03b83bb082e00c41b184cf066612c41118b1f0c6618c42f58abf0be60d7400e8b77060a014c40b8c7903122484512892d04522f92029c30908561ff2024c0490a5a149c199818c809300c419983bb009214a428d8077096205f400c864b046a0164287842f0cf6089402e82c90c622afc2f9853b0c5e2072024c51b00ee0eec38740318fe21fac19984b1099a00c43f7801d0cba1834271847909ce092c63680790bde006c3bd84c519de1fa4234830500920afc3e182d100621fbc00d877b0666007432e85ef096218346368079099a139c12584e308f2131467787e908d20c1402482bf0f862e4c3d2847f04ae095432c8acf0cfe19f428f849b03c2041c043855f0aaa06043f34049898a14d45d08417010500c63f8851b06660eec3f387e508621504555402997de192455f801d968e00745a384cd16060b24168808104110076266801d00320b6c27887b4803b1334018401b80361964024401b805200740298085099a12f400c801b00d901262668053097a00a400e808500da006200dc253096600a400e805300fa02142d1854717de184c26386610a9a133432e860d0cae022c16c80790ce6012416483a90cb618145a784eb159e0064088810307e610ec61c801a809301bc02481c103ee07d40ed8373011204b4381408b85f2071c08785bd0e05021626682d7184a27a4136865d0cb6196427681c70536169c30685bb0a8e0a4426380850cad01f6029801d00521334344868700fa195c3da8c2504da19640e3829b0a8e0216037861280fb18c455f804680a7007400c800f00fa201c019805300f21ed42d482d90c22200a03ec01d02b2232c32e85a90b4e12cc129843100aa0ea400c807d00f22fa4199401b803a00645f4867f00361f0a03ec01d02b20ed41d884b304a6133416c81d710aa11640fd406d96060b24040401d85b6007412485ce803b00740a3806c803b0b6c00e8a3d010a03640be807c810b05f403b401d803a00a43de82db099a13c432c85470cba18942d384b304a610fc02a834917de2db417c84c702f205ec0e3829f0b7e17f406b8b2480fb0b6c26684f10cba169c01484b304a610fc02a834913d20be426384eb09da05e40bd81c700fa19cc57a407d89e2196c2dd80f105222d0200ec17d003900a62598253079a18c455f8b47005201f416482db0032) (ReplayFast.packedGroup 5 0x31464a80e502e20bb46738ca515da001c160850704ee1abc000823f005a112454988b90e221df2016ca1d144e269455881f30059012656a852b007200f402682c115a6010c007852d1662051c1b2804902ce0bb43558ce717c60e9c196823b002e001e00081310892297c4fd8007144d01260278091013e01240f4404f95161124546404d807201ec01e404980d205c201cc033007205cc0248079104201341e987ca809332b40b989450072016441087cb02361fe201cc26b06ca00cc4a28173004a013c5cf8cad0072094c116804900b100e65f48ce7069e0d945cf8173004a251416184cb1662102401c404f806605cc03c8251009a013c3e7857f0f7d013e2688251004a007432e86590c1a2b3c6268c750f8101361b2836102660afc208852b003101263c482b30ef900be3fc800b005d006e00d877e808f002c3f0801b0ef100b6113802c801300243f6404581ca0a12019c03702ea00ca01bc0370049010e0a9800e807f0b1c002403d82e6007a01dc49f048500d65dc801c803f007c01280370f5e008c6158030803f008c1b287b10f4600943d6801d003612c41da865d003e1dda018c51b0a8200ae162800480471e8c00587ac8033096c0008079009a0142008c00b0f4500160028a770022112453d4005800a27c40158031140e0064011805f14f6010c03240318032272c09b8023804629cc10180248047008c503835b1886257403a8047000a27c400c89cb019204040a4810507960152015c15514f5008e00c81250046012453580250186257453d800513e200644e580c9020200d4015815514da10bc01883cb01ba15ac2b28c9f07022652018c40314d6030c4ae80b106b600c40cb8a57007629f417b8783000100ee52b8019139600144f8803b068a071c01e402b816200144f8815506b600644e580c9020200ac01d8c7f0d462a9c2ba83cb032e295c55e829d0f0615141a28a7c806b02c400289f102aa0d6c00c89cb0192040401583f118fe1a8c2bd83cb032e295c55e824f0f0629f2011ca7b14f21114012401994f600442258445089229cc53c8a7706b60a3a008c00513e229ec0aa8064800b0014008800f137d004600280110366014c02d806480230094002ca7b088a29e42248a77089629cc1ad811908120f6c4e5810907b2050c02280050d9a03ec50380230a0a14241d2833114fa295c2b8824f14d9001653d83cb000a112c2248a7314ee0464018400580c229dc01a804500c229dc036804f02320f2c0028a7b14da00fc00c8a73067630f436680fb0022272c50380230306164401582170b12163c10289950bc2179c0f281b5077229ac17e83710652)) (q (ReplayFast.packedGroup 4 0x6e0008822802b000440a401180021502006c7d100161fb2004c001007d001e0158001802e00240008015001a015c0358006801300540bf88050003005c0068001002a0024587865d0bee1f74317891480030004004803302e61fb2004c0090022003400a803300020ec400d8017008e1f0415f82f5027a105c31e802e803705fc0054011801a00540008009002e011c010801b02de048c20b823900210086000801700160034023801500120b44218862d0cb22b3c32e860d0aae008c133851f0912126c02e864f0fb5002600a817f000200243e8401b82fe00ba00bc173006500360068015801e00ca006c17f00021f840058820800f201400d8808800300cc1b2804d000e003c00a800d013a018c0338ad500020134215836517fe05c41768ce70042005c5f08414804314c4576803a802f00e401e80010a060a02006cad5007200f4003800f000201342158365002e0f142658671069e339c181809105da013c0b8852707320034010818b0089005e003800f009a0d9400acb1901220bb400a40078a022b54215810506ca0004298849f073e2b5401c803d0a16027400b8281191e2b4a000c04d15aa10ac1b2852b001e00045718c7716320244176872a80032b4c097803915aa00f41608b3d001e14ac02681470856010c0248063017e) (q (ReplayFast.packedGroup 3 0x12c0018af90cb2151c006800f0c9a05cc3ee4009801200ca006c02f02fe0082005cc39000d00260b980078022001c016800b00360b4402c8025086214ec32e860d001200ac010800d08f211ec5c98014801b0e1c011400b804a00f4257803b005a00c4009807903c6002c01a801d083619642a38b6d0fb2130c5c98be308f20104006400b8fc2002c1b2866d102e00e440e4013895e0f2435086a5002500f63dd802d104214543ee403b80220022016c0250f9e1f2c3e08059005a106c26c401f8576007a01cc47b070e2c24322400180021bda017c001123500b600087cc8057000440d402380021f7a010c001103d) (ReplayFast.packedGroup 2 0x2e000c0088007006e002c17580790032000400487bf000a009c00f40098002001c008803700160bac00480188003001c00d801d0cba183401b800b05d601e412884d10002008c27383b50049002e0058036801300a400f8004800700cc00482a70b62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18462 : (runProg 6 (evenMask 217) (s18462,get4 s18462 0) p18462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4870 u78 78) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1104,Z7339,Z1104,Z1104⟩,(R Z2267 u60 60),Z3710⟩,⟨⟨(R u65 Z212 65),(R (R Z5281 u107 107) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1337 u89 89) u122 122),Z7782,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2673,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5797 u107 107) u112 112) u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u65 Z1689 65),(R u124 (R u123 Z3084 123) 124),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z6914 u111 111),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,Z1950,Z3441,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z7568 u30 30),Z1128,Z1128⟩,Z2365,Z3782⟩,⟨⟨Z328,(R (R Z5402 u112 112) u127 127),Z328,Z328⟩,⟨(R u124 Z1435 124),(R (R Z7831 u64 64) u111 111),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u117 Z2740 117),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨Z599,(R (R Z5871 u120 120) u127 127),Z599,Z599⟩,Z1777,(R (R Z3181 u30 30) u64 64),(R Z4525 u112 112)⟩,⟨⟨Z916,(R Z7026 u64 64),Z916,Z916⟩,(R Z2025 u111 111),Z3527,(R (R Z4783 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5036 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,Z7652,Z1177,Z1177⟩,Z2421,Z3854⟩,⟨⟨(R u68 Z372 68),(R Z5535 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1544,(R u117 Z2784 117),Z4150⟩,⟨⟨(R u16 Z663 16),(R Z6761 u111 111),(R u16 Z663 16),(R u16 Z663 16)⟩,(R u4 Z1831 4),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u4 Z986 4),Z7114,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3589,(R (R Z4814 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5173 u112 112) u115 115),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7728,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2582,Z3886⟩,⟨⟨Z476,(R (R Z5691 u102 102) u112 112),Z476,Z476⟩,Z1567,Z2878,(R Z4254 u91 91)⟩,⟨⟨Z723,(R Z6855 u64 64),Z723,Z723⟩,Z1871,Z3376,(R (R Z4739 u78 78) u102 102)⟩,⟨⟨(R u53 Z1043 53),(R (R Z7171 u64 64) u111 111),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R Z2183 u105 105) u122 122),Z3642,(R (R (R Z4848 u78 78) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,(R Z7387 u64 64),Z1116,Z1116⟩,(R (R Z2290 u107 107) u112 112),Z3727⟩,⟨⟨Z250,(R (R Z5297 u112 112) u127 127),Z250,Z250⟩,⟨Z1349,(R Z7788 u111 111),Z1349,Z1349⟩,(R u53 Z2721 53),(R (R Z4015 u78 78) u107 107)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z5812 u107 107) u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,Z1729,(R u124 (R u123 Z3088 123) 124),Z4382⟩,⟨⟨(R u65 Z840 65),(R Z6970 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1982,Z3469,(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4945 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1141,(R (R Z7631 u64 64) u111 111),Z1141,Z1141⟩,(R Z2372 u45 45),Z3801⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1461,(R Z7839 u64 64),Z1461,Z1461⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4062 u91 91)⟩,⟨⟨(R Z621 u45 45),Z6657,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1788,Z3199,(R Z4552 u127 127)⟩,⟨⟨Z935,(R (R Z7035 u64 64) u111 111),Z935,Z935⟩,Z2030,Z3540,(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5041 u112 112) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1181,(R Z7672 u64 64),Z1181,Z1181⟩,(R u16 Z2461 16),Z3873⟩,⟨⟨(R u1 Z389 1),(R Z5566 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,Z2806,(R Z4174 u120 120)⟩,⟨⟨(R u16 Z706 16),Z6794,(R u16 Z706 16),(R u16 Z706 16)⟩,(R u4 Z1837 4),Z3333,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u68 Z999 68),(R (R Z7134 u30 30) u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 Z2093 57),Z3595,(R (R Z4821 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5189 u120 120) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),(R (R Z7740 u30 30) u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2607 u113 113) u122 122),(R Z3980 u78 78)⟩,⟨⟨(R Z491 u78 78),(R Z5723 u107 107),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1573,(R u57 Z2916 57),(R Z4278 u107 107)⟩,⟨⟨Z748,(R Z6873 u64 64),Z748,Z748⟩,(R u117 (R u109 Z1917 109) 117),Z3385,(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R u117 Z1062 117),(R Z7228 u30 30),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2190,Z3671,(R Z4853 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4887 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z7503,Z1120,Z1120⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3756⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z5356 u102 102) u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1367 u59 59),(R Z7814 u64 64),(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R u53 Z2725 53),(R Z4028 u78 78)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z5841 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R Z1760 u102 102),(R u124 Z3098 124),Z4414⟩,⟨⟨Z882,(R Z6989 u111 111),Z882,Z882⟩,Z1995,Z3475,(R (R Z4772 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4995 u102 102) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,(R Z7644 u30 30),Z1157,Z1157⟩,Z2407,Z3826⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z5489 u91 91) u112 112) u115 115),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1476,(R Z7848 u64 64),Z1476,Z1476⟩,(R u53 Z2756 53),(R Z4096 u112 112)⟩,⟨⟨(R u109 Z640 109),(R Z6728 u111 111),(R u109 Z640 109),(R u109 Z640 109)⟩,(R (R Z1815 u107 107) u115 115),(R (R Z3206 u122 122) u125 125),(R (R Z4593 u107 107) u112 112)⟩,⟨⟨(R Z966 u115 115),Z7056,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2038,Z3564,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5108 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1191 32),(R (R Z7686 u64 64) u111 111),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u16 Z2472 16),Z3877⟩,⟨⟨(R u65 Z418 65),(R (R Z5571 u112 112) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1557 32),(R u53 Z2810 53),Z4198⟩,⟨⟨(R u16 Z710 16),(R Z6828 u64 64),(R u16 Z710 16),(R u16 Z710 16)⟩,(R u68 Z1853 68),Z3351,(R (R Z4694 u115 115) u120 120)⟩,⟨⟨(R u68 Z1013 68),Z7148,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2151,Z3615,(R (R Z4838 u78 78) u102 102)⟩⟩,⟨⟨⟨Z175,(R (R Z5221 u91 91) u127 127),Z175,Z175⟩,⟨(R Z1309 u30 30),(R (R Z7756 u30 30) u111 111),(R Z1309 u30 30),(R Z1309 u30 30)⟩,Z2623,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z512,(R Z5736 u112 112),Z512,Z512⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R u57 Z2927 57),Z4306⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z6882 u64 64) u111 111),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,Z1937,Z3417,(R Z4749 u78 78)⟩,⟨⟨Z1079,(R (R Z7256 u30 30) u64 64),Z1079,Z1079⟩,Z2207,Z3677,(R (R Z4858 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,Z7514,Z1124,Z1124⟩,Z2359,Z3762⟩,⟨⟨Z303,(R (R Z5386 u107 107) u120 120),Z303,Z303⟩,⟨(R u32 Z1399 32),Z7819,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u53 Z2732 53),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5846 u112 112) u115 115) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1770,(R u57 (R u53 Z3123 53) 57),(R (R Z4498 u102 102) u120 120)⟩,⟨⟨Z908,(R Z7019 u111 111),Z908,Z908⟩,Z2007,Z3498,(R Z4778 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5008 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R Z7648 u30 30),Z1165,Z1165⟩,Z2411,Z3833⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2760 53),Z4126⟩,⟨⟨(R u16 Z654 16),Z6744,(R u16 Z654 16),(R u16 Z654 16)⟩,(R u4 Z1822 4),(R (R Z3233 u59 59) u64 64),(R Z4614 u107 107)⟩,⟨⟨(R u4 Z976 4),Z7083,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2055,Z3574,(R (R (R Z4808 u78 78) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5150 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,(R Z7704 u64 64),Z1205,Z1205⟩,(R u57 (R u53 Z2524 53) 57),Z3882⟩,⟨⟨Z459,(R (R (R Z5673 u102 102) u107 107) u112 112),Z459,Z459⟩,(R u32 Z1562 32),(R u53 Z2820 53),(R Z4226 u112 112)⟩,⟨⟨(R u16 Z714 16),(R Z6840 u30 30),(R u16 Z714 16),(R u16 Z714 16)⟩,(R u68 Z1860 68),Z3357,(R Z4734 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z7162 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2173,Z3629,(R (R Z4843 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5251 u102 102) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1326,(R (R Z7765 u30 30) u64 64),Z1326,Z1326⟩,Z2666,(R Z3996 u78 78)⟩,⟨⟨(R Z540 u91 91),(R (R Z5770 u112 112) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u57 Z2953 57),(R Z4330 u91 91)⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z6901,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,Z1946,Z3425,(R (R Z4756 u78 78) u102 102)⟩,⟨⟨Z1099,(R Z7280 u111 111),Z1099,Z1099⟩,Z2243,Z3686,(R (R Z4864 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4871 u78 78) u107 107) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1107,(R Z7342 u64 64),Z1107,Z1107⟩,(R Z2268 u60 60),Z3712⟩,⟨⟨Z228,(R Z5292 u112 112),Z228,Z228⟩,⟨(R (R Z1338 u89 89) u122 122),Z7783,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2678,(R Z4010 u78 78)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z5798 u107 107) u112 112) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R (R Z1706 u105 105) u113 113),(R u124 (R u123 Z3085 123) 124),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u16 Z780 16),(R Z6916 u64 64),(R u16 Z780 16),(R u16 Z780 16)⟩,Z1977,Z3443,(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4903 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z7577 u64 64),Z1129,Z1129⟩,Z2366,Z3787⟩,⟨⟨Z329,(R (R Z5414 u120 120) u127 127),Z329,Z329⟩,⟨(R u124 Z1436 124),(R Z7834 u111 111),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u117 Z2741 117),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z605,(R Z6453 u30 30),Z605,Z605⟩,Z1779,(R (R Z3182 u30 30) u64 64),(R Z4526 u112 112)⟩,⟨⟨Z917,(R Z7028 u111 111),Z917,Z917⟩,(R Z2027 u111 111),Z3528,(R (R Z4787 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5037 u112 112) u115 115),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R Z7659 u64 64),Z1178,Z1178⟩,(R Z2423 u45 45),Z3861⟩,⟨⟨(R u68 Z373 68),(R Z5538 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2786 117),(R Z4162 u112 112)⟩,⟨⟨(R u16 Z665 16),Z6773,(R u16 Z665 16),(R u16 Z665 16)⟩,(R u4 Z1833 4),Z3317,(R (R Z4657 u112 112) u120 120)⟩,⟨⟨(R u4 Z987 4),(R Z7117 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2081 u112 112) u120 120),Z3591,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5174 u112 112) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z7731 u64 64) u111 111),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2585,(R Z3973 u78 78)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5692 u102 102) u112 112) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1568,(R Z2880 u64 64),Z4258⟩,⟨⟨Z742,Z6859,Z742,Z742⟩,(R u53 Z1874 53),Z3380,(R Z4740 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z7172 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2185 u105 105) u122 122),Z3644,(R Z4849 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4883 u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1117,(R (R Z7396 u64 64) u111 111),Z1117,Z1117⟩,(R u109 Z2330 109),Z3729⟩,⟨⟨(R Z275 u78 78),(R (R Z5309 u120 120) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1358,(R Z7790 u64 64),Z1358,Z1358⟩,(R u53 Z2722 53),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5813 u107 107) u120 120) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1734,(R u124 Z3095 124),(R Z4394 u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z6972 u30 30),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1984,Z3470,(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4959 u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,(R Z7633 u30 30),Z1146,Z1146⟩,(R u109 Z2380 109),Z3803⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z5457 u91 91) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1469 u30 30),(R (R Z7841 u64 64) u111 111),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2753,(R Z4076 u102 102)⟩,⟨⟨(R Z622 u45 45),Z6659,(R Z622 u45 45),(R Z622 u45 45)⟩,Z1790,Z3200,Z4566⟩,⟨⟨Z938,Z7047,Z938,Z938⟩,Z2032,Z3547,(R (R Z4794 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5053 u120 120) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,(R Z7677 u64 64),Z1182,Z1182⟩,(R u16 Z2463 16),Z3874⟩,⟨⟨(R u1 Z392 1),(R (R Z5567 u112 112) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1554 32),(R u53 Z2807 53),Z4182⟩,⟨⟨(R u16 Z707 16),(R Z6819 u30 30),(R u16 Z707 16),(R u16 Z707 16)⟩,(R u4 Z1838 4),Z3337,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7136 u30 30) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2136,Z3596,(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5201 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R (R Z7747 u30 30) u64 64),Z1288,Z1288⟩,(R (R Z2608 u113 113) u122 122),(R Z3984 u78 78)⟩,⟨⟨(R Z492 u78 78),(R Z5732 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1593,(R u57 Z2917 57),(R Z4286 u112 112)⟩,⟨⟨(R Z752 u80 80),(R Z6877 u64 64),(R Z752 u80 80),(R Z752 u80 80)⟩,Z1928,Z3412,(R Z4745 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z7237 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2194,Z3672,(R (R Z4854 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z7504,Z1121,Z1121⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3757⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z5359 u102 102) u120 120),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1394,(R (R Z7816 u64 64) u111 111),Z1394,Z1394⟩,(R u53 Z2726 53),(R (R Z4029 u78 78) u115 115)⟩,⟨⟨(R u4 Z566 4),(R (R Z5842 u112 112) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1761 u102 102),(R u124 (R Z3104 u122 122) 124),(R Z4474 u102 102)⟩,⟨⟨Z887,(R (R Z6998 u30 30) u111 111),Z887,Z887⟩,Z1998,Z3488,(R Z4774 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4998 u102 102) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,(R Z7645 u30 30),Z1158,Z1158⟩,Z2408,Z3827⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1487,(R (R Z7850 u64 64) u111 111),Z1487,Z1487⟩,(R u53 Z2757 53),Z4114⟩,⟨⟨(R u109 Z641 109),Z6732,(R u109 Z641 109),(R u109 Z641 109)⟩,(R (R Z1816 u107 107) u115 115),(R (R Z3207 u122 122) u125 125),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7062,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2042,Z3566,(R (R Z4799 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5131 u102 102) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),(R Z7687 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2475 u64 64),Z3879⟩,⟨⟨(R u65 Z424 65),(R (R Z5656 u102 102) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1558 32),(R u53 Z2817 53),(R Z4206 u102 102)⟩,⟨⟨(R u16 Z711 16),Z6831,(R u16 Z711 16),(R u16 Z711 16)⟩,(R u68 Z1854 68),Z3352,(R Z4714 u120 120)⟩,⟨⟨(R u68 Z1016 68),Z7150,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2154,Z3617,(R (R Z4839 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5228 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1310 u30 30),(R (R Z7758 u30 30) u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R Z2634 u59 59),(R (R Z3991 u78 78) u91 91)⟩,⟨⟨Z514,(R (R Z5737 u112 112) u127 127),Z514,Z514⟩,(R u32 (R u16 Z1612 16) 32),(R (R u57 Z2929 57) u59 59),(R Z4314 u91 91)⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z6883 u64 64),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,Z1939,Z3420,(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z1088,(R Z7262 u111 111),Z1088,Z1088⟩,(R Z2212 u59 59),Z3680,(R (R Z4859 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4896 u78 78) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R Z7530 u30 30) u64 64),Z1125,Z1125⟩,Z2362,Z3763⟩,⟨⟨Z306,(R (R Z5398 u112 112) u115 115),Z306,Z306⟩,⟨(R u32 Z1400 32),(R Z7822 u64 64),(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u53 Z2735 53),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨(R u68 Z586 68),(R (R Z5848 u112 112) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1771,Z3158,(R Z4506 u102 102)⟩,⟨⟨Z911,(R Z7021 u64 64),Z911,Z911⟩,Z2010,Z3501,(R (R Z4779 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5014 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1166,(R (R Z7649 u30 30) u111 111),Z1166,Z1166⟩,Z2418,Z3835⟩,⟨⟨(R u68 Z361 68),(R Z5521 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1531,(R u53 Z2761 53),(R Z4130 u91 91)⟩,⟨⟨(R u16 Z656 16),(R Z6745 u111 111),(R u16 Z656 16),(R u16 Z656 16)⟩,(R u4 Z1825 4),(R (R Z3234 u59 59) u64 64),(R Z4650 u112 112)⟩,⟨⟨(R u4 Z978 4),Z7084,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R Z2077 u102 102) u112 112) u120 120),Z3575,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5158 u107 107) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7708,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2560,Z3883⟩,⟨⟨Z461,(R (R Z5687 u102 102) u112 112),Z461,Z461⟩,(R u32 Z1563 32),(R u53 Z2821 53),Z4230⟩,⟨⟨(R u16 Z715 16),(R (R Z6845 u30 30) u111 111),(R u16 Z715 16),(R u16 Z715 16)⟩,(R u68 Z1862 68),Z3372,(R Z4735 u78 78)⟩,⟨⟨(R u53 Z1033 53),(R Z7167 u111 111),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2175,Z3633,(R (R (R Z4844 u78 78) u102 102) u115 115)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5261 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1328,(R (R (R Z7767 u30 30) u64 64) u111 111),Z1328,Z1328⟩,Z2667,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5773 u112 112) u127 127),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1659,(R u57 Z2954 57),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z6906,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,Z1947,Z3427,(R Z4757 u78 78)⟩,⟨⟨(R Z1100 u30 30),(R Z7286 u64 64),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2249,Z3691,(R Z4866 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4872 u78 78) u107 107) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R Z7352 u64 64),Z1108,Z1108⟩,(R u124 Z2282 124),Z3719⟩,⟨⟨Z248,(R (R Z5294 u112 112) u120 120),Z248,Z248⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7784 u111 111),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R Z2690 u60 60),(R Z4011 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z5800 u107 107) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1712,(R u124 (R u123 Z3086 123) 124),(R Z4362 u91 91)⟩,⟨⟨Z811,Z6923,Z811,Z811⟩,Z1979,Z3445,(R (R Z4763 u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4914 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,(R Z7620 u111 111),Z1132,Z1132⟩,Z2367,Z3789⟩,⟨⟨Z330,(R (R Z5424 u91 91) u112 112),Z330,Z330⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7836 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u117 Z2744 117),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨Z607,(R Z6489 u64 64),Z607,Z607⟩,Z1782,(R Z3183 u30 30),(R Z4528 u112 112)⟩,⟨⟨Z926,(R Z7030 u64 64),Z926,Z926⟩,(R Z2028 u111 111),Z3530,(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5038 u112 112) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,Z7661,Z1179,Z1179⟩,(R u16 Z2458 16),Z3866⟩,⟨⟨(R u68 Z379 68),(R Z5544 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2788 117),Z4166⟩,⟨⟨(R u16 Z667 16),Z6775,(R u16 Z667 16),(R u16 Z667 16)⟩,(R u4 Z1834 4),Z3325,(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u4 Z989 4),Z7126,(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3593,(R (R Z4817 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5176 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R Z7733 u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2599,(R Z3976 u78 78)⟩,⟨⟨(R Z488 u78 78),(R Z5710 u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1571,(R Z2881 u64 64),(R Z4266 u102 102)⟩,⟨⟨Z743,(R Z6862 u64 64),Z743,Z743⟩,(R u117 (R u109 Z1911 109) 117),Z3382,(R Z4741 u78 78)⟩,⟨⟨(R u117 Z1056 117),Z7179,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2186 u105 105) u122 122),Z3645,(R (R Z4850 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4884 u78 78) u112 112) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,(R Z7397 u64 64),Z1118,Z1118⟩,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z3732⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5320 u91 91) u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1363 u59 59),(R (R Z7795 u64 64) u111 111),(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u53 Z2723 53),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u4 Z561 4),(R (R Z5838 u112 112) u115 115),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1735,(R u124 Z3096 124),Z4398⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6976,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1985,Z3471,(R (R Z4769 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4972 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1151,(R Z7642 u64 64),Z1151,Z1151⟩,(R (R (R Z2400 u78 78) u102 102) u112 112),Z3806⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1470 u30 30),(R Z7845 u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2754 53),Z4080⟩,⟨⟨(R Z623 u45 45),(R Z6663 u111 111),(R Z623 u45 45),(R Z623 u45 45)⟩,Z1792,Z3204,(R Z4574 u120 120)⟩,⟨⟨Z940,Z7048,Z940,Z940⟩,Z2033,Z3550,(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5066 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1184 32),(R Z7681 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u16 Z2467 16),Z3875⟩,⟨⟨(R u1 Z398 1),(R (R Z5568 u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1555 32),(R u53 Z2808 53),Z4190⟩,⟨⟨(R u16 Z708 16),Z6823,(R u16 Z708 16),(R u16 Z708 16)⟩,(R u68 Z1848 68),Z3339,(R Z4678 u120 120)⟩,⟨⟨(R u68 Z1008 68),Z7141,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2141,Z3613,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5208 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1290,(R (R Z7753 u30 30) u64 64),Z1290,Z1290⟩,(R (R Z2610 u113 113) u122 122),(R Z3986 u78 78)⟩,⟨⟨Z493,(R (R Z5733 u112 112) u115 115),Z493,Z493⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u57 Z2918 57),Z4290⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z6878 u111 111),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,Z1931,Z3413,(R (R Z4746 u78 78) u115 115)⟩,⟨⟨(R u117 Z1069 117),(R Z7245 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2196,Z3674,(R (R Z4855 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4892 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,Z7508,Z1122,Z1122⟩,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z3758⟩,⟨⟨Z281,(R Z5366 u112 112),Z281,Z281⟩,⟨(R u32 Z1395 32),(R Z7817 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2728 53),(R (R Z4030 u78 78) u115 115)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5843 u112 112) u115 115) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1762,(R u57 (R u53 Z3110 53) 57),(R (R Z4486 u102 102) u112 112)⟩,⟨⟨Z888,(R (R Z7000 u30 30) u64 64),Z888,Z888⟩,Z2001,Z3489,(R (R Z4775 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5000 u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,(R Z7646 u30 30),Z1163,Z1163⟩,Z2409,Z3829⟩,⟨⟨(R u4 Z347 4),(R (R Z5492 u91 91) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z7852 u64 64) u111 111),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2758 53),(R Z4120 u127 127)⟩,⟨⟨(R Z646 u78 78),Z6739,(R Z646 u78 78),(R Z646 u78 78)⟩,(R (R Z1817 u107 107) u115 115),(R (R Z3209 u122 122) u125 125),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨Z970,Z7064,Z970,Z970⟩,Z2044,Z3568,(R (R (R Z4804 u78 78) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5134 u102 102) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1200 32),(R Z7691 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3880⟩,⟨⟨Z440,(R (R Z5662 u102 102) u127 127),Z440,Z440⟩,(R u32 Z1559 32),(R u53 Z2818 53),Z4214⟩,⟨⟨(R u16 Z712 16),Z6833,(R u16 Z712 16),(R u16 Z712 16)⟩,(R u68 Z1857 68),Z3353,(R (R Z4720 u120 120) u127 127)⟩,⟨⟨Z1023,(R Z7151 u64 64),Z1023,Z1023⟩,Z2157,Z3619,(R (R (R Z4840 u78 78) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5234 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1311 u30 30),(R (R Z7760 u30 30) u111 111),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R Z2635 u59 59),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z515,(R (R Z5754 u107 107) u112 112),Z515,Z515⟩,(R u32 (R u16 Z1614 16) 32),(R u57 Z2951 57),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z6895,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,Z1942,Z3422,(R Z4751 u78 78)⟩,⟨⟨(R Z1097 u30 30),(R Z7275 u111 111),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2215 u59 59),Z3682,(R (R Z4861 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z7560 u64 64),Z1126,Z1126⟩,Z2363,Z3778⟩,⟨⟨Z316,(R (R Z5399 u112 112) u120 120),Z316,Z316⟩,⟨(R u32 Z1405 32),(R Z7824 u111 111),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u53 Z2736 53),(R Z4042 u78 78)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1773,(R Z3179 u64 64),(R (R Z4512 u102 102) u127 127)⟩,⟨⟨Z913,Z7023,Z913,Z913⟩,Z2013,Z3503,(R (R Z4780 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5022 u107 107) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,(R Z7650 u30 30),Z1172,Z1172⟩,Z2419,Z3837⟩,⟨⟨(R u68 Z366 68),(R (R Z5525 u102 102) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1533,(R u53 Z2762 53),Z4134⟩,⟨⟨Z657,(R Z6747 u64 64),Z657,Z657⟩,(R u4 Z1827 4),(R Z3235 u64 64),(R Z4652 u112 112)⟩,⟨⟨(R u4 Z980 4),Z7093,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2078 u102 102) u112 112),Z3583,(R (R Z4811 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5161 u107 107) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1231 u120 120),Z7710,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2576,Z3884⟩,⟨⟨Z462,(R (R (R Z5688 u102 102) u112 112) u115 115),Z462,Z462⟩,Z1564,(R u53 Z2822 53),(R Z4238 u120 120)⟩,⟨⟨Z716,(R (R Z6847 u30 30) u64 64),Z716,Z716⟩,(R u68 Z1863 68),Z3373,(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u53 Z1038 53),Z7168,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2177,Z3635,(R (R (R Z4845 u78 78) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5270 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1331,(R (R Z7768 u30 30) u64 64),Z1331,Z1331⟩,Z2669,(R Z4005 u78 78)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5785 u120 120) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u1 Z1663 1),(R u57 Z2955 57),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z6907 u30 30),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,Z1948,Z3428,(R Z4758 u78 78)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7291 u64 64) u111 111),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2264,Z3692,(R (R Z4867 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4874 u78 78) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1110,(R (R Z7361 u30 30) u64 64),Z1110,Z1110⟩,(R u124 Z2284 124),Z3725⟩,⟨⟨Z249,(R Z5296 u112 112),Z249,Z249⟩,⟨Z1347,(R Z7786 u64 64),Z1347,Z1347⟩,(R (R Z2715 u115 115) u120 120),(R (R Z4013 u78 78) u107 107)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1723,(R u124 (R u123 Z3087 123) 124),(R Z4374 u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z6929 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1981,Z3446,(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4930 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R Z7626 u64 64),Z1135,Z1135⟩,Z2368,Z3797⟩,⟨⟨Z334,(R (R Z5430 u91 91) u127 127),Z334,Z334⟩,⟨Z1447,(R Z7837 u111 111),Z1447,Z1447⟩,(R u117 Z2751 117),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z620,(R Z6491 u64 64),Z620,Z620⟩,Z1787,Z3198,Z4546⟩,⟨⟨Z932,(R Z7031 u111 111),Z932,Z932⟩,(R Z2029 u111 111),Z3531,(R (R Z4790 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5040 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R Z7666 u64 64),Z1180,Z1180⟩,Z2459,Z3868⟩,⟨⟨Z387,(R (R Z5552 u107 107) u112 112),Z387,Z387⟩,(R (R Z1550 u78 78) u96 96),(R (R Z2805 u102 102) u120 120),(R Z4170 u115 115)⟩,⟨⟨Z705,(R Z6776 u111 111),Z705,Z705⟩,(R u4 Z1836 4),Z3331,(R Z4666 u112 112)⟩,⟨⟨(R u4 Z990 4),(R Z7127 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u57 Z2086 57),Z3594,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5177 u112 112) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R Z7735 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2602,(R Z3978 u78 78)⟩,⟨⟨Z490,(R (R Z5718 u107 107) u112 112),Z490,Z490⟩,Z1572,(R Z2883 u64 64),Z4274⟩,⟨⟨Z745,(R Z6868 u64 64),Z745,Z745⟩,(R u117 (R u109 Z1914 109) 117),Z3384,(R (R Z4742 u78 78) u107 107)⟩,⟨⟨(R u117 Z1058 117),(R Z7185 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2187 u105 105) u122 122),Z3647,(R (R Z4852 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z7502 u30 30),Z1119,Z1119⟩,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z3749⟩,⟨⟨(R Z277 u102 102),(R Z5333 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1364 u59 59),(R Z7807 u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u53 Z2724 53),(R Z4026 u78 78)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z5839 u112 112) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,Z1736,(R u124 Z3097 124),(R Z4406 u120 120)⟩,⟨⟨Z864,(R Z6981 u64 64),Z864,Z864⟩,Z1986,Z3472,(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4991 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1153,(R Z7643 u30 30),Z1153,Z1153⟩,Z2406,Z3823⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5477 u91 91) u107 107) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1471 u30 30),(R (R Z7847 u64 64) u111 111),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2755 53),(R Z4094 u112 112)⟩,⟨⟨(R u109 Z638 109),Z6725,(R u109 Z638 109),(R u109 Z638 109)⟩,(R Z1813 u107 107),(R (R Z3205 u122 122) u125 125),Z4582⟩,⟨⟨Z941,(R Z7050 u111 111),Z941,Z941⟩,Z2035,Z3563,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5095 u91 91) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,(R Z7684 u64 64),Z1186,Z1186⟩,(R u16 Z2469 16),Z3876⟩,⟨⟨(R u65 Z415 65),(R Z5570 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1556 32),(R u53 Z2809 53),(R Z4194 u91 91)⟩,⟨⟨(R u16 Z709 16),Z6825,(R u16 Z709 16),(R u16 Z709 16)⟩,(R u68 Z1851 68),Z3341,Z4686⟩,⟨⟨(R u68 Z1010 68),(R Z7144 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2145,Z3614,(R (R Z4825 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5215 u91 91) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,(R Z7754 u30 30),Z1302,Z1302⟩,(R (R Z2611 u113 113) u122 122),(R Z3988 u78 78)⟩,⟨⟨Z503,(R (R Z5734 u112 112) u120 120),Z503,Z503⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u57 Z2926 57),(R Z4298 u120 120)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z6880 u64 64),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,Z1935,Z3415,(R (R Z4747 u78 78) u120 120)⟩,⟨⟨Z1076,(R (R Z7254 u30 30) u111 111),Z1076,Z1076⟩,Z2198,Z3675,(R Z4857 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4893 u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1123,(R Z7511 u64 64),Z1123,Z1123⟩,Z2348,Z3761⟩,⟨⟨Z302,(R (R Z5383 u107 107) u112 112),Z302,Z302⟩,⟨Z1396,Z7818,Z1396,Z1396⟩,(R u53 Z2729 53),(R (R Z4032 u78 78) u115 115)⟩,⟨⟨(R u68 Z580 68),(R (R Z5845 u112 112) u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1764 u102 102),(R u57 (R u53 Z3116 53) 57),(R (R Z4488 u102 102) u112 112)⟩,⟨⟨Z895,(R Z7006 u111 111),Z895,Z895⟩,Z2003,Z3491,(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5005 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1164,(R Z7647 u30 30),Z1164,Z1164⟩,Z2410,Z3830⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2759 53),Z4122⟩,⟨⟨(R u16 Z653 16),Z6742,(R u16 Z653 16),(R u16 Z653 16)⟩,Z1818,(R (R Z3232 u59 59) u64 64),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u4 Z973 4),(R Z7065 u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2052,Z3570,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5141 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1202 32),(R (R Z7696 u30 30) u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3881⟩,⟨⟨Z456,(R (R Z5665 u102 102) u112 112),Z456,Z456⟩,(R u32 Z1560 32),(R u53 Z2819 53),(R Z4218 u107 107)⟩,⟨⟨(R u16 Z713 16),(R Z6839 u30 30),(R u16 Z713 16),(R u16 Z713 16)⟩,(R u68 Z1859 68),Z3355,(R Z4733 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R Z7157 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2159,Z3620,(R (R (R Z4842 u78 78) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5247 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1325,(R (R Z7762 u30 30) u64 64),Z1325,Z1325⟩,(R Z2639 u59 59),(R Z3994 u78 78)⟩,⟨⟨Z518,(R (R Z5769 u112 112) u115 115),Z518,Z518⟩,(R u32 (R u16 Z1623 16) 32),(R u57 Z2952 57),(R Z4326 u91 91)⟩,⟨⟨(R u16 Z762 16),(R Z6898 u111 111),(R u16 Z762 16),(R u16 Z762 16)⟩,Z1945,Z3424,(R Z4752 u78 78)⟩,⟨⟨(R Z1098 u30 30),Z7279,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2242,Z3684,(R (R Z4863 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4899 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z7565 u64 64) u111 111),Z1127,Z1127⟩,Z2364,Z3780⟩,⟨⟨Z327,(R Z5401 u112 112),Z327,Z327⟩,⟨(R Z1418 u60 60),(R Z7827 u111 111),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u117 Z2737 117),(R Z4044 u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R Z5852 u112 112) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1776,(R (R Z3180 u30 30) u64 64),(R Z4518 u107 107)⟩,⟨⟨Z914,(R Z7024 u111 111),Z914,Z914⟩,(R Z2024 u111 111),Z3505,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5025 u107 107) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1173,(R (R Z7651 u30 30) u64 64),Z1173,Z1173⟩,Z2420,Z3841⟩,⟨⟨(R u68 Z367 68),(R (R Z5528 u102 102) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1535,(R u53 Z2763 53),(R Z4142 u102 102)⟩,⟨⟨Z661,Z6758,Z661,Z661⟩,(R u4 Z1828 4),(R Z3237 u59 59),(R (R Z4653 u112 112) u115 115)⟩,⟨⟨(R u4 Z984 4),(R Z7108 u30 30),(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2079 u102 102) u120 120),Z3585,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5172 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7726 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2581,Z3885⟩,⟨⟨Z470,(R (R (R Z5689 u102 102) u112 112) u120 120),Z470,Z470⟩,Z1566,(R u117 Z2848 117),Z4246⟩,⟨⟨Z721,Z6852,Z721,Z721⟩,(R u68 Z1864 68),Z3375,(R Z4737 u78 78)⟩,⟨⟨(R u53 Z1041 53),(R Z7169 u64 64),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2180,Z3641,(R (R Z4847 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5278 u107 107) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7781 u64 64),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2672,(R Z4007 u78 78)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5796 u107 107) u112 112),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1680,(R u57 Z2956 57),(R Z4346 u91 91)⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z6908,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,Z1949,Z3430,(R (R Z4759 u78 78) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z7333 u30 30),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2266 u60 60),Z3696,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18462 ok18462)
