import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28390 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 1400971) (lf 15435874382) (lf 1400971) (lf 1400971)) (node (lf 5302214667) (lf 1022420478901846028) (lf 5302214667) (lf 5302214667)) (node (lf 892971) (lf 8560172043696106668064) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3506559) (lf 1812062219) (lf 1812062219)) (node (lf 1450129) (lf 1116988373153202222) (lf 1450129) (lf 1450129)) (node (lf 12544308436063486623764) (lf 124809335144496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1657386792527921200) (lf 127557845188696) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5704687637) (lf 981883683739484212) (lf 5704687637) (lf 5704687637)) (node (lf 16711622825) (lf 1144016568389894202) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 104463000387596) (lf 121510733439131) (lf 121510733439131)) (lf 136904835801273)) (node (node (lf 15100813465) (lf 1144039658738401380) (lf 15100813465) (lf 15100813465)) (node (lf 12416589985) (lf 1035945568885194836) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 96766955749396) (lf 1876069) (lf 1876069)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15906349233) (lf 125358687682646) (lf 15906349233) (lf 15906349233)) (node (lf 1495254455082844172) (lf 1022407285298987028) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1958091) (lf 14765293604) (lf 1958091) (lf 1958091))) (node (node (lf 5167521805) (lf 638981) (lf 5167521805) (lf 5167521805)) (node (lf 12550824083) (lf 8264979113515059462196) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 124809335472216) (lf 122610110881991) (lf 122610110881991)) (lf 811059)) (node (node (lf 1253401) (lf 112159112200268) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9298185936127558189114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520908) (lf 7969669057857863204878) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 14020088513050675347516)) (node (node (lf 125906229436579) (lf 123156980039726) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 1135033558256894036) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 999920073488187412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 136354475212896) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 1022439171270885398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 107763951239216) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 15436128358) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 8855419039062914973748) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882073) (lf 6124958620587021942796) (lf 66526426882073) (lf 66526426882073)) (lf 8121131109)) (node (node (lf 12416393365) (lf 139646903238734) (lf 12416393365) (lf 12416393365)) (node (lf 8389107771) (lf 9150593979034708475980) (lf 8389107771) (lf 8389107771)) (node (lf 123710025195735) (lf 103363622961166) (lf 123710025195735) (lf 123710025195735)) (lf 14093884496544902398014)) (node (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 9298185951520720978006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 6936696432321592819738) (lf 62129454243913) (lf 62129454243913)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3473785) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1022435873407041568) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 127555966140476) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 104465954128022) (lf 8265060181606887161914) (lf 104465954128022) (lf 104465954128022)) (node (lf 1117015867454570696) (lf 990876589812301836) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8523817079)) (node (node (lf 2214813709) (lf 1080981567239487574) (lf 2214813709) (lf 2214813709)) (node (lf 17114325179) (lf 1035947767908483150) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212121) (lf 990876590349172756) (lf 123710025212121) (lf 123710025212121)) (lf 3211529)) (node (node (lf 15637749927) (lf 13690847308) (lf 15637749927) (lf 15637749927)) (node (lf 1646791) (lf 9150621011627589025888) (lf 1646791) (lf 1646791)) (node (lf 132506789388489) (lf 990910675612794906) (lf 132506789388489) (lf 132506789388489)) (lf 3457357)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 17046683726) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 124809334849548) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 108862389141536) (lf 811083) (lf 811083))) (node (node (lf 10403029131) (lf 11678031918) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1135002771931168814) (lf 1466419) (lf 1466419)) (node (lf 52232775721043) (lf 15235219512) (lf 52232775721043) (lf 52232775721043)) (lf 16175177905)) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 8412697184591615311930) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956933029675210) (lf 108861046964236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1121530463204868280)) (node (node (lf 2885984291) (lf 1135039056419192944) (lf 2885984291) (lf 2885984291)) (node (lf 104466222547104) (lf 1080983764853276756) (lf 104466222547104) (lf 104466222547104)) (node (lf 107598678076771388835266596) (lf 8560136008302017871892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 15906152589) (lf 138552827412566) (lf 15906152589) (lf 15906152589)) (node (lf 13758931085) (lf 1022425976996937748) (lf 13758931085) (lf 13758931085)) (node (lf 2056395) (lf 8560118003799113007142) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 1089620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286629) (lf 8265060178308352278580) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 15235481688) (lf 118211661586583) (lf 118211661586583)) (lf 2007267)) (node (node (lf 5972893719) (lf 1026932874152804428) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 9372080998813587701818) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 7969714093854136991758) (lf 53332690034775) (lf 53332690034775)) (lf 1711436585663037500)) (node (node (lf 15369412773) (lf 136351119769646) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 8265123247394833252438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863)) (lf 3375413))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 131956697071716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174915785) (lf 1022405086678351898) (lf 16174915785) (lf 16174915785)) (node (lf 15906676941) (lf 127555160834096) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 16107233392) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 9371954894725486215220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 5682263784414951669772) (lf 66526426865737) (lf 66526426865737)) (lf 8389566549)) (node (node (lf 14564139161) (lf 126452897726548) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 9371981929517390020684) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479638) (lf 108861181181966) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204511707358)) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 1035937878814244998) (lf 9150593986731289870426) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 8560009910810986151962) (lf 66527500738633) (lf 66527500738633)) (lf 3547567))) (node (node (node (lf 1384581) (lf 3375485) (lf 1384581) (lf 1384581)) (node (lf 62125695688745) (lf 8264952088618760306734) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 15235022880) (lf 5704933395) (lf 5704933395)) (node (lf 16175194343) (lf 127556100358206) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 981880385204600878) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 102260219166778) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 6936696424625011425292) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523800663)) (node (node (lf 4093861901) (lf 1035947769988956250) (lf 4093861901) (lf 4093861901)) (node (lf 12819325103) (lf 1026943867054456910) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 6789122476433113088020) (lf 15101321377) (lf 15101321377)) (lf 3326217)) (node (node (lf 12416589993) (lf 123158993305676) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 14765211674) (lf 136905372803273) (lf 136905372803273)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 11879669901) (lf 15301640276) (lf 11879669901) (lf 11879669901)) (node (lf 981896882577490058) (lf 1022405085873045518) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133264657432618) (lf 122056528871456) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 12080701492) (lf 11476787339) (lf 11476787339)) (node (lf 1482931) (lf 8855446057362144362542) (lf 1482931) (lf 1482931)) (node (lf 48934106488855) (lf 16845881406) (lf 48934106488855) (lf 48934106488855)) (lf 958563)) (node (node (lf 1252013892092182534) (lf 918836587491065914) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1531963) (lf 8412724206189379584058) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 122055186694156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007707)) (node (node (lf 11476983971) (lf 1144052852743716988) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1135030259721961556) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 104463537258516) (lf 134705543946405) (lf 134705543946405)) (lf 3244321))) (node (node (node (lf 565253) (lf 3359079) (lf 565253) (lf 565253)) (node (lf 1062946280492531852) (lf 126458467762266) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121509793800333) (lf 1044959918052671508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 14362402902) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337364) (lf 1144013269854961716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 1802339) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056403)) (node (node (lf 3825475609) (lf 1117004866700378188) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1080976068271833164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701911) (lf 7305658328797149446158) (lf 69825498701911) (lf 69825498701911)) (lf 1139548161054572732)) (node (node (lf 88859811084653856798556166) (lf 112162266251316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9371927891819419615318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 6789122477532624715798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211577))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 131956831289446) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079625) (lf 124809334964250) (lf 16175079625) (lf 16175079625)) (node (lf 1941709) (lf 14765457464) (lf 1941709) (lf 1941709))) (node (node (lf 10805715085) (lf 16912523388) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 9371972909123995729972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 7969660049559096819724) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 7852433461)) (node (node (lf 6107389979) (lf 138547391594580) (lf 6107389979) (lf 6107389979)) (node (lf 16980091061) (lf 981902372551442510) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940118) (lf 127552879132686) (lf 139653010940118) (lf 139653010940118)) (lf 3162371)) (node (node (lf 3825541157) (lf 119859250413626) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 9150621008329054142554) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 101165404979226) (lf 132506789404901) (lf 132506789404901)) (lf 3342661))) (node (node (node (lf 1646737) (lf 3473789) (lf 1646737) (lf 1646737)) (node (lf 1369155862660448272) (lf 9297996778346138517550) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134419) (lf 1022420480512458788) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 127556503011396) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1116988374025961518) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262892568) (lf 1116994970222968890) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12765696389844703002698) (lf 87970325725196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 66528440164409)) (node (node (lf 4093812749) (lf 1144037459580928096) (lf 4093812749) (lf 4093812749)) (node (lf 12819341489) (lf 1144039658134208590) (lf 12819341489) (lf 12819341489)) (node (lf 15101272225) (lf 8191075026037589147668) (lf 15101272225) (lf 15101272225)) (lf 3244303)) (node (node (lf 3154468899) (lf 136353133035596) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 9372063008604333998182) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 96767761055776) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 12685025445) (lf 16912449620) (lf 12685025445) (lf 12685025445)) (node (lf 1495237412451287052) (lf 16845488142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941707) (lf 990893084097576996) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 12483354682) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1532083) (lf 9371972905825460846638) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 1022439174492110918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 974931)) (node (node (lf 118207768879251) (lf 1080966174076698682) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576115755) (lf 9298167921729048674362) (lf 34638576115755) (lf 34638576115755)) (node (lf 139103322218701) (lf 7969660050658608447502) (lf 139103322218701) (lf 139103322218701)) (lf 2056411)) (node (node (lf 10773132748219717271556) (lf 11677581358) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 1117018059967332436) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 107762072190996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1022405086409916438) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501029) (lf 8560118009296671146032) (lf 8389501029) (lf 8389501029))) (node (node (lf 95667109314694) (lf 15033491552) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 1135006070466052148) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 15235530846) (lf 53332287348821) (lf 53332287348821)) (lf 1728691)) (node (node (lf 10805780631) (lf 9060384846) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 9298122895628379537484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 96766553096206) (lf 69825364451407) (lf 69825364451407)) (lf 69826975096895)) (node (node (lf 15503532199) (lf 119858847760436) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9371954913417183887446) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 96767089967126) (lf 62129454243941) (lf 62129454243941)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 136355548954736) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955087179920) (lf 1022413883174158368) (lf 131955087179920) (lf 131955087179920)) (node (lf 7584211023) (lf 118759872987196) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (node (lf 12819259543) (lf 9150666023434607001652) (lf 12819259543) (lf 12819259543)) (node (lf 136903762043081) (lf 82472767504396) (lf 136903762043081) (lf 136903762043081)) (lf 16980549861)) (node (node (lf 119857170497674) (lf 1008923973335646294) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705583) (lf 1117010363385823310) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556818520) (lf 82473304375316) (lf 193520556818520) (lf 193520556818520)) (lf 3416479)) (node (node (lf 7046897705) (lf 131953878499386) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 8486529217773582450784) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 103364428267546) (lf 132506789404841) (lf 132506789404841)) (lf 3293511))) (node (node (node (lf 7379454317793767374980) (lf 3383707) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 9371864819434403758126) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 1022425978204897318) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662171752) (lf 122059079008326) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7748434236364146507923) (lf 918833288956182580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1026922976333430842) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 7231952416195958210572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 13872496543863466033208)) (node (node (lf 1279055281669701644) (lf 1117018060839911524) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12819243169) (lf 1144046255204073550) (lf 12819243169) (lf 12819243169)) (node (lf 1876195) (lf 90169885884436) (lf 1876195) (lf 1876195)) (lf 3277077)) (node (node (lf 10994520702000933650442) (lf 14362001486) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107537483) (lf 1022401787203895308) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 8560136014899087638560) (lf 909421) (lf 909421)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 16107044942) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 1022421578413490188) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 107762877497376) (lf 909411) (lf 909411))) (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (node (lf 1974449) (lf 1135002771931119662) (lf 1974449) (lf 1974449)) (node (lf 12544308434414017740820) (lf 15235153968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194345) (lf 14899970142) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840614172431630340) (lf 1026919680013271092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 8265105217603160948794) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 7969876222341210996748) (lf 121510733373595) (lf 121510733373595)) (lf 136905574121688)) (node (node (lf 15100813457) (lf 1080990363332509798) (lf 15100813457) (lf 15100813457)) (node (lf 855787295642878112) (lf 1117010363385823316) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 57731139018789) (lf 7969822183543728963604) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15906250893) (lf 126458199326806) (lf 15906250893) (lf 15906250893)) (node (lf 13758980237) (lf 1022413882368851988) (lf 13758980237) (lf 13758980237)) (node (lf 1958059) (lf 6789194543922755797030) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 1089614) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1022439175700070488) (lf 122610110881943) (lf 122610110881943)) (lf 679987)) (node (node (lf 1677910037) (lf 963882479369502796) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 9371972912422530613306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944780) (lf 82472901722126) (lf 138553297944780) (lf 138553297944780)) (lf 1711436586065756220)) (node (node (lf 12148088997) (lf 125356003328046) (lf 12148088997) (lf 12148088997)) (node (lf 55531042021443) (lf 1144040757645852756) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 1044956069761974292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244337))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920488879339913230) (lf 1044959918186889238) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177933) (lf 118759067680816) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 15435874311) (lf 2214731789) (lf 2214731789)) (node (lf 103915996881045) (lf 9371927873127721943092) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332425) (lf 6493893502061884063756) (lf 53332287332425) (lf 53332287332425)) (lf 8121131093)) (node (node (lf 14563877013) (lf 119855693643860) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 9298167931624653324364) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 8560145012202737745934) (lf 140202833862875) (lf 140202833862875)) (lf 14093884496544365527102)) (node (node (lf 8486285992611741450374) (lf 136351522422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9371972927815693402198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 7969714100451206758426) (lf 62129454243881) (lf 62129454243881)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3506553) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 124809335013408) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 118760007204926) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 918829990421299246) (lf 3422724115) (lf 3422724115)) (node (lf 101167016493206) (lf 8412634134196832010298) (lf 101167016493206) (lf 101167016493206)) (node (lf 1008925627905540248) (lf 8191048000041778364428) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147495)) (node (node (lf 4093911067) (lf 1117010364258517078) (lf 4093911067) (lf 4093911067)) (node (lf 1564847) (lf 1117012562409111630) (lf 1564847) (lf 1564847)) (node (lf 15101321437) (lf 8191048004439824875540) (lf 15101321437) (lf 15101321437)) (lf 3227913)) (node (node (lf 11879653541) (lf 13690896460) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 9298240000213807661152) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 8191327230915257237530) (lf 132506789388457) (lf 132506789388457)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 14362001492) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1022439170599796748) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 118757993938976) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 11677319175) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 1144009971320127534) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 124809335242812) (lf 48934106587207) (lf 48934106587207)) (lf 16175145137)) (node (node (lf 98966046916740) (lf 1116991671687872519) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614280857) (lf 8855419042361449857082) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675162) (lf 118756651761676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136904768684216)) (node (node (lf 11208532131) (lf 1144046255673950320) (lf 11208532131) (lf 11208532131)) (node (lf 104465954111648) (lf 1117012562409111636) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644037) (lf 103364025614356) (lf 134705812644037) (lf 134705812644037)) (lf 3490077))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 15906349197) (lf 139652339056726) (lf 15906349197) (lf 15906349197)) (node (lf 15906611405) (lf 1022435872601735188) (lf 15906611405) (lf 15906611405)) (node (lf 2056363) (lf 101166210285606) (lf 2056363) (lf 2056363))) (node (node (lf 25839664226315) (lf 1106004) (lf 25839664226315) (lf 25839664226315)) (node (lf 33538930286613) (lf 9371864822732938641460) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 16846094424) (lf 122609976533143) (lf 122609976533143)) (lf 2007251)) (node (node (lf 2214797333) (lf 1026932874287022156) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1035940071326990412) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 87970459942926) (lf 53332690034767) (lf 53332690034767)) (lf 139104664395965)) (node (node (lf 8412526037914533249156) (lf 138550143057966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 7305604289999667413014) (lf 131407143297191) (lf 131407143297191)) (lf 3424565))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 91277957880799342247591950) (lf 136354743648356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16175079629) (lf 1022413882771505178) (lf 16175079629) (lf 16175079629)) (node (lf 1941733) (lf 103366441533496) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 16644087928) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 8486529193584326639668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 5903624713299868942348) (lf 66526426865689) (lf 66526426865689)) (lf 8389566517)) (node (node (lf 7969822190145161576596) (lf 131950321729620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 9372062994310682837068) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373654) (lf 118756785979406) (lf 123160269373654) (lf 123160269373654)) (lf 140204511707326)) (node (node (lf 3825541159) (lf 12482887738) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 9371954915616207143002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 87971265249306) (lf 66527500738601) (lf 66527500738601)) (lf 3178821))) (node (node (node (lf 1646725) (lf 3391869) (lf 1646725) (lf 1646725)) (node (lf 62125695688721) (lf 9297969756748374245422) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 1022408385884373028) (lf 6107619411) (lf 6107619411)) (node (lf 17114734831) (lf 108864805060676) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 1008901982968873006) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 1008908577555464250) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454455960) (lf 7969714092754625363980) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 7986798679)) (node (node (lf 2214764557) (lf 1080983766262743130) (lf 2214764557) (lf 2214764557)) (node (lf 17114325179) (lf 1117015860944044110) (lf 17114325179) (lf 17114325179)) (node (lf 15101305049) (lf 6936696429023057936404) (lf 15101305049) (lf 15101305049)) (lf 3490059)) (node (node (lf 15637815465) (lf 125358016593996) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9372026978707803340900) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 122056126218266) (lf 136905372803241) (lf 136905372803241)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 12684976293) (lf 15435874388) (lf 12684976293) (lf 12684976293)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 127554087092256) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 12482723845) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 9150593962542034059310) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 15235317828) (lf 52232641372183) (lf 52232641372183)) (lf 958547)) (node (node (lf 10256777027746147745798) (lf 102263507550266) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399027) (lf 8486511182484352008250) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709890977997) (lf 127552744914956) (lf 123709890977997) (lf 123709890977997)) (lf 1007675)) (node (node (lf 8338730055520019054755) (lf 98967723868206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1144037459110920276) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 7969876226739257507860) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789))) (node (node (node (lf 1155205) (lf 3408231) (lf 1155205) (lf 1155205)) (node (lf 1062952877965000844) (lf 131956025983066) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306960629901) (lf 9932922900) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194661) (lf 14765309990) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 14630821978) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 981883680853753908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878962077846) (lf 1859804) (lf 999917878962077846) (lf 999917878962077846)) (lf 2056371)) (node (node (lf 5972959257) (lf 1135019265344110668) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1135019264605585484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 8560036925811680657422) (lf 69825498701903) (lf 69825498701903)) (lf 1139548160517701820)) (node (node (lf 10847144904496058220550) (lf 12080234548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 8412724221582542372950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1044962122311188646) (lf 7305631311597431685142) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227961))) (node (node (node (lf 335889) (lf 3473779) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 136354877866086) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079569) (lf 15234973722) (lf 16175079569) (lf 16175079569)) (node (lf 1957999) (lf 8560172059089269456956) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 16912449543) (lf 11879456909) (lf 11879456909)) (node (lf 12416606359) (lf 8855473082258443518004) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509769) (lf 990873291277369356) (lf 123709622509769) (lf 123709622509769)) (lf 16980582645)) (node (node (lf 120409073868947) (lf 138547525812308) (lf 120409073868947) (lf 120409073868947)) (node (lf 2072765) (lf 1008923970718318670) (lf 2072765) (lf 2072765)) (node (lf 139652943790294) (lf 5903633724897170210836) (lf 139652943790294) (lf 139652943790294)) (lf 3195139)) (node (node (lf 7046766629) (lf 123157785346106) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9298239996915272777818) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 990895282449776666) (lf 136904835916005) (lf 136904835916005)) (lf 3162439))) (node (node (node (lf 1384601) (lf 3506557) (lf 1384601) (lf 1384601)) (node (lf 1450159) (lf 8265060175009817395246) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 8560262136579375169606) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 1135002772535476270) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 1135009369000886330) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844703002650) (lf 7010510422517748121612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 66527500640313)) (node (node (lf 1279055281669750804) (lf 1035953267547095140) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 12819341473) (lf 1135033558256894030) (lf 12819341473) (lf 12819341473)) (node (lf 1013431976714764448) (lf 8560009907512451268628) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260687)) (node (node (lf 3959808043) (lf 138552156323916) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 7969822190140798730272) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 11879620749) (lf 17046683732) (lf 11879620749) (lf 11879620749)) (node (lf 12249124496039062568972) (lf 1022399588717477908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941675) (lf 101166076067876) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 13690830853) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 9372026949020989390894) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (lf 974899)) (node (node (lf 14429659287) (lf 1116994971095728186) (lf 14429659287) (lf 14429659287)) (node (lf 34638576050203) (lf 9371954898024021098554) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232520908) (lf 990873291411587086) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2056379)) (node (node (lf 10773348921001831055364) (lf 11677630510) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 1135032458745249876) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 34637904994347) (lf 125359358771296) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232104501263) (lf 1022425977131155478) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 101166881374256) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1144013269855010868) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882133) (lf 16846143582) (lf 66526426882133) (lf 66526426882133)) (lf 1126034062429536434)) (node (node (lf 12416393367) (lf 125353386082382) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9150566957436944203852) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 8560117990604973473806) (lf 69825364418639) (lf 69825364418639)) (lf 69826438225983)) (node (node (lf 11745419427) (lf 123157382692916) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 8486529212276024311894) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 103364159832086) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 138554572243056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429389968) (lf 1022420480244023328) (lf 131956429389968) (lf 131956429389968)) (node (lf 7584210991) (lf 999920076172542012) (lf 7584210991) (lf 7584210991))) (node (node (lf 1450129) (lf 17046683655) (lf 1450129) (lf 1450129)) (node (lf 12013854871) (lf 9372026952319524274228) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 5903651734897633214476) (lf 136903762043033) (lf 136903762043033)) (lf 16980549813)) (node (node (lf 119859250946194) (lf 1026938371845161046) (lf 119859250946194) (lf 119859250946194)) (node (lf 174830805049390) (lf 1135024762163740750) (lf 174830805049390) (lf 174830805049390)) (node (lf 1585320401457315872) (lf 5903651739295679725588) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3514795)) (node (node (lf 11342766245) (lf 136351925076026) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 8855464099248444571744) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 104463939911706) (lf 136904835915977) (lf 136904835915977)) (lf 3342663))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 95663149400110) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 15235072038) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992432) (lf 1044956074325377112) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 98964972666932) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 1080966172667183162) (lf 1515689) (lf 1515689)) (node (lf 122610379350227) (lf 101164465455116) (lf 122610379350227) (lf 122610379350227)) (lf 13872496542763149099064)) (node (node (lf 1318945) (lf 1117018059967332359) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 1135043453861691470) (lf 12685090993) (lf 12685090993)) (node (lf 1892579) (lf 7010510426915794632724) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 1433771) (lf 14630469710) (lf 1433771) (lf 1433771)) (node (lf 5167996939) (lf 1022405085738827788) (lf 5167996939) (lf 5167996939)) (node (lf 893027) (lf 103364830920736) (lf 893027) (lf 893027)) (lf 3473751))))) (node (node (node (node (node (lf 548875) (lf 3359067) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 16643981390) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 1022425976460066828) (lf 6107521035) (lf 6107521035)) (node (lf 909387) (lf 7969885240535582031904) (lf 909387) (lf 909387))) (node (node (lf 80396297311661228071944203) (lf 1089543) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174686377) (lf 1144009971320078382) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 16845766704) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175194289) (lf 15571058792) (lf 16175194289) (lf 16175194289))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 8412679170193105797178) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 8560172032700990390284) (lf 122610245066907) (lf 122610245066907)) (lf 136905574121656)) (node (node (lf 123156108083344) (lf 1117019160351539302) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612656) (lf 1135024762163740756) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598678076773038304280644) (lf 101165002326036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 12684927117) (lf 131955757547606) (lf 12684927117) (lf 12684927117)) (node (lf 121509793849485) (lf 1022418280415428628) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 8560081975002093977638) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 638983) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579237) (lf 9371783757939645825076) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (lf 111830139851395718072385586)) (node (node (lf 2214797335) (lf 981896877879017548) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 9372026955618059157562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 6125039686479826386958) (lf 138553499295948) (lf 138553499295948)) (lf 1711436586065690684)) (node (node (lf 15369314469) (lf 126455514972206) (lf 15369314469) (lf 15369314469)) (node (lf 55531042054213) (lf 1117024657037197396) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 14765162516) (lf 131407277777095) (lf 131407277777095)) (lf 3260721))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 34637770743823) (lf 139653010145376) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 15234940950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974509) (lf 14765391920) (lf 1974509) (lf 1974509))) (node (node (lf 3288473613) (lf 15436144742) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 8855446060660679245876) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 7010402336126691033100) (lf 66526963769429) (lf 66526963769429)) (lf 8121131061)) (node (node (lf 12416458905) (lf 123154362794068) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 9371954907919625748556) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 104463134605326) (lf 140202833862871) (lf 140202833862871)) (lf 115457101795695841518534718)) (node (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 9372062999808240975958) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 990879889286758426) (lf 66527500754985) (lf 66527500754985)) (lf 3277119))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 6862999539014284247086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107603027) (lf 1022439171941974048) (lf 6107603027) (lf 6107603027)) (node (lf 8523735087) (lf 14765506622) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 95666437783598) (lf 1812127763) (lf 1812127763)) (node (lf 104465954029718) (lf 9298077849736501100602) (lf 104465954029718) (lf 104465954029718)) (node (lf 1117015867454570648) (lf 84671790792716) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8121147479)) (node (node (lf 1812111373) (lf 1117010364392734806) (lf 1812111373) (lf 1812111373)) (node (lf 2089151) (lf 1135026961187029070) (lf 2089151) (lf 2089151)) (node (lf 123710025212065) (lf 8559982885914686996500) (lf 123710025212065) (lf 123710025212065)) (lf 3260681)) (node (node (lf 12416524453) (lf 117661435084876) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 9372026976508780085344) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 118757591285786) (lf 136904835899593) (lf 136904835899593)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 11879669925) (lf 14630469716) (lf 11879669925) (lf 11879669925)) (node (lf 14698504387) (lf 1044959917515800588) (lf 14698504387) (lf 14698504387)) (node (lf 1007659) (lf 999920074293493792) (lf 1007659) (lf 1007659))) (node (node (lf 13624254603) (lf 11678048302) (lf 13624254603) (lf 13624254603)) (node (lf 3959840803) (lf 8265105211006091182126) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 15235252284) (lf 52232775721031) (lf 52232775721031)) (lf 1085498367919587504)) (node (node (lf 98966248267908) (lf 1135006071070359604) (lf 98966248267908) (lf 98966248267908)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 999920072951316492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1024123)) (node (node (lf 11476967587) (lf 1135043454465704056) (lf 11476967587) (lf 11476967587)) (node (lf 103366442483872) (lf 1080987063388209236) (lf 103366442483872) (lf 103366442483872)) (node (lf 134705812644005) (lf 7231979442191768993812) (lf 134705812644005) (lf 134705812644005)) (lf 3522845))) (node (node (node (lf 172037) (lf 3506533) (lf 172037) (lf 172037)) (node (lf 846773498378748044) (lf 123159932829786) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14832738445) (lf 124809334915092) (lf 14832738445) (lf 14832738445)) (node (lf 1663147) (lf 103365233573926) (lf 1663147) (lf 1663147))) (node (node (lf 43433863553039) (lf 14362386518) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 98961684283444) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962176198) (lf 124809469722718) (lf 999917878962176198) (lf 999917878962176198)) (lf 2007219)) (node (node (lf 3825410069) (lf 1035940073407561804) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 1080976068271784012) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 8560027918612425900046) (lf 69825498701915) (lf 69825498701915)) (lf 1139548161054703836)) (node (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9150566962934502342742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166999238) (lf 990876590483390486) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3522869))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 91277957943849737030778894) (lf 138553766936676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101173905) (lf 1022420479841370138) (lf 15101173905) (lf 15101173905)) (node (lf 16980484301) (lf 107764488110136) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 16644104312) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 8855464075059188760628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 6936642381429482881036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 7852564565)) (node (node (lf 1269787) (lf 136348368306260) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 138546787287118) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479638) (lf 14765113358) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140204511576254)) (node (node (lf 7046766631) (lf 12482936890) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575462789254) (lf 8486529214475047567450) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 90170288537626) (lf 66528037642313) (lf 66528037642313)) (lf 3195205))) (node (node (node (lf 1253521) (lf 3416479) (lf 1253521) (lf 1253521)) (node (lf 1369121227842846736) (lf 837765193437495342) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698602707) (lf 1022413883442593828) (lf 14698602707) (lf 14698602707)) (node (lf 16175194287) (lf 118760409858116) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1026916381478387758) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 1026922976333381690) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 990879888347234316) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 4093911061) (lf 1117012563281772634) (lf 4093911061) (lf 4093911061)) (node (lf 140200551866543) (lf 1144037459110920270) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 7969714097152671875092) (lf 123709890961569) (lf 123709890961569)) (lf 3195149)) (node (node (lf 15637881001) (lf 126457528238156) (lf 15637881001) (lf 15637881001)) (node (lf 1777865) (lf 9372063007504822370404) (lf 1777865) (lf 1777865)) (node (lf 9150666052579048063176) (lf 127553684439066) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3293535) (lf 1138823) (lf 1138823)) (node (lf 11476967565) (lf 16107044948) (lf 11476967565) (lf 11476967565)) (node (lf 42336231399437) (lf 124809334865934) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 990888686051000356) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 9371954891426951331886) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022435875957178438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958515)) (node (node (lf 1252047977019793414) (lf 1026922978548154426) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 34638710399003) (lf 8855446063959214129210) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218715) (lf 6124985643284297842702) (lf 139103322218715) (lf 139103322218715)) (lf 2072827)) (node (node (lf 1351717) (lf 102266258800686) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1035953265466703956) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 990899680093700116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 1062952877562298508) (lf 136354072559706) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854107422429315212) (lf 15234924564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 127554489745446) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174434898054) (lf 14630838362) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593222676) (lf 1026919677798547508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 2056412) (lf 999917328870719638) (lf 999917328870719638)) (lf 1859795)) (node (node (lf 5973155865) (lf 1144026464464650316) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 1144026463994544204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 91268994875406) (lf 52232909938767) (lf 52232909938767)) (lf 9335178535360133824700)) (node (node (lf 11342766243) (lf 12080283700) (lf 11342766243) (lf 11342766243)) (node (lf 1026932878448541828) (lf 8486511197877514797142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071983720075411622) (lf 87970996813846) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277113))) (node (node (node (lf 598033) (lf 3506547) (lf 598033) (lf 598033)) (node (lf 131403519221927) (lf 138553901154406) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429390024) (lf 1022407286104293408) (lf 131956429390024) (lf 131956429390024)) (node (lf 7584211047) (lf 107764756545596) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187981) (lf 16912539772) (lf 1187981) (lf 1187981)) (node (lf 12819308695) (lf 9150620987438333214772) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930391) (lf 8191020978444014092300) (lf 136904298930391) (lf 136904298930391)) (lf 16712114405)) (node (node (lf 120409073868939) (lf 139646903238740) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 1035945568885194830) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 6789077440436839301140) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 3825606697) (lf 125356808634426) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9372026973210245202010) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 8191201130125690634266) (lf 136905372803303) (lf 136905372803303)) (lf 3211591))) (node (node (node (lf 1646745) (lf 3539325) (lf 1646745) (lf 1646745)) (node (lf 16174686383) (lf 8412634127599762243630) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 124809335046180) (lf 14698569875) (lf 14698569875)) (node (lf 1144046262788341934) (lf 118760544075846) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262794264) (lf 1144016568389845050) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696389844702937114) (lf 91268860657676) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 13872496543863466164312)) (node (node (lf 1279055281669750796) (lf 1035953267681312868) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12819308721) (lf 1144040757645852750) (lf 12819308721) (lf 12819308721)) (node (lf 827491) (lf 87970862596116) (lf 827491) (lf 827491)) (lf 3326223)) (node (node (lf 3959775267) (lf 139651667968076) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 1022398488668962828) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 101165807632416) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 15906250917) (lf 119861129461846) (lf 15906250917) (lf 15906250917)) (node (lf 1495254455082893324) (lf 1022401787740766228) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1958115) (lf 103365099356196) (lf 1958115) (lf 1958115))) (node (node (lf 1140957195) (lf 13691297868) (lf 1140957195) (lf 1140957195)) (node (lf 1466515) (lf 9372062977818008420398) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 15235334214) (lf 119311441748167) (lf 119311441748167)) (lf 1007667)) (node (node (lf 14429642899) (lf 1135009369605242938) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160135155916) (lf 8559955861018387841038) (lf 123160135155916) (lf 123160135155916)) (lf 2072701)) (node (node (lf 10773348927599102173188) (lf 117659421818926) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8338874188302428700867) (lf 1080990361923141716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8560262109091584475156) (lf 57731273252903) (lf 57731273252903)) (lf 3162411))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 126458870415456) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879339946054) (lf 1022435872735952918) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389501005) (lf 103365904662576) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 15301927012) (lf 1140973581) (lf 1140973581)) (node (lf 134702859493557) (lf 8265105214304626065460) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 15571116136) (lf 53332287348809) (lf 53332287348809)) (lf 2007157)) (node (node (lf 14563877015) (lf 131950321729614) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 8412724216084984234060) (lf 4094124085) (lf 4094124085)) (node (lf 12913288357932669026390) (lf 101164599672846) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 14093884496544902529118)) (node (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 8855464093750886432854) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 14765178902) (lf 57731273498665) (lf 57731273498665)) (lf 3440955))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131956429357200) (lf 1022424878290599968) (lf 131956429357200) (lf 131956429357200)) (node (lf 8523735143) (lf 14765490236) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 9372062981116543303732) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 6936669403027247153164) (lf 136904298930377) (lf 136904298930377)) (lf 16443547829)) (node (node (lf 119859250946186) (lf 1035945570965700694) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564859) (lf 1144031961552699470) (lf 1564859) (lf 1564859)) (node (lf 193520556818464) (lf 6936669407425293664276) (lf 193520556818464) (lf 193520556818464)) (lf 3383707)) (node (node (lf 11879653543) (lf 138550948364346) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 9298185957018279116896) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 107762474844186) (lf 136904835915945) (lf 136904835915945)) (lf 3375437))) (node (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 1450153) (lf 963865983540903982) (lf 1450153) (lf 1450153)) (node (lf 12544308436063486623812) (lf 16845684774) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792662171696) (lf 14765719640) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5704425491) (lf 98961684070407) (lf 5704425491) (lf 5704425491)) (node (lf 1515673) (lf 1116994970223018042) (lf 1515673) (lf 1515673)) (node (lf 122610379350219) (lf 990895281510252556) (lf 122610379350219) (lf 122610379350219)) (lf 136905641238745)) (node (node (lf 6509830161) (lf 1135032459349426276) (lf 6509830161) (lf 6509830161)) (node (lf 12685090977) (lf 1144050653250650190) (lf 12685090977) (lf 12685090977)) (node (lf 1859779) (lf 91269397528596) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 1400995) (lf 15033172046) (lf 1400995) (lf 1400995)) (node (lf 5302214723) (lf 1022407284762116108) (lf 5302214723) (lf 5302214723)) (node (lf 1007725) (lf 104464342564896) (lf 1007725) (lf 1007725)) (lf 3178841))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 16912449614) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 1022435872064864268) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 8560181050895361425440) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 138547391594503) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 1026916379263664174) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1022420481854636088) (lf 1761367) (lf 1761367)) (lf 16175177961)) (node (node (lf 83572884127876) (lf 1080962875541815348) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622837) (lf 9298122885732774887482) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 107761535320076) (lf 122610245001371) (lf 122610245001371)) (lf 136905573990584)) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 104466222612640) (lf 1144031961552699476) (lf 104466222612640) (lf 104466222612640)) (node (lf 107598678076773038304280612) (lf 990895282047123476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906349221) (lf 136353804124246) (lf 15906349221) (lf 15906349221)) (node (lf 14832738501) (lf 1022420479438716948) (lf 14832738501) (lf 14832738501)) (node (lf 1859755) (lf 96768163708966) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 1105998) (lf 13758505101) (lf 13758505101)) (node (lf 31339638579221) (lf 918833285667848244) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 14496325720) (lf 122609976631447) (lf 122609976631447)) (lf 2056437)) (node (node (lf 3825410071) (lf 1008918475643289676) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 9372062984415078187066) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 6493974567954688507918) (lf 1826911) (lf 1826911)) (lf 14020088513050675347516)) (node (node (lf 125906229469349) (lf 131953073193006) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 1144050653250650196) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 122055723565076) (lf 131407277777063) (lf 131407277777063)) (lf 3309873))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 126459138850916) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101173961) (lf 16845553686) (lf 15101173961) (lf 15101173961)) (node (lf 16980484325) (lf 122057602613296) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 16107217008) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 9298167918430513791028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 7969633027961332547596) (lf 53332287332377) (lf 53332287332377)) (lf 8389566565)) (node (node (lf 14563942553) (lf 125353386082388) (lf 14563942553) (lf 14563942553)) (node (lf 1548475) (lf 9371972922318135263308) (lf 1548475) (lf 1548475)) (node (lf 140202699612375) (lf 107761669537806) (lf 140202699612375) (lf 140202699612375)) (lf 140203773386943)) (node (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 8855446081551400173658) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 8191075029336124031002) (lf 66528037642341) (lf 66528037642341)) (lf 3350935))) (node (node (node (lf 1253509) (lf 3219847) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 810743596075876398) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 1044959918857977888) (lf 5704933443) (lf 5704933443)) (node (lf 7449731119) (lf 122058542137406) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 963865986829303854) (lf 10134659219) (lf 10134659219)) (node (lf 104465551376534) (lf 9371864826031473524794) (lf 104465551376534) (lf 104465551376534)) (node (lf 1117012018962432152) (lf 6493974566855176880140) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8523800679)) (node (node (lf 4093861909) (lf 1008926172224684122) (lf 4093861909) (lf 4093861909)) (node (lf 17114325167) (lf 1144034160575987790) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 84672327663636) (lf 15101321433) (lf 15101321433)) (lf 3293449)) (node (node (lf 15637749925) (lf 119860458373196) (lf 15637749925) (lf 15637749925)) (node (lf 1646789) (lf 9298194966416557129828) (lf 1646789) (lf 1646789)) (node (lf 136904835899561) (lf 999920073890840602) (lf 136904835899561) (lf 136904835899561)) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 12685025451) (lf 15033172052) (lf 12685025451) (lf 12685025451)) (node (lf 14698504331) (lf 15234859020) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 14765260832) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 12080685108) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 8412724199592309817390) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 16845865020) (lf 52232775720983) (lf 52232775720983)) (lf 974965)) (node (node (lf 1237015) (lf 1144013270325116980) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 14765096972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1040507)) (node (node (lf 12013838499) (lf 1144050653720461432) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1117015860944044116) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7969849205141493235732) (lf 128108474179749) (lf 128108474179749)) (lf 3178785))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 1062952877965000868) (lf 125358956118106) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15906480269) (lf 1022439171136667668) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023323630321834) (lf 104464745218086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961448974183116652550) (lf 14362001415) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 1008905279020580916) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917878962176150) (lf 127558584336488) (lf 999917878962176150) (lf 999917878962176150)) (lf 2056419)) (node (node (lf 5972893717) (lf 1080976069681348684) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 1135019264605536332) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 90169483231246) (lf 53332690001999) (lf 53332690001999)) (lf 1139548161054703804)) (node (node (lf 10846892702916925472774) (lf 102266661453876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 918844288368394372) (lf 9298140915524447191126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 84672461881366) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3178809))) (node (node (node (lf 335879) (lf 3391859) (lf 335879) (lf 335879)) (node (lf 97318524510351) (lf 139653278580836) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174915729) (lf 1130506870898262042) (lf 16174915729) (lf 16174915729)) (node (lf 2072813) (lf 990910677626060856) (lf 2072813) (lf 2072813))) (node (node (lf 1187983) (lf 16912449541) (lf 1187983) (lf 1187983)) (node (lf 9002857884217955877012) (lf 9150611980239078457396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048106303450790821912) (lf 7231790286609372577804) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7852564533)) (node (node (lf 3959644171) (lf 136347495596039) (lf 3959644171) (lf 3959644171)) (node (lf 1548469) (lf 139646433132622) (lf 1548469) (lf 1548469)) (node (lf 139653010940122) (lf 122055320911886) (lf 139653010940122) (lf 139653010940122)) (lf 1148555359906676926)) (node (node (lf 3288670245) (lf 117660227125306) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 8855464095949909688410) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 96767358402586) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))) (node (node (node (lf 1384593) (lf 3441021) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 837765193840148526) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1022418281489170468) (lf 14430134467) (lf 14430134467)) (node (lf 17114718439) (lf 14765555780) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 1080959577006932014) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423310975000) (lf 1080966172667134010) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232909840411) (lf 8191075021639542636556) (lf 52232909840411) (lf 52232909840411)) (lf 66528440295513)) (node (node (lf 4093911053) (lf 1144034161046044762) (lf 4093911053) (lf 4093911053)) (node (lf 12819341497) (lf 1035953265466703950) (lf 12819341497) (lf 12819341497)) (node (lf 15101304993) (lf 990879888884105236) (lf 15101304993) (lf 15101304993)) (lf 3162383)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 1908937) (lf 9298240003512342544486) (lf 1908937) (lf 1908937)) (node (lf 9150666052579048063144) (lf 91270202834976) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 12684976269) (lf 16643981396) (lf 12684976269) (lf 12684976269)) (node (lf 1495254455082893380) (lf 15234875406) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056429) (lf 96768029491236) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 12482723847) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 9298185929530488422446) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 124809335324742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974947)) (node (node (lf 10268893331) (lf 1035930177802911802) (lf 10268893331) (lf 10268893331)) (node (lf 33539064422427) (lf 9150593969139103825978) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766861) (lf 7010429358823966933006) (lf 139103053766861) (lf 139103053766861)) (lf 2089211)) (node (node (lf 55528894275619) (lf 112161863598126) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1080989262411497556) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 8560172037099036901396) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309861))) (node (node (node (lf 1351813) (lf 3457383) (lf 1351813) (lf 1351813)) (node (lf 1062952877964951692) (lf 138553095848026) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 52232104534087) (lf 16845537300) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194637) (lf 990893084902883376) (lf 7584194637) (lf 7584194637))) (node (node (lf 95667176464518) (lf 15033475168) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716973740181) (lf 1116991671688134708) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1044959923018727518) (lf 1777753) (lf 1777753)) (lf 1859763)) (node (node (lf 10268893333) (lf 1144026464598868044) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 8486466156383682871372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 8560081961807954444302) (lf 69825364451415) (lf 69825364451415)) (lf 2089087)) (node (node (lf 11745435815) (lf 117659824472116) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878649892996) (lf 8855446079352376918102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 90170020102166) (lf 1908841) (lf 1908841)) (lf 3309881))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 139653412798566) (lf 105015240155279) (lf 105015240155279)) (node (lf 123158994157712) (lf 1022408385615937568) (lf 123158994157712) (lf 123158994157712)) (node (lf 8523751535) (lf 108864268189756) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 17046683653) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 9298194940028278063156) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509721) (lf 81373255860236) (lf 123709622509721) (lf 123709622509721)) (lf 16712114357)) (node (node (lf 102264984453258) (lf 981902375437156438) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 1080981565829988430) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7305586274501646270484) (lf 53332690018337) (lf 53332690018337)) (lf 3326211)) (node (node (lf 7046832169) (lf 126456320278586) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 9372063002007264231514) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 8560136011600552755226) (lf 132506789404873) (lf 132506789404873)) (lf 3260743))) (node (node (node (lf 1646761) (lf 3359103) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 9298077843139431333934) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 15235055652) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974385) (lf 14765572166) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 1515701) (lf 963872580610719802) (lf 1515701) (lf 1515701)) (node (lf 12765696388194831515674) (lf 96766418878476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 13872496543863466164280)) (node (node (lf 1279055281267048460) (lf 1080989263820882020) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 12819308705) (lf 1135039055815114830) (lf 12819308705) (lf 12819308705)) (node (lf 843875) (lf 8560027921910960783380) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 3959775243) (lf 688206) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 1022399588180606988) (lf 5167996995) (lf 5167996995)) (node (lf 9150666052578913616040) (lf 990895282852429856) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408215)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 12685025421) (lf 123159664394326) (lf 12685025421) (lf 12685025421)) (node (lf 12249124496039062568972) (lf 1022405086275698708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 8560172045895129923620) (lf 2056431) (lf 2056431))) (node (node (lf 5167489035) (lf 13691314252) (lf 5167489035) (lf 5167489035)) (node (lf 12550824099) (lf 837768492375031860) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 16845946950) (lf 119311441748119) (lf 119311441748119)) (lf 811091)) (node (node (lf 963853893275631750) (lf 1144016568860000314) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 8855464078357723643962) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553499295962) (lf 81373390077966) (lf 138553499295962) (lf 138553499295962)) (lf 1711436586065756268)) (node (node (lf 15369281699) (lf 119858445107246) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1117019159478976596) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 118757188632596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 131956428636256) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 124809334931478) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177957) (lf 104465416306736) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 15435874309) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 9298122882434240004148) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 5903597691702104670220) (lf 66526963769431) (lf 66526963769431)) (lf 8389599349)) (node (node (lf 10805780629) (lf 136348368306254) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 8855446073854818779212) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932669026382) (lf 8560136005003482988558) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 14093884496544902529086)) (node (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 9150611998930776129622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 122055857782806) (lf 66528037642343) (lf 66528037642343)) (lf 3473723))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 138555109113976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069563076752) (lf 1022425977802244128) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 7449927759) (lf 122058407919676) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 1543675923) (lf 1543675923)) (node (lf 104465954128038) (lf 9372080995515052818484) (lf 104465954128038) (lf 104465954128038)) (node (lf 136904298930329) (lf 7969687071156861091852) (lf 136904298930329) (lf 136904298930329)) (lf 1135043461982748852)) (node (node (lf 2214813717) (lf 1035945571099918422) (lf 2214813717) (lf 2214813717)) (node (lf 12819325103) (lf 1008926169741606990) (lf 12819325103) (lf 12819325103)) (node (lf 193520556769312) (lf 7969687075554907602964) (lf 193520556769312) (lf 193520556769312)) (lf 3178761)) (node (node (lf 12416524455) (lf 139650460008506) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8855473106447699329120) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 990900780007997466) (lf 136905372803301) (lf 136905372803301)) (lf 3440973))) (node (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 16174686377) (lf 1080959575597367342) (lf 16174686377) (lf 16174686377)) (node (lf 12544182333624451366932) (lf 1022418282294476848) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1657386792662138928) (lf 122060286967896) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5704458261) (lf 963869285229969460) (lf 5704458261) (lf 5704458261)) (node (lf 2039993) (lf 1135009369000935482) (lf 2039993) (lf 2039993)) (node (lf 122610379350171) (lf 103363488743436) (lf 122610379350171) (lf 122610379350171)) (lf 136905641107641)) (node (node (lf 1297089471455625232) (lf 1144039658604183652) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 1026938369496236116) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 990888684977258516) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 1532075) (lf 15301640270) (lf 1532075) (lf 1532075)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 7305793446681575456800) (lf 893003) (lf 893003)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p28390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8e42b876300b12ebe36386390aea0b3416581950676161c3908ba99052217c437425184a2070a473c7fd0efb21943be484f89be01e22a4c8371015146e436884f0d490c3e7ce8f990a361a9c2a487070d1617ac473830e96cf2ebc3c048e799563214358862b0c3e011402180470092311c60c8c7d04be327c25882410922239a3bbc8670eed146e229844f0e32146a2a4c7190a92114c7c74b5d82623c122a4c7010bd615245ae8fa88a9315245aec047008a1acc1714b5181be044a2a4c7190e2e01e426d854919761c5c5a88b670a5214ac2968b5c96cf2d7c5b6853517712d7e29b853916a52d4638c871716a22f2c5af853b17512d4638c871716a22ec42978b6696a314c42998b509f53137c7d3c45300f13e96022804705cd3e8e367885190be2144352476f90ca1dba5d7c8570f212d6e7d18b5b175d3e8e29b853b16c93e8617f87069e3b1bac24a8f1d0b3d1db6433876c9f3f011402382e29f3b1a9c7cdc2ff0e093e6635385e907da1c0a7cbc0d900f13e561ab838a92770ef449d4f938e32147a7c8c51f19693e3e227851b8a3632d27c6c7eb09011d9602c8765100126064bf898100f13e2e067807882bb052403c415b82ba006c0ad4b5b8a722d6a143c287050a01e27c4c2750cda09827c3c127026a125a38fce8d0d9217fc38f4f859eda143c317847508e608040fe80269ea31c5c3398f509f071f0c3e4880e9d7b1c5c337874a900b3af440247f990be1fe27c0c0db00f13dfe3e487c2906f212c41b487790ee1ee439fc70f0e7e1a6c18f4f7d9036156a7bdcec110d13de633d826704b93dde79b862e8e630d243984f7590da206a7b9c8690fcb21e43f24f1f8aee3c7a7b8c6e70cba1cf27b7c0cd01693db631286b50a1d3dae10283349e730ef42cf482190423ce275ac6410e5d1cc638d87310e661ab475a4f698eca01623d9c8570f651ede40b87b69ecf11ac24b4f658b5217ca787c6571e1d1d763ae873c907b195c39e4611907a18427a2c66b0e911c9638687249e331c6c35c829f05423d1428847598eb221aa3aec71110ee21ec3ae875910d2201c78c85ff0e493d8e102862e9e1f1c444108f39100a1cf43ae868f1e1d3d8643c88049e731c4427a84f30c0a3ce23a1c70f0e853d7e038807503093d76331874290431c3443b887b0eba1d6443488071eb91d6e3ad88209d231c6c7484f5d89ea13cc2ff86930e3d139625c849689c3138403a84e49eb71c3c38f8f599e4a3d5e38786e70cba1cfa2d1c5770b453d563648ab69ea718f4394c6c90e513d461b6874a9e9f15ec2bf81c290731d7441c86108e4f1c9c308886910f220e2406c75b10193d3631e8f4b8a721c3c7a4871f10d21d7440288771d4d3d2629c83ff0cc61c3c34786930e7a116c2784f4790da201a7a2c40d004d3d0e0ff8e9d8e360a6474e4f418816101c013445b88b6201a79fc02302b13cf62dc85a09e773c8c43e4f398d321cf279bc57d0afe009a19ac35d0e360cd279ac6e90a761cf2799c8710fc3212c3f04f318a3219343994f2f8cf63cb6435886d10893cae74488429de319447784f298cae3c9e387873e9bfb37f46c8816b1a013c9678588769e47217c41a483b90761842790c3531da93c7e1de85a29e3b20dc42587fa9e370a0c1174ebb9d761d1278cc71109e21a4c3914f178c02183c33e823d08813c5623184949e2718d4788c70d0e3d1cf6387873c9e1f21a438f4f0d900a3c2e43c88689e13212c3cf4f0781ce0422782c2f500b21ed43b2c8410ec93c0e14e86bb01e60b8212ac0470b4e09540e142d1806e076c0c581aa858f0b1c35682d09e0311b428540ed81da03ac35d4eff85260cc277ec29105c1041601a8291053a041277dc0350dae043277cc3e108b13bde35c84ac9deb00d40a080789c0f15ec2d5862e9c03011c0fd81fd038537fe6ff8e0707a638026ffc3d707b637fa779c399078d3bc638d81ff0c5d3bbe07481049ddb07541774eeb8a0e18ba774c0e902820412773c1fb0ca210243174ee587c21172771c04907ca01e2770c0a90ca208ba76fc32902ad1e5643387948fa721943e94ed78e2e3b5a76ec44700f13b6e3ae88690e4d3b6638687b90f821d743ad8869101a13cc27a86930bfe1c9a76bc67306ce1d2a76ac7150c8e1b643974ed3861a0c3e18780789da30fbc03c4ecf8d921c3c37484631d9b3b3439388690eba1ee4426831f0c161a92766c5fb0c021a9418f8ecb90a2217c3de4ec981ce042a763c06d09c520fe3f186110eb620fa762c46309721252761c46d0e32144420683c89d8321e43dc41b585360bec0da82de9d7f3a7c2ac4ebd90f2206222dc75910f5115622a807108b53a1e7438510866b0d1c19a4ebb9d2a0c8a75cc4651d6f04042404eb58c360cc2759c64d0a393ac614982ce9d5f12e42ac4ead8af2164a755c78110ae1dc2754c7190812143a753c70f0cc60ffc39e869909e13a9638a864d08121cd4355850e9d470fa43814ea185321aea74fce8910313a761ae83309d371c543984e998e360a641984e978e1e1d043a1868f0bf21c8274ac87b0f7721b43dd4e9385160c7a748c299040a0cc2747c70f100a201c3ae875910d221ec38f85f90e7920ee436883a9d1b1c4423284f09d170e541ef86d507653a2643c88769d0f11cc23a80268bdf15ec33881c10b6917b62f680770bdd) (ReplayFast.packedGroup 6 0x12476148578a723a9a42ac5771f99214e0b68cdc909b1c4c749484b807a2d42424c577176121063228fbc906319147df4251808e0942414c2991f1d209e3878fae9047022476f43238e260c8a2c2c5750b09167e2bb859e833700bc0cd4199805e06621d5c03107550ea601883a8875b00c41d640a38056028a089c03d0225045601e8114822300f40884103805a040a057c03b015d06c601f81b0836700fc0d941af807e06ba0cec02f03390f0602083c0878701041e143bf80820efa3a0c70f0e8116862bb85a08fdb21b43f6481790da209a3b3c8790ecd1fd643c88308faf21e43fa47cf90821f3a3d2c8410f491dce42087728f9321043eb478190ae1e023d6c7c90f591e363e4878c810b208c04247f390461fca3f1c8230fc51e2e411878a8c23212c308481190962122401c85f10b91eae42f87aa8fdf217c3f747d190be20a23e3c7c70fa11f6e3e388028f9b1f1c3ed47a7902e1e9a3cdc8170f351e5e40b87968ea7219c3a9479d90ce1f320fcc86503f11d4643287508ed7219440846a590aa1a923b4c8530d491d9e42686a483f31e740fc40858ed6021202cc76900b11d863b380588ebf1d8402c47578ebe0162005c75700151d563aa800a8ea71d4c0054fd7874e18ec366841f013608d40ca85889d770d64332870f02a207cc75d47c38f861f2444187449e7b19542bb8f3c900f21ec436880709f13d763878f5c863f1c4c18f43278e260c9a190c71306410c9638983248e8b1c3c3a244f58e2213d227cc71109f113c638884f089e71c4427944f78e2213da2c3c5750b0d16262ba8588873301241cc4f058e2e3c127b7c0431edd32ae2bd8caa861f1c541874f8983f63e2275ac7151d693d1638b8f4484ab077412a4f07806a3c1a798c7151e613cd63318f349e031c647804eff8e363bfa779c0491de53ba601a8ee89ddf00d477741c3808e070a1e5c04907950f3e02483ce879301241e443c780920f1a1e6c04907991d3638b874c8e971c5c3a547498e2e1d223a7c7170e9d143638c850c8a171c6428543398e360ce2288c7190a21142638c85088a1f1c642874ea58a2e3a92054c0330151064e2bf8192873b15f41ce410b806a042a083c035020d02e602180b88b6b15ec2da4ec9806a3b2208fc045023d02de02180b68167010c05940b5808602d2084c0350211043601a810c8b2b15e42ca45b38af616ca2d8c57b0b6116be2bd85ae8b5b15ec2d641ab806e06aa1d8c03907610ebe01c83ae876b00e41da43b380720eca1dbc039076d0cc638d833086671c6c19943378e360cda2cbc5790b2d16662bc85988e6b1c5439a47338e2a1cca397c7150e5d1cb638a872c9f97010c7e54b0d8e1a2c3200cc037003120d631f88349f3319147cc4f6d8e323db27a7c0471e9d3a2e01c8e8a8ea31d44005409381660244049862e9fab150c0ad4fd389fe056a7e8ce491c861bcc71d4fcf879615f41cd86ba88df11bc23880269f9b19742d04fcb819e3f2a1ccc39907913f2e04980b49f93010c023825e9f6b15ec0e08fb4961b1c443898b0c9d47281c29d8a288e071b542ef87029ce301242594e2f8afe189c0d5823097cf15d42bb8be69a8b35141208e2e9c6338c473843038606046c17145938daa3a8c2c94fad9b9e058467b4f75895e3d663558706909f13744274edb82be05ac6704917827a04ec38348eb9b4205ac686401980c200640d547b9802a005c0ac47218e1a1ee202dcf99188e0c3c468805b007220d47e38edb1e0a1c8446f890311ee243c31c86c70f3f07cc1ac8f588e430c3c4688fc71db63c1402d8039106a1c84476891512fe0d643cf47218c721b2c3868033006e01a448b828304620bfc7d88e0107160b7c0bd86ad0e0e12dc2b888eb0e423d6e2af886b9eea21aa48bcf0500b6245c44a835911b1245e31c86cb1e0a016c01980371f5a1994141823103de3c2c1418fb10d96016c48b4edb91a23f1c76d49179eb6245a7e3c033006e0cec7dec283046d3d663328f0b8e1a3c2a76dc05b1f7a223c1ab879f8d96016c3868039106a00cc01b828304623ec40f786270f3e23b447086391db51e7e3868039106a3d643cf89149eb33d644604fc58d56127c3834f598c721b2c7ac4fbd9f7a0d944874fbd86ae0d947d6c039106a3eb44bf405b80b601a4008806b00263ef27e1c6c70c723f0638687209f7f0a0c0ff82309f7b0bfc14c835d1f1e0b847a781c30baa19a438585ad094a0f1a7ddce1d1b160ab47254fb987fe3a327dbc16518911c8e38687229d2707cc7494fb58baa32aa3cfc665007220d40f9828b063e1efc3e1884b0f921e7c4418f5712e617546558fb1035a099c1244fb399e205946e54fb18baa19a43464faf88d614dc2794f0b8e4221de78588768fd3212c3f44dc18a6e1cf2674ccdd19d205946e04cdd82be05ac66e4fad8c721b2c386891f11ea07cc76dc28b063e1ee676d87b89eb31c347ac87209c6338c42ce8e6a9f5709ec1b18f9d85fe0e2a7ccc033006e09d40fd8230988f1b5c6234ecb9d961a92623c035006e0a446234f8f85fe0d7416f4f058cd61d2a65dc033006e1a343118230995719a42d74c9f89aa1c0a63ec66d04f61a3241ac57918f91f9e41a885f0fcd31f636a85df0b250c3e1878033006e3e74315868b046120ae425882a988f0bfc16640b1807602c25d8c65d0b3d)) (q (ReplayFast.packedGroup 6 0x3ac61498eb10592050408351798352192c1175177860e1c2a8bac817108943fe87f887ca2e7171c2c3916f0ded45c62e38584a2df205c42d50bf905642fa8b6c3410e4945ae408867aa2d3043c77e516785f23bf28b2ce890e79458e365833f1f81458674f873c9e573cac39e515f8286138a840c64b210145767958678a2b71b2478851598bd6016c03c41198042006c08c846ea2af03b48a4515581e603c435d47758f9a1dd28a9c67104b9454609e84a5023d453e23d914d81be040a8a5c5b50be110ce21984250c5d452609f8106a28f008400e8156a28b1a1c341862ea2871f343c3514188f60e441d4513f8cde1d3a89ec9990a5e267289dc42d08bd44e606a845ca26f1f1c3bd513580ee01bc22e51338b720eaa898c7010be944be878810709d61b5c07651038c6a440a896c29105bd44ae33881c10b5d44a630c862d045d449e32786db0e6910be211842f0c5d1da641b8768a24b03d435d512385221aea0c7c18f035544862b584e2a23f16340d5511d81d2041a88dc2d30d75446616d86baa22f163c1d9511589560f1a889c0890151444614e8026a21f021c06480b48e7f3a24760873ea21b1adc171510b9e4e442674a831ea20f022c06a80a8a20b078c0d551039e5e3c42880c46d095d43fe40186f6a1fb14dc82a4ab78d9a1b3c3608ab6a1f71d9c42c50f98d360c7a237c46f095d40d636590349e771b9c7ab8f3b109143de401887ca1eb075479c50f388c6146a750c71b1d4143c60a1810ca1df3c9439242a185420cda876c4b9020243ae2318480a1d31ddc3bf50e781120562872c6650e89438e08082b0a1c30a6417050c98d7e1c8a199c29906ba0cca863c29906d6431c86450df8c461d2a86ec63b0b11436e1fc841ea1b3040424150d59ed2435286bc6e10e81435640084cea1a7070417350d18c7a1c92867c0ef023d401e17c9006a19b1d0c3a085f921971a3c78850c986d61d2a863c62306714316327872ea187193c860c3530e5d42fe0ca8586a17b1d04303869b064d42ee34d8744a17318e478850b7867e2132803c291200d42d61ae82f7068a0e1a859cf5d15dd416e1a3905aa1631b24391432f86c20d2419783310e5d42be3718850a15b035c0c250ab8db60d4439750a98536070a853c601064942961a08fc2a14718047e050a18dba1aea84fc26702f60e0a84ec1fb0c5d426e23284f28b130e9c2c4509983520b3a222c3ff0cce111284bc32b0d7542563658feea0171b7480550939e223c943a0509189021fb63f6887aa11f1354841508d8c92422e36e8eaca1131824278507d810e009a1afc35f20f940c63659030a10f12ec24b5085897611f2841c6d7060e1c1a840c1a90b2941fe2db85aea0fb081477f507b868641e63658722a0ef1afc3648ba4a0eb1d9c434507380ee01cc27544e588c61392838c62d04652a8e1a1834115453dde037807303090cc6309874a865f1ab43a58623066105560aa8153065e3dda837c32902b5089e113862ea057118c815506d8eee1d7a835c1a920d3192c2cc506786c2413a832c6c91fde3c3474350638bfe3c42830c28b0649417e231847ca0bb1ba425c87411d3e156a82dc1ff0661416614986baa0af1fbc401885109020a9c37c50558dc21afc747505390f61d6478850518c721b1c788504f83fe3bfa826c465207d3efe2048fbe9dff0d1477f504b8cde1d22824c5b70b593a3e74784f10bfe18147888f250e79411e3688850a07f1b2438f8e8f09e221ec81f5045903620643ac8e8920873c442fc873ca0833a24278903f8c0a1cf281ec5b7077216b281dc80d09e540e625b86f4a06f3c947e0503582020d0c2418fc120671fcc4395019872a0f1a7eccfd910e53a361d3847d082e1f843f845e58d7e1b9480c84bb1d1a0ee440485e50b593ffe28c8ffea0630d0c7e0502f8d923fba816c3a90f8e0162815c4bb092940a632386d90e59409e42f90258dea408e3fa88588bcb200c2db86f48b2717942c9502185d20b22801c6472005407e3ac885aa03b0fd4393501b8d8216ec37b4f7d8e3e3df280cc46b09763a3480bc4950ff2202280ac7a70ec1404e0a08108a0230a2c19040b9811e02e2807ce131c161bcc6fa426f8ec21e9c137500d8b763b7e31d8edea01706a416450099e1a3f0238fcf470eb21c7a803c6d7059540163be8756a0071b64756500180e6136c3858ee10e0d3ffe326872c9ffb023c05a4f3186a63cc27fcc6eb10fe3fe443e4ffb84f209dc03c4ff9906e1fe442484951fef16dc25b870a86cf0d9c339874e9feb0a2c1934ff388fa3fc63f9882c9fdf18f47884fed8c9a145c3964fe583e63f927f5c6bf1f993fa625d8e7e9f9b18f47e68fe79e1a3c427f2c3411f823dec1914fe3819e02da7f0c64d0e5d3f7e25f8e7e9fbb13142ac4fdb81b206127ecc75b0ab13f3623583f909e13efe28985088e4f1c340f983410e4d3ef60f585f09f5f0ffc2784fa9850209f403c4f8f8fde20227c2c6c3098a1bd279cc7610f4e09c278ec54108da142278bc1eb1dc31b542f84edf874e1612766c1f3064d3b0e06680b69d4f1d443ab4e9389761bd2743c3f91d192ebe3868bae9c5f1c647c24cdd8cce3c5a5d8c70d1d99024e021809296a315e471748798aee3c72436c4511f511c7e386871e90cf1c64743486580663b822c9c5790b25217e3758f3890bb) (ReplayFast.packedGroup 6 0x1aea064c087019202a2916c0e7023d48ae0f38ee2a453237446c8078a44f03a49025225801e005c03c5223801a005403c42c18582041a910c0ed020d487e036807109d548761f680d908ad0ec62b4897a872f0e5c1d84efb82120b0677d80ec856f042415b82c10d75486e15d9012a4330aec774408b8116023431752178b1e0ec288bc3eb222d485612380aea427007c1d75211872216741e0520f827a433a893c03301a201e21aac3d307220efc1d4879d0fa909661aa9126849f093c12c862ea41b15940c2458d8b1a0b42905c7b705dd06ce3cd81b2a41301d4084520783a20bba902c143020d3b1e0388ec69a47031c691501987be4062768c0db1da1480e12981c3003a02ca664c03107b23da265bc2c11a8d214e4298cc902c63332643c6db0db206aa626cc4d02de058c5fc4c438922310a637c8171065309e6528557196d023e0478f36984b309c6378c87055e3092860c64f0d524302900cc1f025e31828ffc7d307812e562df8b94959b048c06f8110959715e42bd8acb159e16fc5664c2b826604ac61551f1819247c2626cc4d02c230028fec037006608d28fcc6270d6e15e42bf86a9046608bc48291f8a20b15e42bf9104a3f7050c2754c7198e20b2a8fcc2cb035531c61708ad9826e039c0834ad595b22b52613cc71184e0aa46104c7185560ab463851f7885a02a25c1cb8302da058c60e4b83984e057c6264b8197022e0a8f7d1ef180205ac61351ef82da47ba8fac01500ba02a28f9c2bf121547c604380b2a3df05bc5fa51ed82920f8c2754c298f06044a60dcc290922306a8f5c6110f7e0c928aec63322b947a62b7872ca3cf04fc0864b9f973216e45cf51e58226239c26651e381d2042a56cc5b915b1478605e8f689e0f15fc16881ab00e63c1c886490b8af215fc4854bd9a3c22f642e38bdea3c316ec2df8bdaa3bf006c0544c5d8b06317289dc12502254456020803d18754206054801b02112e062bc857b170216ec5bf4fcf8d6a15ec2be83c909613e7e65e8ca90de632227b2c60f09ed306635b8c189d1715e42bf81e7035535467c784809a9f324c23d8ca8876715e42be83b29a9709041374d498d6e3e7a482c0351209351e0a0810c9a7b15e42bd806300c217c2604cc0902d630b2697c0d52275348e3b19114994704cc64cd01504d93106168825c98330474171497b81aa115a4a7c53b13f9242e0f281aa87ef3264651849118810e8631d83a107ee107a482c0e901123cda47ec5790af601d403985f08f9f0fbc345876581b611722c8c6570dc23c9a2c5c6dd2101013601e804d1a4512a63b284cc858b184c30d8260809f192c756404d807e34d40208d49009a0b5c69e804f0dae1b7416d8d4b09520f941ef8d51058a351a254c6dd0dae00fc69a80411a9212a46a387cf1aa20b163798591129e34bc23d82c51a3d0b6e09e84a507c6139a027c03f1a6a0b5c69e804d008235247648d1f05b6352c09e84a507c6139c74586d50dfa351c168804f1aa10b6e7648d1f007e34d416b8d3d009a01046a4858b08f6351c1ef82da8b1700fc69a88fd055a34bc168858d0daa3544379894e85b73b2468f804d0082352474583950952162c16d8d508f9f07847b245918de6160c4bd44a9872a0eca1cdc7cf10010b6e026803f1a6a0b5c69e86f3129e242c23d82ad1a8e34bc2c883b2809f34bc15685831209013601f8d350082352460c804d027a12941f184e7008a0b6c16b87050b523f3a026c03f1a6a0b7402682d71a790136174804d1a5604e401f8d350082352460c8c1705b63c0c08f84a90d75013601f8d350082352460c8c17009a12a488c404d9a96353c01f8d3500823524025804d009e0e6c2d48d5105ae34f437982f50f6644563c8817e873700fc69a80411a92306460b839b05ba0b5c781811e873701d41cd83ca9a9f00fc69a80411a92306460b85571a9e0f8488a839b873644628eec1ab05a2079c2d751db8b32079c75651d982863bba8b8c6c122e1458626286e122c2156a8ebc6890d0a18ba8eac9990a66268278cc6b91e31082e31682090416219a8e9c46b09f147461ae838aa39f3b4c03c85eb0e150e6626a845308a23b4c383870b0d5617541cc84aca07f119429c903ea2cb459442c51cd881214228e5cfd922b53df62628f7ca393216437c51c7a06e1cf28e2c4530ace1144769870a90bf15dc42f51c39e223c347d74805900a3f728e0cf11237f407c37a51bd8b3e1bd41dc84b7095946ee2a3874ea04f19642bb85bf204d1fd63fa8868a37321c48dbc8110cf146d61b0874c9e3314442078f18a36711b42564dc18dd237028d8c5c70de9414e31a9052a35f06fc01351ad86ca3af28d5c87d10061bd28d4c1ff068e3a728d3c6dd035246961a782c8a347150478051a183860b7a8cfd16f0b0d46762a08fbea33745bc37a50238dea408c2cf51999e4e181c18f51978dee46564018846a327182c18e851aa32343dc793518f89aa1c1a8c6c82b1015462e3f1841ea313161420b87e38fc620b2153c2a70ecd461e2a18748a30b0fac1db51838ba61c228c0cfaf101a21cc392517f86ca1d2a8bec64d215545ee2db82670cf5457632b86e10b8e45747935021845e08d414080a89e8721fc43e882b1006161c37b8195204129be31a8f430e4a3c441a086c914dd45ae8b5887e9e8718d47a1833b0e49))) (q (q (ReplayFast.packedGroup 6 0x4d267078da502d6343a7f6c6db1fd94d1e2a38748865b0cb431751698a4e200c3fc84bb25620ba48b48496a687043c9a143b787ce0eda58ccb1920a22c429a2c1ad26054d0e1748efc99b705c466d53418a5620164029338a5534aa4970533f8cde16b287dc6e521f63a4a84ec64f2182427299ec3e9076d20fe41f927a9fe7131436192e30b8e3fcc415869910c21bd299dc039006e16627f9c6c3074e3fcc97140938196024a99cc52b1f714cde02e8026a5a7118c969508788c6421a99ac18b046111c608e847101f142be2bb90aea66712ec7499331a63a11f2997c7ad10e9422e31f908aa65b189435d480187ba2002995c15109ed4ca614a86baa64f1b24386907f88c641fa2d7c4d5220106f60de85aea64b160c1d553238d56143a990c3a724f54c7e080890ea63b16dc1cf8eaca6370f644005319829a4b3a98bc5351f714c561fa8610a03b18f4333901ca627199c308531182a24b3a987c6f508ee45c2986c15f09014c2e02380490b694c263168230a60f0e7c2cb53058316070a981c6550b7e1b8c2d053018c96165a97fc02d0062120a97ec5bf0dc61bda83fc57720fd4bee03691de81db03b408552f98f361d5297bd12502ad4bd607d8480a5e71f8c86d52f188da1aea977c54123654bb632f8838a5d73d8495e4e938d863a4a974c4f70c1e0c8a958c6c3256142162319084a5cf196433c52e58c1e0c92971c3a722e14b860e082dea5bf054495e52a9a2564aa42f74e938dca3a4a96ec6330b8e19e27f8cff109054b6e32c85c70c660e9c8b89175a2ea19e296cc15114714b5e1dc843ea0ff1bac42842499e122044124867b035a41fa96ac1ad05d20b7a969c4bb09014b460f78610a59f11941ff84f6a59b18643168234a59700dc019822ca593007c0118156a10f1b9484350998dba426220fc3f5083d4b1e6c38cfd02d637da962c1711bed4b0e0a0911ca58307fc149834b066d13e61ff84f8a57f196433e52bd88ca4ae295dc82b0fc23f5a8b9c63322e54ae61fc84f6a56f022c0545021a042022411a52b58d9a18cc2e38465074e0fe42c2918d09ed3a461b48e909e7f007c79f52b38046042a958c6e509761be2957c049078a009a0efc1df038539ee25d8e7aa53b04f408f51538382454a5ebc5bf17d12f1623284f686732f5c5be853517890a7e14f929d0671476e8ed85f51d594ab638884650a35409e36190269e33082c78c8338a5571b6c86150bf8b8e1b04319916b0b22099c43f90bf045d4aa60f683e50bed45ee0e0912b05be16dc17486f68b5f19c412e917b0b5d4a9e31c86c70b0d4a8e20780269de311cc20685089dbb10247784cc9889a3b72126d16b0b2209a4135887f19923c2401f803b049933262c8887f105645c443e880322d6171c37092a30dea04d466487b51dd94a9632281ff045d4a8e2e390ffa1fe16428f5c71323d545ae32b86330b22171c8b54f798ce244ac0e085b71ef13a660ff8e98a54307ec322862ea53f17bc89583e5078d4676236919ca53b00740108158a5370cc43994b318c7618cc5985197a32e19ea87bd0f70b2140de81b8f269f4f11447d35299a2c63dec85b525785d20e125cac5c7172945662f4915882ab1c6c0aa42b782820ada8fcc61523f146062959180a0bb14c482e439b87aa0e6a82fc6c920bd464e37092568233019c08c460d8c1a464a800c07520012d4630a8b509f2f01147cb51a585ee4692908c3db242142862bc90a0a4c3103493043b188460ec2901c0cd240545061ea9140a29f04a48a7513183da44c280dc6e320354a160f39284a23f079c88f522d826e48b290bc3eb242d48762b8921ca2e318cc8b8512d85f244b242fc65f10bd215637388549097048c42548498dce2122128c1dd04a1013601d804ca0d70fa41d9430f8dba41aa14bc617061d0a5614b8294a52f3dfc43a8722a52b054427a529387be16b28d3c29105ee469a948c5df251f1b547cd415d83d205721cdc129072212441d6839b099d4a2e0a0928aa51b0f841e6528b996e4882944c6d50b2946be02391aea50f033c7fe52858b1e06aa941c0d5085a444a940c6130c4608ba768c1eb1da1025e04b80950c5d481e06a9206852b0a54013527f8c8618ba0a9c86702a6009a93ec63d07f2105a7cbc1391f2d416638d9058a4f70fd420b52799e5a19f28d2c291234949de3698ffe9f8b12cc7e284aca4eb0f841e442639456282429a8a3884b7098c311825aa4e715144fc42c583f609cc1628232a4e3220c3a1526f86c60b82936c6cb238d1436286850f08da1542935c5d50e1549a61b2874ca4cf0d94782526581963ff2931c2f71df9498600f802308e6055c287525f8d5a0b8292ec33d0641409e37584bb204d496e17f82e0a4b318d48b152578d7e471a92ac2010131494e33485ac90f30ef42dd887890033da440084d0a4a348cc088524f853a03e2892c0f72249085610a862e801300240cd524d87b63da2925c187035d49263e68058a40f10a405451f781aa47da11bc2ad240d08b6116861b046d491e0899245a2860f0a88bc023222d490e1518102a483051c893523f87c20f1a91ec4ff0a3d2d9e5b3817ea477013c0d5523981a202a2850c29121410f7e1ca83df075d48de0f68078a46b049c0ec811105ea48ce3db8784a46301ec05e80b0a45f177c31f868ca2ab455408f42d985b2) (ReplayFast.packedGroup 6 0xa4436d82f704b246948c582cb0a2e06545db80fb167e437423183a71fe1067e0d083530c9e1c3c2ba86c305063ad48b490ab0d56145c0cf83f3067a2aa4534863b0b1207cc4128ecb155d0fce36186e10342193c1a98283215645a428b8eb50d56067c1f9810113d20a2c14186e10d86162441787d10f5a0ac4174838506ae4d6a1f9c70f0aea2aa4534863b0b120d6433281f3104a3a2476088390e8a0c8c1f98527029a144239ac64d0e692d16334937c8f634dcc0d08bcb0f622d145f2832f16292d169338a95a3522c6a3d8c1a10d861ec493383530c8242ac564828b067a04048b48517168a0a0c8948589152a209441781f31d821eb418f82b106ae495a9b9c1a106a64dca3d8cbe506ca1ec29c2d26714892f2e5e59267178d4e0e14586e122170d6433281f322154e062368ea0a6e728ec0d086d91d6a28fa989c09702ad0a962e386330dc21b0c43f887d25fa20ac4018587054a1bda278c851101213c27c7c4811f1e13c297ec5c70aea1b8438786c310fe21f44158803261e21422c4c63b0b123b7c0ca85b725021a328b4c6410e65422e14882f705bd3bde2e8868c9d97199c1fa88389cc70ffc9894b198a961d323d8ca451e0a28fa18cc46502021b0c1458151067a1bc427b860f0c123b2c19241a194860c641ae81a08757188c11941a186320d5c0d086c3148a0d8c4d089d30cca07cc1a0887726fd0c663618ef70632413c50f8463097626ec9b7906320f50c6636192fd08c612ec18c83ab154241ec1fdc10120c50eae361937f0976118c361886f0fde4dbc2404319a5fa45a418c8b19054612ec23186e10d8621c44378869106e1fbc3fc88031d1211f424092b11d263cd41cf83db025a16dc0ec82ef0f5e1f4c3be8acd09320e4490883c1260647b458a908b16210c6673192fd22d21b0c9bf82a30976118c370870d0d8621c44378869106e1fbc3fc88031d124ac47498f3503b24bfc23e848107b604b417787af0f621f4c3be879d159a125c24c873b00820e4490883c123da15dc99383ab06320a3c146863d0ea20fec3084e638dda4bf425d8ef71cc54bf677b8a1e886f191411843fd8cba15dc1ac883706320a3c146861108020ff421b87530b4621243cc81cd035d06ee0dd82dea5db1ae484e840d0a21418e43787ef0901398e2708e629633469c58c4ef7a3523bda265c6c309960bb437c4ef7a0c611b48b486e10d863bdc4e989bb25da0d0483d810105160d64438886f10d2268441b87ef0f56200c74482b30562065497e829b053a4dcc293873d0cc627f29b9c8b9116e4a8c29284090a22055c044809526e31944983c27304614a8e77892a30a114bf617486e10d8645ec16f8a3d035a47b442a9303147616dc3798a3f090a18fc98352ed93a626ec1a0907b051621a47448ec123313bde23687190d86274c370829105ee428416f8a3b035a4144438886f10d220dc4018e8923da28f48bd8ef6a3db16ec42a516983422912888c6450465418e8d490628b4719742d150638a3e274c0ad8a2d02a237a27f3cf470eb2418c5e24ef793420d649b141a1a3520682586cfe71f7106861b28a43161a1b0c0d0911115420d0c0808f050e462c54438886f106e1fbc4018ef725a62c0a77bcaeb0cb2151c89f8b130dc64c0c2df92fd035a167c37a82e905be0ee425b8ef6a223068488886c306821c8c43787ef137604049698a1ea2234d345864bb3895e47b425a4b538516203e0f9832483432c34361880f03422c0c23186e51e0a2ecc9c0913f22d221ba0d0c6c324ce0d04391926315b23af414882f705be06b4437880310e220dc76b81a116a62f6474941a18dba0684166480f8522151c88891bb227e3c1417b92630c420b7c08e92d102ae007489a81c28de30a2c3618809101e20343f787ab1efe120415883250de2182c3524b0d9486274c5868f050d864e044348f6125da44fc293937114594bb6361938110d24dcc4d08a3f0c6a4bb451653738d864e044348f6126e628b29c0cf1126fe18d458a537f86821c8a9bec6e50976118c3fc8803092a40f47495355867e4d529bdc28b20ea458a9bcc1fb04e6454a976c1f313fa4bb451e53779e1a426a9bac3ff0bc9480e0ee9202a6e70d9c29393719f7227f29b7c101137544462a38366a13b0a6c888419f8c9e1c640fd866d04ea42747e4822f0466067c168910f04bd067e860864f0e321b640cf86bb053a4d3a9acce591cc21bcc725534f8c5a103420791fd004d2ed6320872c97674d3c58a4b5396a62ed49ac8bb2a5a311b42a38510a3171c64236918aa52700dc01a82cea3171b6c8914fd78ce646ea3c9c6690f253ab63f0882b0aea18ec9688fd68343069c0d081c28f2717449498eac83330a3c14687510f260662894c63b074e190438a866d04ea42740fd83f3225208cc0ca809b231616229b6c63b074e0fe47a285271d0e202c3f08416a6d7369473e847b1cdd4da629c8fb8a6cf37a40af8da48e6b145c39a508990a23d1c84453658a6e41329b1c6651e4d253e4a78a1ea6c3195c31a9036a6b31b8c32f9358a6bf1c643368ee6a6bb116c7d7535b8f7a21f48cc53598b7616829abc1011b494d5694b884ca6a72914516853913f94d4672c8e5508f6362a950c66d25414bb62bb83ff25d93d8e38b86731ec54d3e5818aeb204e2c4a9a6c5470e994d2e7288d471b49)) (q (ReplayFast.packedGroup 6 0x62c56c82c6a7b313145ce86dd0d7a291c5cf89d50dba0d847828a48a03f407c81753d78cd6461a9eac6dd149d4d0e98e864504ea06dc34683ef0be52e969a1836317494f4e43d8f56a7a3144c7544ba5974a4d0c5ce86dd0d7a422c17b81ad0fea292413d834f07094f3e0d6908aa6871b744d150258dc6409442a4ba58dba291a5cfc6e30c6a16fc8e047f58c6a4c0c3fa8f10973b1b6c36e8a4c892f1af43fc8803092e4d0c37c4a858cb2196c5424b97972e2e942dd8b9c972b2e545cf53cd9d7e09321e5c3e307954f2e2a19268a7930a0c88853c786ca2c6291bc3ef246d4f1629893c38dd220f29e0c52f277f18d42ac886b1e214ef63ac9050a7771b8439e53b9874e36626a8d339020211946a853b786a63ad29dac52d209902be03d80aea7671b4c396506d827e3bba070c12f01c241b2979cedf074e4bca9d8c46b0a6a3eba9d7d2a7175241429bfc3d924f91e9e3d3826c9e4315e479053258d924dfa962c3db264949ce93989fc853f05ac962420984120a7a08cc05f02314a163749284a75b1c64806537986c64de286ec6cd21b9168e37385a28b5f15042d74edf8d9a3b7a898c3f1226142ae32090aa9e871b047a150578d8a415a9d5c6430d1923ae4758e0c9627150c28a93ab162618848c353ab8c26461a9d4c27b07094e9e1f68456a74b1024326851716254e8e2a18fbea72f01d49cb53a1808200f424c5393a726414299dc64726754e7e2e392e6a2f30a0c1a7830f035245e44208201240d4e762e88596a73701b422b516f8b761bc48b78f84a72716ec9c9483f87ea20fa9ccc81125cd465631985c723624654973539780da11629cac6550cf14e4e80f8f84a663191c36c84c50d861fbc4019330a0070e7c2db9002a72329542df8a5aa6634cc47c2538f8a8a3d129c6c1f3063d4e2e31b92bea5bb196496e4b89971214b45c64bd397c614b45e953898c8a31f29c3c6370cf94dce32b8678a6df149c2ae4ee78e3215ec3388ee6a3cb04a48f2525d82a2497298ac63d26294d76389866503e618429adce89269946c636091b0a69b14cc7ae5333a55214e49ae51078c8a0a0c1169107045d1e6e0c3879aa63b07ec336827504b941b68368102a61f16fc42f479b8f361e5c0d8901b03354ae60a892b8a5a714cc2ac52a98cc614e43a252858cc614ec3a24a838cca2a0a92bcd8b1aea058c0b78d672226335a12fc1fb04bd46de30c86210d19462e19e8a6a843b083410e862ea2e305a46784a838cc62a0a2d8c6690b6144a632b90fb8cc6280a85fc3b90879428e3158260955f1b0c5574eb38a4a142274dc3510db642ac7598e9aa11303ec163500d8af64bc27f8cec110993d960a88a2c96272c4c3964ef79e4a4142158c101067a0ac25f2c01717c93bd6322868c957b19a455e47ad8d860e9c3d64eb18c9e1cca413c6350e1a1b0c7888b6d10e221bc4158803104d3a060fe92848b6b4abc2da4ded8d864b4a5f2c05f02112ee60f48ef4859f0a4c16780e91d612db62ba907520a12cfe0a281848e6b102428b873516271aac2844aeba5fa16423e1cfef1e4a3cd2101c46d0a222bac78041bd840606f2193c7c3064d2c0e3dd875921460c7a575c4090a492b262a3913e957b18fc77b4a9587de115a546c1f31d9529a67b28326904f1b0c2e3930e8f5b171c8cd91708de31b0c806445b8b7e167a126c6e11079067e8d4819f13a50686413845b1b81067e126819f0e2206841b286f0834309340cf871103421bc637886e1063226ea0d0c19f02a20c4427686ed24ce068475e858102b617b451f85c71bd91bc60a88ac9067a1bc49678b6c8343067c0a8824d08ca06843a6852709e628ec76a833b13761bc60a884650e22040437843f38e221cf443e908910f50a9609f8184849b4aac0d0419f833e2cfc12683f3054a1eb432b8a8c8f5b46a458142a594d2067c1f98657049a2cfc5468abd0f5a0a941ab8590951b171c3198e93236e21823d6cb3f033e171c12683f314d21b842c0867703421bb455e828b02020cf48858a8d0c9e0d4c3d64a69833e0fcc3708b3f0b8e18cc0d086c305221b6c17b83511e8616441ab8c7087e7093459f81a107e62a541978b0308c612ec1b2874d1d7a1d2c575852714d22c4a1f9c3f306ca2912534c65310f10fce5348713049a067c59f85c70b0215d433b81a10dda2f94080833d05162f2c5dc835307e52f2e3618bca97cb1bb42708abd159212ec7408ebd0bd92f2e23190fa94d309340cf8b3f0b8e18cc0d086c305221b6c17b835105960b2456c81950b0e20ac430926306ca3a4c5dc424d84b228b40d08bcb26de06845168b3f17962f940cf86c314d20d5c2c882a50c9e0d4c1264a698b022f2c37085c70cee1bb4327835314d20cf4145910b0f5a2682534cbcb1375093632b90bf03de07ec1268a689e4315ec2f68cbc97cb28b45db8a4497bf128c1704bcba182462a59fcb3f14752ede1b2934c967f3c840d04aaf88c64cca548c089247120e614582b2905f200c3f786c3090a4c7437a47b186ba413a3d6d37904e607ec2f6822f1b120b446a38ec905c90fce1b28ebd0bda36246a391e7070d067e9b987b1145a067c12cd1a913a5067e37081a10d86193c1a9819f04b22b14080833d05161cbc35683f322162a421f9c5810dda0d8c954827307122f7c2f691e70b76362212cc3532182) (ReplayFast.packedGroup 6 0xaf43cf819f0dc20b1c36d8199090626ac1b18bab211629540d685bb0cba16844198f23102e21f4378824d13e6112c52d4483833216242f282c70c72464c32e866313322eac5004199858e17942c486e106b219943a2887b0eb23f0c0f987bb063e1a8c191814d10fa1fbc43f882b057a1e7c0cf86db05461af435588cf11a63aec51b93d113e60e9c76f84830b96066236ec2f70719162636d82c70bca1e7c1a08b410b12457452d458986821b6c2f282c70f3e0af40cf8b410dba26ac2c4844b13e516262f286e10cca1d1443f882b0f3e0b1c35e85888dbb1b7436b8bab06c619b49a14b4186760d5c1ac831313562d0452d82f727512d0697e824c8f3f1af416385e50dc22a4c58e83410c72471c3cf865d13364de45094b1d8f622732549c6db14310af62f286e10db62c745a0873d057a17e44ee8a9313992d0616386db10f622043ac875b1d5a2dac5a042bd963a179437086db1ee21cf42fc8665057a4084549ca9322b540864ee835f13553ab68288a18857b284c15e899a963b2c7443d88810eb21d6c16390a51683179436d8fdd14312c762f286e10db63dc439e8665163a29545d589aa963b1794370873d0bf245b4549c5e50dc21cf433288730eb62a4c5d58fdd13352a4e439875b1ee23f7450945e5858e2c74549905110d23a247608b4106823ab42f28a930dae3abe2998a04904305444104ead9ee23abc1d048218a5a20825e4cf250e852e3e1a78841013610825b5c63922b51f8e3f19320962f12e48754a938dae2a4a2f2c6d70bca2a4e8278a608e9f0d643a145e58bca2a4c225874e95272c7436b8ead0dae1d3c58e82c70c7217945c786bd0d522dac7e088691ec24da45e4935f152621dc58b4ead86822c5e3d88b1696770fe433193691d5a202a2f2cb3b058e2c7481085e4a17f14442b2850ea043408435e82c70e9e42ee41585898c8a0a0c1a78588a0cf034c88950098a7228121d0c7430e82181c87c4199905643743f0814f02ca0e840cc4fb9a0123ee2827d2670e9d411623283a709052bb6387866307ea18443df887f21760c7a3a7c6d7142e2bb436b8a350dae1d3c5024bcd8b72294a3a7c74f179a14cc58e85270dae296435582c70dae2f848108fbf1481408636b89f0979b2f3458e4fe785ee0e125e6c2c720a21d3c5e6865710d23a243a18f7116823abe36b835914a62eac4d44be18c661f7e1d387df205d2f46374936496831b5c534c7b113b513be1ac935d1e4e1d0c34d84ef14d12cee36b8a1695db1d3c1638b1d0c723d2c7f347dd8cae1d0a3a7cfe7163a1f7457686d714b22cec51a86d70d564e8c52082c70c724144438881125ce16e4529866f0cb219f413388730eb60d3c17b836507061d3c0bd936e96771b5c58e8aed16763b5c4d44b3b8dae285c16386390fea41440f9886913b63d8498c92c090d7456c4358eae8fbb1f7458ec6db0dae297a3eec6d70fba285a3f2c0db08b11f7e799927a8fbb1f742aa84548fbb2f34163863915da1b5c58e8b41074e2dac93d865907ea1f7c3ee87d10fca3b7c2db85b9208a2f8258ecaed179a2c7416386390dae40845b18b3b0cb20fd41d3927b0fbe1f743e887e51dbe16dc2dc8bd1208b412c99f8527217d408657682c70dae1af43558543230e184c31186210a223f9c4f88639074e49ec3ef87e10fa221c486e8fc1032a0cec8104fe78dae28125e6c6d714b12e7682882c6963b1b5c4f88ba5029a054496089da960b4ddc8ad4aed8dae2982571cedf17523f0253ac5b927291fd638685751cc617964389050858f1b5c36e82c714950da6437880310e220dc37186bd0d5a168496a86f6858f1b7450885e5058e067c2628b9d0dc21af41b490450ab10da6163819f0bca14cc36e89fe858f0da416388691d12179437086dd0cca3c9c1ac87b113a90da636e8bcd13450b1e2f286e1173a1b74163836914ea4c943fa8b0894eb2e7436e86bd209e4b041ab814d1e2217e431a8f2710f63f9c2258bce86d340bc4f542c78f621b745ce82c70bca2f348178369233a4c9435e8aed160a419c3348b1c86d32b8c43b8a74857b0da474882bd16dd419e79a853b26fa21f25e6c2c717570bdc1b18b6e8bcb4f54163904b17564f545e6819f0a861b742f29067161117965d58bcd033e4f542a28527058e19bc5ce86dd0bca419c58245e58d7a17949be85ff1dff21bc7884bab979a067c9ea85430a8a149c163866f173a1b745d589ff26ea28825d5d3dd17552f369888eff179a2e7416393d50dba275451785270cde151c51093dda6fa21bc99253db8c6a456a9ecc4090a214c469ea904b058d3bfe9ea82c7209611942628b9d0d7a149c7be8eff10de21a43f78f5b9ec212040af909a9dff1b745ce93d522b618d49338a48979b419c9ea4ba5a57a3c348174b6f8d5a4b8216dd0d305b617ba58fc535238521de33281f306b20d0443b9324963b3c4431a8b1e8cc3198431a85bf23723c42163d1a9058e2e945ce86dd179a2fa458e86e10cca0d645b78f26979b2f3436e89d4979b1b745e682c7149d2f365d28b9d06b23d5c5b7c87b0eb24c923fad03f15d90b1e8bf862324d21d1c77f82c7033e150c3358b9d0dba1af484581ad149218d478887f510d2275c5b78bcd1ec24c42163d3d9098a2e741638f5b26490b1e0bd8ba504720d94845926305ee0d3c1c1827d0386)))) (q (q (q (ReplayFast.packedGroup 6 0x125c89f8751940e05f4500436986d227b236bc53f0bca201436b46fba4ce296a36bc6d70a7e179416386bd18de131423287ef20a23df47ad88688daf14fc16386db101221bc99c8b6b140d14fe0429267142a2a4c2f282c70b8e18e4828887110224b9c4fb449786ca021207ec6e5077a197c8114085810a03f20ccc63b0fc63b7a0a7c713151902160cc86db14c60b1c82882c70c7202144388811029e125c33c414f829e14fa24bc14f0a7e196424b453f833229720bec6e32725053e0a7817d010a0664163905110e220ac76f89f489df18e4586449783322822200c6e3237905f61a780850bca0b1c35e844b029e205c0cf863922b621c4437882b0fde200c9538f850df6065434c82e921121202055cb1d1dbd021616385e50b7606640be8b75029e0b1c2f285bb033202140be8b4901562e8a0bec0fd029e02141b481990156282207ec1991435021607e8085033228e4163814f0c7206642f28a1b033e456c4348f612672282207ec44b01fa17940cc82c70b8e16dc8958a9b23522c940f981990bca0b1c2e385b722562a6c0428bd5029e18e43fa8b7882a739042c18e1681fb0b1c2f285bb0332295a042c5e5058e06642dd8a570332179416385c70b6e02142d6866914b9021604281990bca0b1c2e38a5c812b1b9481540858b6e32ac20486a70c86381c0c8814f0332112c0428a1b03de1024163863903321794355819f102e456c439875b0ab2149c288809511b21aac2048511029a0b1c31c915b10d23b041e2804903321b5c3568153255e03bc5d989df068203f4191408588961024163814f0c7206642f286ab010a1444293817d033e205c8e5417d97262e1c25f8fd920a102162db8cab08121a9c3218e0708920f1c225814f03324b241028a1b058e18e40cc85e5033e205c8ad88730eb6156489e8085145505d6705816f1a15053e36d819914c503f61ab82e081570b1c04ec6390fbd021604285e503320b1c15191a908c61b9425d905110e221bc41587ef0ff2200c6f68e93256246c409680fd0b6e2c9475686690f5e16b43be83b902221262042c5e5058e13bc74985cb0b924ac40f982a30c721c3423186e50976066435e905116da0d04438886f10e60a3c146882b0fde1fe43c5847d1bda4bfc9d083a3025a3ab43d787b50ed61d447b4814f015602747f2808502ea0d5c202840102fa14fc24b44ef858e4ef442d4369833246b44fa435f8a4e412a15ec6e1209d066616390210c720da415e835f0bca46a45d5904106b206644e483a7205e2ea44388b8f13b10666277835f0332149c2f286ab1f7e067c29989caa08340840cc84ef06be149c2f282c70d5641044cb8fbf23a9410631c83a7205e2ea443889a7171f20ac3f090dd032a2e3a810c369057a1b6c8d48bab0e7727741ac89aa86d30d7c2f282c70e7640841b486390dc227841d3902f10e221a43f08e891e4e181420b4369858e40842f286e10cc60da2810c73b06be179437082c70db61af44f98c6f0cc64b6c7938a5b217621fa637c6db140d1cee277835f0332149c2f286db0d563efc0cf8533140e066429386ab09de1b6c39d8fbf040605342f2835f033e14cc37082c70c72456c4348e891d823c9c30386650b120d04191473b89de0d7c0cc85270bca1aac39d8c6f13ca3efc0cf853313f131be36d873b14520af41af85e50dc240bc4348e891e4e198c3328bab13311cee277835f0332149c2f282c70db61aac298853b033e3efc4f084bb20be3a8a15ec4ef06be06642f282c70db61aac39d82bd0a4e1b8481085bb1eae21fc43e882b10061bc47498f8518de2792810c52714aa288c25d853120be067c7df89ec9def0cec7e14c6f9f7e067a39dc4ef06be066429385e50dc21aac15e873b18de280433185331e4e067c43d8fbf0eb240bc4f64c6f8332149c2f29021058d1cee85282bd89de0d7c0cc85270bca0b1c36d86ab06ae1cec52a8ef72116205c0d68fbf23da31bc15e473b83321cec1ab85e5058e41040cc84ef06be149c2f282c70d7a1aac5008533033e3efc4f6902f175221c485d8a509def179416386db0d7a295477b908aa14b066429385e5058e1b6c52a90218b761b8435e86ab204140e625d905e89df066481c85390db6281c8529039058e0d7c23281990a7241444348e8910e23b047b086390aea266433284ef2352272a852c199207214e45d58a0106c6422c0d682c70bca47b44198759033214e436d9051140d40e62f282c7214a424c4cf8363175628c42dd865d207142961af87b1212621dc4e850938db628da77bc1ad1ded417e1d3902f2066417a827d0f72361408e2dd90229def16ec8124ead9d5a0bba5d4d2e3163b2ea481743699dee3c9a1afc35f13361794370866506d23c9c1ac8b1c86d32a4c77b82c686bf1b6c50c835f06c62eac2f282c7142627342dd865d06d24292820c5bb20730da482850219e763d5c1dc887d095a200c81c501b941a14dc5054ebb82fa05ca756c5cb03a24a9a5a0d20b0f0929b67b09040902f13140cf42bd93e61bc452a4199857a066436d91a913b916264e5835f13310af60cc8589057a46a44eb42bd8bca0b1c31c86e10d7a0af41ab9092857b3dc415e887c8f3f198c4cc4589975646a42f282c703321b8482888691d121cf4241c6630cca29b215ec8031e46179416386ad23da4b5480d41998bca) (ReplayFast.packedGroup 6 0x7b25d7cc77168f05ac0b08c1c83d707ac3a841ed968e2ebc0f682ff1dc12ebe5a38baf1e36408630e861506f61a3278dcb47175e408448586270c2a3c6a815c6270c2a08d2810c2f7168d3f6631c8ae29a9f353c61a4fbf8afe15f403293369f6f0ae41194ef783c2070a63bcfb7183d30960ee8f4e8be735242f94b47975e2d1c61286b704fe0de416f4c25968e31dc5d7861d0d6e18543548ef706e61a341648fbf1d9230944e34ef7968e35245d785f38d6e0b8416f81390c3a15e430a857b0d1a0fbc06c81e122b217ca5e1c1d103aa31b25a3cc77168e1aa48d289c6968f46a45318b4706ae2ebc5b8c28307152d1e5a38baf204626b25a3c9df0c4e185463b8baf050608c40198d491fb215e42bd857f0afa42dc3df8f7f106e21d477b8be9212a2d1c21680a5195e009c5b88fbf023a217c5e14ef79dee4082811c36304f60e2a810cbaf0506189c63b8615045d31de5d7861d0c2a31dc8828e8b0d1931de5d78283175e187430a8c770d1940161a7838c9fcf075406382709fcb0b4416f4fd99fb216dc30a8baf0c3a1a327ecc283175d094635b857b0afe0b84128910c98bb317462a427f84ea09fc7a74baf975e43045314c778d6e3efc354834f15b20b2a5ebc7df0a452d560f38b5507e2452a5d7cfe71fb23f947df85b717ae15e42bd86a90e0e0fc42f881e70d6e1aa46448c7715b22ebc61a82ad138d3f9e2bc8a4e9fcb2f5c3548f9a97af2f5c52e4fd994ba0bfc5ebcbd71e413efe35b82e1221a0d8c7be44a9825e12a27c5cc7719120ab461a4f7d83c23d3a5f8c5790af62fb6038806f0be12f5e2bd8bd70b8e16e45f84bd78af215ec5eb8bec9ecf1c1c1f88fbc811f03bc0474f5b83ba0e2a78fc0cb04c13c2e90f8eff87da11725c9cb9314813b861f787509d632b740808ba69d5b186c311868c9d1f16fc52b4b93833e2e4a6dfc3ed1f4e13aa6cac3ed1f1531be31a8f4a837f00940df83c897df303c61a816b18d12f561ed9004976b1b8429686c3102e29b48e44bb3902e1be25d8d09d0d752eae23590fc975317a42f5807897471aac5974b9d88b215ac5da4b8f877a39da5c3c46d23992de62368b2e96eb018c02f84e296d7198c9dd4b658c723dc42dc939910fd2d86337930a8b5b17542d64b57868641ec99782b296ab00dc9154b498dc645ba597c045009212d2596cee10e152cae8d489d8832f28942988a3e82ef289429d8a0281430e9c81a409f82024254439878b02ee027c050817310de1fbc438882b0d9218f41d38ae321ba40d424281d307ba065c233846902663a9a407c3a7101d2c7624684911b7d2a6e054864501152a4e968862123752a36145925c8a93152424a413b8276433a53ec71123021a7c73146db8cca1b6a43cd0a72061203e0808d94900b15143a644f988d613e23fdc34f1fcd125637584948feb021438c8625081e4ca23efc719265a14423a2c6e70e891dae23290468e430cf40a890608d231c8419244218d3e1a4434b86a11761106621085ff08311d462bd85790be51b6e78586db0d2a442236dcf270d1e3c2a335cebd03851986133938a8bcb18d47e045c98516466229fc14d101d125e1a282c8892b197c78f43c18dce471a1d1c46b0a6e1ba4747436983c20b921afc6d102020aca150c10b23c60a821a5c34b25820a4c84c92c320150b1e38c92f084bb0d8c12e8ffb02360bf417240fd86a63ac2071c085006e00d416640858d7a0b1c04285e5092e14fc3728463097603f4388835f0c7241445b6887110de21a441587ef0ff2200c7b085c908fa120437c86f523624c5c1d180e3025a16ec1b485271e8a280a1b4c4951ece0f048a1811086bf1dac07ec0fd0bca14fc24b8085058e1aac3ef83692746067c3308c6f06be19aa330c0850d560da49d185e50a7e067c16386db0ea10da62f2853f092e12ec16383690fea417c33047f586d2179429f849709761b9416386db0d7a1fd2330cb2b02fa19840cf47f596e62cbc2dd919b0de119862f2853f092e12ec3728085058e1b6c35e93d70fea1eb482f86608feb02149eb85e50a7e125c25d86db0d7a2cac5978b9f16591f7e3ef85e50a7e125c042866f0ff61fd443747fb973a424a3f1c36524c51f7e07e86db16c22d942f284970dca1af429f84bb058e16ec37a885b0eb242e21b4d1ad010903f616385e50a7e125c25d87df0d7a1f8c0cf905f01fa18e404286ab06d24e8c5188eff0cde1fd69be85270e911f8e297866a8fbf021493382c70bca14fc24b84bb0dca1b6c8ca8a5a8ed7021429f849708c6179437284bb058e1b6c93383652116498c8d6874d0e9606b408785270ca63d9c3fd88370ed621e452a476b96ee4c0c5b946d78a861d32335c4bb1fb22daa330cbef01fa2dda24bc08506ca02142f2853f092e067c3a685450a862874163866b010a179429f8497033e1d342a285271d7a3b5c78286bd09de29f45ab866116a919ae04285e50a7e125c0cf874d0a8a1b6c5144497892e1b5c2f2853f098a021416386db0ed61f7c51b8a29237619ac3378a5b14aa1b8c8ca47df8db60b1c2f280850a7e1b5c24b876b0c722dac0be887110221f7c933939f144a2b2452847df858e179429f8b6b10e61d6c0be80850dae125c2628a31227e149c2ac476b93f61d4456489f88b930e942e485848daf14fc04285e5058e1b6c36b85270a56)) (q (ReplayFast.packedGroup 6 0x243c14588b7131e25541a989911f3209cc413898a916f3b5c277888512aa00d498f8d8a916733346b581611ab922b60988d82904f00cc01b81fb26f208c44c3864b0dc6209c4bf48a3921e0a445f54885867625ca435c52f10d520ae48a87d912391e6e37185bf1f091bc60e3879a8cc33d4446c4253879212d204fc25300f2149c1b39223244a22cc04f9228862b407c7494205902e2e7a04fc8a31152027c468853b115a11b42938533116e1454284862515a6223c01a9356813f0c5429988b70a7622b48ce889d08da1c6431e8b811ed63a44195814d06763f04438882b1022027c4478085188e428480688cb11761bc4460409f840a22140198029006e027c45d8f990c9608c433088c6970314ec456852702ae11b401980370a221864316930695a7021414882c692e709cc96548b38a4e0d9c1298079116648a429c88a28fb31b6499d40e385220bdc071433786a60cda277c08505224a4a19bc1fb0c9e47f218ac6c30da2232c623888e84a7149c1b382532451099602380430c5a1884132425384a6095e458853b114d094e02480450a4e12d423688a70a7222d2004c58300124b120d9c1e107ca16a42f841b1805600ec8f0415d848209b2040d0f1010a488202ac2ad1b11014e29c84ee80a30d94402404b8a4a4f6428f4007988a012c18a804b000e02ec84c400780a6014402580070d6e1aa426683cf00aa328464b8c3b0102086c61e82c90e1232bc8f38bbb17010206025805500a202ec30a8627045e1adc35482a505962b4a02ac053000e087c64080c1221e3052029d0c1209e001a028c04b000e4304028856f209d01460258145000e00cc05d86270c2a014c02891f3020e31dc1178017003607a466480a880a3012c02985690d6a15c4312850904ae12c430e85690e9207b42b88051203632e2029c0bb167d01461d9839f1a9d012e0438253189203940d9800700aa021c6248007006602ec0288c110182020462c821b187a3154029804b00920f3c1f0815d0999014e2bc821b07660e7c61e8c5d184a3dac4ea8341043e316a025c3b3010e317c1c88c670096014c0188c571fb2061c00587530f9a1e6490880ad0361094e04380072506318a0d9c007010e0ecc1cf81b300a230440608c59043630f462e90c10af229320d9c087000e015600d91f718c50146019857f0afa4182003cc0f066e001c062808718b202ec15280c5017a304c05d8c2302ca3ff4625400784a2303c05e8087000e094c1c08c10800f094461e8973099a0f3c043805100aa014c1d98bbf0702318462b8fd918be0e4424883c3248e1f6400381b2977f094404383811871133635a84cc97770ecc2bc8c2108f6205c6188c1b0b062efa4b9c337017642644b94b378c3a18545d4868c92e7021c6344337810e0cdc2b8856b18c50cde35a8337099b3edc2584337981e021c1e784cd12e60cdc61c856f187d25ce630856f194113361d9839f0c4a185421a856f18d10cde2aa80c5017a021c0288055076615e42bd83151822316462f8c3d04a60e442488fd907862cdc5dd87d3074e1ff426643158ade32ca12bc571079e0f847e7421987020942043c0550766030c05f8eab010e2fcc61e8253181a2ffc7db8c050722167410c8bf7250e2fe40728257062a0f0c8a1913a862b3edc6028487092612446058c070ace0fb48af4257810e030c10c8bf700aa02fc5f98eab04a62ffc61e8c0d1f6e30142ce825707660e4402180bb17ea0c542488c0707da057218ad2451095086606180871d5630f460680bf17e6094c5ff8fb7180a167412b8043011e086212bc3b30af215ec01b8bfd12e5086604380c31d5602fc5f9825317fe30f46068fb7180a167431386b70af62fe410c8c01066e275c18a8c0304ae3f8a5fec58317f9086604380c31d5602fc5f9825317fe30f46068fb7180a16741d9821917fa160c2bc857b148d021e05f8087182d05760ae8250810f021c7b78eaa9f6f15ec2be9274987b0fbc61e4eab818e320a485c1d703b2074c4858c7e98eb15e42bf81c5039e06ac63a4c6d87ae3da2485c6270c2a31b47db890a994b3aac5664c9b95b2094263cc44f17e1314662881631915310e020803f18f12b566528c4319352b4e2bc857f1eee06aa565c57b15962b5482385c715a542ee07291e4a1730dcc16f4ad58af62b545654bd997b229027dec53326a5324e639895e987b15e42bd868b1f7930ee6508491187d0ece1d98c9287ef0fdc61e848d091e30ea61ecc95092630f2853c139219d0ece1f383b2a14b036484cc1470309424e0688184a1131ad483ec045009212c2830c04320f9413e21685249efb0fb48fd4bd98af215ec5ec4f4f803645221e7c57b0afa0f3a78fcf770c3a189c7a78f7d06c63c7a7bec6b7030a04e4937425383ba094c7a74237825a08da745c34f1d1509fe35b86a904320b2c88242618c3a185413f82611efa1a32130c2610c2a31f42f9c1e11dc1098613d861d0c4e1adc30a86a905fe0d8c17082610716245c06785f323d20612823c5bb0b7229625b2c53316c94106021804704c93d9e2bc857b0d523d9c3824beb81c6243a594c6350c722faa56fcb2915be0d045524b2986860cf45944fd998be315c2ce8c6698e73f6465e4c2198e611ec6104fd998f6167464e4f1ba44a041a63bc2bb1a8d317662e8c66983b1b347ec41eda182) (ReplayFast.packedGroup 6 0x14c1a9864f23fa07fc48d83590fb225e402d8a590c66188c0f792cb04ce038c4848665112a213437387bf04922612029c02900a60d24327863080a700a4071805500a6099c44440558dc2016c153891902a6241a029c0290fb21b8407182a700a60d4c02a882b1206054e19e889480ab01a402d806b00521f6437685f70dc20a9c33280350d8218cc2e3916b0cf6465c1ac884711ee1f4402a85868053038c029890d00a600a44c6815300b626241538665006e00e415988ed0b2225f443f864b1022165c2db867e805300a401a8037074a0aa46bc43a5854e016c15980531312228c4be863302a619948d4891d03e61cfc421867c8567014c47042a985560bfc46041538052014c153866504ce4b2c19d8347123a0d640f9828b112a1cfc34787a9118e0aca014c05300b6262444382a70cca00d4014803902a6099c134826b25960cec1a3834f123a24341ac81f309de0a2c44a873f131a1a3c3d488a312fa254408082b11b3236441d2837316ba35d20a9c05311a2014c153815303e6237a0a9c05300b6262447988a312fa18cc01a803902a60aa44218bbf0b06366415782ad1caa0dec72642a9854e199402982ff235224741ac873f055223020a9c05300b6262447988a312fa18cc1538665006a00dc01c8d812596054c15783470cf6247442183590e7d23ce029898d00a6016c4c482a711e623b44be48f380b61b840298989054e00dc01c864b061e16642cb890d0d7a16dc8d4891d06b2225415490fe91db014c8b588e186b2237e8d4891c91a3038c48648c782022542460c035006e386c1578d84912b0a2c885405b806600dc02d884090631904369872e80b7014c1a986451062016c4c6483180a600cc01b84ef10622472277c6e106760a9c029910b05160d3c48642a7854e003c02988f306a213bc153c053001e23cc46f82a711de190444a800f11be00d446088e50202362a460c00f00a60d4c47942a7801e0a9c4724895801e0cec19e91fd03fe2382444c35325950a9e00788df001e014c47987d911da18cc32b86770d9e00d4019803700d201ac1a9822d04ce221447885f7054e1b842e3919700ab0aa402a48858da6430a153c00f00a623cc3ec88ed0c6619dc36785750e1e00d401b803900d201ac47885f70dc2171c8b985871aee387c4128479054d209e19f83368f4316dc8814053a352003c44480530c6a225436dc341066d19860808dec866f0d6419b45ad8cd216b2318c1ff23f90cde0f986da80a722a438e88c700a6191402d41898d9214e47dc405381c6003c33086310dc21ba437388f11212258c4c28053126240bc4348ec103f246a448d40538af6003c47886c90e3a190c0c4893f12f21b7c029896d27020cda330c87b0f761d64817866101c6003c47188f903f246a4488466190f61d643218fc7216118c6007863126c62222318c63106b246a444a4631801e222219bc877123507e61ac90b6831300dc01c939c801f003c01980371775003e0078b8103f20cdc45488270cc241345e886e720ca249c491892d06c60bfc0c4400f9702003c492800f15c6209c17f836303f2259c19b88a90cc240bc4348e891ee21cf44b486e916de463c4ab4415a0a620f20fcc661082a14b40fc800f1f3225aa20ac55500ca01ac22b81f9066e003c45486c9082625dc31c841512d62c3449e4415866e1c74600882683f31554032806b0cee11720c4c4d516de1c1a04fc2ff0e15003e19b88a90d9219840078f1310d23a24033806500d201ac04f93791ee22302050c10111f1003e050800f11523e645f940a1988e209a007c337115200cc01b81fb1f3225cc1a793070c621944007818912c22214497890708c602820c4c33712e60cec45486c912ba1792007c03703120c4401981fb260e1864007800d08da07e40ab851083f300dc0c48311066e1c7401981fb260e194430c86610e6e003c00685410a4a055c286418991a200cc01b81fb1f3225cc1a39307123219444888661066e195c45486c90e1e08e401a8033007218f478988711022335c6cc8c33082a184433e807d031207e40e780c50f4209b2442c827110a1b544874977904e300c4bb892f17ef1b545fb4c03866e1c744138039106a016c32189289803190c02d4bff90fe2ff6408937297ef00dc01c86490b312fce0808906977f195c33d49838c824eca451c0370072228a4aec06900ce0194035809f0cc221a47448f7126f219844ae8f992786260a571c8270cc2195c32e896b1f6a25a2442c037007241a44874827910a198419b8ae30d7e1b84033806500d201ac04f8bbf104e2fae32b8635238d209e019803703f63e641398827125d2efe034806700ca01ac04f8661066e2b8c31e91930cc2197432b8f9926f2260a571c337006600dc4a686c903f63e644b9827314b20cec11886350ca2192c498897915c616e49bc8984977707ec9b848d1806a00dc6bc4337866e23425cfc9030b8e241a5c0c06700ca01a4035809e930f4b4c74f8b6a923f14cc5b549158aea3e8a487cf9912ed23666b68ceb02ca370a465c6350e49198676b866091771b2431a8b0c90d718d443548b782a22252451c6d520d1209e32882308cc319844aa81fb121e040401a8033006e00e41398d990462192c328882712fd19866238660904f0e9c49a46619dae198415182f7114519863308ed7123e))) (q (q (ReplayFast.packedGroup 6 0x3412e45b5801a16d2488c00d2139243e00692a2921b00349764909801a4aba483c00d1991240e0068fa6920300347cb48ff801a46ba14ac00d0529082e006820a91f7003476848f9801a473a1ccc00d073123de00691c488df003423748f5801a3fea0aac00d02a923ce0068b5091e300347d4484f801a213a436c00d10d923be0068e2e850f003414348ed801a3d02474c00d1e6d219e006886691cb00347714027801a009a03cc00d00f1238e0068ed291c31c6c38c815a91bf14ec13148d186ba055a463cbc90bc92306339866f038519ae76b866a916f00341f68f808223049c08847e78aaa2ed23b5c0850fcd074e388876a8013074c00448a98d923ee23ecc6c70fb1228e3588080913b1cdc7de488f82720612444c13924190ac6361908485271b4415840538526014a0e3c1c72495221e32b8a84815f02f40574471853a11c2421c08520b120fe04291a48593021416442cb810a0b2a36fc0850dbd20ae042911e856f1a9c35486ab056d1a76141834725490ff634e83fc904702147a147e7852231c23ecc70d16d91f263869314859f021416742b185160ac23c9c6d121c5199e365935486331c4418c46418c324d3a318c7111cc517de31f87928beb18dc93d458d83aa348a249c0850b19001609180df0926001461445199d424bda27bc7590f760a2c8b18601063d13be36890ec82bb072480a815c892f1aac25844859ee221ec3ac907a88ff0124022846d09611046743918d1dbd0eb69ed8f2527890b360a1912e816f021416640b5816a205c52084b9144d02d65078a0b097e285a048cfcb016e02d422e8457012219b493f43a59f7a4d4c2958a388163003491b40058ee61f240588005077d0cc61c883d307590cbe01580bd0ead0c0618082de8567022427f8158855f03bc41142a98dca19641de85bf0b3e1f9c21e42a785ca42a417042498d7e1b245c542458d7e1b2c7aa40e38a762872052c02d0056332a040c143010101ae2358b1e80d30fd432c843c80cb362c0b58cfe80a7021424b40398252049c72740378ca208040528230806b04a40894033890a1a4c23f40298f823dfc406887509ee17fc39240138c9e08b4119818d0355004631f85df25110036071800c801f184c3118234801b00a4009800f054e014c0088035001a00cc4714011806e00e41988596801b014c0088069001e004c1538ebd03860194006405380260a9c75e805300d201ac12285f080cb39a41238e34806b004c1538ebd049200a401a8033854e004c0298032806b24b42dc8928801b0a9c0068065001e02cc6a1801100d2003c00982a71d7a070c00680650166223c01a80371a6634b468e823f055e0ab469b8d3f06f634ea153c36500250926009836500a6004c014892f00670194019803900d61d343a586130c4210d42b1845c848b00dc01c806900d6228c32585f50b2d019e31b8243048a4e2c765884280530194035805308261162009c05300ca01ac22e8029111e014c4c58941049221c44aa88110026264431a806700ca00d401b806900d60aa4153898f05660cbc49a8bf70a2626044b7931f08ca40d42c18d78865f004c014899117c2228c4bf42b380a6019403584590052014c4c5824910e2204415482a7131e019c0328037007201a40358bf7130239bc2c18e208553004c01489910c6a003c47a865b0cf10a9e0148037007216dc2e3930112fd092601480531316004c4c8888f00b71b2c789405586ae1d2a029d2670052019c032806900d648a2009c35300260d943a586130c4647f2009c053005222144c7801312e2019c01a806b12aa13ac262931f1b3d014e009806500d642ac8be845e80271c54014800f001a004c029927700aa15d412486412766145415381ed11ea24d402d896f0c761c4415489410822199c41f81ef23ae32ea154c05500a649dc01482a7126a092432093b30a2a25bc45486cd0b6e3b7c41687f325564c7c82242a780a6092432093b30ac63d12124c06b00a60194050d27708b1014e0298055805201a4033806500d61f644c0864f06a647f41b290de80a71f64007806900d6014c47880550bee028479888e28143003c02a88ef005223d458988e911ca171c319803500724ad497983a702ca365a02ac00f005223d458988e90896238c9b688e480a7014c01a8039129a4aac48481011e624ee449840538052014c798895500aa014c2ba832f0c9e4aac1a988fb23fa252c49080a11662244c145833d116e07bc32d83f923d50156029802924ce2552029c05300aa00a43ec8035006600e4034806b0bee262c2e3824900b6365c682931f02e20d447294249805200d48be8519263e368a029d2ab00a60e9c153936d04910a9e209806500d61162029c7d900ce01a403582a70bee0aa42738053173e23e447f85191cf50aa62a28749113a188430980330072146421a405380d201ac3ec82a70bee00d402989611246171c08085191b45014e035806709ce01a43ec82a70bee12ec029864d007200cc28c84350c4245fa029c035125e014c2e38d9c854f2c4c225938f11f22494491832f0e221b9418c8910849302840338035007201ac589938f1202139c4ab81010976364a050c02912aa2c4c4a1405b805224d41d3895480ab0a0c444405381422482014c029110a014c071890906a6193c8fe81ff12360cf41538029110a) (ReplayFast.packedGroup 6 0x58c6f44a4b97f2292c6fb4c2582c6057c6c44c239dae0a9a274c06300be13a2610c37b1ecd306e04282bb0e0930569b38e0e88bf0fb422f4c13910a1492608cebd054d214e4298e0e981b177403c4c079b02057c6e74c058b520b8a205c6b905c50266205809897f32fe467e81611ba52fe60b18c04886b1854312843497eb0a441654baf82ce371214ac2950595230610882231c0d22ce0c588c090a73b6c6b0816119a5109642984251166336c6ad4b47975e2fec5a38bf502be2fe2602c16f19c1292e67681691b89023604680a88d03185431382328c27186483843ab8c260eaa14fc681053e35ba340d2c702de05b4669429f853e33b21e6c6811495089e1f183cc8427084c1134c03852202da5f4c5750aee2fa2114c6330d82467c8d8421584520852600c6192611161636785851fe220925fbc63523722fce36585e4979b010401f803b1a612f2601680310056333a2bfd23b031e15fa525cbc91aa6049c6b44a47979a292c2df8a46979b171c5e6489b940e272c19f89b28837226c20d88a08d0304ac340457f8afe1aea5f0c04703ba01e2456c13511592f26096812b024636c25ddcc8519061aea5dac74b0a9919fe33f8d27017a339a340c131024a355233fc0c3017e330a2fcc6810bf219fa5d9c429242d2ec606080c5197d2ea60608d2a973f01046364b99847e090c68a492381ca248a5c5c03120592e06248895e96f71c6438a85551f212dde5bb8e37039e38625bbc1d103aa38520e6cb77039a075c0e48e28839b2ddc71181cd1c712dde0e581d903aa38925a0ce2b039238ea566c12316822b323f3c4650fcd2dce29893cc90a710940b788529167059c0b48cca884b33a445942d9893e0b62002c43b00090fce21283f296df19641ff843d1ee63c4a5b6c46b202e4ec25afc5bf080125be4b7845108a621b4471828507152d5e31b88110fc2105c801867896a31b4486c4b37810a15ec8914b31828a0364058464b83f615e4325862e963f4de44d4492181d2439a476c0431241163e09380df0556040a09ac12f026604d46b4439781b61a2c1f78458843b062c12a804707d6163c10e88ed072d2c360a384e2960b1c349bd47f786ca0e2a3f6d3c50fda2c5a28dc3bd0a361fdc78a4af182a22762577d2d913bd2bb66ba8d6702c2335a571cf6513a5264629489911489033606580cd07152b3e022804705c92ade02381e100f12a166d3815f1c2124b6296892d10f63dc21dbc3b71ca91636098858c913b155444e4a839fc21472540c6cd0da22b424c8cb5f145914a64c88a390a5228aa4c8c5310a5a28724c7c61b0c2641024c6c1510341262e2998aec8e8b14cc3a24989929e2824522852f1455253e4a785330a6227e218fc6cf051618ec76f83a7104a4624760860f063d1d760a8875c913b227429689fa930f0f4c79c498580ee01cc271497f874e20b43f9803292fb0d644cd492d8f763d1c0a8929509e6183c496439988da15041cc851092f31b446a849779b4a43c473e497386b2199a4b8c5710306060422888f892df114c22888e30e161a2c1c5432383e60d6419147f5881a1fd22cfc29105f202da245c6e51e46200c857859f09161bd24b6c16d19e125ae3618bb28fa31b043e888030b0e1bdc0ca82e9059125a641a8b2292cf414c9e2496385162452473cab7159e1b445cc4603805603147b444d182521344473803489ef14cc4c344f1867e13da212c6050c0613c2045c6190c421094045923892c315e436a86ba8ebb120c296903a8d1f1c9439185f90d1e1d724aec64b2511255e14882c890630d6487244838a5a220424187428f83174c36a87048e83081c48844838a5a22043ee8741090643ea3a0c88110e614b486644838a5a22047ae8741090614b4440874516e63ed44ae4741890614b444090d70e81120e07e87c1110a120a190c6a30641120e241852d1102435c50b47c18a5a220486b87c10e8321cc7ae87410e861a3c2fc8f1116f51f0629688810fba21cc4188f5d0e821d0c34785f91e221f045bb48318a5a22043a1888110e614b42fc883121961d02418c52d11021d145d084838aaa13b4241851e8f833ed45414483910214b43a18f5d0906255c3ee90d712c205444184483867614b444087dd0f82120c4b383a12165120e19d852d1102435c3a287c107423d743a1896713ae2bc47da848292af155427689570a3d2576541874292af257429689570692258a4b3c55509da0d3428f49639102435c3a289d70fba3d743a1848315de3ed4578495d92ae220429690d70fba3d743a185f912ba2584579883195de20c457849618cca1554276851f1d2229fc4188a8092bb14b458247458cba1d124abc52d11021f0485e852d11021d0a4aac0fb05d20b2a4a8c1db260917660dc85d91955071e01f92f9038d101e203839c929b00ac0188d0519f21bcc681494b8d962d5a4a1c63521de4f1241cc6cb1071250626a870292531b2449490331e2524fe06a8458927b02240ab493587ce1162498cf331f81106e015803107ea18dc20d492f89aa1b547d04839805e00b419f8838925b1a8c192492988ca4bfa493c7251e1a4ec220fc02b0062107a492c02b006218f486d4923824e04449198eec801b003459b4921801a3652047c00d011d24760068dbe923700345d447f5801a1fd248cc00d1761244e0068f1884bb)) (q (ReplayFast.packedGroup 6 0x190c7d880cd06761e349d59389089e194c17f909907160d5c85888691d123d5c3a189d710ee47523c6c74504a6033426d833b0e0221e402e909907160d5c45c90b110d24d6c453474584a6190c7d880cd110a136c46a88792712113c44284d906760d3c46a88e321320e2c1ab89ab14861b4e4ee89c5109a3dfc5038a5511061d122e4c35910623a549c640cd868e03320a7cfdb0b9103361a7878d110a094c14b808109b6136419d86451f621b4c29288350bbe2fa40668b0115762cd431e909511da21a45a7814f1515033625b80cd113920d63228ead1fb64e9c4bd806f10a608c496483af106a451c0d540cd8b6e177c38088e911da23740668aab183a2b42066c101019a35fa476cfdb1f55237653c8c1d1531033646e83570486033468d48e98bbe17ac2db891b1302307449b489d95ce2a9484a810110de1fbc019839f074e25a2369c4d909b6094c3c6864513be227463e844f1fb61b4c4e389ad11ba069491448dda53218e4527489d84a6136c46e8879889e246a3c6c88514c5094e1a382528b930bfc8e84253869e094a2adc52d1615094e001833b096e43c443c85c9142a22140bd89c1147e42c4439875b0f16156c293810102e636940a682528b93000c50a800313823e7425b833b00061e3443c89d906ae1b241458b0310f642c443788690fde3b042e486991d6d21e6001888514b51e360018a5c8f130a2c0b987890f1a3b0443a88788dff14b451946d386ae3e72160c2c11b0919fe31a83368bcf2b6460a45a78c6a3cbc46545a58c6a3c3a24dc63524f2232a001c67700060fb43b2443b8d5a0b7a04cc6570caa295a01bc3ed0c4e117404c8fbe8007339c001803707da10ec33b83ed1a5e334c5f7443b8da647ea01bc67719ce000c83586a90c2a15ec65788fd07e22fc455b85790c3a2d5469e9131110a149401b8c1911d110c66a2823f048634d2205cd911a0205946ed4003a14a000a1e1c1b905c9000e0018cf885b30e441e983c2858305ac67d40a38a22103c48640038006304c673400380061bf438083f119ce19dc051842b086217c4160849b11c210ec04b85a70b4a0b6420545998fa60f0a160c67700060fc46738d2f058110c633b913485b30b641c5440b881612d2160c1c70582336c7c940a380061bf4051864919ce10c4112859884a7080c28f40a38c92000c2e985e70dfa136c67386770146127c1aa88ed04a6238421d82d9012e446412d867484a7128c24f88850095028e00186fd19ce0fc42e982530e02071c24d843b003e0f2405184b50a2e317467042538582481445187170e32008c129443b91c244940ac815706560b1a1aac4a3113a1d32001c67700063c2a052d39114bd028e25a846d0a3d000e26d8fdb09b2339c33b84870006128c25280a308aa1b4c33b8d2f0826109c576867f1bfe02946ba8e131be238447048e031a56075c21d86ff01fe0d52576c67717591bfe020875f00b21e743e68bd4814719dc22a867709b2339c69786d300061db436980a3018e109c3698bc9082612942438c6d03ae1bfc57680410eae1d7c3e9879d17aa306e683816b1b312f561c8913307852bb66cd816b1a111bfe24f812b18ce30dc37f911a8007339c36984d90cee121c0018db51a5e115421380a5007a33c46ba8e131be2380c091884b03ae03145ea400399ce19dc22a84d91a5e1b4c57680030edb31546c0400389b21b4c24386771a5e000c051cd1302d636a2001c0c7024a00f433b8d2f084e2f2420981d71836335c6cc83db0ebe1d5c3b6877d0226000c0514c1b824a00f4425816b0f0649346834aed95da1b4e60d90f0893713fc24d923d0da62d8a21ac3b3073e44e421a845499cf339c67cc6771e1533ce2368ea881332eb489c809908a933b648882e0913b1c5c16c419f9482067c50743a5874a4d4c44e8a08918f195c46348ad825622b2197c63525cd00ee01d832e81c714e40714ceb8246453265dc0d11975312e07a8c4a8c5304fc849408b8c52022a459c4d525dd06962f381a483b7076c459408f8086023a1fec69b07f92cee3878b3a82bb00fc0ae4b9d9ffe2e72674c1fb260d038601680e08583050c16042058d860812673ccb319cd0ca6194838a99cf32d4040867719a6136489c934884a7153c1294b6396c6056a670c6b905c10d5670483551c05336e38a808099b31c94364906299a70fb4667c0d908b92eb60678efe96c71c6c84b4001800244ea5acc24119e5161e8ba858686730ce45b185390a6e2d625b1cb630a762eb2666ce5b1bce058c7064baf999a2ebc6b781631ac12ebe666816d175d33366c38df702be374a665cde71b42057c7064cc99a1a379c0b08e0c834b06944ae4cc39e5619f2432c01d0322219265fce0f1a1e05846f44cbba3be4522657c3f123b617b249ac429126932ae183838c9943301c6f84c478d5a0b8a2cacc4724d101960328dfa834f069c2ca4aed99b205ac6ac467f95da19fa638c16f02da335a636c3db07ae39aa633c12b02623612630cde91b4a05946874c5f8d5223f43824c5da0de3b5262bc4ff20dd0da675e8369184531560b58cf6989702241958156988f159c33b8ec71dfd30ee0af816d1bb12ec632882170c5d2bb60638bb0838f2bb40e38fb2987305940b38cfe98633af461141c795da057c0b58ce4830f061c0e34c2986ca0e225fcce0f1cba) (ReplayFast.packedGroup 6 0x420c0409006893321ec3ac90c887232b3417784990f5e0e448ff44f98a6a13e2418c14d10612c4643d875914dd2c2e19e878c96130cec4654af983522c22348d0331bd917fe36486c715f10c8619092e889eb054427985ff09e902de0ed80b689e73f044348f6102a213d4279860f0d461a42554c3591551077e0ef82e6960b103c2068265004d212672c8dbb091e397a27cc15109f1175e2eb83e124a509ee336827b245d1da631a86bf0cae17948e3887110de20dc40185bf1092123437a45a18cba1684231876895ff1b2c5824af38e1a1b24231907526492bb63b4885495d32b6405b450b8096142a573c6d52305156e322855a8843108480e4ae58d7e46fc8644ae195c2058c0b38d7295c335940b68dc8958f375c6128df8958b0b5c12d496d82e225b2560cb8318b521366c58dfb02be37623c6c3590f1a213255ccfad1be11ca61a086350e510c8e1919284906320c474a8944955b3194617816b18152a165428dea95534d8c191ce9506452a9e3b68df091db23b472e4aa58a3e2eba1f9c24102d60fca550c6ab0e092a7e30c850e9533076456649239b7a394472289231bd1188600d834f0211186638c86190c42102495b4a97891e12346d94a8f959e33b2441ce0b11063792545c1cb03aa389a544c2831de92a1e4e8833f137129ee4658a79a1622852203cacf05c233b435c84068c972bf425f8af68bc7192c0fd8c408bc3178c2f0807894ef372c2ab8dea94e70a6c1704a71988e1c1a535c23f03923262533c3db07a639ca4c5cb7b0865220e0b08d0a852b220c4b491a90529261e0ff93c8852b220c4c082950aa2333214ac5511106261c14a89811c1a396c0b78d0c930f220c4c088830aa2258c72d4981929e2912411c5c7104525a6442819e92c7290c1a083431541254e38587070daa461233fc3410cfd0a56044893d259203a414a49498d960a2c34849479cfa36f42488e76928b0d64766493980ea01b422e49379cba2436707816f1a1d23f6706816d1b4123b6707816d1b491f765ff87dc91d3035488948dd8536258203fc6c9157501f603f807d0c2122a60429122913b0bdc3b5438385ee0e0a441c5510fb10a5617b829490f30bf417d80788def1b848b286f690af462c53847138e26258a41ac4c509ed0c2e4e689d5074e2722184c30b06112066227844900f1203e03a939a900f07f401347d99c1e39f42ab8e828f6b03a4989403b8ede00ea3a2c3ff100e4aa2380cda71a2205ac708455b842e25ec211862e894337ac68881651b4d10d61b28ebd18463d6c172430d861a35c467781651b8d0fce1f9823f048633021f9cb59198909065cc8d7b0482345a186c2531ac6058466a425382d6057c67140f98a5a11941f94091819e0242066c1b705c900de36286c3157100364428037019a1aa407c870504c2189435b84db04a60a0c6a482e3001a128c63c855a84a7033428f8cb281f31c048104037868e094c066861d268e033426c843504a6033435a86b7069e43c418684a309fe03e401b430d89b203346108525069e094c5bc830d040615ec0018a5103da1aa438284a117e24262186c30d11c6029c47944a198421ad431386150d521c141c585b71d160d5c11882af096a0ee479d4253819a15e4001833b096e094c5c68be317b62f1c364863908ca3f0443787ef09022e34080834f1589094e066861d00060d3c610851f21e232046168c75094232b43a483b30af215ec0f68a510dce094a250c3b30062128c2508007187e445464b8123130d094e5c482530a5a2f4c23c8bcf15820a2c3ec46fd9efe49c22efc4651f1d03362ef80cd09b613641bd8371159e0a1a2efc5df01991b4e4ec8359134d177e26c87648b9328cc2958a028ab711b475943c18c7a40da1b4c40f23ee3002184c30900f10d567a4872310d23d84744885685eb29b440c4253962a156c59241998c7a4a620a7c63911510336066814f05fe0d947cd874d0d5a2f7a0a7c6fd0e020d541b28368819b033426d814e819b0d3c1e080cd04a60a5c040833b03320bd494888850a4a136c2e488850a4a16dc38088ed1b4a3944369874514ce177c543474586b20cdc333863d154d1b4e54f8af90bbf0ab49d742f5a52219147d8888509b62e445998aff17362f9c31d88ed15122d341ac81f3131506661e084d904a64a4499e88850c8a3ec429282970102000c0cc8ead274e25ec90e806f0176033c11882d103562f2401283c9179a0bd22e4c4db09b220d217ace451cde36947428d4d1c1e38cc0eb83db0256352a0ccc253110a19147d883c10a4a033414b808109b6000c19d85b70bbe23b40cc82f50b921b4c5398c1d151d1b4e364835908421b4c59e901d16d11b4e31c8c1d25322aa22e4cae1183a2c4217ac7010dda0cec25b90b11c8a36947288873025a07543ad82f50f6a1e947f3855e8333177c99e88850a4a0a5c040819916862b1c4078bdc8333221429285df267a0a5c040819914ee29ac4078a96833316dc2ef819906b21b4a0cccae51642066457943c184a603343a2834f09b60cec25b85c907824e245078f9b0d7a1c8c43488731d821d6c2ac853315d22ab40fc8a7a8783190c7d885df10f2251449c89471292198c29986390d8e0f022e4c6431f6222145c88ab915fe2d344a98ba1051614cc43c86e727121724544478d9d2a20c23a2c74504a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9a0fec71909fa085c7bb86451ebe08c410081fd12023f6c40784270aa211c41538909080d0a562a88cf3042b203c7ed4097812e24f400b811501a2426444780a70a0a141c9648f5f1eee1c6414a91f9079a0854334866a879b029c08a8097127a0a5407a80d12132223c28292c91ebe4a0454485510cd630142584295927a005c068888f01124b241b98cec812f029c27f806d16f204547af8f771202029c283871911e64a841b98c2106e63f6c02f8f5f1eee240438c88f30c8a4b2404b8cec84bf138414a411580da029c28b84ff2692097c053851709fe141c2a8846d00da1c641c5838d055e0f346258089221e121c1128acb1c8a1e3c1b182e30a3219d42d584971ca2000c08a425f8a2e24f4010838b071a0abc625910f014e4b242a8846d0e3223a412f82e304c2156c5d884b10cd241cc62a425f8cda4d7c130825e8a2f01b40e3838d014e1544236835301d908ae4be89cc842f191433685e319d104163bb858e81db03548278f6d153d01b68f191e700da30fc076806d0a4a32fa076c0a701da24e408640eda3c615440768ec91d52042c08690f10a2e008c07580750cd62af436f93ac80db029c0368455014e18a41c6822b042e3b2438c840917a6042c08690f109f600840758073020a15442588e0705c504161c5836318a901b6314838b020a0d8c4bc806d0bae25ea552c3531d4a042c97d810c92f301bc03990808efb03a449e4105885a2f4a036c55101da3b2403690f1096101b67648be918aa041403a806d0ef919ae1e4843389621542053c15b014e10cc1bd838106ea153c3358ebd05062a9476a85ed158e291c0cf8a59142a2704519897914052a960ad8aa48cd73b246234433814e10cc3358f7701ae223c618854e885f10bc4ed4bff80061652335c66b02b6071c2198387043e029a3a3c0d7054919ae05384331d9209cc13e8c110a9d10ce053837106f2056c5c480a706e20de42a787470cd6088c21987328cd7056c28f8bf8814f056c0538c290cd6306c33580a717fd31961d5874a97ff056c2128f7717522ffa335cd4718510b9e17d866b05cd2e261778b8898ab070c1714c41845a3a041194c29814e30a461fc35317523ddc1c64c299852029c0ad851f18c130a6614806d021930a60538c2906a60a940ad851f197d30a68f3838c885f054451a40a78a9e10bc1a980fd0a3a029c61f8b3f185130fe2a7842f06a63102217cc3f18aa0df42174c55987e153c2178f7701a20dcc4478c30885f10bc0ad8c550a42305262ac15b085a305261fcc55187e31760688b3e98ab153c620c365070910be314842f06a6430c65b838c885f3b242a78c41085e0dbc623d0131d7a00840758ed703bd10be620822b0c52153c1c58747085e148438b8cb301aa4ada217c2170a3e1c5c659842e988318a461fcc290a9d2ffe0ad8bfe9877006c08540f1823e008407891a0986f487c84c4c2f94ba269c4e0815313b12b5e56f8f3b13ae0d0419e8ad687e71b848c886f8847f090c11f83f2984b0dbc14f4c1b86fa071a3d3cda51c8a35347328dbd1c42212c12180c1039e1e9c3c24ba99daa004a432c8650385236660d8e028f6700b40188d988f473b2487891008f03205c75842ef85de45c46e542ef82c605bc67242719bea37440b08cfa822b075408a87a31fce2ea413841158f661e04177811511b1156e1f0855b0cd20f222d4c1bf0b51308633482a685830b046fa4c1da5060192472cfc511ca1c2a565cf211f162b2a60ccc3b02ce372a032c065182731c467881711ae930360b58d9e9817058c6b34bff8a3e22b246ccd59055a36da456cda51bd2059c72e46b1915a2362076c6ab0d621ad40764bfd9eb212c25f8c4d51ee92f9e6ab815f1b551e461ea83d91cd510ce38a90c101a7034c21992b68323064499a45a98b523bda38dcda102e234321f9c3f31a4918663799234865b1c6c196417f8c4a1862000c00102fd1e3e10b822b0c5d11be259804908dd1df6054801f0791000601e878f0f221df4000876290031bcc40048ad915a33440b08d5e915b05ac0af8cde826b22b409a8be697d30094010920907912f9e6f9812d026235b25eeccc717ba34a25f1c4db09b201e25efc5db18192f760b58d1895c3313462d486583162192563cae1158d23f647e8e5a96df14ac5b74119821a042c878811882bb03040ae4433842210ca5d8c42317612f6e6ec8c391b152f560a484e292f3205c4bc4bd3a3c6042c23a8ea8979f16fc7898f2d065d2f3625f93c08dfb0d6437e938c8a7f0a2c29f44158dc21afc20a4a6594da3e32262c52d098a119484d930d22c1215e42b8343068229922c3c6330b0d262e328898b04652eb61ab9360974319645cdc5bf0cf12e6635f8f12888b0ef422246a590e61b2c81885fb0d4925b68f1911312d92e469a491d9197d2e364408b6a8453171c1144b899bf633fc0b08dd892db495c4b68064861302141844b7b95b2071a5bccd0f1cba05c46d24b698d7e1bd25acd05f1fee3072184c3090e0d2d561a788f119552bf636486bf15f92d3e0e481ae969b1b840a94b438b6e2fda24ac1ad2259111624a824708892cf61de8094966712645b54b258dc24d8a191c35906452c8681982b088430d042104b158c6a1afc2df91b90bc9197e5fe887089f30ef432f853507fe13e440587e908792b362318afe8f5f) (ReplayFast.packedGroup 6 0x4548f980ed0a2e40aa0a0c1370ce9021e0438141027e04dc7ed414181da021c3138615045d021e0768087022a051c34080d12419045607685ab25060b9a076c137000e101a043c6150c3a03b409b80071dc23edc33a8f77010d03b634681e4810f021c003857b0af217b40768ee1038a17cc33b83b3006204546218f39190504de11880db079605042288bb9050e04dc12841418c2a1aa41e7872f079608c461e856b02823e7c30e85630e9215ac0038ad90bae133428983388283185435483cf0e5e0f2c1188563028207a448385d6879f0f2c118837b19350f2e1e7856f05ce185435483cf0e5e0f2c22585630d6a1adc9418bd6879f08c42b785068463001c30a861d0afe08c434684510ea201cc1e790ab02190f3e003857f0462185430e868d08a21d4403985630896189435a852304c3447428842318ac615ac2b783cf046209841c64339867232e2118c56b0ade158c1e782610c4e15e430a8231069e3c1a2ebc6250d6a148c288939722390f3e3138615079e08be11791f307190f3e8fb801b000e15ec2bc85ed24363e7c52c834f1d9204641e78a4715aa289a2bfc563000e1874313861507961144346844b0ea2079c11886b50d6e1aa4941861a879715ac0f2c00707660e7c6a78f21000e15e42bd8b95079507260e481e48afb47cc8154517920a31a4646816318a50ae627f82b88797001c2bc857b172d0ae63138e9d02b509868f981e4801b135400641e58c4e185411841c987660e7c35a86af0af21aa40f282b90afd021e0438c59018a2fea08ac115076503b66159200800f192c2eb90a50bae001c076879501da001c2eb864b0cea489c39640ed8bae001c0a183ed0c9600342714007800e0b9c2d592831916318c0b68c2c800f175c32583ed001a1e3c5ea80ed044a145c64083b30af615f41e58c9707a6138c09e9115000e04841d9803118be19dc13081c91e711e3e3d387b5155a18743a481ed0bae192c3c747b58f4e2d1c62b85d70c96003427f861d17691e9e32586748f2b489c2c7466b8c3a1d2433581ec8f1f00344a7466b929e32e20e4c1c90cd51cb66288c628ceb4304827466b978631fa325c64b196500263ca879d0011192e2b585d68c371f7c86085228baf1aa47d045ab95822e0c6248167183d07260e781c918d5163e6268ae117f605a462443cd81de24f2058d2670161097e00b805f020d02c6203806d010a3ad405883cd0a3d02c6058855104be01b42a78cf308da47d43fa850e853f03542168a9a84bf02c412f806d010a0a7c49093810aa10a7e14f851989fe153a14fc40711d9097e0588089080e01b47e9815b02ae005c569825e81630a0c20380b1053e292c03680851d6a147c38c85188ab7205c325430582820c1478d4519a5160e321c1c2f712ad02c6203806d070602c42038936853f101c212829f00da021475a923c816302c47e94517843e03b2286c06300c21d42283cc69186a05ac10f8c0e894f22a42538efc8a0b453c89b914089fb37bc6be816b19e913ee8748cea88ab1afc5e74285850a2062219cad90fc5102e311862b0c361ed2203c34f00d90f36569855086df1c6477542fd95162d02173d1ef17f6316c0b88c1e83bf077c17040ed9812318a058c4ff016101b68d4806c81630d842a740a781b23b9204bc3e10319022e0a889da80db022c053809700da2a94085847501d901b604580b100da0a041528097171102c6036808b06e20dec764810b17ca008c00d8cec812f478c045c09700da035c447838106f23ddc618806d04e60bf410d82e7014e1c6404b80d7111e02c484c837f07020de47bb88ad1596022c27d82e5054e230421942fd80da025c1c080d7111e0de47bb8c3100da025c06b888f07020de417e925f21850bf6036809706fe09cc05883791d86102a173c28300d902c604b806d01ae223c1c083791eee30c40368273012e0dfc7e980fd06f239942588e5c812f025c05880eb909a30646058d748163029c04b84ff11d9025e03680a7043e025c0e3406d80da03ac62e8d47016107f6991872c816302c40fe80eb014e0e241a98c1509f603b2058c1fd00da0dbc5d782d501d60d940588295175d02c617e82fb01aa47dc216801d002a488c88380b107da0f841f3923b092e15420fec0eb127a03bc07a914700da07f41b282e683fb029c27f88ed00da03ac053836f127a03bc27f82250aa2443c24387a681d701b420381fd1d92404c01080eb08aa0ddc17341fd880e01b40fe81c706ee13f20fec0a7080e01b427f81fd079a13f61be8c64880f01b420384551eee2cfc1bb837d0196351c5d4840b97b6102c16284b195be084e109885688ab01b46a381c7080f01b40538ee909fe101c1be8b78880f01b477483cd812e029a0fec377184901b6053806d03fa151c7bb83651d7a1d2c3398c23076304e40784295885a11520fec7f700d904561e983d91929025e27f934880db01b408a8f5f199d01b608a80a7012e07f4036421786860d044d741fd9ebe0ec4286818d885a25ea036cc3f022a3ddc0fe83ab0c8a184c04b8f5f00da029c4808fdb00be23bc27d818d0709084e1ac873b068626ba0c6cf77045a4f240c681ab04020eac322861306ae2a2455e924f0b6e3104013839d07722b5c5ed41fd812e04547bb806d014e1c641b988f3052a13f410b81fd042619a47af8f771202)) (q (ReplayFast.packedGroup 6 0x9fc1a08e0b0cb203fc1ed85cf1a46126a2d5c2ff0e160e5c1c5835706ba0d8c2d547af82d6342a194c329071900062b18001235213b40ad836f14c637ac3d3c539140d0dbe0a889dc800f001c1b744a7800e129a14fc007053d1e5600391448127001c049440b800e102a058c00701610cb6003832c81a7001c069478f800e262a3b8c0070f5d1d8e00388a88ea3001c9894747800e2d8a3a0c00722a90876003821c8123001c048472f800e228a166c00705991cb60038ad28103001c04046fd800e2a6a36ec00712310b1e00382c68d77001c9af46b7800e3d8a35ac00725411abe0038edc8d53001c9454691800e210a127c007049d1a360038efa8d03001c8eb462f800e455a138c0071e0507a6003862e829f001c35d40018ac61a042268447089610b400091a909da056c0e381e9029e0bbc441827114f60d544388a0514062044379863526e5053e276815b038e2b645f8870b0b6e13b40ad9083029e18d432b8f4b05de2fdc4d9414f89da05dc0a740018d0210b4223844d084e158c3468447089a13b42aa815b15de00043488119038d1a4627682631bd500062768deb04c6121c5c48dcb1bca33940e38ddd058604cc0618ad903d20f646e68daf04e20744000468d885a19ac27682631c221c04688816102de37ac72f834523c517662ec89028d0313b4291467588a61144335c29906ba21e41c582df05c2046c5f0464b83e63fd2313cd2115b22f72312c6350caa2e6a30ec723119641da2d3ca5f0b4e281c40685391719169e50c9369140d11be08e846e89e7092451a8a3313a2283437085910c6a195c18a834110ee2c541ab887110de267c5188811100617bc7bc917b078a1d0224ad0510e460cec1a08a8715f20e0a22dc341166510167ab885506ae12520a7c21705fe1c2c38385b70d7a1b5422d840514661014501814f1491116e50a89cd06821016463857d0807195c2d3428f868213ca146c283069e1b72005c00b049228cc51a8a0d143a098478984bb10de1fbc40182b10cc23a4c8d8839f137216dc8468a2e8017098431286350c3a3d2c80d853708ca1b245138f1310e221bc43488370fde200c7b08e891e520d5c005847d09022da48d8839f020216dc510908d136d002e51389290d921194264800b178a05444e7829920b5002e40188af144e18d4130860908061014428828920b6273c1a08337051e0a344ce800b22f61f3451183bf08b5189652c8bab14491876130904d14162eac50b461b8d7e1b245d3461597a226344e645f39e26016c3648ab280ff3c4c02d807e8bdb27d45308a1b14562c8481745798af2298a012c01f004a1034433410b8216043401185ec823f03bc8d9811e8bdb01d41d745d7897637b407d86b08b1f163c53045ab9436282453189f513be26b436484208b33286c5158a6313ea271c08086911ea5163e50d84bb145515fe54e8b2716fa10845a5457d84ce3e520f6c9f5132e26c44e489e313ca0d640f6445b8dc6116a2bdc9a506b2275a22dc65508b515e64fa8a611456286c348902e8a6b21a4744886f0fde37b479a89f68a2f289c79a8a04862b232c18a8f128a1b0d0c59945078322070a274ce8f14c10ae643e887b0fde1d6415c84cd848a3c4a1fbc5c7275d0f8e4d789b510ee264a1e7c9d7142621dc4d242c9845e0b241ac89cf135e19844e643cb8dd22b321d9c3c511fd0ce6075821f038d02ae50a89ef0156292218ac34115f90c1679692e684a30d7412842e78a76281a164c993133a19844cd42b9938a28a452f8661143109fe53089f514c628ac18a8a1a84c31b843748a2684a30d5c1b182318462271c53189ad0cce277a118c22f006e1b846178f2910f61d6478989dd1356054c4e2422f93b6297c50b88771351086617b8bf483db0a2c76741eb8d5a1c1a0f4c3051a8d079619f8948839314c47ef41878cca1bf20b2c97112dd050624388de826f0f64533412d868e261a01bc6bf006d04561f68b9c811f14d45b64087805e061a01fc5990ead001e659803f00be021c02e80070ada0612043c03f010e023c08a4007807e4224003850d0092011c022857b195231146398b8119390456003850d0092011c02286b50af215ec59784e907ee25944ac895b12be16ec6138fd8811f00fc00a91f7010e00fc00384070b1e13fc3dc4087800e00fc2868049008e011435a857b0ac62cbc2b583f7192500fe047803f026e1d1c0e48165025a00fc0438137000e05042be81148393023c1bf808f06f605940968087026e001c08acf9f022a29020b2c12d011e021c09b800703d60f9435a84ad0cd5023e860808e825b00fc0438137000e1ad427091fb07c62b6425a408f807e04dc04780ed827e3f6a047c08f007e021c09b80070c3a18543468c691efa32e465e8ca90aae2f62047c1370a3e001c7708073010e00fc31286b504c100fe0a080ed007e0e0413f837f205500fe01f86270c2a0504119403f81da021c09b814103ca001c1d980310c3a1ad435b86150d521d2434681c903da32e45dd8c35197a303c64483db12162f640628165025a14cc2988c531e3e31ec01f87631ed21dc43c192311096305c0478c4483cb03b409b80071eee3b8208accb918d2155c654400980121d7a076c1370cea2fba043c08701da035c444821881db021c003813701da1adc03681150592086c15c858e822b) (ReplayFast.packedGroup 6 0x4cc09881250256390c71d8db91b02039c91682d3056e127c0a743c1a21e34e21ccc56f1c890e5e6888cf10aae342a193c1510eba120c34c86a3101a4a543078605064d052e0c1818100f1033e26a814b193e1aac83e80ce86d3238c08d8bfc829713541b485e90bd617544b8908f08a6240c471811b17fa052c95983c886d3135422589410b6e11fc1788527113e22ac45a841111790d160068708865b19cc3a54323994a485218fc59514050c56383870b0d7a1e82173c6c905cd088e087857281a7088c069430d922e1d02184c4fb10950bf63548f7480cf15942b0806685e3011473842ef89fe1d1a173c3ff0bbd0b5e036873485ab003484142c98e320b061b18140857318dc97340b78fc60d948bf908b05220bdc91680b6853f1afc3709360850f1b84411859084ff10cc10c4263910a4aac036926884a33dc452842498a6212fc9e6423f8b7e2fda118c12724a20bc2117cd0102d2376a105c28310824a0437e41ed99923bbc47541cd8dc61da20e3c201100d05de26984d7050d05ae35f91c082cb158408741358d920fec84a40cf88a61144067408f877a023a071c26301c604d20aec56b021d05564a882e281c7098c071853713f1050635a8fcb1f1104de2308762821f019c28a91a902b60d4c5c480eb23ee4aac61d40ab983a03aa04dc15113990236358830d091e12345f38a9680cf0004005c56324d10006005800100ce144c51b4067813602ac09b800b0ac6148c0878a07143227cc291846d0e1e4e5c52d872d236612bc08689c504a20f8404681011b221f949438c331a3e019c1c58ac51355043e22984510281026e05581370016158c50c8a29140e026c52f40ab801602ac841815d0e32144c23688b30b5e043c17f811b03d61c2c47d89610b6e06cc1c6838b10520cec1ab815482bb002c0008a36815704dc0058001146e420c05582ff0e160fbc2db87070daa420c2898563272e0e5c49f810d07160d5c1ae815d05ce1c020aecb39170a2c1c55f8bc1067a0c7a0aac9dd13e628644e2831f1499050608b866b024104de0058a6282434b24012407f85064012005c00b00fe112c29185630242009408b4121801601fc22585230ac619d4964811788da11448d984af0792046c2ec410f88a2114c471926b073222cc38583c90d160ca4964409b897614ec73f407f822e1c6403f800b08961144229856310f2026c811810f02aa098409086bf026e0a0c14f838b071a0d3c329835706760f040f641378d7e071c17780fb0e4621a429a8e89133a273c1ac8b24824327c45028a1713b626a436483590841043e228845310f2408c38c844b0aaa053494185030a024a1c08792c9078e0ebc13081410d7e01340908c130e4621a4744828307160d5c592879f1e4d04868a3911d23c6102c0398121166e1e5434081c3079e25340e6900f1fa238c409b8d228283281451389db13520d04191409b828205544ef8a1b14c227d45158a0906823d4c31e83f510e221bc3f087ef083a026c2eb415584160cd20a0c61b0e3214042c78a1b14c227d45158a090c7a118c1fa91a92592277c1e383410b323d4c59b887110de295c3f087ef077a1074240816b1c09043e281832902821a14344810e82830ca41a286850d1205541c3411780fe000451c8117026b038c4fd41179472045c51a89fb08b6274208bd0b5143a28d44fd89b90282143203fd08300fe02ac005410f8a060cb44b640ab88a2114c471870b1236112c14b86830d0e1a2c7ac81eb0e0e158c0b2835d015614441b4849314e22b6404640aba3c61d4408b857880ff002c22585228017158c000800b00fe144c21680ab088e113451c82490cd612544348e8909e5033e471870a8157113422383090232238c7e2870b17e2046c5ef83c91e7e071a03fc00b0ac601fc291846d0156033c3d1808d25064a1c8d984af07c211643f280bb021e296459586e106224b241e49379185d043e3d18aa707be23643d98c130c3a21bc401887110220134380863526e616dc1ed810f225646a412883e3046208bc1c5873905ae13f42188a6b0996266a087c3c923524b22067c72d0a4502ae005852308da1c642438555116616bc1f08ad908b224fc3f280bb019e0f7c5e486ed05fe07ac385813512c206cc02688d905fa4c6c2f6407f94ba002c00085630aaa01fc30d8f1310de200c3d588711022148c23684870e5a1e8c8d984af07c20f7c22c893f0fca1ecc05d80cf0e02304c55380ab1bfa0e2c5308a1b138e14f417482d70202205415a84fd047e1bc2055c04d154e043c30d863506ae0d8c16a835d05ba15fc4438135058213f417e8679100217340ae8626811b071c28880d5011901fe31a8523001622cc84183e100fe21c440887e505fe1c2c1c585b706c6221c33c400b800202ac289844d088e1c3451c800b11c61c2c2db8a330c6a195c33c88450eb2420c2f940ab84fe158c055826102ee18d432b83150572133428b8f2710e221bc40887ef235219e416485bf26f2284c5118661137d0c5632b86350f620bdc2be831482ef289452c81771fd22852055d39721060bfc08687070e161b542db80ab0c6a16dc1f79373127e211460985aa8afb21c443488111d1219f42be8f288bdb382c3d78d9e8b571d6453d457985c6052c55b427f8aaa16ac8d48a1b13be163c46d88d714ba15e45308a090bda))) (q (q (ReplayFast.packedGroup 6 0x2ebc21691f4846f01240228de11bbe12446d64011846e0044933805f00ba0124022806100c615c42b484b3116248a412b82c484b30adc45842378022017c02e818481630df4567401981020b2a008c2590f72004412c8017002a04b40ab40118022112c8fa4011802247d400c8b8700aa2dd43ec4019a5060962008c25909fe00442a08019009216b445388b1171e231200cc01704b200540ab852705fa0aac38e88a704c2233433186bf16661cf41a1887b11221d6434e834b1fde0b0c00c8236802302c417e8011009216b42939267118a1b9c32e855104ea12dc23f401180220bf6933805f00ba0184031922884b3096419a81ff04b3499c155805f00ba0184031922911320bf412c888c85fb21dc45542ab85fa23541a48eb50d5a0d747d24019802e0054155866900321abc0ac92c085fb0bf444288d485fb235412c90ab24ce22644468891119a017c02e806100c62d3491441fd8a2a07f217ac6571985094629893c504a10bbe3198a7485930bd42ac42c58092011473f8b1d1cf109d675f873c84b307ec13a866d1f91045602e80630c9a1162050c57300ba028412c811484cb0db4132425980be018c2b3825881430174031898301410aae02480470555062631d8188858724cc828892a856f01240228946855717442d8426584ca263c35b42599746139a11bc04920a239dc4ad893b12e908c61b082991f4907b637091ab0b2106f6368907e834b1c4c43e418b8cb20fd4220418988ca0fe474641638aca0592095c1f314f901564b482590256290c31a80e70a4e22e41a08a0f0d921ca4438886910223a2402a8a450cae0cdc46393c31ee226841ab8a1f00f628f202aca430256283c39488691d8221bc3d58341033e18d40b180e70a8e287c2ca8463031228f4337818b13760a2c81a829305d22b9c51d83a713d23b9c4d080552719062e095816301ce151c2ca9083033d0626073816313fa04ac2a38595143e1ca4438883710de067c993885f051616dc8bb89ba82c7067c0b1871723522b8c4e98a2d01ce149c44282ff1dae0d9452193c71342129c1a08ed903e61c844dd4163a3522b8c51680e70a4e04ac52288850b4a290a073c0e7134225a452191a913a60d040958635066e29141b291a913a625a45218341025618d407389a1066e1d3452240e781ce0d3c13983630712086431482a501960b12073c3631376058c4b48a430d9646a44e98341025618d41b39379148a28f404c85770dce016c57f91c708c2039c52082ff031216dc2dc8a3b0daa0d144a74189825625a452186350cbd039e4b48a430256016c438883710de1b2c8d489d305161c342df80e682c725a452191a913a60d040b1871911c22b8c627416384e60e241cc8c5d070904ae51f9385147e00460cf8011145a2214521873711720a5c0b189fd0a9e4d4c095818b147618e40d2908313760d0c0c48a0e834b28b452188b9001a020426c84db141e147c47e81891eee449c38d418b834a1c0c26d881882571cdc0088885148628b49a9854f13fa19141418fb1147a15dc45c89e90a42062c33689a102561b1c80e89d3068e2cec507418b951217a454a897b101e03645aa81ec82c719141418fb1147a0a5c0088a2d0e6e287c4c889fd08d61b9c9d8933310160d5c3f48837028211144d04011a352274c0088a1f0dd21c64322873705063ec451e82c913420d6417f89fd13024a141de8b0b1ff204dc4dd40118e5a26ec8d4888514860d0c4e9828b059226840fc87bd1efe1eac43a8a0f06be3f0c0ca8011147504ae9488a3a820b167c07bd083052e0202076c5b7096e1c22073c8030916100450f407b9ef207042f78671037a081c1e285b5122204748694071a43e00347634009801237c415b807101da3602038c07b1c7a01c40b88cf680e301ec71e80091be20adc0388e43079e36e462e8e3b0556037c08882310efe205c082407b801237c41e78db901be0df471d81110f0a1edc11b8e17044a00246f8837d06e60f3c0388e431b72037c71d86191c9204443c287b7046e385c0738cf700f603dc69c407b801237c41e78db901be38ec71f81110f061dcc15b807b017a0c8c0578e270472062c49c89510d062af477e91dc81ef00246f882b71ebe321404840e7801237c415b8fda80e300246f882b7214900260048dcf01ee390c722922707bd002607b8e4301ce05ec15b8c85029a04ac0b18ab9180e443c8788e3d240a01341618c77059a006c70b8e3b00e20f441f483f1015200bc0e88e411c92104c00442b3893e1d8a09dd1f7031a006c90440f7827612dc0bd82b71c8a03dc67b8ab907b605bc71e84071eb20bba07bce45027612dc15b80f71b9e301c0b18e3d080e47dc0c6801b07de486c38540f79c8a0adc27f82b3124203dc6c0816d1c7a0bbe177872b247904ee0bd8e4705fa121c2478db9245a32843b6813b06520f3217ec2b71c8e155c50f84b7190a0fec1f182fd033d0f8e722817b07c50fee722817b15b20f8e65083dfa5061db21edccf71be21db455c816f243238f21e7c2b7079304e47ed43c1801a13aa1ccc22d0756184c2f142b7856e3912169c1d9173d0ade15b856b1c850ade15b8db9008a12dc2b7810e856f0e6472285630ad6391c721848f021e0bc44584133827e0434042862e826301dc0e283c7071e2e2a095c0c3017e0f0467b40e7990a) (ReplayFast.packedGroup 6 0xf061e083c887374d441f3842708ad0cc62b68e5c83a326cc08089f68397392c0e881cb1c39093e76a8524825304a42488e551cc20f5c015803d049e38f41fc833107361f2c3e387d305b2166c2ce85c51c5a0fa402c43f9807a398472a84910252093c71e84b707ae00ac1fc87d30ffa133c9ac85cb0eae030c1c08dfa87f3093c71e83d700560b642cd859d0b7616f471690d507d3480c05e8d40849f0f5c01580c503ae1d7c3ab90d50f3a1f4c19885bb05b1087664780c7017e38f46a080c90ca2108c12791f08397392c64781cb03aa07647168e3d1cc2445c10e439587aa0f6472b83951ca90f062b78e5c828f0f8c2b8814707810f8e1f6857116190f6e1f384292426481a182c3ed224109fe203827f00d9079e31b8305205d011e382870703ce137c0a5804707190f16319882284a715bc08741ff89da16040ff83c52352286c57783db07c601b45c9815b08ca2a041d2909b1bce20243f783e914ee371c224818d04a612021f4d1e7186e358c3c08de287c707fc22583c487b7056c22588850a3e153c1d28de6878b0f141e7d1a913bd0f1650d81ff02a2271c52e828b067a0d344348fc3049a298a1a6cf611d824b941f141ff83fe0f148d48b0083ff27d41d38465138e13b40ff8b5115de4bac3f541ff93ea0fe423289c703fe0e9c31d8b51206a1fc4531834d0c9e4aea1e2c3db0fd60f141e78583138e286c1efc46516a10f6e50d89c707b63d8495e84ed25b10f6e7608f61166a1c8430783e2879f0f3c30783db1ec20f7c59a83e388ca4caa1efc3db14363d8496f43db938e20941ed90dd14350f3e1e7846514350f3e1e789c707b64ae47c1872087b71ea41458b35067a0d7a1e7c9c71d821c821e2ca1b13ea11944e383a71dbe20b43f98b50831315cc25b8188877b1b0c36286c115690e2687891e7021d0db61b486ff178d0da62968054839313840e4434b8ada0572164c6e108ca0b221a4cb1127890936798824c86530cf4808432382b6038c665424d85ae45f41a991a9110a0ca40cf83a506460d249bc824d141a27344cd8359064d09360ad819f00da09321a4c8850646056c0cf806d06a60d24126c24d146a022e0458dd5067a276a1a4c8850646067c50689cd14260cf44964323833e270c4da824d849a21ec7a3887d0fde195c40b86c309ee13144fd42d7910a3cc416b8b9322fa0ca4191833d15622b7455d934115850bf614584bb05f90cd60808d66865301b49d242d7910a0d4c8d48f3116362c9c57a8b0126822c3c7f682d686470c4403693a5074a056c96c83531ba90bf623185770dd6146a05ac0b51cfd0bd64d889f113922d344cb42f195a23fcc55542359c02254411a42c580a202da161c5c70d82195c1c181950b0d041e02485ef06c60b6c8a9849d078a1ab43598207020d091612285e4856f12ac2a842ab820200ca07bc34f01ee0862154c6650e9d079600c908282c707cc0f240118022058a03dc01100f50a16008836882cb00440b242238022088a0a5c0110295019e0088066838f00440e34177802205da090c0110241045e008811680030044000415d80220572087c011021d028e00880a2804b004401242658022206212fc011050909760088b3084b700445ef425980222f8a12bc0110bc108de00889708463004445b41fd802249020acc01112390456008891a820f004436e40b18022244a050c01104b90236008891080f3004432040638022243a030c011120d017e00888f880bb004447b4049802223d2023c01111e10116008884e8087004443640278022009a00bc01100f10056845895115d1004600882b7002a010c12c8017014215ac1784017802a010c008805d009201140318567092e3ffc22c401580860aac008808d002a04540588732802b023402182ab002e0054023805f0e62055a02fc2c30086004402e806308b2102432681fc808f017c00b810700be018402e8063008e48a445888b50a6e005400b8159011a154c665408d858622c40218049002e0054022856f23ee15ac28a856302b2097c04640478462011c45a42318086004402e806316261172023c2ab0e9a13b445882ab1632149c5b088c500222324021805d00c61164453927707fe0aa4466404385860b1417a825b1162010c5b08543118a229c45a84f904622262021c2c3058a0bd412d8237111a0aac02380430862095a12dc8d50c6a017c02e806100c615142a09229116a3d2c453423785ea235416282c30556017c02e804700860184031825b04ce0bf445a82370a8a0ca49144237802a005c1558043008e096c13382fd02b222d416182f50ace158c4588257046e09940a8889885fb0bd416185430a82095a17ac2c30022017403182fd0646223417a919d08b10bf646a82c500be018402e806305fa48a445a832998de229a191c2fd11aa017c030805d00c648a445588772352226212bc05f00c20174031922911621ba416288d50c6a095a17ac05f00c2017403182fd245222c437482c511aa18d415580470086096c133825784ae0bd217ec2ab0e990b1600888c88587004415bc05d00c61172055c0ab11d90aae00b82ab002a2342155c2ab00be01740c282ab04b3012402285690ae215bc259825885570d7402f8017056e042444882ab11320d4c00888c906ae235431a929906c6223215bc05f002e0d3c08382ab884a)) (q (ReplayFast.packedGroup 6 0x1740384073852e0b02037c1b105fe055414182390c8a3ec402e806f046e0dcc038c2a7027203c40c2809701a2141c21d406f82aa06c402e8071008619141418071089605540d8805d00be0bfc7d891a925220a5c93388850e163d640008573000f1a0c22992610dfa01bc003843705a229c4764885280df18b408a806e80e305540d8805d050608e402f82ff071619147d891a9252222140388f5900e6048428591470356070c53882af01de071c21b407385fe01c40aa81b100ba0a0c11c926700e6023415b80a30aa1045628780ef038d028e3168f590236047413281c712a60e72046c2ff00e206c40aa823924ce0a0c02e80731d920e2c16e870b03d646a494888850aa2046c08a808d0356035421b408d8326451c112844f0a4a214a039c70b0bd219147d88a71038606fc2a840718362499c0068551052e0bfc0aa81b100ba0a0c11c805f110a46a43228fb1001a0fb4271813d25220484037807305c6070c8a3850b154201c40c8817f0f2901ce0c780a3189610da037ce0104020234171405f80ba46a4933888500be033c22585230aa6010c2b9405f82b60a5c28f805f0a9e1f6402a405f810200342a68991199501768d482ff052e0a0c933807700de01cc2f5805f0d1a46dc550800d028e138c182805d0a120c8a0d8c171036106fe0df8bfc836308e417f870b24d60a0c1c682371eee3d7c34380d9120229c4432823482e30bfc141838d046e42920aac297060e05c40428f9b05aa08e42ea8105860e021414b8291020a0c340aa4171852207920b3c6ad0e0905964bf90dc827705441a64131a5562ea2094c8e10ea1049e296832682470d9484540a38d72028a089c3bd11cd04362b5825282070e14007838681f3096447240e38e1a1a9206fc34109e9035e19e878881a71c4407c40bd83fe293a01ac9610c2e164a007c379006a003c06b8381030a3ddc09c8c30806b02f41bf838106f2497c862800f01ae42641c080bd06f2497c7d0837f054a2fd403690e1006a2b7c4b182730962399c299889a818726bc1ac8992817b04e400790ac81670bc456d409393b622144ee400f86f20e041bf818104e602cc049800f04fa030c0868035017a497c1e6856f115902f68628adf0426324405e8271127902f66ed81671b21024e1bf83791d31003e05e80b304e60dfc1bc80d301fa0de41bf838104e602cc05e80d301ba1c540c0810d002215b428a815b04fa4b3400790c30c9e024c0f486ab0d5a495416f8e0101be038c25040df88e20ecc25640dd8e9a004494d40d383020434069800f22fd02f60c080b3021a09cc1bf838106f2078c10d91a9017a030c069c035019b12c468081711b21030e4028ebd01e230c205ed0c31daa1ab47f240b386fe0e041bc876a814f1b841ac849926c500ae8878de9197e00ac63080cb06c63d3c059403195e228ca015cc61197e343c0b4803100560a8c15d8ad906fe248a015c169006200ac09f80cb1d9204241528dbd003603741bf837d007a02cc0048e5103aa031409381110f063da41e880cd0295025e006870681230dbc51b40579506147a002c005006a030c6fd4035800a323c0b28d41017a030467f8e3d006a15a472e80d30d0a0a5201ac00502ca35040608e3d017a33fc05d8133078236ec0188d8b109239742b7821b07020e6c7dd8308800b02446a081130aaa04cc72c83c11b7600c46c580df0246001472b80a71cbe21242ab80351bf639743c1878701b20e6c04b87db061233fc02b84cf03620bac59f8e4a814f00c405581130aaa07140028e5707c204cc72c83c11b7600c46c580df024600f464780d9014e115c32184130252121c25e9019078e4a347798e55071e19a40988b8b075207a400b87c7028a1dec725810303aa3eec1068e3c8253044c2aa80051cae029c06c81c5026639641e08dbb0062362c06f8123007a015c09d8b3f1c9607540ec8e3d0d163982002c0911a82044c2aa81331cb20f046dd80311b16037c091803d07aa12440028e5f038a04ec16680d90252395410a8413228214143ce82a30ffe01b437684ce838b04cc72c80311b164d4423d8e5d084e093c1db413b805a4354376821c812304cc72c81130122397c2ab81651bf504a61f381288123044c09d80911cad04a60e281cb028a005a048c1331cb20f046dd85550062323c887809119fe0f9c1f79351025105960188d8b221e49941eb413b806202ac943856907c204ea089c3c1022604cc424825d006223b40b2805484bb15a402a4113826639641e08dbb0062362c06f805723ca015c0998e59078236ec0188d8b01be39742688253102d015e0998e59078236ec0188d8b01be048c02b83d907ba0e5472a8e610156097472581130f0a1dfc3db8777059e3eec67584c905e50b3e90b8bb3084e2de2099c133059b00c40554133866204ca10ec02d1ed201b43bc9242827737640188d8b079222b2099c031214a02aa073c56f1fb500c60188c8f026500c61f48e5901ce37ec1e08dbb007a04ec07491e32586392c10e855502ca24dc47480890852055c72a82cf00620f6410d858d0011087609d91e3010a039c72e923d09fe2a0a09dc3e917123974087904f255604ea073cdfb191e397c07385550aae39641f682cc81cf0fa411180e68187030c10e8cfe87d3323c04043c195b20f0405543d7987237621e4c18d1871) (ReplayFast.packedGroup 6 0x440c289e520ca28720c2c4bb0309065e225938f144e285c4f886c91e8a149c2a18fcd1469064e005938f1452286452f84bb002206162b38e7c817f002c78e8ef1030a46dc36f811708a6135c12b406785fe3e841b1925e8057150401591a902b500ae2b4800b090e019c0c98dbd1bd203940158d4d0aaa383c05f913b024a2d9a0c9c00b00ce15a42f340139e2621c440887e90c6a14ac8e18cdd0d3e18c2005c013001506462ab8c0c831f04f43a0418d8e320214396830d22cd06168d1854101ba0b1a0b8ca370f4e298a047c6eb011d01c604d8171080e01b40388a5f000a0d04534417182e249a40388a5f14c2195c31a818513520d8c8d4827326f2276c3fd8a530682270c373926c830b29840388a5f0c6a46a436d89da82e305c49348a6082e3026c7578a408137026c4e187b113b6026c4e192ab14be05261a08127869e001204dc0710546049c5308a5f0c6a026c4ed882724b20a2c4d488691d124de452985771ee21b9c2938149023205c20a4ca2715e6285a04dca5f0546049c530809b00b628d44348e890292150428b414994be049c53082a3013628d40a487a302e3285c0b2c101021a36920a4c05b10e61e2c0938a610546026c51a83430d9618d432b8a2704c240dc50b835708c604040588cd9029a12dc0b9817b0445049e9e58a3500e2297c31a82c51386016c1a188691ec23b040a491b50a8a049a0a4ca5f13860d0c3658a3513b610bc06f8b530a4e0d9c4d44127944e249c5024113817200aa00ec2f7003903f617b829106c64b8207ad0a703bd037635c829b01ea018a014c7230e4a1a4c34a860100520c9206cc3ef01b2005a069c0c104dd02ce14586c510a1024e76b8994811748b410c404b8e5e012a03bc51f001746a41a98ed5012625a4005852d00ee022a049c09300ee27340c789b48127024c03b80b31d6a27040c789d88167034c36c809300ee01c400589690dc2221403680dd02420ed405989ef138227645248b4902a629449bc89a6816701dc0388817110a0a0c0028113016639b41d3830b067a26c206ec51d22d228ca069c077110a01b439a89b9031e2742049c0710016205c4b486570dc209d4038800b102e25a427b809300ee2214036800b0e6e0e9439a89e0812701c400589691daa1b8440b87ad106a27fa03bd0ab06a2002c0388885033e0e0c17b8219032a03ec06980771fda1cb406e881701fa27940b281271442002c038865706a202143708647012620bc794881d108e0d5c2af909f270d049e8d38bbc81fb1b842988ded0fd61fcc74487d710c61cf41288ec51f0a194c81e40dd8e5a0d44038800b110a067c8558a15058609248d38b7e80ef034c1a8800b110a067c03b8a0d024e0d5c44e407786a2086456c800b110a067c8558071102e01dc519807100160d4440b821901f60bdc38a86c31dfa1d8c1ab846121221642069ce9b001622140cf90ab00e21cb42ad80d315f62dcc57b40d3a1562cac03886c30e5a0d4410c80fb00161fb44e740938c8e002c32b8071010a1b8443f887d10f622043f08b57266220bc3dd875b0c1e1a8c23c855f02be0c940b7841880ef1b0c370852d01a611943f3828914da0ba416587eb25e900761b181028027043407e400b81fa002c442810d033d002e00584130aaa024c07e80130e2a47dc0c680d506a6082c9db801d00ee321a009c353012642ac14185551daa004c7bb82fb071902ce8398c3702b205241c6409381ba297400580dd235201c495583531daa00140498b01067a2aea049c4131fe602cc19e8b228017024c0c2817113d640a40058262831f0cf4002418585ae27d2049c0dd012505c6798826281bb098c1a9836501b9024e4428093215627d40ff8f3100da4e9451c409393ea093452e407180e21c748d4809280e301c4442833d2556270a0a2c2ff020504e673282431a9904c630f90a2822742ac4ea89bd067a01c204dc09b09da46a40ad842f138637a41c48335142d026e1b4806d09da46a40ad842f1bd5022e8d4888500da044c04d83530115026e04d89b5102e0b2204dc4ed02b604c404d8dea82631b84232881702022992045c4ed02b6022c4e140cd828a033208ac86f10fa410a084c7eb0fde3a24437904281ef03040ea80f6820b0a6c0dd40f784863262073c9990a72267a066c0e7019a424c54882fb00c1033617f80e720da0df4066806d00222de2066c2fb24d2039c836837d06ee003c07b81312352033400240e7820a0bec1be8c5d01a2039c03080a900360424456410586fa00141bb837d0666041417d800f075604c48bf84b1045d041600780f783f608cc30b839881df01bc9b540a3832e2972039cb5b14c501c61a9800480df0f9c1d7402180360084237405f821e0e5c02a405d887a0ee4929404384d209ac7b4400794c2402451a400185060bfc003823700020e32003c07300de0152000c64505fe010c38585eb1eb249ac07b829725220a0c93391a9110a08dc22580010ae6001c02f404381ee05c402e807300de010c02a406f80de01c2046c7911cda0f4c73a4071910a26ac8d48995050619147d880a30aaa01c41ab8993011a0cec14586cb01de2c0c9e989a4811b02348d48995067e0012038c2830c8a3ec405182ff00e20e2a077d2671359028e14b82ff21060a4400c82d50209023644289aa80e3191414182ff0206)))) (q (q (q (ReplayFast.packedGroup 6 0x18fc5578ded010a074207bc0f70b1200045019129008e07fc1a0863500aa45b401480e713f61cb44a740f783fe055450186350f621b6c4e540e78c6a21c443488111d123dc43a193c3055228041ab89f900f6266205dc0bb0cae03d437086bf1e2621a474481891e4d02ee07a86e10e5a28cc50a903f1405013626a80f5096e070c0f186c3009a026c07381bf052202ec10981c503da40941ab93ce81cf013404d84d501ea078c36181c703861b8426b84d3096e0a2c0838213038a1bd42bb886110b64ab440881e5233a06c415c81fe817712dc89582db0b6e0d5c0f6404d89aa03d40f186c30386195c0e38737096e08e41ac804d057a0fcc19d81ab05d20164148900a80b3071c19e81be809b135407a80230dc2073c0d380370136071c44a81be806f195c01b86e109aa135c26984b7090e4d8431a824523260d5c061887110de1f843f4881110061bd437c85b70b9a173c2df82e905da15ec00d804d002e02ec073919d0836077c1ac88971396272402c83f5082e4e2c3e680f705b210fa0efc41b111626644cb80590eae0fd42fa87cd0ede107416c80af087d039e0ef835901cd077e4e689d1207e272a0e7c4d501ea1b8425b81cf0d7e077c9b086350cae17941ab91c710e221bc9318527106e200c15984a5093e2d7c37a861f209215ea0efc9a7014e27620e7c4d501ea12dc0e181e3043a0af436181ab03da06e62db858a834f269c4ec93831381067e0f583f102cd067603b8e8282fb0dac046402982a22084786802882bf18e48ad88691d122964370817d123e294407e815f03130d5c0ac415fa6c629fa00cd08f0031011e17f8085069e20fc84184dd008d05661a7889c80ff01fc41f405786761dc200cc08521060be4148872d001a006402b8cb4828f4b4c07692e6827f043c02a41399bda2554958412f89e221ec19f83a11ef63a5a00ad13f05ee0a4400a9262824b07cc1ac86650e7d043e1b2808c8217078c9a081e481bf1afc78988691ec2042c06f8a3108aa27ea085c9d708aa272a07ac07114b1023676b808c81c301241c5408d9e0a023407086d7146503863a68011011a3af440289a714a2280c51281131cca35341238549276103561c580c98e161c1c1f78f1681830bfc04f8fa103d60b8421d81e107610236402859501820324111810f011a32fa064d0c7001e1b5c00488051fc63af4064813900221d32064c995133a26944cf84f91331030606086d70192056a046c8050b2a15a406088051d7a4a3406a8935011a15a400885550bce39f46f48dbd128e067c85d40c1900a1654111854301c2056c08788ed06560302070c8050b2a088c2a1810f1d7a48b449080e1041224dc19581de81c320142ca8fd50445032675e880504120a6407a90c681830d8482d40a98a662cca040c34b1f4101be0ad8aef1bd1008e2b3806f00462822037ca390ad61cb42b38b871e0215c44748b90804715c42b584d50396186c50d84d7096e11940118a5d0896114c0ac89f50312293c31f8257026a271c04281a6804711947898e0f10de21a43f78f610902057c967401b8046006c08e8a8e809b0f0c0dc91510b65002e913800a805b0aec066401f98c2305406880a9003e032402688ad044a087c0048de91b4a3534710802d0182073c092808100de39f409780e10ec24dac3cb83b50b020672037c3ed182a31840fe810b00de3dda040c3d1075e39bc1ec80808217318460a80d10152007c4568225043e00240648de91b4a353471080c1039e042c73e8125027e0f441ec83af1cdd04fe6d28e7d0192013407083db26d5049615182ad019a3942085c3e3182901be243802f182a0344054801f115a089410f8009019201342aa806f0f6639bc6d28d4d1c4203040e7810b1cfa4dac1ec84a8821715c460a4081828e39f2017c02f005632ec65a80810ae500be2aa922d01f603240268dbd0492087c004813f1c1e049463b822516ee38840178d23069e042c4bb83d91cdd04fe068813f0c4202a2124ccbb17f1012e34885010161002e005804a82e3002c0b84073801601ca11bc00b1d4502460058090846b002c3d3423380160dba117c00b0b4d089e005850a843b002c39d4037801600da052c00b0149085600586fa8427002c9c842038016080a106c00b11a5082e00588ce8403002c51441ff8016281a0fdc00b14bd07960058a3683c7002c50c41cb8016298a0e3c00b13b907160058a548387002c52d41bf801627120ddc00b0a4906c600589f28357002c52641a3801614820cbc00b15bd0366005852280ff0d3c10c80d90c460d3c15f807f027e18a4856911081b30d3c0d18219051a04fc06c8a88830b026c31a8a6f10de46a400587ab0fde1c3c4ca8857133a266c4c986e908c60404149828b19b2198448a82e9264e12dc4d489a315ce269204dc00b135501ae0c2806b01362962035c0510016065c5058185142a286431a86bf24d2150c506806b13ed065e0c2819724d2067e00585550a4e150c2a29273143a289445d8a28832f49a40c280110976121c36181970326165473e41978976121c1b08ebd236a004473e831f090e39f42ca8227171e29420c9c00b14b61c3450a89d900a246b493480b714062894528852705fa27020c2c18503263d120c2c44b271e065c0c28a0b13c63d1429385431fd628320c2c1971e8a112c9c785270a86) (ReplayFast.packedGroup 6 0x283203ac05d009200cc030902f10d23a2400a938f14721b843318f2706ae4e3c51c80150cc640bc438841301b232d41418cb100121f2411d8141133d01862a0828303110176024803303ca017439681bf03c61504396811902c9017632280610cd2080405c81cb002a3cd443f87e910f6198c1fa82370e321c3c228805d035615d431d883b03de07a420683c70172072c331870f0aea3cd443d83f50c7620ec43e880310fe1fa4105820d087a11041dd92530d821b8433b85b70d161bdc37a800903aa130411e80d280bb02e40e586630ba20172030c2010172072c00a8f3510fa1fe411b80608093012422581b080c3078c59e81c4809300cc024844b13cd0126225804927ae27d2024c10d0896005402488691d122dac79a852713ca3bc405f8177022d012622580491f8627ac0028719068e45e416082f480930d048d489c8806700cc22589f0806728d49eb803314c21c6402481fb0c7a276c19b82c1135101260198347000900ce01991a913b500ce1a081fa802f018400b813300660cf401ad1a9038d005e019804900aa005c03080b90396003410086e90a620d1c0e38b0b06c6026a019c1bf069e01240df8035013605540e1801706ae018409980751956015425b80b9039609f414082590402078c9e2905d10fa05b43f787ed00661b341cf830f035501d602481bf006a026c0aa81c3060e021402a801706ae0184007909901a208b40d481ab0c6601d42db870480eb02e40e580e70029012600b836300c202e40e584d504021ba404d91a9008e071c0a981be806b0d8c00bd1a9038e018405c81cb05fe040c19d800d04021ba400b86ad0d660a240cf8167031e16dc17281e1006a442c04d4035835a018417f8103001a080400081c30172072c0e081c510aa3c8c43e93c500aa137c0a580e0802f005c0ac81be802f02e40e5806105fe040c00682e1253a03cc11b813d05be06b410086e906760004145878d013607040db8075035600d44b080e10092005c065813080eb071405c81cb0dd2070c38785750d9e3cf441990f303c5018605c81cb00c20714373807506ae041c17f870b03d61c1c36a81ab2352087400082df038640045f681ad036e3cf407c8f230a4e21f441e410784020bfc84181bf0e1616dc0f5807506ae02e40e58061038a1b9c2bb870f23523e8416f81c703c61af40d6828b0b4101d604f810b07d616dc03a80b9039601840e286e70aee1c3c8d482ff21063e840e381bf03c61a9c35e828b0d1a04040838d8d1b1e10ec23b8121835a2bb2085c0b9039601840e286e7000246a417f90831f42027c0e381eb037e1b542f881e10602041e1b1809b0172054c0e54061813e46a40f19083037e071c2e981ab0baa070c31985b70172072c9bc809b043a01840d883a7067a1612030c5d50386174c0d593790172072c10e81c7210606fc14586330bb6177404d82ff03d63d640e185b70172072c00a80e700aa052c111852700c21134083855304024f443748830820f0c0c2d4828481cf14cc3ee40c186ca0bfc060838a8173043c02a812103f60054085810710223b5c04d80e70386057c8d481c7027e06ac8d381bf0516005497385fd0bf617e409081fb06ca20dc0f18bcb040246ec549866f0172478c0e29303020206b4120415f81ce043c09f81ab02420d94052913f234e01b209fc12103f6041c40880e703864b7400a412186ca043c083881101ce070c17f8ebd020607145ff8fa10daa0bbc0d54107827e041c3df8121038e057c0b582010a5e00520b5ced701361cb40df833d16a60d940a68a9282bf079429580148243041c29391b4820f207c40581e30ab212e41008bb703ca4ce400a40f784fe1d22073c677042902de31a89310be901461fa887110d21f843f488111d1249ec20e818b00d24e2c7ae8f71048602bc3ba82d8802b46a44fb80151dae0d8c11c805100aa07fc36489cb114a228450480b7140a000407b82ff140644a44d981050c6a259c9ed828b067e27e4438886901ce006c41b88111d82149c1d28b0500f611b42888a01029a15dc373832515fe07dc0fa846708d21d4c3ea8799020e21545a78402820f17042e183bf035e168a05bc36300a201540ff86e1276a27ec38c80b70282280a05bc051102e07fc31a8205020e05aa00ac05100aa07fc4fb89cb1332005450483590cce26cc8d3883f01ee27fc0ca8a0500fe0fdc0af4015802a27dc028805503fe499c50193db10de1fbc36489f9162e02dc0e8401583fe27dc9338a0327b621a47608365139626640f9801513660cfc5a9814d15261c844fd401586ca1c5c17b84a70029041e2db912b140101464fb805102421cb40ff8107140618d48ad88691d1205f40d3412183fe041c501863522b621a4744805102fa49a450491a9139604840ff834113f2118c31a86e910ee266494f8a010aee073457f8a0501ee26ca0bec1071406149c2a1854114124f0c4fc405183fe1b240838a030c6a27ec028852700560a3c2a9817d139501460ff805113f22f449348a0880a307fc08380511412073c0d3c10d034d073e84780ba834f074408c8da4820f07fc4fb810713f2112c4f0902f10d23d8401581a713f603645d292df029a272c00f87b10231069e08389f900560a0c0008189821a02fa083c10708962782083c001140a27dc0ff902f207221bc4ff87ef1006)) (q (ReplayFast.packedGroup 6 0x469c4e0400d801a297459581c310d23b0401286e90dce1b845128a5114b20bfc00c89c103f2269c1b185ef22560704338810500360f944848207014100964348e89001a297401291290e7900960068a5d004a00f62998014801b00942aa803d001a270417b81230fc62b6460181db01ed00360068a25007a29640e183430d921c8c43787ef0cc100361b2800d1466070c3648fd715261cb44d3814d13822cac19f929716a500361b281c3004a155427680150b924ce440688730092003452c881721920b9c19d80fb043246a45514049802a13b40128555144a152c25c913f011e2942022c2ff00060d8c1c5800b04ee09e40e0804501a9011e23186e50cc21fcc071403189aa3e8436a82ff03d6027c2a088b3044606cc85c400380060e32012c05503861b248d489d90682009452c819314ba42c443787ef100600c44e08291017628941a781388063070c4ec8341004a1b2452c8193216221bc3d587ef14ba029c4d383630dc20c64330829314662894174846d0a82006c082810d00c500960e189d906821b2402389c1051604040188a2508c600f452e86e91d9e038c1ab86d30fe6120425b809f0b6e0bfc08181c30e1a4de41398a51004a15dc09082de80630bfc0e184d500562fc4111809f1f8a046c0bd818307ca035c12d814d10ba00c201ec365004d000e0018102800f001c0fd400386e20014007800301d62e24024803d04220a8410b805880930dc4007800304362e2201ec3710705000e0018371001e00f4008893711da0d743be403d86ba003c1b880030446056c913806511da144c833400380060d7456c803d01d20a0c1b8800506ca003c49e815b121a13fc913805f02ea05bc1398db51c22123c0518a2b0402273c33f899c807b003c1ba837106ca00f4002890d244e0a0c56c85191eea017c07a87cf02de403a01ec37504360224074815700a6478a001c00f000602aa013c027001a02341f182ff0206000c1c54027804e00341968ebd0181009e046800302890036006925b028a0bfc3568096801b1d342518145011a3c1475e800d05fe0352006c00d06fa3d7c7bb8b2d012d0096356838b03d6025c1f1400b88760b9404b830c80070a0c00580030a4e0cec01280f5002e009c01e86350092012c42287590e49012e0058a570132005c31a82670cf616dc2dc928f149d012601280f5002e0cec001852700160154013803d0c6a0dec133804910e221a44088e89177e09447b885b71446003438540499612005a01eca5114ba3dc443d875914f1009e01280f5002e0dec3e080270c6a18e45244027807a009407a8017001601541bd826706760d1c1398725004e0cdc4d386570072003418a4027804e276201ec37b004a03d43e080170016099c19d8a5d149e2ca47e1802790e2204495f8014804b0094001400b8006002c012c6ed080d002e1b8832d24ce03d41b88ebd06f6003c064800d086a3af409e898501e1000e934828300062624001800b245a01540078e11004a087c9078026804b48b40078a848017003c001800b13123842005c00f06e20dec02a803d06720b940ee80490286002c01240498fb2087c02f888302c229da01ec37b06e2497c001803d244e3e844c480b4807b003c02a821f004e000c380852901b60dc41bd925f05ca000c22f84e105c229cc8d48f9b053a037412a842b0251009e1cb81910e01009611887d8800701540128283004e000c01e819c804f003c3ec8077004b0dc4013846d06f601242888025081e2a3a024c02708da1c641bd837105ca497c0ee82c7096a037428182730442083c70382a6804f012408d804b00aa009c06d806120e608c2030c11f04be3b92013c04b023604741b8802708da06ec2844027801e103c2068503004e1f640da82308097003c10f8b7a809311b41bd8371001e2dc400684ad0e160f943b2403d86da297201cc9ad133a0d2404d402f8172072a00fc6bf000200cc370801f0a72005200fc3a31d0641340158a0a8013007c004844b005e0d0409689c8805f00040048033000a0dcc04689f5005b0d5400a401f889623a4017801e801300b42b88008805b0004019841309da00b45bc8a91115900b6209802d1a1e2a44017402d800a05a46f4815b0f6241b2004c001006639f4007800902f619dc19d90d110e221cc3f0878b124a4dfc02480fb15b236f40168179007a00e472880c521e90126000803321a221c43f08e7d1b4a49f400a847b1e9a01ac50d400794c2001c513803317a2285a003c0cf00c213b408680cf0056001c741403380c201740248033002a01d404e801500c2012402e863d00661afc386902f10e221bc43488731d121e2c05f8a1d0e3203449eb8a2b0cc62dac0258f270a4e0d5c05889cf067e04940a0899c81630a8c058814d23c604041a181731b4a05ec0ae404b802a1f8406880cb096e26dc20f84130cc62dac79385270446021438c85f7144615dc025813710a1012e1ab8527010a1c64457828907fa053c4e7847508e6012c8a480ee81a31b849eb8a2a819726dc40181b90de902fe817886f10061fbc31f86bf0e1a1b9425d84630f862abc04280bf20ae26e49eb89c6817f32c41a58ca6813b027400a80610066017435f8049144228bc3e193d7149d0276024801500ba027400a80610092017401980759416283435f87c327ae286a030c07500c2) (ReplayFast.packedGroup 6 0x6602a8025002e1ec40008019139e0eb44e640198032009200ec055002e007401e8029133e029c19b8083146900f61a08016803b005c1a0801d0002011401e8017009a432451a404d86d21a3a022c02501fa015400b8029146100f64348e890e6e01d200ec02500aa005c00e8341128600a400c8a1c803b009400b873700e2027c00e86bf0dc2264419d8bea804b005c02691a900ba00f401289d112e64de44cf4025802e01343658055010e1c8c439875b10de1eac4388811007a01144b98839004a18d44a1808900a20054773853325a60cbc95f888b00e5014632b80170c6a21a4744887110220054299934d00a20d5c03d8996804b015400b804d008a25cc043803d00b2009400a853316662c7a044d3791339011600b804d0d9601540438723007a46a404489c9011e0164012804513b5023e00b863d1286272c2998050811346a44498897002e01343658055010e1c8c439875b10d23a2443787ab10e2204401e8ee7132a199400a853316661cf44ed869b000218d4969832f257e0f742ae81d704d62d743c989cc810f005c1a1804c810718d40004077939e22544ce4075874a3dc201ec075002e0134242803d00a901d602a803d2352013402a801713ae04bc2bd8357067e0a2c0c388bf1186017451886cb0e4621c443988110eb600c431a801525a60cbc95f807387ba15740eb80c719450176026805d0029019e00b841500e1017600b834306a901360268053802e46a410b404d80aa005c02689c300a601744de86391f8621c443488111d120d8c0008657278a26dc03d89bf16ca005202fc02d002d017602689c300aa0bfc0298017013218d436a872510e221cc408875b028e0052029c0171326000431a8337235226ba026c01700aa011605480148087005c36586c9136900d600b870d14ae28ac0de8a1a805f005c4fa81991359006e0298596802f46a4021802f006a0114026801703f61b8402f801b0e7a149c05c8223030605c48ce807523650116017801703f61b8402f801b006a1cf411a805c806b00bc00b81fb0036015448f8014803700d443d87bb005e005c0fd86e1062201cc022801b013608744a28aa90c960a2419d81bf078a469c0d5401b80360154022887d1006005c0fd9379038a1e6c0f1401b808a006c039887d100621fc41b887b00be010c017801703f61b84387806706ae4de40e280770aee4c0c0d6908b037e1b14059846100561002033c7bb03ca2a340df8f4706420cec00e404580360794039831110f61eec017801703f61b84033809b043a251435180450029019e1b1801b03ca21fc41b887d005e005c0fd86e126f2019c0e281ad0aee47b40d591a7037e0a2c0e981e2803721ec3dd802f00e6010c39681bf0516251404d801703f61b841b186c510fa1c3c19e83250c1607dc4289379038a006c0f140318e32022200dc33d051621f43d5887f106e0a4c1af846908ce0ba4043801b260600c2039c043002e0534039808f03ca020c236872d00da089a047c3110465020e00b803280e7023c00b81fb03c61b0c0a6887d0f5621fc408887b008600bc370820d041601cc30580830c1a0c7418d81f5062e1194234846715d61d540f287970e5a06fc04a801505260d7c0d882b903b2066a047c14d062221f40218609011e0fd400a407390fe20440178017014215dc0e28073012208bc0f24091808600bc00b81fb0dc21cb40df8015057216dc8958153013501ce0a68043002e06c4039846d0e5a0242050c87f005e1c3c02f814d062221f402186110c6e023e0d8808f012b078c021802f002e07ec370870f037e0a2c05981d308c20794048d3d100da080a047c72d012101ce188809080bf00bc33180148087078c01780430cba0714332809b225616dc100801703f63a4c42c8e8900bd010e0398201005e005c0fd86e1041a082c00a82371e6a21fc43e8f090fd220443fc8803014207140f18463210e02549588e93011e4df407283b907763e1c08885b70ce216cc3c1809b035a010c16980ad19ba092a050c0a309da02840178201002a3cd443f8837002e07ec987805c814700bc11b801504023cd443d8f4703ca11ac7d740a18402005c0fd8055017215440e4802e80e7080405c805f10f63d1c05081e500e6474c30280a2814346a40e3805f10f61eec43e8201005e005c0fd86e10e1e1c6405086c505160cf40a98329064a026c1ab860726f2071424580770111028602f887d1006080400b81fb037e0284100805f10fa1fbc40191a9014a071400b81fb0b6e16ec2c581aa814b0a440e3802f002e07ec37081e31d2616dc895809b15520cec09c40a3805e06840f240a19d26078a02fc201005e3cd400a40318e320414582805e801f19dc007401f8cee00c2006c01f00190026004800c813f19dc05d409d8cee073a02ec05d0019013633b804c806700cc006407f80fe0032012c02500190006000800c813309ec006408f968a0032046c283001902260a0800c80ef19dc05240758cee3be2035c44b0019019e98e800c80cb499c00640638d760032030cabd0019017e35a800c80b3191400640538c7e0032025c99f233a265a024c49b005d011629c8744800f001c07a402585063ec2007c2ff0e3201141b181050ae2060c007809f0e0e019c7ac882b214e42fc0bf8c00801b285459581c3001a42c4828833f1492))) (q (q (ReplayFast.packedGroup 6 0xac495880ff0b9e17341c84005802e1afc2f28871102221a44e781250c4a0112001c7b10dc20a8c00b86bf0026086407d8003013a003c5cc887110de21a441b87ef1d1237b479489cf06ae0d6484593450089000e10c87b105ee004c00b8033000600141d18571001245241a080110042273a007c7b1139a0e0c0ca82910026005c04e8a0b001e469c508400f8c6a1b8435f870d0aea0f142e38229050e20f43e892a7091221bc412876706261792005c0170f62003a000c01723520004005800f8292277a005c00100161c6402b81268017004c000908f2352002c36a801702b600a40a489d08003002c009800f000224bc00d4001a352005c10b801900161b5400b80010cae2d0c7cd400fa352004c00b8001042e001400c8025136a26bc43b8993003e003a012c019002e004c00080432352085c2f2886f000a002c31a8025139a007c413800f030900963d586d50202009400b80010c6a1a8c66c84b71f41009600b80010cae00940ca8b4312b9006600b8001008646a410b85e510de1eac002800b0daa286c4e389df05160a4c17487c1012e00d2005d1a90032004c013808500160204037400b8032009c0ad80850546002c00b8001005228bc4e88a0d20a221dc4388869007a20dc74485b9080900a600b80010cae185400989cf02a202046f440278016006400b80010c6a006c00e8027002e28bc4e88a0d143a15d41e540278086005c00080270052273c50585e5051604ec43440278cae005c3748bd108d637044e681a51421007605e8a388037005c4e389b5136e2f444dc400b8026423c26a80170056085c11180050302060c066837301f2025c38581e10d4e002a00cc013002e000400c908f2352007c10b800480331c6400b91a90032006c19d8771042d006e00980170002003c8d4863500360cdc4d1899d030a1b1c3748bad0319006e00b80010bfe273c3748beb0a76005200cc013002e000400782ff235218d450d8a4f1456277c4d686c90aea0d0432d872716b227d42898015022649846a68439247e39da009c0130032006c3d889df002e007452786390d8e009c51c83a5051d009e00b80190026007452786c70c72006c17b80550e5a28ac50d915b10de1fbc58b80fb069e2fd200ed1a7003700640098017138e1b2c00d8a39074a286c232801d0c6a470c00a401d8026006450d801700360e9451c80550e3e206c0008fdd14c1006e0098019138e286c00e8019002600045308817002e1b2c83d8343020221bc3f782ab09020e7c34c86a315ca252c2db8583032a006c527401d8032004c50d801d14ae009c00a8487002e271c36588d711b6015431a805b0cb221c43f48811065e4afc2db81d7225626b413591a913be00bc333814d0486080c29393bf0886110426184c7072600fa013c01300320f3c00b802700aa004c00c89c7067e1b2c2f2886f0fde0134515402f802600644e3801d14ae005c0b193791359009e00080130032271c1458a2b0032004c53089c7002e011c50d401d802e004c00c89c70b3646a44ef8197051641e44378035007211b400a80270026007400c89c72352065c00b907910d23b044ef85770d9601b402489f5005e407401889ac8093004c00c840900c6144429f89ac804f0064009801d004e298200ec013003246a40cb89df0072005c4e386cb00aa000432a85e510e221a443988111d821e2c0288a1b003a05348088b5306b61f143d280150092040419781d71d7609b200ec46d00aa005c00082ff0e32004c00c8015065e0bbc2db8a4f0daa258446e801d068a0a7403c4051802e000436585e510de004c00c89df0516166c01a40398aee004c00c8a390072000453086e300a2286a017c01300320d5c1b1802e80a3005c0098019138e1c3440b846520ae21bc027d0b12352065a026c4ef143500e600c8013002e28e40138a6105fe271c02d886f0fde1b2c01c85b70b72293c36a8709096e286c232847d073e013a01cc0130032271c00b86550c6a46e402d401380ca01340094027802e115400a401380720d94013801300a201643f1872d0116288c203904a80b326fc56489b680a30d9400a801700ca009c03886bf179a0152009c013002901164db899d01fa288a009c01700ca0d9401380710d7e46a47898871102200e402a92dd065e16dc009803d0a562dbc1dc933f01bd00f64dc8a3101fa267a009c017002626e42c58a2e8073005c0328365004e01c435f80550c6a46a400a8039007a0114789887110220cbc2df89d71462269419f812a808b00f401c8065002a196402a8365004e01c400b86352352011402889d702c605345498a2310d6284a028c065009b00541b2802700e2115400b4045a352005c04989a5067e08fa01ec2a306ca009c036836680730a8c1b2802700da44fa014c017139e0cfc4db402586860d7a00ec01727b621c440886c908da14442938015277e03b4197401980aa005c014803d075a007400c80250e6e1cb443b803906c603f45118205031a289a01ec01d002e0d0400c80250e5a01540148a0b1286005a014c07f0049007600c80250546015400b801d139a1cb436489cf0dd20eb429884b908c6000408a81090902276c3fc880309ca25ac54c8f84803b1ec40124019804a015400b87b1003a27441b4805f067600644ed806720aa023423087630c3e18ac65a878f0345) (ReplayFast.packedGroup 4 0x5c00086570026001c370863500061afc00a800b001a179414f8beb10e20d5c29d8811136e2e844df807b2352030a006c00300a5002e0098001000e005c32b863500160d0c8c9400b802e0d0c00a853b002600040038003001e005c00586570dc218d45f9829f10e221bc1ab88110f56200c5d084cb001a0c44413883900360044025801900f628c2008cbf310e220443f487e127160fd431a86bf17ee173c2e68011083a00ec057401b94464de403b4019802e18d4009919d132e01ec4f640118c6a0fd405b841d087e0314020924905b100360098001000e000c007801717e621c431a801510222e843f4829f06ae14ec2938657235227444e789d708da467403d89c9132a00dc9c583f5095a090c96b400b802a195c37080170c6a1afc4da800d17e60a7c5f5887106ae14ec4088a0b1742284c03d897d001500364da800d002d003e32b80130002001c37080170c6a000c00a903f0a7226d48c9800d867e002e8d489cc801316dc27680170d7e0d0c75c83df02021bcc1cf82b5032a165c32480d92695000e0098001000e000c00540058026002400b40038026005c001833b000a00b4019400981b20032002c0170d7e179443788030ff21fbc3708beb053e004c04e87b1054600140e6853b0012284c07e822a801337b474984bb08c6)) (q (ReplayFast.packedGroup 3 0x132c30188130a79003e005800d0d42000c4e38a1b002e004c0008007008e28aa006c0150012002c50d80130002001c00b800d14ae13a481381e7145646744fa400d80260004003800b1436000c4e38009001a196446b88db002e18d4386800f08c611a42338a2b233a27d481781e707ea21c443785b70b9e173430887e11022200c895841d2716132c4d680c500fa07c4753400f80260004003800b1436000c4e38009001a005c31a8aff079d003600980170d321b94515919d13ea079c37781348013002c0098a1b147200540008007000600744e38017173218d432c8871102219e400b8b9910de1eac3f780088017) (q (ReplayFast.packedGroup 2 0x40048033011a000c00380170e1a286c4e380bd08ca018452b85770dc6002c43780b3079d002e0018a1b009e005a004c0030016271c50d88db002e18d40098001000e155400484ed001a182434b8015001e121c2a08023233a46cc4fa83b9205e079c438886f0b9e17343f087e91022200c20e80692716) (ReplayFast.packedGroup 1 0x2043c00940018026002403580130002001c0048033000613b400240038026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28390 : (runProg 6 (evenMask 217) (s28390,get4 s28390 0) p28390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h103 h104 h106 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28390 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1887 53),Z5990,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2725 53),Z7466,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3885,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5265 u103 103),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2159 u46 46),(R Z6478 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4282,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1429 91),(R Z5550 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2328,(R (R Z6855 u64 64) u128 128),Z2328,Z2328⟩,Z3098⟩,⟨⟨(R u96 Z803 96),Z4692,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1649 96),(R Z5756 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,(R (R Z7117 u64 64) u128 128),Z2560,Z2560⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1117 86),(R (R Z5023 u15 15) u79 79),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6114,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2744 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4077 u15 15) u79 79) u103 103),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u121 Z1280 121),Z5333,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z6674 u46 46),Z2220,Z2220⟩,(R u57 Z2927 57)⟩,⟨⟨Z546,(R Z4474 u106 106),Z546,Z546⟩,⟨Z1470,Z5575,Z1470,Z1470⟩,⟨(R Z2398 u78 78),Z6912,(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R Z3180 u64 64)⟩,⟨⟨Z899,(R (R Z4930 u15 15) u79 79),Z899,Z899⟩,⟨Z1718,(R Z5781 u106 106),Z1718,Z1718⟩,⟨Z2635,(R Z7167 u46 46),Z2635,Z2635⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z5039 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z2001 u40 40),Z6222,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2781 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4102 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z5393,Z1330,Z1330⟩,⟨Z2252,Z6718,Z2252,Z2252⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z586 68),(R Z4550 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1510 14),Z5690,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2428,(R (R Z7000 u64 64) u128 128),Z2428,Z2428⟩,(R Z3234 u64 64)⟩,⟨⟨(R u91 Z961 91),(R (R Z4948 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨Z2672,Z7297,Z2672,Z2672⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R (R Z5055 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2083,Z6330,Z2083,Z2083⟩,⟨(R u53 Z2819 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5525,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2289 u106 106),(R Z6775 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u14 Z654 14),Z4606,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1583 96),(R Z5727 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2481,(R Z7064 u46 46),Z2481,Z2481⟩,Z3352⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5844,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2704,(R Z7388 u46 46),Z2704,Z2704⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z6014 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4054 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨Z2190,(R (R Z6530 u64 64) u128 128),Z2190,Z2190⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z490 u106 106),Z4302,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1435,Z5560,Z1435,Z1435⟩,⟨Z2342,(R (R Z6868 u64 64) u128 128),Z2342,Z2342⟩,(R Z3102 u123 123)⟩,⟨⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5764 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2585,Z7135,Z2585,Z2585⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R u86 Z1121 86),(R (R Z5027 u15 15) u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z1963 104),Z6142,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2749 117),Z7586,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1299,Z5356,Z1299,Z1299⟩,⟨Z2230,(R (R Z6686 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z555 4),Z4490,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z5586,Z1476,Z1476⟩,⟨Z2402,Z6941,Z2402,Z2402⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u86 Z908 86),(R (R Z4934 u15 15) u79 79),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1734,Z5789,Z1734,Z1734⟩,⟨Z2649,(R (R Z7172 u64 64) u128 128),Z2649,Z2649⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z5043 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u104 Z2068 104),Z6234,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2785 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4108 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,Z5402,Z1336,Z1336⟩,⟨Z2256,Z6732,Z2256,Z2256⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z592 68),(R Z4572 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z5701,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2448 u103 103),(R (R Z7021 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u4 Z976 4),(R (R Z4967 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1814 u103 103),Z5820,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,Z7305,Z2680,Z2680⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3873,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1189,Z5201,Z1189,Z1189⟩,⟨(R u57 Z2093 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2833 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4222,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5532 u103 103) u106 106),Z1394,Z1394⟩,⟨Z2293,Z6783,Z2293,Z2293⟩,(R u57 Z3011 57)⟩,⟨⟨(R u14 Z660 14),Z4630,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1590 91),(R Z5732 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u104 Z2489 104),Z7071,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3359⟩,⟨⟨(R u68 Z1013 68),(R (R Z4995 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2709,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2709,Z2709⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1105 86),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1919 u103 103),Z6042,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2736 53),(R (R Z7487 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4060 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5294,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2198,(R (R Z6600 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4374,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1447,Z5566,Z1447,Z1447⟩,⟨Z2347,(R (R Z6882 u64 64) u128 128),Z2347,Z2347⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5772 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R (R Z7144 u64 64) u128 128),Z2606,Z2606⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1125 86),(R (R Z5031 u15 15) u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨Z2753,(R (R Z7611 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4088 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1311,(R Z5372 u103 103),Z1311,Z1311⟩,⟨(R Z2239 u123 123),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z563 4),Z4502,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R Z5668 u106 106),Z1495,Z1495⟩,⟨Z2407,Z6964,Z2407,Z2407⟩,(R Z3207 u128 128)⟩,⟨⟨Z940,(R (R Z4940 u15 15) u79 79),Z940,Z940⟩,⟨Z1761,Z5795,Z1761,Z1761⟩,⟨Z2662,Z7191,Z2662,Z2662⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R (R Z5047 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u104 Z2073 104),(R Z6278 u46 46),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4114 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,Z5407,Z1340,Z1340⟩,⟨Z2267,Z6743,Z2267,Z2267⟩,(R u57 Z2956 57)⟩,⟨⟨(R u14 Z609 14),(R Z4582 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1539 96),(R Z5717 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7036 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3317⟩,⟨⟨(R u4 Z984 4),(R (R Z4971 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨Z2693,(R (R Z7352 u64 64) u128 128),Z2693,Z2693⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3877,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5233,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u121 Z2125 121),Z6362,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4242,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5539 u103 103),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2316 u46 46),(R (R Z6792 u64 64) u128 128),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3062⟩,⟨⟨(R u14 Z669 14),Z4670,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1634 96),(R Z5742 u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u104 Z2498 104),Z7079,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3385⟩,⟨⟨(R u53 Z1036 53),(R (R Z4999 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),Z5867,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,(R (R Z7433 u64 64) u128 128),Z2715,Z2715⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1113 86),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z6100 u64 64) u128 128),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2740 117),(R Z7518 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R (R Z4068 u15 15) u79 79),Z225,Z225⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5302,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2213,Z6642,Z2213,Z2213⟩,(R u57 Z2921 57)⟩,⟨⟨Z523,Z4406,Z523,Z523⟩,⟨Z1458,Z5570,Z1458,Z1458⟩,⟨Z2388,Z6896,Z2388,Z2388⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z885 u22 22),(R (R (R Z4926 u15 15) u79 79) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1698 65),(R Z5776 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z7151 u64 64) u128 128),Z2611,Z2611⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R Z5035 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1990,Z6174,Z1990,Z1990⟩,⟨(R u53 Z2758 53),Z7641,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4096 u15 15) u79 79),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1325,(R Z5380 u106 106),Z1325,Z1325⟩,⟨Z2243,(R (R Z6706 u64 64) u128 128),Z2243,Z2243⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4516 u103 103) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z5678,Z1499,Z1499⟩,⟨Z2415,(R (R Z6981 u64 64) u128 128),Z2415,Z2415⟩,Z3230⟩,⟨⟨(R u91 Z952 91),(R (R Z4944 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,Z5801,Z1765,Z1765⟩,⟨Z2667,(R (R Z7237 u64 64) u128 128),Z2667,Z2667⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R (R Z5051 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6302,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u53 Z2809 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4118 u15 15) u79 79),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u91 Z1379 91),Z5412,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,(R (R Z6763 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4596,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1568,(R Z5722 u103 103),Z1568,Z1568⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7052 u64 64) u128 128),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3331⟩,⟨⟨(R u4 Z990 4),(R (R Z4975 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5838,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R (R Z7361 u64 64) u128 128),Z2699,Z2699⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3881,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),Z5257,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7831 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z436,Z4266,Z436,Z436⟩,⟨(R u91 Z1424 91),(R Z5545 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2321,Z6831,Z2321,Z2321⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4682,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 Z1640 96),(R Z5749 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7094 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3417⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z5003 u15 15) u79 79) u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u53 Z1879 53),Z5966,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z7451,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5994,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3886,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5266 u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2161 u46 46),(R (R Z6490 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u104 Z2891 104),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z464,Z4290,Z464,Z464⟩,⟨(R u91 Z1430 91),Z5552,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2330,Z6858,Z2330,Z2330⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u96 Z804 96),Z4694,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1653 96),(R Z5758 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2576,Z7123,Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1118 86),(R (R Z5024 u15 15) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z1954 104),Z6122,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2745 117),Z7567,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z251 u22 22),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨Z2222,Z6678,Z2222,Z2222⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z548 4),Z4478,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z5576,Z1471,Z1471⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6916 u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u86 Z901 86),(R (R Z4931 u15 15) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1720,(R Z5782 u106 106),Z1720,Z1720⟩,⟨Z2639,(R Z7168 u46 46),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5040 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z2002 u40 40),Z6226,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2782 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4103 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨Z2253,Z6719,Z2253,Z2253⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z587 68),(R Z4558 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1519 14),Z5691,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2430,Z7007,Z2430,Z2430⟩,(R Z3235 u64 64)⟩,⟨⟨Z966,(R (R Z4949 u15 15) u79 79),Z966,Z966⟩,⟨Z1789,Z5806,Z1789,Z1789⟩,⟨Z2673,Z7302,Z2673,Z2673⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,(R (R Z5056 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R Z6334 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2820 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4206,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5526,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2290 u106 106),Z6776,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u14 Z655 14),Z4610,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5729 u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u104 Z2482 104),Z7065,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3353⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5848,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,Z7389,Z2705,Z2705⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z6018,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4055 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z5276 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R Z6554 u46 46),Z2191,Z2191⟩,(R u104 Z2904 104)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4303,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1436,Z5562,Z1436,Z1436⟩,⟨Z2344,(R (R Z6877 u64 64) u128 128),Z2344,Z2344⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5765 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2600,(R (R Z7136 u64 64) u128 128),Z2600,Z2600⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1122 86),(R (R Z5028 u15 15) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 Z1964 104),Z6150,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2750 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z284,(R (R (R Z4084 u15 15) u79 79) u106 106),Z284,Z284⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨Z2233,(R (R Z6688 u64 64) u128 128),Z2233,Z2233⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z557 4),Z4492,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R Z5658 u103 103),Z1479,Z1479⟩,⟨Z2403,(R (R Z6945 u64 64) u128 128),Z2403,Z2403⟩,Z3203⟩,⟨⟨Z914,(R (R Z4935 u15 15) u79 79),Z914,Z914⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨Z2658,Z7181,Z2658,Z2658⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1152,(R (R Z5044 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u104 Z2070 104),Z6246,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7696 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4110 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,(R u57 Z2953 57)⟩,⟨⟨Z595,(R Z4574 u106 106),Z595,Z595⟩,⟨(R u86 Z1531 86),Z5706,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7030 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5822,Z1815,Z1815⟩,⟨Z2681,(R (R Z7306 u64 64) u128 128),Z2681,Z2681⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3874,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1192,Z5206,Z1192,Z1192⟩,⟨(R u57 Z2095 57),Z6350,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2834 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1409,(R Z5535 u103 103),Z1409,Z1409⟩,⟨(R Z2294 u106 106),Z6788,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u14 Z663 14),Z4634,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u91 Z1592 91),(R Z5735 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 Z2491 104),Z7072,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3368⟩,⟨⟨(R u68 Z1015 68),(R (R Z4996 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5859,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2710,(R (R Z7396 u64 64) u128 128),Z2710,Z2710⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1107 86),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u117 Z2737 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4065 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R (R Z6626 u64 64) u128 128),Z2207,Z2207⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z515 u15 15),(R Z4382 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1448,Z5567,Z1448,Z1448⟩,⟨Z2376,(R (R Z6883 u64 64) u128 128),Z2376,Z2376⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z859,(R (R Z4921 u15 15) u79 79),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5773 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z7147,Z2607,Z2607⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z5032 u15 15) u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1970,(R (R Z6165 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u53 Z2754 53),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4090 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1313,(R Z5374 u106 106),Z1313,Z1313⟩,⟨(R Z2240 u123 123),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z564 4),Z4508,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,(R Z5670 u106 106),Z1496,Z1496⟩,⟨Z2409,Z6969,Z2409,Z2409⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4941 u15 15) u79 79) u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1762 u106 106),Z5796,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2663 u123 123),Z7195,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3839,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R Z5048 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u104 Z2076 104),(R (R Z6290 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2806,Z7746,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4115 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1370 91),Z5408,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2273,(R Z6744 u46 46),Z2273,Z2273⟩,(R u121 Z2973 121)⟩,⟨⟨Z644,(R Z4584 u106 106),Z644,Z644⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5718 u103 103),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7038,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3319⟩,⟨⟨(R u4 Z986 4),(R (R Z4972 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R Z7358 u46 46),Z2694,Z2694⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3878,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5251,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2847 117),Z7825,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4246,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R Z5540 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2318 u46 46),Z6809,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3072⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4674,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u96 Z1635 96),(R Z5745 u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2503 u128 128),Z7080,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3386⟩,⟨⟨(R u53 Z1038 53),(R (R Z5000 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2716,Z7439,Z2716,Z2716⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1114 86),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1947 u40 40),Z6102,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2741 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z4073 u15 15) u79 79),Z228,Z228⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5309,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z529 91),Z4410,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1461,Z5571,Z1461,Z1461⟩,⟨(R Z2395 u106 106),(R Z6897 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1700 65),(R Z5777 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z7157 u64 64) u128 128),Z2613,Z2613⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1131,(R (R Z5036 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1995,Z6206,Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,(R (R Z4098 u15 15) u79 79),Z334,Z334⟩,⟨Z1326,(R Z5381 u106 106),Z1326,Z1326⟩,⟨Z2245,(R (R Z6708 u64 64) u128 128),Z2245,Z2245⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u68 Z580 68),(R Z4532 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5684,Z1500,Z1500⟩,⟨Z2418,Z6990,Z2418,Z2418⟩,Z3231⟩,⟨⟨(R u91 Z954 91),(R (R Z4945 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1770,Z5802,Z1770,Z1770⟩,⟨Z2668,(R (R Z7256 u64 64) u128 128),Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1176,(R (R Z5052 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6310,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u53 Z2810 53),(R Z7763 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4119 u15 15) u79 79),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u91 Z1381 91),Z5414,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,Z6764,Z2278,Z2278⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4600,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5723 u103 103),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7053,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3337⟩,⟨⟨(R u68 Z999 68),(R (R Z4976 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5839,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R (R Z7369 u64 64) u128 128),Z2700,Z2700⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R (R Z5258 u103 103) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,(R (R Z6446 u64 64) u128 128),Z2151,Z2151⟩,⟨(R Z2881 u64 64),(R Z7844 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R Z4274 u106 106),Z440,Z440⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5547 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2322,(R (R Z6838 u64 64) u128 128),Z2322,Z2322⟩,(R Z3078 u64 64)⟩,⟨⟨Z758,Z4683,Z758,Z758⟩,⟨(R u96 Z1643 96),(R Z5750 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7098,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1881 53),Z5970,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2722 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),Z6002,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2728 53),Z7469,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z199,(R (R Z3899 u15 15) u79 79),Z199,Z199⟩,⟨(R u96 Z1226 96),(R Z5267 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2162 u46 46),(R (R Z6492 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u104 Z2895 104),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z487 u78 78),Z4291,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),Z5553,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,Z6861,Z2334,Z2334⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4698,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5759 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2581,(R (R Z7127 u64 64) u128 128),Z2581,Z2581⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1119 86),(R (R Z5025 u15 15) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1959,Z6126,Z1959,Z1959⟩,⟨(R u117 Z2747 117),Z7576,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 Z264 86),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1290,Z5339,Z1290,Z1290⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z551 4),Z4482,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z5583,Z1472,Z1472⟩,⟨(R (R Z2400 u78 78) u106 106),Z6933,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u86 Z903 86),(R (R Z4932 u15 15) u79 79),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1726,(R Z5783 u106 106),Z1726,Z1726⟩,⟨Z2645,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2645,Z2645⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1143,(R (R Z5041 u15 15) u79 79),Z1143,Z1143⟩,⟨Z2003,(R (R Z6230 u64 64) u128 128),Z2003,Z2003⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4104 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,Z5399,Z1334,Z1334⟩,⟨Z2254,Z6722,Z2254,Z2254⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z589 68),(R Z4564 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1527 96),Z5692,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2433,(R (R Z7008 u64 64) u128 128),Z2433,Z2433⟩,Z3237⟩,⟨⟨Z970,(R (R Z4950 u15 15) u79 79),Z970,Z970⟩,⟨Z1805,Z5815,Z1805,Z1805⟩,⟨Z2675,(R Z7303 u46 46),Z2675,Z2675⟩,Z3610⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,Z5194,Z1181,Z1181⟩,⟨(R u57 Z2089 57),Z6338,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2821 53),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4214 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5530,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2291 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u14 Z657 14),Z4612,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5730 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2484,Z7066,Z2484,Z2484⟩,Z3355⟩,⟨⟨(R u68 Z1010 68),(R (R Z4993 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z5849,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,(R (R Z7391 u64 64) u128 128),Z2706,Z2706⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1103 86),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1914 117),Z6022,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2734 53),(R Z7483 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4056 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1253 57),Z5278,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,(R (R Z6566 u64 64) u128 128),Z2194,Z2194⟩,(R Z2907 u128 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4306,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1438 96),Z5564,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2345,(R Z6878 u46 46),Z2345,Z2345⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z843 65),Z4722,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5770 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2601,Z7137,Z2601,Z2601⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3782,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1123 86),(R (R Z5029 u15 15) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 Z1965 104),(R Z6154 u46 46),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2751 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z291,(R (R Z4086 u15 15) u79 79),Z291,Z291⟩,⟨Z1302,(R (R Z5363 u103 103) u106 106),Z1302,Z1302⟩,⟨(R Z2236 u123 123),(R Z6690 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z560 4),Z4494,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z5659 u103 103),Z1481,Z1481⟩,⟨Z2404,Z6957,Z2404,Z2404⟩,(R Z3205 u128 128)⟩,⟨⟨Z917,(R (R Z4936 u15 15) u79 79),Z917,Z917⟩,⟨Z1736,Z5793,Z1736,Z1736⟩,⟨(R Z2660 u123 123),(R Z7184 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1155,(R (R Z5045 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u104 Z2071 104),Z6254,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2787 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4112 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,Z5404,Z1338,Z1338⟩,⟨Z2264,Z6738,Z2264,Z2264⟩,(R u57 Z2954 57)⟩,⟨⟨Z599,(R Z4578 u106 106),Z599,Z599⟩,⟨(R u86 Z1535 86),(R (R Z5715 u103 103) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2450 u79 79),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1816 u103 103),Z5823,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2683,(R (R Z7319 u64 64) u128 128),Z2683,Z2683⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3875,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5224 u103 103),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 Z2121 121),Z6354,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2836 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1410,(R Z5536 u103 103),Z1410,Z1410⟩,⟨Z2295,(R Z6789 u46 46),Z2295,Z2295⟩,Z3052⟩,⟨⟨(R u14 Z664 14),Z4638,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1594,(R Z5737 u103 103),Z1594,Z1594⟩,⟨Z2493,Z7077,Z2493,Z2493⟩,Z3373⟩,⟨⟨(R u68 Z1016 68),(R (R Z4997 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5861,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2713,(R (R Z7397 u64 64) u128 128),Z2713,Z2713⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3755,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1931,(R Z6086 u46 46),Z1931,Z1931⟩,⟨(R u117 Z2738 117),(R Z7508 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4066 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6634,Z2210,Z2210⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4398,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1450,Z5568,Z1450,Z1450⟩,⟨Z2377,Z6888,Z2377,Z2377⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z864,(R (R Z4923 u15 15) u79 79),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z5774 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7148 u46 46),Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1127 86),(R (R Z5033 u15 15) u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1975,(R (R Z6166 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u53 Z2755 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4092 u15 15) u79 79),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1314,(R Z5376 u106 106),Z1314,Z1314⟩,⟨(R Z2241 u123 123),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z566 4),Z4510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,(R Z5671 u106 106),Z1497,Z1497⟩,⟨Z2412,(R (R Z6970 u64 64) u128 128),Z2412,Z2412⟩,Z3209⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1763 u106 106),Z5797,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2665 u123 123),(R (R Z7201 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1162,(R (R Z5049 u15 15) u79 79),Z1162,Z1162⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6294,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u53 Z2807 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4116 u15 15) u79 79),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u91 Z1373 91),Z5409,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2274,Z6745,Z2274,Z2274⟩,(R u121 Z2974 121)⟩,⟨⟨Z645,(R Z4586 u106 106),Z645,Z645⟩,⟨(R u86 Z1544 86),(R Z5720 u103 103),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2454,Z7042,Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u4 Z987 4),(R (R Z4973 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5834,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z7359,Z2697,Z2697⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3879,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1212 86),Z5252,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2128 121),(R Z6386 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2857 u103 103),(R (R Z7826 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5541 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2319 u46 46),(R (R Z6817 u64 64) u128 128),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4676,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1637 96),(R Z5746 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7081 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3390⟩,⟨⟨(R u53 Z1041 53),(R (R Z5001 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5958,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2717,(R (R Z7443 u64 64) u128 128),Z2717,Z2717⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1115 86),(R (R Z5021 u15 15) u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6106,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2742 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z230 14),(R (R Z4074 u15 15) u79 79),(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5311,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,(R (R Z6650 u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z535 91),Z4414,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R (R Z2396 u78 78) u106 106),Z6899,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3158⟩,⟨⟨(R Z890 u22 22),(R (R Z4928 u15 15) u79 79),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1706,(R Z5779 u106 106),Z1706,Z1706⟩,⟨Z2623,Z7165,Z2623,Z2623⟩,Z3517⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R Z5037 u15 15) u79 79),Z1132,Z1132⟩,⟨(R Z1998 u40 40),Z6214,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2761 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4100 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1327,Z5383,Z1327,Z1327⟩,⟨Z2247,(R (R Z6710 u64 64) u128 128),Z2247,Z2247⟩,Z2946⟩,⟨⟨(R u68 Z581 68),(R Z4538 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1506 14),Z5687,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2424 u15 15),(R (R Z6991 u64 64) u128 128),(R Z2424 u15 15),(R Z2424 u15 15)⟩,(R Z3232 u64 64)⟩,⟨⟨Z956,(R (R Z4946 u15 15) u79 79),Z956,Z956⟩,⟨Z1782,Z5803,Z1782,Z1782⟩,⟨Z2670,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2670,Z2670⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R (R Z5053 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6318,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u53 Z2817 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,(R (R Z4120 u15 15) u79 79),Z387,Z387⟩,⟨(R u91 Z1384 91),Z5416,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,Z6769,Z2285,Z2285⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4602,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5724 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7058,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u68 Z1002 68),(R (R Z4977 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z5841,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,(R (R Z7376 u64 64) u128 128),Z2701,Z2701⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3883,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5259 u103 103),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2157 u46 46),(R (R Z6448 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4275 u106 106),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5548 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2323,(R Z6844 u46 46),Z2323,Z2323⟩,Z3092⟩,⟨⟨(R u14 Z773 14),Z4686,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u96 Z1644 96),(R Z5751 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7106 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1883 53),Z5974,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2723 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z6010,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z7472,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3967,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R Z5271 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,(R u104 Z2897 104)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4298,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),Z5557,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2336,(R (R Z6862 u64 64) u128 128),Z2336,Z2336⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5760 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2582,(R Z7133 u46 46),Z2582,Z2582⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1120 86),(R (R Z5026 u15 15) u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z1961 104),Z6130,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2748 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 Z270 86),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1291,(R Z5353 u106 106),Z1291,Z1291⟩,⟨Z2228,(R (R Z6685 u64 64) u128 128),Z2228,Z2228⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z554 4),Z4486,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,Z5585,Z1473,Z1473⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,(R Z3183 u46 46)⟩,⟨⟨Z905,(R (R Z4933 u15 15) u79 79),Z905,Z905⟩,⟨Z1729,(R Z5787 u106 106),Z1729,Z1729⟩,⟨Z2646,(R (R Z7171 u64 64) u128 128),Z2646,Z2646⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R Z5042 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u104 Z2067 104),(R (R Z6232 u64 64) u128 128),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2784 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4106 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,Z5401,Z1335,Z1335⟩,⟨Z2255,Z6726,Z2255,Z2255⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z590 68),(R Z4568 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5697,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2439,(R (R Z7015 u64 64) u128 128),Z2439,Z2439⟩,Z3257⟩,⟨⟨(R u4 Z973 4),(R (R Z4951 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1813 u103 103),Z5819,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2677,Z7304,Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3868,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R Z5198 u106 106),Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z6342,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2822 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5531,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2292 u106 106),Z6781,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u14 Z658 14),Z4622,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1588 96),(R Z5731 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u104 Z2485 104),(R (R Z7067 u64 64) u128 128),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3357⟩,⟨⟨(R u68 Z1012 68),(R (R Z4994 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5855,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2707,(R Z7392 u46 46),Z2707,Z2707⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1104 86),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1917 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4058 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),Z5292,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,(R (R Z6568 u64 64) u128 128),Z2196,Z2196⟩,(R u57 Z2914 57)⟩,⟨⟨Z493,Z4310,Z493,Z493⟩,⟨(R u96 Z1439 96),Z5565,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2346,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2346,Z2346⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z845 65),Z4726,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5771 u106 106),Z1659,Z1659⟩,⟨Z2602,Z7140,Z2602,Z2602⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3783,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1124 86),(R (R Z5030 u15 15) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 Z1966 104),Z6158,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2752 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4087 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1305,(R Z5366 u103 103),Z1305,Z1305⟩,⟨(R Z2238 u123 123),(R Z6694 u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z561 4),Z4498,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R Z5661 u103 103),Z1487,Z1487⟩,⟨Z2406,(R (R Z6958 u64 64) u128 128),Z2406,Z2406⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z938 u27 27),(R (R Z4938 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1760 u106 106),Z5794,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2661 u123 123),(R (R Z7187 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3835,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1158,(R (R Z5046 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u104 Z2072 104),Z6256,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7723 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4113 u15 15) u79 79),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1339,Z5405,Z1339,Z1339⟩,⟨Z2266,Z6740,Z2266,Z2266⟩,(R u57 Z2955 57)⟩,⟨⟨(R u14 Z607 14),(R Z4579 u106 106),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5716 u103 103) u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7035 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u4 Z982 4),(R (R Z4970 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u103 103),Z5824,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2684,(R (R Z7342 u64 64) u128 128),Z2684,Z2684⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3876,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R Z5225 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6358,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2843 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5538 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,Z3060⟩,⟨⟨(R u14 Z666 14),Z4646,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1633 96),(R Z5738 u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u104 Z2495 104),(R Z7078 u46 46),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3382⟩,⟨⟨Z1023,(R (R Z4998 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5864,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2714,(R (R Z7422 u64 64) u128 128),Z2714,Z2714⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6098 u64 64) u128 128),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2739 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4067 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z6638 u46 46),Z2212,Z2212⟩,(R u57 Z2920 57)⟩,⟨⟨(R u91 Z522 91),Z4402,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1455,Z5569,Z1455,Z1455⟩,⟨Z2382,Z6892,Z2382,Z2382⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z873,(R (R Z4925 u15 15) u79 79),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5775 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z7150,Z2609,Z2609⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1128 86),(R (R Z5034 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1988,(R (R Z6168 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u53 Z2756 53),(R Z7639 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4094 u15 15) u79 79),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1317,(R Z5379 u106 106),Z1317,Z1317⟩,⟨Z2242,Z6702,Z2242,Z2242⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z574 68),Z4512,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z5675,Z1498,Z1498⟩,⟨Z2413,Z6980,Z2413,Z2413⟩,Z3211⟩,⟨⟨(R u91 Z948 91),(R (R Z4943 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1764 u106 106),Z5798,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R (R Z7214 u64 64) u128 128),Z2666,Z2666⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,(R (R Z5050 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6298,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u53 Z2808 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4117 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),Z5410,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2275,(R (R Z6747 u64 64) u128 128),Z2275,Z2275⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4590,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1553,(R Z5721 u103 103),Z1553,Z1553⟩,⟨Z2461,Z7046,Z2461,Z2461⟩,Z3327⟩,⟨⟨(R u4 Z989 4),(R (R Z4974 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5836,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z7360,Z2698,Z2698⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3880,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),Z5256,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2138,(R (R Z6398 u64 64) u128 128),Z2138,Z2138⟩,⟨Z2859,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5542 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2320 u46 46),(R (R Z6828 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4678,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 Z1638 96),(R Z5748 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7093,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨(R u53 Z1043 53),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z5962,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2718,(R Z7449 u46 46),Z2718,Z2718⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1116 86),(R (R Z5022 u15 15) u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1949 u46 46),Z6110,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z7544,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4076 u15 15) u79 79),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u121 Z1279 121),(R Z5330 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R (R Z6652 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z541 u79 79),Z4418,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,Z5573,Z1469,Z1469⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6900 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u86 Z897 86),(R (R Z4929 u15 15) u79 79),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1712,(R Z5780 u106 106),Z1712,Z1712⟩,⟨Z2634,(R (R Z7166 u64 64) u128 128),Z2634,Z2634⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z5038 u15 15) u79 79),Z1134,Z1134⟩,⟨(R Z2000 u40 40),(R Z6218 u46 46),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2780 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4101 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,Z5388,Z1328,Z1328⟩,⟨Z2248,Z6716,Z2248,Z2248⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z583 68),(R Z4542 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,Z5689,Z1507,Z1507⟩,⟨(R Z2425 u15 15),Z6999,(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 Z958 91),(R (R Z4947 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1787,Z5804,Z1787,Z1787⟩,⟨Z2671,(R (R Z7291 u64 64) u128 128),Z2671,Z2671⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,(R (R Z5054 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u104 Z2082 104),Z6322,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u53 Z2818 53),(R (R Z7767 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5417,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2287,Z6774,Z2287,Z2287⟩,(R Z2998 u106 106)⟩,⟨⟨(R u14 Z653 14),Z4604,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1581 96),(R Z5725 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7063,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3351⟩,⟨⟨(R u68 Z1004 68),(R (R Z4978 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5843,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,(R Z7379 u46 46),Z2703,Z2703⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3884,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1221 86),(R Z5264 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2158 u46 46),Z6450,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z7847 u64 64) u128 128),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4278,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5549 u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2325,(R (R Z6847 u64 64) u128 128),Z2325,Z2325⟩,Z3094⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4690,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),(R Z5755 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7114 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z7461,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28390 ok28390)
