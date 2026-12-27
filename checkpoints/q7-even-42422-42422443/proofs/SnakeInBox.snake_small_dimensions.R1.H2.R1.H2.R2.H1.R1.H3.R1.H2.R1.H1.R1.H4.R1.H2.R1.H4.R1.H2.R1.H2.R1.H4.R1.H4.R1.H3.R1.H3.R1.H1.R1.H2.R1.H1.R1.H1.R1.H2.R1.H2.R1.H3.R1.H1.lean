import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 999907978860085268) (lf 90117)) (node (lf 127004935774371) (lf 125351037140997) (lf 127557308317776) (lf 127004935774371)) (node (lf 130306960629957) (lf 125356808634426) (lf 130306960629957) (lf 130306960629957)) (node (lf 909411) (lf 124809334931478) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 3391851) (lf 999903581216161818) (lf 1646761)) (node (lf 105015240155279) (lf 139646432804892) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 8855355991966666555450) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 1022425979412856888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 136347495137287) (lf 108862657576996) (lf 5570207763)) (node (lf 9224218816401005428890) (lf 1035953265466703900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 9298122896727891165262) (lf 136904298930377) (lf 136904298930377)) (node (lf 991351) (lf 999880490532110348) (lf 991351) (lf 991351))) (node (node (lf 33537319477269) (lf 15301640197) (lf 104465953177656) (lf 33537319477269)) (node (lf 118211393167559) (lf 1144050653250650156) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598382910851810972958756) (lf 9372081019704308629600) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3449251) (lf 999887087736193038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3490127) (lf 7969714098252183502870) (lf 1204363)) (node (lf 3825606697) (lf 1026938369496236039) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 13825114190) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859787) (lf 1022407286104293408) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 999890387479085088) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 15435874332) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623764) (lf 9150548933142830039098) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919587536) (lf 972881979761164350) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046451145187332) (lf 113258623778860) (lf 999900283486535718) (lf 10182981046451145187332)) (node (lf 17114325179) (lf 837765192095219756) (lf 17114325179) (lf 17114325179)) (node (lf 16913268957) (lf 1008923970718318676) (lf 16913268957) (lf 16913268957)) (node (lf 13872496543863466164280) (lf 87970325725196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966546583) (lf 16912539772) (lf 107764756545596) (lf 14966546583)) (node (lf 7047028807) (lf 7896044228741662457902) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1022401787203895308) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 114358739402766) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3227993) (lf 104463671476246) (lf 188423)) (node (lf 3959791659) (lf 1080989263955099748) (lf 3959791659) (lf 3959791659)) (node (lf 8781587041621250719886) (lf 17046683732) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 1022408385884373028) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745239183) (lf 3408255) (lf 104464342564896) (lf 11745239183)) (node (lf 3825524759) (lf 1008918473160097820) (lf 3825524759) (lf 3825524759)) (node (lf 135804250415303) (lf 8486430127586663841868) (lf 135804250415303) (lf 135804250415303)) (node (lf 13651122103079349665842) (lf 1044959922079203408) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214797333) (lf 139647037456428) (lf 118758396592166) (lf 2214797333)) (node (lf 12685025441) (lf 16912449580) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 1117024657037197396) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072827) (lf 999902480764993548) (lf 2072827) (lf 2072827))) (node (node (lf 1297054836503805968) (lf 1144016568389681159) (lf 990906279982137406) (lf 1297054836503805968)) (node (lf 15638143177) (lf 9371873826633658515502) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 1022398488803180558) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326241) (lf 990876590349172756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598033) (lf 3391845) (lf 6789149501329412243482) (lf 598033)) (node (lf 90673421238059478307651596) (lf 1144046255204073479) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461164236816) (lf 136354743648356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735087) (lf 1022431475763118118) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 1105948) (lf 999890387747520548) (lf 5436088337)) (node (lf 33539064487963) (lf 125351037141020) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777753) (lf 9371972922318135263308) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 1859806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 107763951239216) (lf 7969822190145161576596)) (node (lf 55531042086981) (lf 117653516222508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 9298194958719975735382) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548160517701820) (lf 14765096972) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013838499) (lf 963883579015348302) (lf 114362363281476) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 9150611976940543574062) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789388489) (lf 1022420479438716948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 7969822183543728963604) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 114359142055956) (lf 548875)) (node (lf 8486285992611741450374) (lf 126450682986503) (lf 127557845188696) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 138550948364346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 10067140630) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3285391) (lf 118757591285786) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1008901980485435420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855446076609906966672) (lf 8265069188806141919290) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 124809469427768) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 139646432673797) (lf 122060555976740) (lf 12013707411)) (node (lf 68723570860077) (lf 1144039658134208540) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570648) (lf 9298167932724164952142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986798679) (lf 990874390789013516) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797015) (lf 15436128358) (lf 114361557975096) (lf 10805797015)) (node (lf 127007486173379) (lf 113261375242286) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 9298276031209849946212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 91268994875406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3293521) (lf 999889287296352278) (lf 1597587)) (node (lf 11879653543) (lf 1117010364258517078) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945543) (lf 126457662455886) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 1022420480244023328) (lf 1663147) (lf 1663147))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 999895885037305888) (lf 80999653353768227677749252)) (node (lf 1080961229026295952) (lf 17046683676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 124809335308356) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10201768068) (lf 123151745122309) (lf 103365233573926) (lf 10201768068)) (node (lf 12819325103) (lf 1035923578652311596) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162959) (lf 1117010363385823316) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905775456441) (lf 90169349013516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966513807) (lf 17046757502) (lf 118759872987196) (lf 14966513807)) (node (lf 5973352521) (lf 9150422825756193669166) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 1022418279878557708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 14765113358) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3440987) (lf 999907978994302998) (lf 1237127)) (node (lf 12550791339) (lf 1144039658604183652) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 131955757547606) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 1130511269615927332) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3539327) (lf 108862389141536) (lf 13892706443)) (node (lf 11437512784544570687526) (lf 1144026463994478620) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 122609976631447) (lf 963882476215369804) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 120960775381080) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 837765192095219717) (lf 127554489745446) (lf 5972959257)) (node (lf 104466222612640) (lf 102260219002924) (lf 104466222612640) (lf 104466222612640)) (node (lf 193520556703776) (lf 1144050653250650196) (lf 193520556703776) (lf 193520556703776)) (node (lf 208915598835820) (lf 104463000387596) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1297089471455625232) (lf 112155823800325) (lf 8560262132181328658494) (lf 1297089471455625232)) (node (lf 630859) (lf 1144009971320127534) (lf 630859) (lf 630859)) (node (lf 108807456308923179341512744) (lf 1022413881966198798) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 7674566191972782178324) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253511) (lf 3359079) (lf 990888685379911706) (lf 1253511)) (node (lf 26941189316623) (lf 1144052852743716988) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 136354877866086) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 11140882470) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456911) (lf 113258757996572) (lf 8560081973902582349860) (lf 11879456911)) (node (lf 11584834534455804051482) (lf 138546787287068) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769429) (lf 963883575726997582) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131093) (lf 5534662810227242549260) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959644179) (lf 13690830853) (lf 999913478297354288) (lf 3959644179)) (node (lf 125907840311491) (lf 139646433132588) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 9372026971011221946454) (lf 843875) (lf 843875)) (node (lf 210015244697662) (lf 990873291411587086) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 8338730055520019054755) (lf 1117005965339246597) (lf 127556503011396) (lf 8338730055520019054755)) (node (lf 12249124497688531337228) (lf 9298194936729743179822) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803273) (lf 124809469132820) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178809) (lf 7674692292762348781588) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 14765162516) (lf 1138821)) (node (lf 1384489) (lf 136347495596037) (lf 15571075176) (lf 1384489)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 1022418280818081818) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3457393) (lf 127553684439066) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 1144009971319816220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 696403) (lf 9371873833230728282170) (lf 696403) (lf 696403)) (node (lf 13577312604388730732592) (lf 15235219512) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 95660598984709) (lf 127554355527716) (lf 14161207443)) (node (lf 16912982202) (lf 1144040757645852700) (lf 16912982202) (lf 16912982202)) (node (lf 23220338762) (lf 9150621001731984375886) (lf 23220338762) (lf 23220338762)) (node (lf 16712130791) (lf 6936669403027247153164) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764239) (lf 16107044871) (lf 14765457464) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 125356003328046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 9298276032309361573990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 8560117990604973473806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3490133) (lf 8560036930209727168534) (lf 172037)) (node (lf 12416524453) (lf 1026943869403299936) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 139651802185806) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 1022431475360464928) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 3391869) (lf 999900283083882528) (lf 79174300680324)) (node (lf 12550824099) (lf 963872580610506780) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 9298239979323086733370) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 958547) (lf 1022435875957178438) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 131948911886341) (lf 990896382766727206) (lf 14429659287)) (node (lf 12819341497) (lf 13825065004) (lf 12819341497) (lf 12819341497)) (node (lf 15101321423) (lf 1080987063388209236) (lf 15101321423) (lf 15101321423)) (node (lf 136905641107641) (lf 7674638245168773726220) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999887088542466190) (lf 963872583764852794) (lf 14899707964) (lf 999887088542466190)) (node (lf 14027399367) (lf 7896125293534955274286) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1022435872064864268) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 6789077440436839301140) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204807) (lf 3318163) (lf 14765178902) (lf 204807)) (node (lf 26941055131685) (lf 1135033558861054054) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 125359358771296) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 1044959919126413348) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 9060384773) (lf 118757993938976) (lf 1140973581)) (node (lf 8120639529) (lf 1026933971449659420) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 1144026463994544204) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 14496325720) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 95663149137925) (lf 101166881374256) (lf 12416393367)) (node (lf 4765294659) (lf 1144016568389681196) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 8855446079352376918102) (lf 123710025179345) (lf 123710025179345)) (node (lf 1711436585663037500) (lf 107761535320076) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1319057) (lf 1080976069681348684) (lf 1044957172092174398) (lf 1319057)) (node (lf 13758980291) (lf 9150548926545760272430) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 1022435872199081998) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359023) (lf 87970862596116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3506535) (lf 7305739400187512029210) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 102258474057756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 138554572243056) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 855780692867924016) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 123154362794012) (lf 8560118002699601379364) (lf 14026940557)) (node (lf 105016045559987) (lf 1080981565829988380) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048106303450790821912) (lf 1080977167783460942) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980582645) (lf 990869992742436876) (lf 16980582645) (lf 16980582645))) (node (node (lf 102264984453258) (lf 13825515598) (lf 1044956071641022512) (lf 102264984453258)) (node (lf 1026930679425286276) (lf 1144031961552699436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 8486529217773582450784) (lf 1892579) (lf 1892579)) (node (lf 1148555360443678910) (lf 6124994650483552600078) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 92370051022980) (lf 1144027563976278094) (lf 999917877820325958) (lf 92370051022980)) (node (lf 112713566560397) (lf 9298276001523035996206) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1022401787874983958) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309881) (lf 103364025614356) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 5903651740395191353366) (lf 1138823)) (node (lf 7046766631) (lf 138547525812308) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139599) (lf 131955086458956) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958115) (lf 1022435873004388378) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 3424627) (lf 6789149504627947126816) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 688156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1116994970223018042) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 12617277500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190509587) (lf 102258474057733) (lf 999895885439959078) (lf 46731190509587)) (node (lf 69823216705583) (lf 1135043453861691420) (lf 69823216705583) (lf 69823216705583)) (node (lf 190221015138330) (lf 9372026966613175435342) (lf 190221015138330) (lf 190221015138330)) (node (lf 16577781975) (lf 6936696424625011425292) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595727) (lf 16643981319) (lf 990896384243122236) (lf 14966595727)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 9372081032898448162936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 999906878945787918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3473751) (lf 999900282412793878) (lf 1220741)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 122609439662223) (lf 15435874388) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 1044959918857977888) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 3506557) (lf 999902482107170848) (lf 1171471)) (node (lf 3825623079) (lf 1144016568389681180) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748119) (lf 9372080998813587701818) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 16845946950) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 138546786959365) (lf 999906880556400678) (lf 1677910037)) (node (lf 12819308705) (lf 15301640236) (lf 12819308705) (lf 12819308705)) (node (lf 17114587351) (lf 1117018059967332436) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521802424) (lf 990893082486964236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 999903581216882830) (lf 1135009369000722437) (lf 999906882167013438) (lf 999903581216882830)) (node (lf 14564270277) (lf 8486430111093989425198) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1044959917515800588) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178785) (lf 82473304375316) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204805) (lf 3473761) (lf 7674566195271317061658) (lf 204805)) (node (lf 26941055082509) (lf 1135039056419192944) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 138553498501216) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735143) (lf 1022413883576811558) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 95666571690012) (lf 14899478560) (lf 2214731789)) (node (lf 16711622809) (lf 1135020364117164060) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 127558584336488) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 990896383437815856) (lf 14563877013)) (node (lf 14161600707) (lf 1144026463994478636) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 9150611998930776129622) (lf 123709890961569) (lf 123709890961569)) (node (lf 139104127525053) (lf 999913475881435148) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813457) (lf 1144026464598868044) (lf 999907982081310788) (lf 15100813457)) (node (lf 927853687049044106) (lf 8486511175887282241582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789404841) (lf 16845488142) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178801) (lf 990883187419037716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3260777) (lf 7674692296060883664922) (lf 1384593)) (node (lf 97318524510375) (lf 117653515894812) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 139654889193596) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762097385646) (lf 1044959919931719728) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 126452897726492) (lf 999903581887250468) (lf 1204243)) (node (lf 105015911211163) (lf 1035951066443415580) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 8412679181188222074958) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 14362386518) (lf 127555160834096) (lf 15944730714125)) (node (lf 56630687948871) (lf 1144037459110920236) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 9298194964217533874272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 990876589946519566) (lf 3162371) (lf 3162371))) (node (node (lf 125355601207428) (lf 117653516222471) (lf 127556637229126) (lf 125355601207428)) (node (lf 114912724033677) (lf 113262180548666) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 1022418280549646358) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 999903580813508628) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 108861583835156) (lf 90119)) (node (lf 127005338443943) (lf 125353251864660) (lf 1044956074325377112) (lf 127005338443943)) (node (lf 121509793800333) (lf 126456320278586) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 124809469149206) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 3457387) (lf 104463939911706) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 11677319196) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966728) (lf 9371864826031473524794) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722499121) (lf 1022431476971077688) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812127763) (lf 136348502523932) (lf 999913477492047908) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1080989262411497500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930329) (lf 9371909873022863589454) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800679) (lf 81373255860236) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477261) (lf 15301910628) (lf 999906881764360248) (lf 33537319477261)) (node (lf 127007486189767) (lf 1144052852273938476) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 9150621013826612281444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3482023) (lf 87970459942926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3178833) (lf 990879889018322966) (lf 1335435)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 12322920480632667160590) (lf 117661569302606) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859755) (lf 1022408385615937568) (lf 1859755) (lf 1859755))) (node (node (lf 24740957888523) (lf 3408249) (lf 91270202834976) (lf 24740957888523)) (node (lf 16174686383) (lf 16107044892) (lf 16174686383) (lf 16174686383)) (node (lf 102762974708232082422267924) (lf 9298122885732774887482) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587504) (lf 1044959920871243838) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 83572884127876) (lf 5637505029) (lf 8560118003799113007142) (lf 83572884127876)) (node (lf 1564847) (lf 918829986595848236) (lf 1564847) (lf 1564847)) (node (lf 138553499295948) (lf 1026938369496236116) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466033208) (lf 6936714439023520940044) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819062927) (lf 17046683653) (lf 990906279847919676) (lf 12819062927)) (node (lf 5436416069) (lf 8264979110216524578862) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022405085738827788) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 999917874062229518) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3277145) (lf 999906879482658838) (lf 319495)) (node (lf 3959808043) (lf 1117018060839911524) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 123159664394326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 1022413883442593828) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892722831) (lf 3441023) (lf 999906880153747488) (lf 13892722831)) (node (lf 4228276247) (lf 1026932871938015260) (lf 4228276247) (lf 4228276247)) (node (lf 119311441649815) (lf 8855365009061525962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 13959454800) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 11677319173) (lf 122060555993126) (lf 3825410069)) (node (lf 12416589985) (lf 17046683692) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 1135039055815114836) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089211) (lf 103363488743436) (lf 2089211) (lf 2089211))) (node (node (lf 10625756950164750401552) (lf 1144016568994218042) (lf 114361960628286) (lf 10625756950164750401552)) (node (lf 8560262142083443769540) (lf 963865983540953134) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 1022399588314824718) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195173) (lf 84672327663636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 990883187821690906) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1135043453861691397) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858317001) (lf 138553766936676) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449731119) (lf 1022435873809694758) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 102263641554972) (lf 91270471270436) (lf 5436219409)) (node (lf 34638576115739) (lf 126450682986524) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348821) (lf 9372026965513663807564) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 2056414) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 12483338298) (lf 999907980739133488) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 126450682986540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976446263456) (lf 9371981935014948159574) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9335178535360133824700) (lf 1044957168736731148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476983971) (lf 1008919575289135182) (lf 122060556238916) (lf 11476983971)) (node (lf 12248998395249496195084) (lf 9371972905825460846638) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789388457) (lf 1022425976996937748) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 990893083023835156) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 999917874464882708) (lf 286739)) (node (lf 1035920284480454790) (lf 131948912214021) (lf 127558248792168) (lf 1035920284480454790)) (node (lf 8117504253868195217548) (lf 139650460008506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 15234940950) (lf 614443) (lf 614443))) (node (node (lf 5033271307) (lf 3375473) (lf 122060555894810) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 1035923578652311580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906933904) (lf 8855364999165921312826) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111225344864161882050265136) (lf 138003608961080) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 139646903238684) (lf 14765293604) (lf 14161191059)) (node (lf 68723570860061) (lf 1080990361923141660) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117012018962432152) (lf 9371954909019137376334) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 974951) (lf 999881590043754508) (lf 974951) (lf 974951))) (node (node (lf 10805797007) (lf 15436144742) (lf 999917876880801848) (lf 10805797007)) (node (lf 127008023044291) (lf 11677630510) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229092) (lf 9372063007504822370404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 7674638246268285353998) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3342673) (lf 90170020102166) (lf 1597603)) (node (lf 12416524455) (lf 1117010363385823239) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 131955220676686) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 1022421579755667488) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 96767761055776) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 9298167921729048674362) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 15235317828) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 123154362794028) (lf 7231979452087373643814) (lf 1237015)) (node (lf 140200551866543) (lf 1144009971319816236) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862871) (lf 1135024762163740756) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775325369) (lf 7010510422517748121612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966841495) (lf 918836587491065914) (lf 122060556173372) (lf 14966841495)) (node (lf 7047094345) (lf 9297996778346138517550) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1130511268005314572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 14899331086) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3473755) (lf 114359276273686) (lf 1368199)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 136353804124246) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 1022425978070679588) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892968591) (lf 9060057093) (lf 990906277968871456) (lf 13892968591)) (node (lf 11437512784544570687510) (lf 113255335444508) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 118211661586583) (lf 1026932871938080844) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 124809335472216) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 837765197262700590) (lf 990893084902883376) (lf 5973155865)) (node (lf 104466222547104) (lf 963872580610506796) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212121) (lf 1144052852273938516) (lf 123710025212121) (lf 123710025212121)) (node (lf 1711436585663037500) (lf 7674728317161321299980) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10625756950164750401552) (lf 112159112200268) (lf 118760007204926) (lf 10625756950164750401552)) (node (lf 647243) (lf 8265105211006091182126) (lf 647243) (lf 647243)) (node (lf 108807751456828358694338600) (lf 1022418280012775438) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440941) (lf 7969714097152671875092) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3408231) (lf 999895884634652698) (lf 1384583)) (node (lf 34637904994319) (lf 1144052852273938439) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 138553901154406) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194287) (lf 15235072038) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940559) (lf 5637373957) (lf 96768029491236) (lf 14026940559)) (node (lf 11584834534455803985946) (lf 139646433132572) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769417) (lf 1008919572671791182) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 5903597691702104670220) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644171) (lf 13691297868) (lf 114361021104176) (lf 3959644171)) (node (lf 125907840344261) (lf 1008923970718318636) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 9298276023513268551766) (lf 811075) (lf 811075)) (node (lf 210015244632126) (lf 999880490666328078) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1351717) (lf 1117005966212005966) (lf 8560226107782356140102) (lf 1351717)) (node (lf 121510062301387) (lf 9371981913024715604014) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803241) (lf 1044959918052671508) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211577) (lf 7969840197942238478356) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1044957169273602068) (lf 1204357)) (node (lf 2751782949) (lf 136348368306260) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 1022420479841370138) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 3482023) (lf 999889287967440928) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 12482723868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 963872580610719802) (lf 712787) (lf 712787)) (node (lf 132507192074449) (lf 16845832248) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 360453) (lf 6789194543922755797030) (lf 12013756563)) (node (lf 1564735) (lf 1117024657037197340) (lf 1564735) (lf 1564735)) (node (lf 23220338714) (lf 9298194954321929224270) (lf 23220338714) (lf 23220338714)) (node (lf 16712130775) (lf 990876589812301836) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112087) (lf 16107233392) (lf 1044957171689521208) (lf 12819112087)) (node (lf 8486466154191170060422) (lf 126455514972206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 9372063008604333998182) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 101164599672846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3359063) (lf 91269531746326) (lf 303109)) (node (lf 15637749925) (lf 1117015860944044039) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 14362001492) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194637) (lf 1022435873407041568) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 3416479) (lf 101165807632416) (lf 918813498284261508)) (node (lf 12550824083) (lf 1008908577555300380) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 9372026955618059157562) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958515) (lf 124809469542470) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 131950321729580) (lf 999903582021468198) (lf 14429642899)) (node (lf 12819341489) (lf 688172) (lf 12819341489) (lf 12819341489)) (node (lf 17114603743) (lf 1144037459110920276) (lf 17114603743) (lf 17114603743)) (node (lf 136904835801273) (lf 990888684440387596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581619568790) (lf 1026922978548154426) (lf 127555966140476) (lf 999903581619568790)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 120955675107340) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375389) (lf 7010438369321756573716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335879) (lf 3375457) (lf 14899396630) (lf 335879)) (node (lf 24741897609229) (lf 1144040758115811430) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 126458870415456) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 11006664740) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 136348368306183) (lf 122060555943968) (lf 2214731791)) (node (lf 8120639513) (lf 1035941170838618140) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 8486466156383682871372) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 15235481688) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 963865986829303854) (lf 990895283926171696) (lf 14563877015)) (node (lf 13356277955) (lf 963882476215304236) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 9298167937122211463254) (lf 123710025179297) (lf 123710025179297)) (node (lf 1711436585663037500) (lf 999907978323214348) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813457) (lf 1117004866700378188) (lf 14899724350) (lf 15100813457)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 124809334865934) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408175) (lf 7231862348601457147924) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3539303) (lf 990893083426488346) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 112155286667292) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178595473) (lf 139654083887216) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 1022431476434206768) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 125351036682245) (lf 990895283120865316) (lf 11879587985)) (node (lf 105016045559963) (lf 1117010363385823260) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 1117005965339295822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 78074720927756) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 13825531982) (lf 14765391920) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 1035951066443415596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 8855464099248444571744) (lf 1859779) (lf 1859779)) (node (lf 1148555360443547838) (lf 7305586271203111387150) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026913085091496068) (lf 1144027564110495822) (lf 118760544075846) (lf 1026913085091496068)) (node (lf 121509793849485) (lf 9372062977818008420398) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 1022405086409916438) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 7231979442191768993812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 6789095455934860443670) (lf 1204359)) (node (lf 3288670245) (lf 139646903238740) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 136353133035596) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 124809469181978) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 3473779) (lf 7010510433512864399392) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 14362001436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1144016568389894202) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 15235252284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 112155286667269) (lf 8560081975002093977638) (lf 46731190542357)) (node (lf 8523341871) (lf 1144050653250650140) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 9298276019115222040654) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 7674566187574735667212) (lf 2039929) (lf 2039929))) (node (node (lf 14966841505) (lf 16644104312) (lf 999903583497863228) (lf 14966841505)) (node (lf 4899528773) (lf 139649654702126) (lf 4899528773) (lf 4899528773)) (node (lf 108202919607636519910162470) (lf 1022395190134030348) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162383) (lf 107761669537806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3490135) (lf 990895282181341206) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1080989262411497477) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532684431) (lf 16107044948) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693613) (lf 10738229280) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 103364830920736) (lf 9961448974183116652550)) (node (lf 3825623063) (lf 927853678659469340) (lf 3825623063) (lf 3825623063)) (node (lf 122610110881991) (lf 927853679062138956) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 1022435876628267088) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 138547391594540) (lf 7969885243834116915238) (lf 2214797335)) (node (lf 12819243169) (lf 15435874348) (lf 12819243169) (lf 12819243169)) (node (lf 17114587343) (lf 1144039658134208596) (lf 17114587343) (lf 17114587343)) (node (lf 9187586568371679461560) (lf 999900281741705228) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 1135009369605242938) (lf 7969885257028256448574) (lf 1318945)) (node (lf 15638012101) (lf 8855364992568851546158) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 9396051980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 5903651739295679725588) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335877) (lf 3490145) (lf 990879889286758426) (lf 335877)) (node (lf 33538393350157) (lf 1135039056553410672) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553310987325458780586000) (lf 139653010145376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 1022418281623388198) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 229381) (lf 127554087092256) (lf 3288473613)) (node (lf 136351858360472) (lf 1144027563506122780) (lf 136351858360472) (lf 136351858360472)) (node (lf 9076770979996205891734) (lf 8412724216084984234060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 1802339) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 999903582692556848) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 1080977167783411756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 9371972927815693402198) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703836) (lf 114358605185036) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2617548835) (lf 113255335444485) (lf 108864805060676) (lf 2617548835)) (node (lf 1679437) (lf 8855446057362144362542) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1022401787740766228) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244337) (lf 91269397528596) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646737) (lf 3309929) (lf 990895282449776666) (lf 1646737)) (node (lf 97318524510351) (lf 123151745122332) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 7600977394952135344186) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 15235153968) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 131948911755269) (lf 104464611000356) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 1080987063388209180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509721) (lf 8486466157483194499150) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 6936642381429482881036) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025429) (lf 15033171973) (lf 990895284463042616) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 1080989262411497516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162274341) (lf 9298240000213807661152) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195139) (lf 6493974567954688507918) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 123154228576340) (lf 999917878491414608) (lf 1368103)) (node (lf 130306960662733) (lf 12482936890) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 1022425977131155478) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 104463537258516) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 990906277163565076) (lf 155655)) (node (lf 127005338427555) (lf 125351037140999) (lf 14765719640) (lf 127005338427555)) (node (lf 130305886822541) (lf 131953878499386) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 138003608682518) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 3506539) (lf 990906277566218266) (lf 1138699)) (node (lf 105015105904807) (lf 95663149137948) (lf 105015105904807) (lf 105015105904807)) (node (lf 8265082710607389065360) (lf 927843783457488954) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 1022435875017654328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 138546786828293) (lf 114360215797796) (lf 10134659219)) (node (lf 1548349) (lf 1117018059967332380) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 8412724217184495861838) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800663) (lf 5682272791614206427148) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 15301640199) (lf 999907981276004408) (lf 33537050976269)) (node (lf 127008023060679) (lf 102266258800686) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132933) (lf 9371981942711529554020) (lf 130307766132933) (lf 130307766132933)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3244369) (lf 999887088273063958) (lf 1597579)) (node (lf 7046897705) (lf 1080981567373705302) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945547) (lf 123159127523406) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 1022413883174158368) (lf 2056395) (lf 2056395))) (node (node (lf 24740957921293) (lf 3424633) (lf 7674638256163890004000) (lf 24740957921293)) (node (lf 16174686377) (lf 16643981340) (lf 16174686377) (lf 16174686377)) (node (lf 12544308434414017740820) (lf 9371909862027747311674) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8892402629997261095088) (lf 15235268670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83572884127876) (lf 8926167084) (lf 101166210285606) (lf 83572884127876)) (node (lf 17114325167) (lf 95663149137964) (lf 17114325167) (lf 17114325167)) (node (lf 16913244364) (lf 1035945568885194836) (lf 16913244364) (lf 16913244364)) (node (lf 113643491687329514818043960) (lf 7231862344203410636812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14966546575) (lf 17046741118) (lf 999913479102660668) (lf 14966546575)) (node (lf 5973286981) (lf 8412553062806469427246) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 1022407284762116108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 118756785979406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3359067) (lf 7969885235038023893014) (lf 581639)) (node (lf 3959775243) (lf 1117018059967332359) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125265038) (lf 125358687682646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 1022418281489170468) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198713999) (lf 3473791) (lf 107762877497376) (lf 113811198713999)) (node (lf 3422871575) (lf 1080976068271767580) (lf 3422871575) (lf 3422871575)) (node (lf 135804250415255) (lf 9150512914241415659596) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 15235416144) (lf 2056437) (lf 2056437))) (node (node (lf 5972893717) (lf 11678031918) (lf 14765309990) (lf 5972893717)) (node (lf 855787295642878112) (lf 918836583665713196) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1585320401054597152) (lf 1144046255204073556) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2056379) (lf 990896381021896716) (lf 2056379) (lf 2056379))) (node (node (lf 1297089471455658008) (lf 927853678659469317) (lf 990910678028714046) (lf 1297089471455658008)) (node (lf 1663051) (lf 1080959575597416494) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1022405085873045518) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 6789122476433113088020) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3457381) (lf 91269800181786) (lf 1106053)) (node (lf 1433647) (lf 1144050653720461432) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 139653278580836) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 138003608813606) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 112159246352412) (lf 6789194542823244169252) (lf 9731956877)) (node (lf 34638576050203) (lf 131948912214044) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 9372062994310682837068) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389599349) (lf 15571116136) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437539397643) (lf 12482723847) (lf 108863462883376) (lf 32437539397643)) (node (lf 97926681079912863791333380) (lf 131948912214060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 9150666042126304673878) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 210015244697710) (lf 14899314700) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013854883) (lf 1026933971449659397) (lf 14765555780) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 8855473078959908634670) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835899593) (lf 1022431474555158548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473719) (lf 999900282278576148) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 118757188632596) (lf 548883)) (node (lf 1035923583082487942) (lf 131950321729620) (lf 1818844) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 113263388508236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355938164704931299370) (lf 16845553686) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1812062219) (lf 3408241) (lf 14765211674) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1116988373152940060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 9150512904345811009594) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 1044959920468590648) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 139646432673799) (lf 1044957170347343908) (lf 10403111059)) (node (lf 68723570745373) (lf 1117019159478976540) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150593986187843141784) (lf 9150611994532729618510) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 974935) (lf 82472767504396) (lf 974935) (lf 974935))) (node (node (lf 12819112091) (lf 16107044869) (lf 118759604551736) (lf 12819112091)) (node (lf 127008023109831) (lf 117659421818926) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 9372081021903331885156) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 990888684574605326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144031962022789206) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 136353267253326) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1022424878290599968) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 7969822190140798730272) (lf 81000834017446539126980612)) (node (lf 483379) (lf 927843783054671900) (lf 483379) (lf 483379)) (node (lf 12618104419557713788998) (lf 9371954898024021098554) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974965) (lf 16845930564) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 125351036813317) (lf 7305766428382346068006) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 12482723884) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 1144031961552699476) (lf 15101321431) (lf 15101321431)) (node (lf 136905641238745) (lf 990883186882166796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14966841487) (lf 927843786745823290) (lf 14765490236) (lf 14966841487)) (node (lf 7047159881) (lf 9371783754641110941742) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 1022425976460066828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 127552879132686) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3490139) (lf 118757322850326) (lf 1630343)) (node (lf 12550758539) (lf 1080990363466727526) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 138552827412566) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 1022431475628900388) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 1105925) (lf 999913477223612448) (lf 7600842263877932630150)) (node (lf 11437512784544167936022) (lf 963883575726948380) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 135804653068487) (lf 1080976068271833164) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 124809469689944) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 918829990421299246) (lf 999900284157624368) (lf 10268893333)) (node (lf 104465954111648) (lf 1008908577555300396) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212113) (lf 8412724221582542372950) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598835772) (lf 999906878811570188) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1319065) (lf 963882479369502796) (lf 122060556189758) (lf 1319065)) (node (lf 614467) (lf 8486466139891008454702) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 1022425976594284558) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457325) (lf 990879888884105236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3424615) (lf 96767358402586) (lf 1646727)) (node (lf 34637770743823) (lf 95660598984732) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595529) (lf 139653412798566) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 16845684774) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 9060384796) (lf 990893084097576996) (lf 10805715085)) (node (lf 11584825526706189451290) (lf 1008923970718318620) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769369) (lf 1026933971449708622) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566549) (lf 6493893502061884063756) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 13691314252) (lf 118759067680816) (lf 12550627475)) (node (lf 918844288368394372) (lf 1117010363385823276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 9372062999808240975958) (lf 811043) (lf 811043)) (node (lf 1720444884563640382) (lf 81373390077966) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10773096719422698307588) (lf 1117005965339246599) (lf 114362497499206) (lf 10773096719422698307588)) (node (lf 114912724082829) (lf 9298239972726016966702) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 15234924564) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227961) (lf 990895282047123476) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 14899380244) (lf 1335429)) (node (lf 3288670247) (lf 136347495596039) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 1022425977399590938) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3359091) (lf 90170691190816) (lf 13624254603)) (node (lf 1450033) (lf 13690830876) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 1008908577555513402) (lf 680003) (lf 680003)) (node (lf 132507192074417) (lf 1022421581634715708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 1089580) (lf 7010555472807673069606) (lf 14161240211)) (node (lf 4228341807) (lf 1135039055815114780) (lf 4228341807) (lf 4228341807)) (node (lf 23220273178) (lf 9371981930616901648462) (lf 23220273178) (lf 23220273178)) (node (lf 17114783975) (lf 84671790792716) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966595735) (lf 16643981317) (lf 14899675192) (lf 14966595735)) (node (lf 8486466157489772093574) (lf 131953073193006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 9372081023002843512934) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 990896381156114446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3408215) (lf 999895884366217238) (lf 565253)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 113813078204559) (lf 15033172052) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 124809335013408) (lf 7584194605) (lf 7584194605))) (node (node (lf 112159649513604) (lf 3441021) (lf 7674692299359418548256) (lf 112159649513604)) (node (lf 102266595197074) (lf 1080966172666970140) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610110882003) (lf 9298276008120105762874) (lf 122610110882003) (lf 122610110882003)) (node (lf 974947) (lf 1044959921408114758) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 136347495268357) (lf 8560145025396877279270) (lf 963853893275631750)) (node (lf 12819341473) (lf 14362001452) (lf 12819341473) (lf 12819341473)) (node (lf 140202699579599) (lf 1035953265466703956) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531563521933528) (lf 999895883695128588) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999903581619568782) (lf 1035930177802911802) (lf 7969876249829001691198) (lf 999903581619568782)) (node (lf 15638012103) (lf 927837186387722286) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 122055186735116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440925) (lf 7969669061156398088212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598023) (lf 3408225) (lf 127553416003606) (lf 598023)) (node (lf 33538124898317) (lf 1144040758250029158) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192781) (lf 131956428636256) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 15235055652) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 2953019397) (lf 14765260832) (lf 3288473615)) (node (lf 1405189058262794264) (lf 1080977167783411740) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798002144061571270) (lf 9150548943038434689100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 16846094424) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 1008901983103090734) (lf 999902483180912688) (lf 10805780629)) (node (lf 14161584323) (lf 1080976068271767596) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 9371954913417183887446) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664527069) (lf 108861046964236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1843361) (lf 1135019265209892940) (lf 127556100358206) (lf 1843361)) (node (lf 13893198019) (lf 9371909855430677545006) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 1044959917650018318) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 6494001592850987663380) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646725) (lf 3178857) (lf 999900282681229338) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 113254932512796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 138555109113976) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718383) (lf 124809335144496) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 125351036682247) (lf 103365099356196) (lf 14027071633)) (node (lf 103916399648923) (lf 1135024762163740700) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297449857048) (lf 1144027563506171982) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549861) (lf 5682263784414951669772) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 688133) (lf 1044957171152650288) (lf 18143888236557)) (node (lf 1026932878649892996) (lf 1080987063388209196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 9371972933313251541088) (lf 1859747) (lf 1859747)) (node (lf 1148555359906676926) (lf 82472901722126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026913085091496068) (lf 117653516222469) (lf 14765572166) (lf 1026913085091496068)) (node (lf 121510062301381) (lf 9372080992216517935150) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 1022407285433204758) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391803) (lf 7969849205141493235732) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 84672461881366) (lf 1335431)) (node (lf 3825541157) (lf 1008923970718318599) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 138552156323916) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 1044959918455324698) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3506547) (lf 7969741125347505913888) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 15033171996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486623812) (lf 8265105217603160948794) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057660081) (lf 16845865020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 112159112134700) (lf 96768163708966) (lf 10182728842672787832836)) (node (lf 12819325103) (lf 1144052852273938460) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 9372062995410194464846) (lf 138553499295948) (lf 138553499295948)) (node (lf 66527500640313) (lf 990879888347234316) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403111055) (lf 16912449541) (lf 104466221613116) (lf 10403111055)) (node (lf 5436416071) (lf 7527109347266800336942) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1022398488668962828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 990900779202691086) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3178841) (lf 103364159832086) (lf 1613957)) (node (lf 1400875) (lf 1080989263820882020) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 16643981396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 15235022880) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 3359103) (lf 990896382364074016) (lf 9961593089371192508422)) (node (lf 4228325415) (lf 112155823800348) (lf 4228325415) (lf 4228325415)) (node (lf 135804653084887) (lf 7896134317226884448332) (lf 135804653084887) (lf 135804653084887)) (node (lf 811059) (lf 124809335406672) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 139646432804869) (lf 999907980068044838) (lf 3825410071)) (node (lf 12685090993) (lf 16107044908) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621446862) (lf 1080990361923141716) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1121531562716496056) (lf 101164465455116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528777241) (lf 1144016568389681157) (lf 999907981678657598) (lf 53328528777241)) (node (lf 14564335817) (lf 9150512897748741242926) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243881) (lf 15234859020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244321) (lf 6936669407425293664276) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598021) (lf 3514795) (lf 87971265249306) (lf 598021)) (node (lf 33538124849165) (lf 1144046255204073477) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901283135817486237712) (lf 126459138850916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 1022424878693253158) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1089564) (lf 6789149506826970382372) (lf 5435957261)) (node (lf 34638710399019) (lf 117653516222492) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061472918) (lf 9298167931624653324364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 1859804) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 1144009971790233646) (lf 104465416306736) (lf 14563942553)) (node (lf 1613893) (lf 1135020364117164076) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 8855473100950141190230) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703804) (lf 118756651761676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11208532131) (lf 113258623828046) (lf 990906280384790596) (lf 11208532131)) (node (lf 42336231399437) (lf 9298167915131978907694) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1022405086275698708) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260721) (lf 990888684977258516) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384601) (lf 3342697) (lf 103364428267546) (lf 1384601)) (node (lf 105015240155303) (lf 131948911886364) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178579089) (lf 7896125300132025040954) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 16845766704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 131948911755271) (lf 107763145932836) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 1135030259721961500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 8855401038958056620110) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025421) (lf 15033475168) (lf 103366441533496) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 1117019159478976556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 9372026976508780085344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 7674566188674247294990) (lf 3260675) (lf 3260675))) (node (node (lf 6912598055) (lf 123151745449991) (lf 14765654096) (lf 6912598055)) (node (lf 121510062301325) (lf 117660227125306) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 1022431474689376278) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 999906879348441108) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 999913476418306068) (lf 155659)) (node (lf 783718705347707014) (lf 126452763508820) (lf 14899937368) (lf 783718705347707014)) (node (lf 130306960629901) (lf 136351925076026) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 1044959918186889238) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3539307) (lf 114359544709146) (lf 1006739467)) (node (lf 96218744414351) (lf 963865983540641820) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855378520966094717072) (lf 7896134307331279798330) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 124809335210040) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 138547525812252) (lf 118758262374436) (lf 10403094675)) (node (lf 33539064438813) (lf 1135032458745249820) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008925627905540248) (lf 8855446074954330406990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040503) (lf 5903633720499123699724) (lf 1040503) (lf 1040503))) (node (node (lf 10478020865789331144716) (lf 15435874309) (lf 999913478834225208) (lf 10478020865789331144716)) (node (lf 118211393151171) (lf 112161863598126) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644037) (lf 9372026978707803340900) (lf 134705812644037) (lf 134705812644037)) (node (lf 3383707) (lf 990883187016384526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3260753) (lf 87970996813846) (lf 1335443)) (node (lf 11342766245) (lf 1117010363385823237) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 125358150811726) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 1022418281220735008) (lf 2056363) (lf 2056363))) (node (node (lf 42334217805837) (lf 3449251) (lf 990888685782564896) (lf 42334217805837)) (node (lf 16174686353) (lf 16912449564) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486509076) (lf 8486511182484352008250) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1085498367919390896) (lf 1022425980218163268) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10000416900) (lf 5637505031) (lf 990895283255083046) (lf 10000416900)) (node (lf 2089151) (lf 963865983540641836) (lf 2089151) (lf 2089151)) (node (lf 138553499295948) (lf 1080981565829988436) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456473) (lf 999889286625263628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966841499) (lf 17046683655) (lf 114361826410556) (lf 14966841499)) (node (lf 7047028805) (lf 8855274920576303972398) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 1022408384273760268) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 122060555796494) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3391835) (lf 990900779739562006) (lf 1171591)) (node (lf 11745452195) (lf 1135032459349426276) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092016033906830) (lf 126458199326806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 1022421580024102948) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745222795) (lf 3506559) (lf 7674737335355692335136) (lf 11745222795)) (node (lf 4228177943) (lf 1117004865827602460) (lf 4228177943) (lf 4228177943)) (node (lf 122609976631495) (lf 9371873843126332932172) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 16846028880) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 11678048302) (lf 14899527718) (lf 3825475609)) (node (lf 104466222612656) (lf 927843783054671916) (lf 104466222612656) (lf 104466222612656)) (node (lf 193520556769312) (lf 1135043453861691476) (lf 193520556769312) (lf 193520556769312)) (node (lf 2072701) (lf 999903580276637708) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455658000) (lf 927853682350473292) (lf 999917877283455038) (lf 1297089471455658000)) (node (lf 5302231115) (lf 1135002771931168814) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1022408384407977998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375405) (lf 6936696429023057936404) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3506533) (lf 6789194537325686030362) (lf 1187975)) (node (lf 34637904994343) (lf 1144052852273938437) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 131956831289446) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1044959919260631078) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715087) (lf 113254932381701) (lf 990888686051000356) (lf 10805715087)) (node (lf 11584834534455804051498) (lf 136347495596060) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769431) (lf 9372081008709192351820) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131109) (lf 16846225512) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959660571) (lf 12483354682) (lf 990906279042613296) (lf 3959660571)) (node (lf 112713432342723) (lf 136347495596076) (lf 112713432342723) (lf 112713432342723)) (node (lf 827491) (lf 9298239994716249522262) (lf 827491) (lf 827491)) (node (lf 1720444884563640382) (lf 127552744914956) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013887651) (lf 1080977167783411717) (lf 14899773508) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 9150620984139798331438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 1022435872601735188) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 101165002326036) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 122060555845652) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 131950455947348) (lf 15571058792) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 13690896460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 1022405086678351898) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3441009) (lf 14899429402) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1135002771930857500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 9298086856935755857978) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488242360368) (lf 12348842040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 139647037456412) (lf 14899511332) (lf 12013723795)) (node (lf 16980091067) (lf 1135033558256893980) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454455960) (lf 9371972923417646891086) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114800375) (lf 5903651734897633214476) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966595739) (lf 16107217008) (lf 122060556140600) (lf 14966595739)) (node (lf 7896134315035445444742) (lf 123156980039726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 9372026979807314968678) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 96766553096206) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3424597) (lf 990883187553255446) (lf 106501)) (node (lf 11879653541) (lf 1144031962157006934) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 138552290541646) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194661) (lf 1022425977802244128) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 990893083829141536) (lf 81000834017453136398098436)) (node (lf 417827) (lf 102260219002908) (lf 417827) (lf 417827)) (node (lf 12618104419557713788950) (lf 9371972912422530613306) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958563) (lf 1022431477910601798) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 125353251864620) (lf 7969849215037097885734) (lf 118207768879251)) (node (lf 17114325167) (lf 13690830892) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 1035951066443415636) (lf 140202833862863) (lf 140202833862863)) (node (lf 136905641238713) (lf 7231916387398939181068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 855771900466610318) (lf 102263507550266) (lf 1044957171957956668) (lf 855771900466610318)) (node (lf 13490512069) (lf 7600977388355065577518) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1022431474018287628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3539291) (lf 122060555862038) (lf 139271)) (node (lf 837765199679471754) (lf 1117019160351539302) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434569) (lf 139652339056726) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 124809335046180) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 113258757996549) (lf 114359947362336) (lf 1187857)) (node (lf 1515577) (lf 1008919572671741980) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1117004865827668044) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1044959922616074328) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 927837185984806917) (lf 8560118009296671146032) (lf 10805780631)) (node (lf 103366442483872) (lf 1080966172666970156) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212065) (lf 8486511197877514797142) (lf 123710025212065) (lf 123710025212065)) (node (lf 208915598770236) (lf 8560172032700990390284) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15100813465) (lf 1035940073407561804) (lf 14765506622) (lf 15100813465)) (node (lf 13893214411) (lf 8855401021365870575662) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 1022431474152505358) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506477) (lf 999887088138846228) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7231952423892539605018) (lf 1187973)) (node (lf 34637770711055) (lf 360476) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353743) (lf 136355548954736) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 1022418282294476848) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 117656804573212) (lf 999900283352317988) (lf 11879456909)) (node (lf 11584834533905444192282) (lf 1026938369496236060) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103971162662587912732344344) (lf 1035941170838667342) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 7674485122781442850828) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 13825064965) (lf 122060556075056) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 1135024762163740716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 9372081014206750490710) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678942) (lf 6051207674188580175886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773348921001831055364) (lf 1135020364721520718) (lf 990910678565584966) (lf 10773348921001831055364)) (node (lf 121509793849541) (lf 9372026949020989390894) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063144) (lf 16845537300) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 999902481301864468) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 127553281785876) (lf 1597573)) (node (lf 3825541159) (lf 138547391594580) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 126457528238156) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941675) (lf 1022431474957811738) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 3391859) (lf 6494001599448057430048) (lf 10403045515)) (node (lf 62125695688749) (lf 13825064988) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 1080966172667183162) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 124809335242812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 1105964) (lf 990888686185218086) (lf 7748434236364146507923)) (node (lf 8523341883) (lf 1144046255204073500) (lf 8523341883) (lf 8523341883)) (node (lf 190221015138330) (lf 9298239990318203011150) (lf 190221015138330) (lf 190221015138330)) (node (lf 17114783959) (lf 6493974566855176880140) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819112079) (lf 16644087928) (lf 7969849227131725791292) (lf 12819112079)) (node (lf 8486466157489704943750) (lf 136351119769646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 9372081028500401651824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244301) (lf 104463134605326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3424599) (lf 96767089967126) (lf 1155205)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 131406606491847) (lf 15301640276) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501029) (lf 124809469231136) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159850864772) (lf 3473789) (lf 990895282852429856) (lf 112159850864772)) (node (lf 4228325427) (lf 1116994970222805020) (lf 4228325427) (lf 4228325427)) (node (lf 119311441748167) (lf 9372062984415078187066) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 15235334214) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 136348368306220) (lf 104464745218086) (lf 1253401)) (node (lf 12819308721) (lf 15033172012) (lf 12819308721) (lf 12819308721)) (node (lf 14967038159) (lf 1080989262411497556) (lf 14967038159) (lf 14967038159)) (node (lf 1121531563521933496) (lf 96766418878476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581619536014) (lf 1080966172666970117) (lf 990899682912272446) (lf 999903581619536014)) (node (lf 14027399365) (lf 7896134300734210031662) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 124809469067276) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490077) (lf 990874391325884436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 139269) (lf 3440993) (lf 6936696432321592819738) (lf 139269)) (node (lf 33538393350181) (lf 1135039055815114757) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 136354475212896) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210991) (lf 16845668388) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 95666437472284) (lf 1044957170078908448) (lf 5435957263)) (node (lf 16711622825) (lf 1117005965339246620) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 9298122895628379537484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 14899970147) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 1080959575597105157) (lf 103365904662576) (lf 12416393365)) (node (lf 13624729795) (lf 1135019264605519916) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 8486529212276024311894) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104664395965) (lf 990906276626694156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813465) (lf 1144026464464650316) (lf 990900782826569796) (lf 15100813465)) (node (lf 13893197963) (lf 8412724199592309817390) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 15234875406) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 6789149498030877360148) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253521) (lf 3228009) (lf 101165404979226) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 5637505052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 139654620758136) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040714415) (lf 124809469362224) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 125353386082332) (lf 7231979450987862016036) (lf 14027202705)) (node (lf 103916399583387) (lf 1144031961552699420) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 8265105228598277226574) (lf 123709622509769) (lf 123709622509769)) (node (lf 138555110105316) (lf 5903624713299868942348) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 33537319477275) (lf 1089620) (lf 14899609648) (lf 33537319477275)) (node (lf 1630279) (lf 1135030259721961516) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8855473106447699329120) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 6789095451536813932558) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125355399856260) (lf 117656670355540) (lf 14899789894) (lf 125355399856260)) (node (lf 130306155323589) (lf 112162668904506) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 1022408384944848918) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440955) (lf 990896381558767636) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 6789122477532624715798) (lf 1597575)) (node (lf 7046766629) (lf 1026938369496236037) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 139651667968076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958059) (lf 15234973722) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3252619) (lf 990883188224344096) (lf 13624369291)) (node (lf 11879702697) (lf 15301640220) (lf 11879702697) (lf 11879702697)) (node (lf 12544182333624451366932) (lf 8855401027962940342330) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132506789224625) (lf 1022431477373730878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 83418980732527781374738436) (lf 113254932512773) (lf 7231952430489609371686) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 11677319212) (lf 1564859) (lf 1564859)) (node (lf 15034196172) (lf 9372081009808703979598) (lf 15034196172) (lf 15034196172)) (node (lf 13872496543863466164312) (lf 999887087601975308) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819062935) (lf 16912523388) (lf 8560172059089269456956) (lf 12819062935)) (node (lf 5973286983) (lf 7600896323561772761134) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 1022399588180606988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 108861181181966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3211609) (lf 999903580947726358) (lf 122887)) (node (lf 3154485291) (lf 1080989262411497479) (lf 3154485291) (lf 3154485291)) (node (lf 8191291231262545068174) (lf 16912449620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 16845635616) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 999903581618815008) (lf 81605370723237347941498886)) (node (lf 4228325399) (lf 963882476215304220) (lf 4228325399) (lf 4228325399)) (node (lf 122610110881943) (lf 8412643151291691417676) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 124809469624400) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 139646903238700) (lf 114360350015526) (lf 5972893719)) (node (lf 12685090977) (lf 16643981356) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 1117019159478976596) (lf 1843297) (lf 1843297)) (node (lf 1121530463204868280) (lf 990895281510252556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528777233) (lf 1144016568860000314) (lf 108864402407486) (lf 53328528777233)) (node (lf 15638077641) (lf 9298086850338686091310) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 16845471756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277089) (lf 7674539170375017906196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3375461) (lf 999889287564787738) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1144046255673950320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 131956697071716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735119) (lf 1022425978204897318) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 229383) (lf 7010510435711887654948) (lf 3288604689)) (node (lf 34638710399003) (lf 123151745450012) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 9371954907919625748556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 2056412) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 990899681972748336) (lf 14564139161)) (node (lf 55531042054213) (lf 1144027563506122796) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 9150621006130030886998) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054572732) (lf 122060555780108) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11476967587) (lf 113255335444487) (lf 999913479639531588) (lf 11476967587)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 1022418280415428628) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309873) (lf 96766955749396) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3359083) (lf 990896381961420826) (lf 1646745)) (node (lf 97318524477583) (lf 136347495268380) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 8265060181606887161914) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1022421581366280248) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 136348368306204) (lf 999907979933827108) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 1144037459110920220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 9150548944137946316878) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 990873291277369356) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 15033491552) (lf 999903583229427768) (lf 18143888187405)) (node (lf 98531217821735768226848774) (lf 1144046255204073516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 9372063005305799114848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3416479) (lf 990879888481452046) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196643) (lf 123154362794068) (lf 14899871824) (lf 96218610196643)) (node (lf 130306155323533) (lf 123157785346106) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 1022435872735952918) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bae34492e9916222cc44647f58e0e1fd2973c5ef11154b9645f888a8feb0c4c96f88c50f061f5c3fa8b3ea5c71bac3a447f58626194c0fd92c50fe94b861e488c10efe211c45e8787115e1d243588510a5bf194c3b347f5863a2e5a3eac8c30ecd080e3fa85931336080c90b87450faa092417d8b3f0c6a0c14381865325bb0c3c96a8c74a5b715bc37a86490b154b563a792d3915e4b3e3c388bd0ec94ade8608ffb256305fc7a447f58b26266c101820c8fab0ca410642038e06194c0ff81fb0452080c2cd8b970ece23143c187d7259d166e065824906520a3a101c22903fe0c4c18d8b970196092414741ff8b3631dc3fa81ff06362e5a0ffd2b70b3631dc38381ff18ea089c116864f03f6080c3358c6918de4ac43b2877f118622c43c0886d0fa91fd60ff8c750fea4b4631f8b3ea5534ab445e47f58c1e186495b822d044e07fc63a87f50b3631dc383864f0ece22f43c388af0e9645d659f910d861a2a923fac6e30dd6162c63047d58c62193c30c860f0ad216642d98c610b161b8c3a4459b83fe31d495b82290c9e187c30d81fb133619cc33386750cda30b46378b9718d218c42b4820f03ca10742cd8c070642199c6378675172e4aa48ae459b8e16090c156827705ce10661848b3e84ef15a43fa87f90efe1e0c3e9886b110609dc20c859c883b0c4c18a8c0705f60c0c1828163167e08fc1e5860d10fe220c3c38783115e212c3a886b10a2d106620e860c882f19dc61641ff967e07fc20b870718ed105e0ff86f9256e089c11692b518c218ec2b3864f03f619cc33386750cda30b46378b9718d208fc14b92d10e12312c20c87d10fa61f543c3877f0f02222c440886d0d16183420b859a8833199c6378675172e186c96a83130a721dca0ffd2b7044e08b495a8c610c76159c32781fb03fe31dc33986670cea19b46168c6f172e31a411f829725a21664434886b10da1e1c3bf8781111622043ea868b0c1a106413941ffa56e089c116822b0452187c30d81ff06260c6c18b8b97180e080c335830f05fe31a4637834525a2063c8d7917504ae44320ffd2b7044e08b495a8c610ace193c0fd876d118623143c0878310da1f5c0ff8b97040619ac6348c6f25a216620ffc1ff1336099496a820f0cca31ba0ffd2b7044e08b495a8c610ace193c0ff820103ca2e5c634870b25a64b6c63786670cd231dc616876d11821dfc44083cb167e08fc31d860ca5b7079495b81ff172e4b4c1008c690e16089c11692b518c2159c32781fb25a24b542cc92d98faa4b5e453886ca5a70c4c18a92d2a5ab193c0fd92cf967e4b1611f829704e14ade95b92c5172e081433b8675185a31dc1e592cea5a74b2c60352d18b6216cc95a8c60a59f31a4958877f108e4b3690a8c3ca597187c30d830f05f54b164cd8265258a31dc336820ca43b487430652c986f2167241cc86f112620e2962c7070c9e07ec59f823f258a31a43328c6f25524b1e18d92a6a58b09944cd859304194a9e3b692a704e14b0e306884b1126220a922d2450ed94b060b39246a57f1444358874ca57b0ab417352bb84864ae615682eea56b186430792b4a56f266c95252b18e06193c95852b58dea162a959c51107ca211445f8810a56323043b252af908a4ab645f88aea557224c3eb52a9852e2cfa953c7d711262312952c2070ce2082a951c06325431fbc3c7c8890f1d4a7e1a9839083e700ec11381f284fb012c114827d040d4a760a080fd023a07143d2929b915a1eea94cc0d90381042e08581090dc104a601c8128a52f12d425e86e0a18f0e7c1d490c6a513168c1da928883e707740f95295809a0d5c1e7838e886710cc1ab838ea52719bc948c3cf0c554a260259288a51f012c11580828247041c091528d820e4a2e0ab8122a513082c0158392a50f133426386e0a50b0ec4214848aa50701341da8082a503436c34290cea4ff00dc05847c3915a1f0a93dc04b24f549f6113804b03ba082a93dc20b002a020a004c04b04520832001c00900060004031837b0f12202e455880aa4f31d0c3879270a4ef11d404152758f0e22bc3a852738fe61fec3c38785115e213428985150d6217f43a852718cea0c943b8526f85da49b635f8516a4d71d0432486f50eb949a616b82d90105499e1df8082a4cb49943a888af0f0e1fcc44a82e70c121b02932c5fb0bfe1b0417392639132229c3fb5261820a049a92fc3610dde029c2b3858310c61e043e5c7cb10264976913860b07cd496e03b8506a4b3205c30687851109495e33b8446a4ab22fc3f95253855a1c1c1779251a45a1d9a927d2350a85493645f885289131dfc4604483890601ec244524b8d961d72924c7f50ff61dfc3c288c1109a1d943018514a44f1904913524786321984121876b248b48b417552438c2e0bea140c1b3050206c2920c4e30a8548fe2b78588a47b1eb444f879ea477197c1e587650d6e144291cc30704820baa91bc3b90e6948d62f78852a4671bc4918c7410ebd48be3838768a45348a43c388af0e9a1ab4359876905d248b6460922b91661fd2914c7f3117a0ba435c8768a44f029c13152258e821d72911c845108e1e1c3bf88af11821d242fc8764a4431d9c90fc60d118248764598880a4371d0c1938774a4330ab417652178562082a90ac4910a21484e1a983af0de60dc22f7c8bf117917b62f680810bdd) (ReplayFast.packedGroup 6 0x10228bac3bb01052206423888126250b2e165831b0cc21c1c3b688c10efe211c9a888bd0f0e22bc42985130a220f2c616917518ea0c3c8cb5175a2ea4b428cbc0b10a6e0c7c6258c57187a141455284e30a8e05dc8cb5351816214c4296934f985a312c9a6c3cb2487124c288475f8e8a1d7c3b086cb24854d2e3df93498f1e018a3f6c89f0fd94d0644088b310351fc642887f0883b124c25741ff8e8a0cac3ba40b181621d1418f841d18de216c63b9341172e092433582a3051607fc616846f0d521a9c11686150c8610f41da93438b4617ca9a0c745063e1074637885b18ee0c6c9a053258f0e1f1a886c6470d4110769a0932518ea443459f863f063e0c143a2841d172e4d0c3ba8c77268f194c3839345a57e1d929a1c6750cee31dc9858c2c883b195c18d8c7724361dcc30f866d0ce61b4c6348c2d0ad210729a0c31f23a544369928c75221a2cfa99fc6d305f5443688691b0a67b194c3b253258162483428d9325154a306c61e884507921e1c408830f24d6318431c836107ce029c59f533b8cd61a9a99cc8830c194cde333876ea66b029c7b253338e2e1dba998c6ed18794cbe3bf88b0a65b0c3459f52bf917a23043c3877f115e211c95f93298bfa1d3a992c51b183630f4987c3c924294bbe3a28249063a0bfa96ac0cb08854a861a29147108a1d943c386ad261d466e45f8844a28f1454289860325dd216e3338774868b22f446087870efe22bc42383448f0b1e1442d508180c64a8416a43458a2a144c2fe86b10e910be632992f281630c7c05886290c3a1d144cd89970eea31dc17c830305fe0ac41598305061e2cfc9918c75185a1c1c32f850885f302c418f8163078a14544228787115e05b44cd8997241a0be4182830f26510be631486150e8a0bec36582b10eba4c0429140b1816209340b78344816302c417c8345863e0d123c1d1470582414a1a2c78318ee1d1418182ff0dba0d1499647838e8a0cb418186d30ee50be60588c570e8a266c4cb816302da4bb417c8c77065a1dd43a2864f0ce6199c3368c2d18de31a41e584510a2a211c3bf881b083e0de462587170ee50be6552816305f231d41a28783167d1e06291920c868b1d14327865f0cc2194c3158c2d172e31bc2cd80cb0d3a110a17cc74505f2193c32983450c550be618782f9172e0ca40b1874513360bec383876511821dfc42385130a2a124c1e58c4b185a032c99243458c8a31ba17cc163068902c630f82490162058c17c87808f0718fc186874f0a1222bc35b8787108a144a3c0cb970e8a1e043ba8c768f0319841a2c70706361db4460877f108e144c165c491187902c61248b9725aa31dc330932f0e0e0c6c3b688c3118a1e043c187e30fae0c7c1248b9725aa31dc18d87070cc208f43a282fd0556466c8408997059607440588aa502fa3d1a165c1b3036a04ac05c82cb04ea0b3c14a8344a65f09245cb92d518ee1984996cb3f0e0e0c14187850918e94b5630f8745065a1dd2284c63f25a91416282807f0a114cae1878520a5bb1d1496e5329a5a231d226ec7450e2e0c843b944d789ba1b4426b53278cc21c1c18d8766a64b0ac433b859b088e0a4c114838d04154c8e1eb83d500594c863a492a9263f1c0c32c87668b3b15a42ce531d8ae219bc1c687190b5d4b46968874e8ea71bb43a9531b86561dc298cc22d044e162a98bc5710aea082298ad21f0ec94c4e28886bb0c194c363c3887f0c194bfe2968562a5ef1d4430688af117e21fa97ac2a3069507fe97a8b3f25ee0f2c32f820318de1d140ff9313261a31d4322862b0ae21b7463483010e06058c97f5313a5ee0f2c32f823d261a31d49358c610ace18ec61e860d0922221428893118f0a213297bd2f7167d4c3e4578748a5ef4c3497b52f58cbe18a498781e50e0e1d9445e88c10f0e1dfc457884725ea31d41e58745260e14543a68163060a0c02987d30f18364c4c63a83cb2622197c28a851124761aec460877f11022cfc320860d02c618a43a2823f172e0ca418782fea62718f498553118cbe4be2987c65f1336265c9808b3f261a31d498792f9a5f2211a987c2b30c524bd61e5874525ea0c3c180530d8c7e4c2e9838749261322bc3c38845117a48ea983c3cb0cbe1ab43588765260b4bec28853039166211a970c6310ca64b843b2530187a60f4401652ff8a2a4bf63b292fb8912211a97cc48925e54b36159802c8407194c97988c10efe211c10183cb25994bde1878c74a5eb058c28a52f1a5ae230a977c6b70ec94bb62b9857500594b7618f8302a58f1c143b24815912620523fac51b0c9a1d823e8c635089a0f1c05383e484071fd4616820318d215c40ff92ed047a18a4124824b049a2cfc3e892c725ba1be438285a9071a312a96ec2b3167e18d4329874502da0bf418292dca58f266c11682068fa32e5c14b86350ae2194c0ff81fb1336265c0168389258e16a42d8868911161e1c3e888bd04e602e422385370eca1c1462552c7972e07ec37c92c6a5db19ec3a281ff1336265c97882fb05fe4bbc36986df03ca0acc11492ed0ae20f541c4835b0c5616a41dd85850bed4bc60ff87450ae24bc43298305061e31d43a788af0f0e22f4979c7070ec94bbe3a282fb05fe0acc0f286d30ae207fc4cd92ef0b5208b42cd8206a5e318b4319862b079e306a977c99b132e0e24976c16f0059)) (q (ReplayFast.packedGroup 6 0x3a4c104938481e73b1c36286cd01e638fc070871b0e723b541d481490a82117c4128823113e22ac420879b09ea13cc2548eb9072600a41a98ead09364a2c6f74eb99d7201142558e0d02a2020c07780e91b7e376404380bca6ef05440415363882a262c4a989e10c361a9c9b887430d9a1b1415392e524d21ce427f850326c54dd625d84c3036d39b60e4937709e503ce77380f30e711ea645587a89ccb140c0414e05a6aa212a079c15b01e5278630d8625008e013422093870e66381473289e0912f22cc44b86c09ccb3b1c75c841b1bb1278636b8049009a1b3426d89e11daa12ac75c4e05809238324a9c98b26e2399436686c51c0a1ce434f895324d11eb69ba87ac92a73b5473e86d70d9a189c30d8049008e012c0268e0d1bb239b41468eb909b609a42558952a6cf4d9c08f883f907e1e9645687a4a6cf0e9427a5365a6de1e2a745c7bd039538167028e6589024d9a702c7330bd64d942a8937f0092381473282c11d1539960258e64a6cb4d942339381270f012c0248e931c1a4e161608e6ca70703ec09653818e86020c27f9362a537099414d4795a5361e529bfc50326fb120404147e3914e1f8a44cc8a711321b029bdc7b926f322ac3cd537790824dd644f87bca6e74d543fc48398e1212b441c8596a6df22b43ca4ee782ba03ce079808293173a749b8861b0d461a844c5803b007a3b9c72b85791d594db61848914931703dc36286cd0e6e08d49b686d50c36020c947804d0b56262c7738e6d0b2a3ae274ed3710daa1b3430d86c526de3a742ef86a30d42162439b858b046a03dc01e8083003a08d40f853718d9a186c36285e90d424d3e1de87349d3b4d3c3a28e9ca6df4d3c3a2936d0bbe3a7674e8c6318020c2459c536d8d9a1b1439a815f0e6d4dae3ca88ad0f554da62ab8520a6cf11f49b2c51d1dbd4d8e29e8ee2a6bf20b425047e1a4561f829a7c74506211e3e27a80630f1e210a9a0c78d113e209299fc33d0d45292e02382928f8b227c3e24a499492292c041531b81d6020a98ac15f0105213638284930a26213442e87fb118e0bac979c6050ed94b9615382a501054b26335828ea49b485437685fd0e911466175899b0a31492e3a186752635266e3fe8801109d21fe3a187150cda1dc220cc317245d080e92688448163106460380b118ea4b2462b899b154902c643f83050832301c1018c77016218b43a788af117e21149a7487f8832301c1018c770c2e184c3078321106f4cfc3b84489914e20da20cc41918ea2cfc120864d18361914637862d07924d7c9258c4b10fe30b429a8c770ca64bcc244888090ff492c625841918ea193460d83c9167e09043248c610ace1914637862d0c22183c32a844d268218341bb887f117e222c34385b10b6631a438c85a8a497106463a864d18360f2459f82410c9231842b3864518de18b498a8c7726c6492c6168655089a183434392e510fd492e316841918ea1914637864918c2159c59f82410c9a306c1e4931518ee124c9af852f18ae11549255363a6be106463a864d18360f2459f82410c9231842b3864518de18b4308860f132e16c42d98c690e2a16ac2d481f306ee4d04616852f08520e0c1c48c5706de11548f0857922094d0632a844d0c1a4d0420f482190ba20829afc41918ea193460d83c9167e09043248c610ace1914637862d0c26183c9af85b318d24d8c625931518ee1c543b75363883231d43228c6f0c9231849af85b318d216c432686110c1e265c38c85ab0b5207cc1c5838506de479c9b0c579221d4d7e20c8c750c9a306c1e48b3f0482192463085670c8a31bc31686130c1e4d7c625933318ee194c306888311262314979535f883231d43268c1b07922cfc120864918c2159c3228c6f0c5a4c549af8c76a62b194c3829314a6bf106463a86450c92184c307876f0e2a17b4908535d82be08d49adc0f7010549be0b3926ea6b320043fe441988322cfa9aac89310dd486e299921a88334d5445f88af08314d5e18b92bca6ab21143f982410612184c307935518ee4d3c3ba831325794d3e29c853b269d4d5618b824106121fcc95e48bd917a1fcc9a8c7670d720b9a97cc8550a8d4b3692a88ae883318b420c874ea593080c63b80b10a56312c249852f185a0f2c316864d0c8a306c6378b3f089a492e55280a72565451e3a2924a9337080c63b80b10c5a19343228c1b18de2cfc1e48455014e4acc24985391895211e187875e903322cc42a477f86f23ada20bc8af117e2062165c5692591080e1658c2d0cbe4be410142cb8406211c3bf88c105962e5c33b8707267a266c6374203a28e080c63a82cb172e4bbc18292bf05962e5c38384170c1e4bcc99e865f18de30b44cdc2a30b351e1e38186590ec9105e1018c7505962e5c1248745228e105c2b785710dba318463483030dd618dc1899320882f4d4418291470e8a0b2c5cb8249082e144435b86b1040631d44cd89970e9a22bc3c388bd24764bcc3b48c2d0c9e0c4c315830307aa0f5c15892cca6a70de42cb514782c6080c8a38c74a6a3080c63a935102c6451e1a29146a6a30b2c9778b96882f0f141e584170c55080e1658b97049202c43a2831d061e0bfc17d86cb0eba31bc10193510c1e069414953518e8a0c3c1658b9704920c74925d24b05f51d76322875ca627029c1b083e6a5a3119c2205197879e) (q (ReplayFast.packedGroup 6 0x1e2c031477d8f12018a007c77d001d1dee3bd800ea48b0c643308167048649122bfc5670afd16062b385808b07159c2c14357809a0d5a992c5732649447e3a1911e924b1d0c49248818ae2220293ac46724e93cae3238f2aa133191c84c40f38e8203ca42dc74310b51d763a0875ca66f1d0c99b41ff8cea07fa999c74326654a9602592a4a72703bc93f53198ade4c6294fc04d253d166e33b859a8feb1d043fa53918cbe4b1a219c04d08654a3601c928ca51308b494441238072048a9c7c09124fd49c63a19270840f012c103420980960822105c04b0415083e025820e872701341c94397809a0e5a1c8c04d07210e3e026838e872b01341ca47738e861dca3b8c7430ee11dd63a187748edf1d0c3b747778e861dda106c04b0419485e025921686071d1418140b5806e02d20f4c57503d10d6e2b9835a824f00e409340cd808e03322d7c5710b5d498601c9260826b012409a40b3806e02ca05bc037016d049601c81248b1715bc2c5458f8ade163a2d6c5710b5916ae2b885aa8b5315c42d441f1807607c20fcc03b03f107d601d81f483ef00ec0fb436f807a0dba1b6c03d06d90dce01e837286e300f41b84375807a0dd217dc74505f50bf63a282fc85ff1d1417f43018e8a0c022c6c56f0b1916462b785908ec71d043b147618e821d823adc7410eb5189e3218626a62f012c98b5213807a484a9c6c25b04ae3ca2990c6370dd64c823bcc779001d4e2e04d862aa7131c7c45188b1916622c43a4501983fa16e48a44f079e0e3ebc0bc9018a70f1b8408b9370a70b188c126824b0dc24e0624b849900594dfe85d91a70a8246a29b8c62326e136fe0a280351b7d4dc631080a125d91096212854d09090d5e1ab8390a6db1b1c3678734a6cf011c025828ca6cb1bcc2ef873486b30d649b1c04d09ad482e0cb81ad0ac53e5e7cb8269226d478e90591090af2478a2c4c6f3246e16229a0c71309b21b2439c473f826213fc39f43598e26135c1ac84d88e7f1c4c26b84d907620d661ac83908e7b1cf4361873ea17b3d147fb817f21794c961d983b906b539962808e64a5b305cc0bf8f12a55b140c2b152758cd20f3c221500789fe135a800d00f02fe3d7a7b5d0071ed6106c8004f2b8cd2119c353486f8cd211cc353446d8cd217a423686a080cb01d4039806f00e2267c032881b0baa21bc93a8f2a942f09043fec31726ae1fce3fe8801142d1d463a888af117e1fcc945c16705d9498e38186590a113cae032899f007a189c48a898300de01cc038881b0baa01d4437927912c6269418b8f2aa1bb17bc42f4f2b8c7e1bac4b18241134a262432c8e5690df0a8c3358249063a49ec14548198ad21974385928a80cb03cc4cf8f2b007a189c93a8065223e25144c18963134a18dc37582430632498a3ebc819116109de0ea834c80cb267c0798f2b24ea00f43138065002a01cc18982071e2225144c189631312159c31b8243055a0b9c0fe870b0cba1fe413b889312e21f5c437866904e243742cc528b83fa166293ad36d12c5498e3308e56a2574c943f950df8d9212e439c4f2b80ca01cc00a82071e2200f4313831f223e01940398015040e00dc01d803d122a2694383894513062624330823f0636159c0fe912b21be3cac2bc82590b324b6413852218dd618dc3a54f118ae23c4288fc70f124943762d882950d451f3644987cca13300dc01e8479082541861e59214a0af05e47074fd787d60f6278ccfd102f23c82788c5d50e22220276ad0611fae05cc84c4ec79fa23ae6790817920b93ab6334846f0d4d3a762ea8e938cca1a8a73ec4930a25395e3a588bda55a22f240fc893103d392671f8f1902f2415a71fc17302fe3c42706c2e71bdf49d43f94dbf89364d9a6d5d357062e4942534c2b50dc12946121831505cd285e464931e93df0c8c1a649e18c3e1a9a4ead2ab0ff126ee93186c0935f084c73349aba6ca018a4c5c03d23d1256e334846f0d4124963338770910700ec01e90dd224615e488f48818cca16aa422c845117e214c2a1486d8e2613e439a481b8cd60a8c35146278ade189a3b6c86d114e2072313c6f30bbe1622079c0f3131617542d88e9d0e86189c30d8745135e112434f888308ce1db440d89d5127d206e31b89d5261624823b6c56714d226ec528893b13de090438186590c760f2c44088b3103621ac46084210b321db405c826f03f60a344ad48838baa159c3a18745135618e44928a691376294449d83c90482196430688831126212c1e49215142d249631c85b10ace1d0c3a286eb1b5624924eac03700762752432c89310c9275673e8e5704b236fa4d5c9d7139e26ac4ea891d0e0619641848508935f03cc01b803d131617542d88e9d0ace1d0c312861b0e8a1a9c20689e10c6e1bac1518def124b26bc49289cb1436281c18482410cb20f2497b4def8dd61d0c3a28dab13ae273c4d5891d129a1c0c184849106320ab49324dab8dd618dc01b803b007a159c1b0857d1b56392443188a7116a1d4412e891493c3159c53489bb14a227543818659054618e41e4893b12b6090418c922092a714c42b148278392209c44487be8f1b227c3c6806288bf4d0403140f3a6c64dc44c585eb0c36254c3538e9d13c217542bb86d90daa189c33d80f30e660a9c0418153054607e422f800903d121063a5879b90c6229c45a445f9c1a) (ReplayFast.packedGroup 6 0x534e07080d71ef53f4e018803500663f4aa68c3a91d81533e7588e630b2a3b3aa66c78b10a2173aa65cc770dd23102a64d38109b109d61218274915b0ebc45654c790c6230aa62c1db03d9530e91f836b115953062d8873ca97f0ddc25954bd861a52ee31f874ea973056409453fd8ace4ff2a5bd2a90e9d52d61598300a967123c25054b181da02daa57c66f0c5552b607280b6a95719843b354a98c2e0c02a53c21f2691492e195824924961b4c18154a58dca1d32a51c30d27a71bb49e954a185fa0bfc369861f0ee1521e31c9486a93f0f241f3549da3361eca3b4c6fb0ed13596a4e8d2709d23592a4ec4e709c63502a4dc6f10e69526631e874ea92f187c181542d89c250b2953c661254d5246a488c3aa92b19bc38c838d0b51524e1e085f6a9231bbc62f548f8dda1d3241bc321061e513441b9224a91b1bc439c548b8dfa22625bdc6370c7e2deaa44c4910a25521e1b08582a90b30642258c2aa9070bd43705481a64618aa9c2d38506011e0e3c19194a5a71244969544b8ee61dd4369944aa8ff0f3ca1fc66f287d509e3799426a8fb181c288547b8e1e1dcaa22c675288951e631f874897cb19845f25477862e0c2c426c167109951d638c85aea8e713942575471855a3012a37c4e5083951b631e93d4868b059c18b8344a8d71c642d554698e0e4932a33c5690e1622621a2c3450ed138fe3318e3ea8cb093417f4401880218aaa31c6e50dda3502a30c793115d517e8cd8514a6974d2c0e0545d8102516e03e850ea8b315a438593f8a8af266c28a545589261244693545389c61072a28cc7106163012a27c22b041920de3078617106d513636186cb0ee2512e30f82faa89331c41868b3ca88f01dc2465445864a1ddaa21c6770c55117e1d5822508bb117c22e52d38df64b4a458c8b111814b8e31b92e2a883024c93f524d89224932a13c711284d50fe1c6843ca87b19bc36486c3071a16a439684d4a8771b84a1cc35506d950de38a866d0edd50d618e93e2a863124c38292d38dca488e91185110bfa180c9698748a49b1bb492692230a222304a1854338bde1444a18c6030ec950be1bb84aca85b16c439a542b80460ad2a14c5b106ee16a2a13c5d3283950969888512a83b16a42d6860f0ce24c64a0e8206a8474aa43a5542183c207c2a0fc831117150760ee858aa7d70d4c1c753a3a74622e22f2c6e50dfe4fac272921506ee21242f285a8a8371b9c24984e526a54f2e28d93caa8330ecc1e085a8a82f22644248510a82b4ecc90a54138a02176c39a541184364f72a07d0cf2192106c7c1540d845a081aa05c1e5040d502624d9014a80f1bb49de540586c61ffc03154038c921bd43ad540187660ed439a53ff90d222822f2c8630b621c7a2c4c5e50b110dae325836b247d4ff644b88c0a7f7092414953f9a6221b029e6c64927994d4e1b09352a7ef1bc49cb83c10e714fd61e392f6a7e711c42b153f1847217c297cd24d25f14fbe1478291048e082a9f6d3030a214fae24984e5242a4fa6256848910914f9e3ef878aa7cb055c09253e384920bea9f0c10b02494f7e86d90d10e3a42ca9eec78b0fbe0a6a94ec63925394d4e9a9930ea7b711949ecc51b0ac14f5e4609303261d22ce4599210a7ab4abc3a553d38c7e1d2a9e8c36123c94936981932f24994f3e3d4877ca79b1bd491f53cb8c9a1d6a9e4c5590e794f1e23283cf08794f16150829f01054f0e19286750ee94f061018546a77f147c3ad53bd8c7a1d229ddc71724e14ee6957874ca763090c9d853b7861e49aa9dac63d27424ece9578748a7630c2c3a593afa59a0baa9cdc3cb273648529d6c81f10954eae3269224a75319cc99953a789ce481a9d2c4e90a854e8e3c28542a743124c9cfc3c90a214e76339852f0edd4e6e425881f08414bde121830b25ed4e6611781f8a72f1bc439b5395846e17c29c1c3cb0a214d4e24e9339905e2122962c6e909d21c7a95dc78b0fbe0a7294ec3610af949be12182eea4bf08bc0f85253846e17d28a0c70f21bf19cc3b7481d903a12242564e3f847e221a21fc61d087d22fe8a0859523e522ce8ca871d240d22b61a9839291570f2444348a789ca1c7a39fc0690e7d20e62b48838914b0f24937489f82e64a722c4c56f0b1122763849352906f1d0c41b489b8c82497a44ac31724a510961f5842491271b4486f4891830238fa444c041270521e632b92c490ef0c5495d457d8ace15f208ec0310239165e2b4859683df00cc0f741ed806607b21b2c03506c90d8e01a8362815b00bc05640a9805e02a2055c02f015502be01780ae825b010409640bb807e02ea05fc03f017d02f601f80bc824300c4090411f8062047a1bec04506f90dee022837a86ff01141bf45998ad216623e4c8b30f91218645988608f2722fc3c94869917e21a2419c8bf1065003e444800e900f2224403485d911221e23eec8890fb91e8644487a0900b227c43b4801913e20123f3c8010fcd20ee42e883a90632174418481790ba205a3dbc85d0f6d221e449933890fb224c4484863914e2292417c8a7105d202645388628fff1ffc404487b8ffe21f2415c7ff1055203e3ff880e90a3214443d47df90a21f7a3bdc8ad0ef5200e45688028ef322ac3bc46c1913a1b02442c89b0d811e4e44a86c08c1b221c3064791910a1832031c79300c51e2e3c880628f13)))) (q (q (ReplayFast.packedGroup 6 0x3b94769871d1d212c2e2b78571161616d458154f58186110aa00c5710aea082a9a7c2ed2687182c28b5289846607d2942ceab09363b4a93ec56f0ae60dc2428c8510f153e962b8857309760e4a7c2d36f0151236646e88e10105235e46b88d901053ace7698ec50a8238f21b7c3f5076e0dba701c2c11be537662b7857116272c1458985b3161929160ab812894670edc07883f9091928ae2b7857100da01ac2f84a2181e25442028c78d00a1285636786c7077e4d3a502c6cf0d8e50024fec23103e926667598ecd0956380a4c2c56f0ae201fc03e85f091a70f2c28a476381ee122a2d3c6f50ec5169632986fb0ecd05361da814c809f01040278f7489a7183c30b828e8867079415a414f82a653d20a6c22d2685014e1a98370809f01147cf8053009e010c7c480451f3e4a247d684331f4a053403f8081075e04d47cd8027020a082c7b684d30936285438e95191f2505362198fa5008a3e7c0218f8925123eb42d28135029e05340a88f6d1f261cf438e8a151456126c2718f9b1f5228cc1a993eb06da14c41fa85628b4b013c0228f9f0052009c08283931eda134c0218f892a323e4c38e899889a701147cf80431f12169436192130de6564c7cd8f85093615e45024433808a3e7c0218f8925123eb402781530766142c90986f31f3607cc7c285791309013e0218f89008a3e7c6ec8dd7009e054c26183b3026a00a4a9085a70725013e0228f9f00a6010c7c48433045608b439e8f931f4a3eb438e8a15009e3e0c51581d509c627f2219cdd71bb201147cf80431f12013c7c1814f08663e4c2698135004e54842d3820a89a7010c7c480451f3e37646eb805503ca082c94295188867013c7c181d1009e3e0c0a780431f1201147cf8dd91bae10cc105802703ca015409a44339f4a010c7c480451f3e01246ec8dd70b46169c9428fad2a421c7409a88d3070a020a02ac4cb09a61b82027c04f008a3e7c029c4cf1f55013e7d280431f1201147cf8a210b26168c2d39285009e3eb2028c7bd0391013e6eb8dd92a4210cc0218f89008a3e7c027805100aa014ca8c8f930e3a285409a807f029a3db40e4849b0f7a3e6c40283530b9615dc1b84a219f4a010c7c480451f3e22b47cd959924fa4a247c2858f1f5a15e45028a2109ca2912accd2892b32054439e5599826a4a24013873d143b08ac10549fd9f4a010c7c480451f3e28744fe84e514664a144568f9b09363db4a76c105029a04d2942c5a30b4e1cd2219c0431f1201147cf8dd91bae14fc2a08fa11f560ec421494ed099e10cc1ca80290056168c2d2813500fa01dc1039285090a191c35182790d2d565e0ee81f0ab2b08a411b85aca9bb124ca6e559383ea07cc11985aaab230ac412582faab1f16bca0685a8ab1b1644119923eab17056409155338dce54caaacc70f2ab1562607780f708190d9e323847706ce1032ac3c4e9246b1bec91a85468d2f1a7434b862aab0b012402381b8ab07124c28b55818642216aabfc6a906861cf2abed269010617ac39e557b8e0e1d9aabcc3cf08ce50faabbc4df02a6143aabac6650baa1a82ab9c8a10e45488e3828493244551b6a3693a0aae3508c3b2556f892655a2355d2e50d531aac30786a8aadb191c23c86a0913b15a444e556b8de21d72ab4c749255e4e0a101c2032749559e37f84e7271155964249382aac71c5c3b9486990d222ba745c78d1d15558614a834eaabf16fc38f555d81220bfa949c571252550268f39409240d556e339955986421dc2aabc4910f255556431888eaaa71c642d4555187c21124350554f8ba21994350554d839e13ec2b153338cce4ccaaa5d30d0f8d22164438884a7e7074c9f9486790ca212a40bc81710cd48de1ba83bb246d552611981f8aa8f0eec1b75545a706550e98888b90e9d55061bc8838aa7f0f241f0553d8ca618cca9dc4550d0d29b61208a6caa7314c42b055378c621d3aa9ac6d306012186430888ca9c3538446155338b7e15f2a98c30b0e9d54be2d9857caa5b18c43a45235a46a1d92a95c4550a8521ce37687488fcf20640fe88730fce0b32a05c5dd281616baa94c5eb00ca020aa93c483091a03ac2234111821e0444a92c72d0e4e1b82097c027004204bca645523826a5486088810f0dc1547e04780e524fd1e8e40787a28827183c30e840c8817104c30a840aaa3b101c1f9862aaa370554092551982a208ac16d529186e20db43259290a8eb1414287807d28ea17d2a8bc6170c52103a3d8c027004605c2222c80f0f6110fe21f8444aa2b19b43bb47ff8a82481a3ccc3630ffe1e62a89c0f7091954461fe848caa1f03c4245550d8c1e1874207550b82ba1432a84c6852421541e0408079091554162d98364a5d718c4975550387421e321f6c3ed07fe18aaa80c21d0066010409e9348a9ff10b406641138226024417a8170a9fb4d5444254fb82261b82a7cc0fb023d53de1138206a9eb130c09a54f38952141aa78c73305b553be27c8134a9db10a4267838ea9d70244059479d810e02f4055936f0f3902fe04380be8b0f161c1b853518bde49549a854e9a9d2221c3fc88c526a153a635a86bd29cf1d9ca72d22d05cd538e11781f4a5d74bac3a454afa64652ba8bac03d22e953864318720a9bf1bbc3738c3ca9bb1bfc27384aca9b71e4c45054d98f3615f2a6bc0d501a64292a6ac08d0179) (ReplayFast.packedGroup 6 0xe2e026838b0059480e2729202ad5b03c49c756ab8b723612b54c4910a2d5a9e0248047036d4ad637a86492d42494c92f92b4ad4b025c14456a38bea162aac6d58d0bea48fab13c2272c4e4ad2b50d69901020eec0f8858aad3f124444b569d8bfa145ab4dc531019606d2b4cc5912b1a07c2b4bc6fb0e0a34a2b4ac6470cd20f3c93a843d2a3e014c20652d58cee4b52b49c24906520c0a306c3c90c1a221c9ac884b11494c1696384932609515eb3f831328ae0baab48c09101691f9612182ad03fa0b2413892ab0fc95a3e87d825d1e915a36061843e96cf2b9c66780a716cd5a2e2d89689852a1aa2b43c12b036149de23d92769a8f1b9c3758d46ad0b191449286c324495a0e64b816715c95a063228b64acff1c3c3b8567d8b6a2062aaec3c92ce149b633082430632221c3fc884b24da0bbaaa5c297047e552c1304093816a024caae567b8792303aa11d4230ecd4df623f937cacef0754191834aab8316fcae05475878251d2a94c5e92a5152be2b894aea70b1d149c248b18c6222c208fc145023d57be1cd95eea8171b4ca0552b387924aca6d5c7071b5559be325966ea3f71bec8fd412f80e204ba3f3c70b0fcd530e32594c2a6a71bbc9a9489f8062227ab32c2ad2ced55ee329957a8243050c09055dd82865772af2c0d72bc9589e11696268f3b03443ce554d8a5a55329f9c53127e5504e3889412acbb0ee428556238e2a5992affc1532cb90fde1df83f6ab3b0574aff54f1847253c2aa7c22d2c45531610994c486cf0f441b355338c5e54ca44ec65b1139535e321954e8b0f0eec2c340bf81a202faa69c0d729ad2dee07194d2911318c45bd47d98272222214dc0d5053656743ec55d181d25742027c03f009d014e1d78052ab570394ad55515877249f29f5c7152a29184e1d793ea81e7184c079529f875e4a7ab3cc67701960a4ab3bc241062e0b9a458c8b12af559d63879336ace717841b5567182ce1452b37c5d12a9e0fd491f566d93360bb2b35c5152cd34bec3b356678bf217fca7356658a725452b31c3c10a1d4c5611a9314acc30efc34f965f846e17dab2ec4c5026958d61b6963506e1596e1d480e30ef9596607880b68b5b1c642d65657808204fc3c656558de6162a9c5c0e9019a57449c556538cee1102b28d6250249593e077938eac63187c31484468b0b0564b18812487ef0fdc2c28374ac9b03ac0665267846e499a04ec09f013a18aab25c0f5091953de0ee94f6ac9303ac242553f8cd20f3c323862a8fc318f4a9f42cd855a0b343f082e6ac8f1c5c4925645878e0f82b21c6f12795590636486d10e71224e26b871311261352148c3b107210a26148861f051158fe299853919ed58f629d8c888b4f19242d3563b916e21942c1552f8c5e54bab1cc2a3259155c6076938ea3f71b94ab851f1848622527d1cfa323f6106c8f8483986f216cc41c54f9827253e2279d349108613caa7dc38f2bd20e4a08ac11529f558de04380d1015558d6325858aac6700d41d19348ac63006c0098159077a020a0e1c1c3015558be1d98082abcb0234af255f582ea00bc070883f827657d2278c0451d15047e08f883f09e10dfe1bf880f00c50a16142862aac5b1564b15c15d0a1d58a6222837cac4f1684104866b0be95896010927ea9e3057ca7856238b46082ab10c1792c19587e1dd8370ac3b100c059561b82be1ccc1e0850aac3303b4059561781da49fab0ac353075e0db2b09c3f9090958461dc8506ac1f03741ef80aaac1b022405545358e2e14d43bb560b8472020ab04c615088d581e04380d1017958162ef86430d45580e0868134ac0319cc3ba55ff877a15742865503808a540aafec0130036020aafdc1e1056957e60088019010557de03b807b0a1d57d6020934aabe7001c05555f18e261c441c955ef808a0d44a0255ed847217caaf5c4711cc957a633785aaabcf024c04a862a844f089cacb55e5883602f23d3c0310f4d10c601b80ed0105109e21384310c55578e1cd835106f60d8c401880c8eef19cc3bb53a98a6a4ea2af0c35506e5577e321895a887710d421d862a84f709ec141862aabbb03f408e55db804a0332aecc1590249496e03d925a83b7084c0ed81eeabaf08e4118858a80a3037c02855d589161214ae9c6470821574604c827b0199499e07b9266ab9f023405d489191223bd40bb8efaab9b12ac70355cb812e4bb2ae4ce190a82385aae3c5411d0957160698dceab8737740a28e32ab8316e469a4e5187be03740574e138ade15c462e8c610b72317a4d7ce13135e3942adfc1490282379a3d3d3490f4e047aadec56f0aea538aaddc1590a1d56e607180d51b9d56de1dc8370ab6b567c6344e13843e08647204de19bc206040bb8dda9bc337840b98e12ab6703640708daeab63100c1b94e79830239e2ad7c6c7244956b676085411d9d56ae04780cc9cf3060c6ce4e599cb239e410a8e669cb3088c10c8e589f4b0ecc7d255a99d7e150476655a79bce15046f255a58d3e4fc2ad1c17301fa36fa69fcee5161715bc2b88b0a82ab05540944d399a7216cc69f4dd9820e049a585cdd9161656862dc85bf1601567e2d98c6eab3b4de405d41c38f2a070a4fec56f0aea27f2acdc5b50b7235ca716c5791c59566609d812cab2701140208dfaa577037c95d55198d9e1b6c2b8857309b613642148390aa23)) (q (ReplayFast.packedGroup 6 0x1d2445b88b526aa218cb8942b9aede1ba4380976d09220ae43338ca72c8e0b0c15b8c9d28e6139441a883326062284830930f0e4a322463f85b128fb119c88642b9aeda1c0415c947cafc319dca4a838d24ae58c421f83cf051e0efc1519512ae275c4c15e8598afbf2bb457d8af92fbb16e4ba157938b7221dc9b98818aeb70c2cb8f563d9036522e144822d27dd22c632988b09d431ba47504ca789221c04374887f194e522c424947d10b64184b1e575582ce4d0e9a182ee88331064bbb88c30c022262a3ec4910dd232ac65486310e9251be45a88af1132466ca3e453584820c24bc992cd05cd0ae637482ad195632a43188749116a22bc431919b05725acc64e85352eb50ae637482ad195218c43a488af233622dc9aa86bf05720aec2cc8ca70e2a51bc9c19754afb7376409382b305f95f6612096d3878e5b4a750c48f09ca3a8444c57798cbe5de43b357d7845a0832beac1fd0b315f4e1618898afa316e42cb57cf8df64cf2be6c6612f9739f4be4d2fb258d5f1e32992c6af8b0a8c79557c382ce522204ec09d02e15dde3b288c32eee2302b4ac4672d295b6e18382410c6a5b6aba1c6e9091e5d0a2d2d22d0b495f062b885ed1dc95cd62479734af7f0244b0c57338f2620b44509732af7b29140aa8348ad13029c1b0863b10ca20543e6929d07d25b642d884492d115eee151933aaf7316c41678724af6f23043b3500d82e64032a73c3190cc2090ca73535f8dd2123c272879326bd5ed62df862f0ca6231443e8b37171e0a5c34457b3a5f6144abd8c66111095ebe314828eaf5b19143b0572187965c82bd5c74b0bfa5aa2bd4c0cb036d5e9e29091c4af4b190c91f57a3916a20bc250436986d20d6abd0c7490c7e2cdabcfc65f0ec95c162b497048b3b19642ce579d82ce2bfabcdc31929555e668cd9060a75f4ebc3a657978b7e35c2a37c8b5115e466ca37866d27d650a4bab546f916a122445b935528dd5e56185874ca8531bfc272848f0912218c2569429114d5e4e18493d2af230304144578f9a0e35441e585e4ae771ba4b5997131a9d51bea3785992e76353aa37cd771aa21bf4a3756a383e25a84b51578dad425d04041578b84520aa2bc2d78518255e268d491b30e3a45f2bc3c6f50b155e1662a844d18495e0eb2c96c30d4d5e06322875aa9d30e3438c866f2b1d221697e930e85c3090c330926d29d20b84442577f8ba25252aa8c63906c20f243338645261e212c4328815253a16c4aa8577da6224c3abbdd011240a126c8f25779a5f64182bbbc899260651f2bbad2fb27055dce3299422aee306dc0d9809701995dbe29091ceaedb32ac9698cac815b021c06880acaed70ee428757698d92137abb3c56907965c12bb2ca4520215d8e86a901102fe3d82bb0c5390ee55d7e9d990608a33059c28c575da3365d5abadd06119115d6617b862aaeaf4184b1f56dd8c8e119cb6e57558a6a3222b1fc53b2c7d5d4e4cd948891031c54440575188ce5d3e1e7840cae9b0fbc31547778a761ddaba5c09d2ded3c3e0c28f0eae930e2cac753c1a7825222101c45104064182ba3c84b20c15bceb3183c12de55d1633685a8ae871bfca6d88a6ac8b0ee41ba5259a4b2591242cc87d10b121162258845261d5d0601e803b0b215cfe0a984dea6a712449a9573d80ce00b2b9dc48f28e55ce6417849cae6f15a432d83cb110d522e2b4948aae6b1394b99c8a72e535ca424e571f855a1bb4b8f56dbadb60bb2b63c5312d8d5ba6376848f2dd15c7e247971ea9df140ca7757318de65a62b97c3ab0f195cb61b09644ae5719dc22157298b620d7491f56c788ca5b1ab93c7110b515c96194969aae471f743d753f58c7a198c9fa57218cc6221ab8fc70d24c95c760b396ceae3749548cd849102ce5bfab8cc17309415c5e025804d0b5d21e60fe88788b3319442dc86fd0b31070e04480d902ea070ab8ac64b247d2006018803509490d96412880106c95c4e2dc86fd0e415ba62b496e8ae23042c093570f805200ac534467d86c21bbc2b383c90c66219440a8887253a19f41f0570d8c7615f240bc817293d20c612096d88d83127441886c0ae1715a432d8886ae13059cb7c970793360baab82c65b26195c0e01583692d31229e37488a6ae034c0c91596ff8a2e182c17556b38dd25acab73c6e92dcd5bf61b09532adf70dc420556f982ce5b329a7d19b24aa4d3a453c6ff114d5bde08a8170adeb01fcb79c07d0bed5276b66949d030d5bc631785bf0d0d3fb68bd8a451fd95bbeb3696cc8f9f1edc3e756ed8fee5bae28b860711315ba63848898adcf15a437e969eadcb124432b82430c665b34b6b86b50d7a5b8e424884f11324d6430482eeadc30ee41b656df828a13cab6bc3c92dad51ce37f9472adbb0f3c207486186c22182b6dc6bd110d5b66053864104c15b5e96196ccadab3fb479f817f216d5b4e3208886ada3061485b56cf892241a61e58516880b3f7483481791e650fc61f884050c555b3624883c90a2d5b2eaf380b290c318bc2df953310c21a22b64c79310bd5b1e1e792d4ad8b02e40db56c381de02dab60c60f0c3a1022b5fc6570d115af62e996bb8e2216aab5cd6992d420db2b5bd5e727255ad6031882b08b50d4e37985d3284e162c2c783af06a6192c1b656b38dfe139439156b1a14e3f740b99068ad5f3f8c83981791e71) (q (ReplayFast.packedGroup 6 0x536e2b394db2abd4cce2959332ade3195422896f0afff2c2457c8ac8af1f1c64bc75343a4564c0c9a157fd8cd21102bfdc5b125892d5e3198b56aff3197cb6957f782f61282169c7010e3e1c8c38e85470a8603841d582d2afeb11242a154818cd25202229c453083d5fce0e28e3aafe3187420857ef89c2157a169c2d305a24d2ab35c2410c6a221a924d7ef0e022a6418b82ad02ce4924b3557ef8e021ba420c555382ce554abf6d7570fed557e373955e997f114422a8cbeafd7115460657e9a9ce2f12bf3c307153d54e62379538aaa71ba42489552a7af4f5c3b35775aeea5ceabf2c04902624df2b35c2ef0c0a182cb3557e3879659c2bf0cb3d060e2a8abefc4e70a85589e0ea9626afbb0a8cbe9c32304ed5ed69ac88c90ff64c4424987672f67180c28b56a588f25a92bd3c32305155e862dc889caf3b191475642b986460ae2bc7c38d09bd51f6334947caedf197c615576d8c8a206ab7ec2412df95bae0b396eaaebb5be4608575789222262baac31710995cee32f8766ae6b0c8c0d94ec9855a0c5c76457339fe23f440bb81831f8653ac78156fd8ca636aab76c6150c3a1a8ab73c7190ce216aab64c07900ee0b6ab52c6472f755a8e1a7827d06915a8623c86a8ad3714942af56778a5a55342b184f725c90e162eb87190cca0e142d4566f854659da360c56706c21b02b33c1b103660c8cad551f18cc247c2157c56d055e1e4ab13c3232d35229eb7e85bf114e3362a2cc07728b1588e3749734994f08fc14b96d895f31ba42b38ca6838f071c18f8af90e02071c18986e9064e32b457f82ad0922059caa9d6e32dda5d52a39d4a316f12be60e3831f15f150a63389552a83b059c43b4ec9acce3b229afc243055a1c04374848f11321fdc43b82e702f64d7a764d4230c0a3832170ced128c1071e0e382e1106e31640e382e11d924facac086e92f4222dc0ff935528513b260e382e1106e1c04374871b0a4214e42828491283a22d4457848923365d5c27294732f4e3b24be9542998a63154bea8b8ea83b2cdca518a9ca56b181c8cd96a885c30b8462d45a780ee0aa2170c71b038e50a4b11830f2b2259bc37a86490b4e0b8417f82fd0c3e093436982b30a3e5d04b81941c85c3071ca14830f2cde169c28f81c702de0b828e4d3030922145c303969e85c3071c187871b2c4659bc8e486490dea5d04ac8970305c2124495a42e18e020b844aa816d00594ad60b197b2a3930c3cac885a70e8a092497794350566147c32486f52d325a842b783ef0c5619c495a96272d4a4722b37c1c72c4659bc62a8b8f0e020b84bda8c50acdf071c1879623286a0aac62a86530e021ba42489776ac470c3cac8864524d6451c0fb824d04922e3c18d919d21f62cdcb47825727264572acdc6412dad52ae2b3946125c550a6a148c5aa83b50748e45429a5a63162a0ed717005947561c3835aa393192cba096a32e0601ac0164d718092011c0d747258a1e136a170c31b2955071e1708bff038e0ab439286f50c9235c443f94030a3e472462191d50ad2314a8eac4e509221c04374871b0f2622644168849093a41841ae958d2d3248fc03d83bf004649fc20683cf18494726ab28d709d43139437497329ae32be41708d7d17fe124438086e915fe059c6b886070c02145c425884f26b25b6c5bc4d7189220ab4a144d4da47e5854a0e472597fe0ab43808af905c21ba438d96230a0a1c946ba8d731a9a21fc27285ed1ae2566cb7391c910d6228c75085988e4b588c5ff82ad0e022be417086e90e36159cb4f886b114659bc43f85ed18aa16fc8ea8c4309ca1c9415e859918a559be24882ad0dd21c042b39429913221243fb9428ac472be4b1195651ae9588e2488bff055a1c0457c86e90ace22643fb88492852559638b9760a853124457f81670a2e182c90c830716f13a8615e8724994f5b24b7e4af98dd22ffc37d841989220ab420c47e3860e5992170cbff05c21ba41568c530922519c54e87d590925f0a2e8c2411b550b260fe87f70fc60b22170c87f18b6071c17086f5280659bc28f42e185c221fc2e88bff062e0ab46218c510faa506c1518f2b18251f5638d85050df6310c5c78ea10cc21f522e8c71b0a0a2ffc18b86fb0a7a471c2728af919ed0b865ff83170cca15c40e386450e821c64a148ca7292a0e3429b85d10b5e563cabc81e30c560f1437d86e9171e304c62884910c72159c170545982620734bb854298572329e37d8bff184a2be618b97788f7f16e438092d710c6166415e8720857314dc06597e0818301e406093ee838f5dbc15c87bf055a0c54a2c8af917ba35ec9dd8d532eda1efc9dd8d530cea12449f587150a7650a4ab28d08801f003c0e34af9aede0ae4a2c87bf2c46329c9dd871b0a0a0ab438086e915f222d4b9d848f09ca22642908ec8994f1ba465356238dd2588c9f5866d0e2a14ecbc786310e9222d445794292eb9516615687010f7e1ba438d885b10fe591c248850528b2139429d84910a423b2444c884920c2144c0b38acea8b3353ca2c9756ae271c0427296b3057e12ba3dfc6e90e020c5cb898d80838f1efc0e2c1c500be071ab89d71309220ab445a88af1132466c303979d2d515db66bc85692fb95cee45a8863116e4d546a78d510b320af4b9d4af98dd25e54bef856915f15c4ebca8afe994f0c545ed8bd90c62) (ReplayFast.packedGroup 6 0x148490242d3855a003c29a974305a6046463585b90b9231c2169c2ad0e02003c3748897106a5d0c16985b102d62a7c2b5976d17220c549af456b855e046462e42d38b62139437485770d8216d4168816905a6305a29ac00f055a1ba4380889910920ae429a856b1536311437a93cb2eb915ae15c800f0ad631242e4c667243515ae38082ad0dd222643fb82b915f230443fa93cb060a1b0c5289271171914d638082ad112e21ac193921b0a664f0c43f866717a63584bea8d6685c30a54b6c41f383e62202169c6672ad90b4638a942f2e890abe2dc85b518bd05a662e94db18cd059662494db18890466336921a801f1244007867b0dd2492438082ad02d20b4c17094ab0a6a22d4457882f10c62264a339255055e2004250849d0e461c7c304856b074e0b442e488751552269c185811905da05943bc4535a77a5e5456442e1a4920b8463c82d3001e0ae4924871b0a6a159c2b48ed11db614142ab8c6529ae31b229ac00f05a605a437492490e020ab4ba185b11552307c687980485a7492415c84e5189d05a615c86e924921c0438d82ad02d21f5429a850505a62aa229ac6e90faa1c04156800f24925a9495a82ad15220c5429a8a808fab229c0b482b924921c0438d82ad170614147688b1d0dd222643ea4b83a9d2003a453c16905721ba492487010e360ab445385051da2226442497c31551229e00786e924921c0415696a527f10b8615c9249189d0b4e170979482d3003c15c92490e020ab427484e5038e2bdcb5293a517a9003e24886e924921c04156800f11320b4c45a8168801f003c0e384e90e360ae42828ed085a7492463c800f038e13a43748701055a226442b82d32e864924453980317061bd4324856c97073384a958d86914f0ab437487010f2620b444b88a305a6003c0e3864d114e1bd4b1148a789d21ba438088a3106a49241568b8329b6229c5844b83914620d49248701055a2c5c453d7132aa50b4e00781c709d21c6c15c85050dd2492438082ad1ad22bdc1698d6f05c205a2169c6e909d2536c1698d5a8adb13a46c642d38c92059c6c2416b8dea192475041698e925e543188b16801f0b4c92484910dd21c04156953b1706492415c84910a7e1ba438082ad03aa229c30486070ad615b471d8c4f001e472428b88a3109e5b8cb59935906260b3c17683050691003e0b3816b02d22434484800e914f1ba444c88970f262124451885f105a338c45397872fde1bd43249622afdf3384b7c97feaf0f2bdcb7c8cd899c72c5cb7c8ce2aa77492438082ad2a76365c58e9553062a603aa9dd249057212443748701055a146ca018c4f09ca600292cc6492e8144ae96692189a1f19145a1824124d60c1440d9787173607ac528912b244d339e03b848494d70f1c92c484580ee121a3bdc32712490ae6bb082b88e431954228868685731ba49248701055a0ae495a8aa885a70ab438086e9256a49242488909121a1d1c58b86310e9222d4457889923360abc303856b2d5205ac0b4877b0f760b4c2908eda85a714fc0ea97f2857329ac24886e924921c041568721038e13a4a9d8d0f05a6339caa996f9108a0c544248d1f17ea519c15c8d949a1f1914687553b8c8e343e37492490e020ab4554955302ce0c548e48b9b11465fec40d47218e021ba42488a6b24920ab4a74852d0e422c742928d0e8e4307549248701055a1c84a9d95532f330c545cd553ba4922aa2390c6450dd21c6c151881b06460d342d882cf04720b6c3908151114606cc0b191c8a9d3492438082ad2d4a53a458e93a517e953a624886e924921c0415693f98a361fd476d830511321fdc5288b9a94d7124437492490e020ab4bf781c714d6147ca9d9403163a343e67396f91db64fe2535d7ef3012071c27487010dd2124492482ad0c9a343ca7494db14d6554c0b383151b0a2f8a535c64d0e8212443808a9116125e64b948b1110921c648308a6b15b553a69248701055a2fbc58b93a5862a554a687c6e9300e059c8e4885511464b146c2980b1a1d361624897291092145c37a860729d1343e6c385b91b0a0ae468784512749602e24886e90ace16fc2da88991b1e212415c90611a31601e27484910dd22c5ca6d8b090dea53a4b94856910922c4483082b915b55fbe24886e924921c0415697ef300e2e0e6cb8b1d19ce059c1e496f910962124427889926b218045c15807a4920ab4c058c6524d60c145548c1f1686059cc03580b8922492438082ad18e62be460f57efb0160c5492497ef1b2e2c74c07cbf502ce5b1c68f865507965c74c06c84b109e4d645c1d6db17055fbe38086e909224924156851b280660040ea852d2fdd602e9248701055a554c554580784825bba95ac16709225e5445a88af256a2262bccc7010b725f549ffd3ff25895ca632486f509d21ba441788632e515dfe1ae85b127995d8638b83272ec153a627484911b1b1ba4b4f980685a74924a7485670ad236346ca977f05a65e6468f54e98e021ba42489249055a1e4c1694a6b871a19bc94994e903c616ba169ca6714d613a4374885311420b4a528c2ad14a160269248c78b00f1e4c451882d2e535ca4962580598ca1b0460f553b8dd2601496288a9114621f4b4f85670bf618046c3953b19c1601624884e90b62600c6c38ce10b7221146c294951a1d600e37485bf0d82338ac00cc7318ca))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4985459d8f0e4bc42ce585fa12a3c8412c90aab0bb071c62b51c59fee471424d91b6b0b7144c957948eb0b34354902854123f9615ec268f60b0ab14b40ea9770b0a70c3446c53cf874e4f3aab9c6fb0dd26004a199572b0a36004391584f8bd217ac041584da1aa05fc0ba901102464232b04c60f2c11612e232843ea7131b949c45849a3fe47dc20d8faab08f01b40348506a5a319a40268047079e4b42c22c54310aa610e981934cb0830f2c982583f87660ef421e583d8baa5c9abcac63f2f2960ee024804d09bd60e609c813b1f7560de29b81b2ac5f0134b1752cfa59e2042921c3cb248638141655835a53e135abdac8c7245d275632e89d49caf0c2412083190cc2395a9d6c63f061a1d2a9a1c3172e3d4bce1e5934d275a108a177c4932f6a4d0c17788c125e541a62499068ae570f3cb95583387620e4a165c70905950b2638582c8b06315c438c838d0cde5e3c37085af2a4210ca6f7cdef05d90fa635d86af0d6a1af493243e387d217f41f154e58ae215bc2f94e579cae60c435994e4b0631d9c3568e56b05f0c5cabd582d861218fc12087fb1172059c3a586b305d91e462b38639078e1e424eac31514a207f44ea827084970ac41258302b0571adc3b357b38bde466c24997b3258d0b2e32d82caa96b049c6ec94b4b053024401652518d7e1adc18c925124dd35fec008d7f09c635b2c13c1b3012e06da20ec46929e90aee15d841cacfb00acac785f2a7ff0ddca6e47c98f9209825c8c567172105a61e781688b871c042da93ff2cf915f61af85c30af94436333910cb04b22d443184890e02139c249841d0e460aeca3754458a665112c11c16724316086332958eb03f0ed41c857fb8ace5feac0ec25d1eb9606e290920cb03318a42045817a2c215e48755815abce49fac09c52d0d921b0c27d813109b160460078cb2b01f003c65c580b860a0bf2c04c639014e3b42a11c63f06360c34a115807a4923252c02c0e301ba0982bcfc1d50691209e4138460a867466ca1952fba0c24becbcf5803814e3d82c00c4e9038d5ffe4328af8aff718ec71f57f58cbe19845cf57f38ca619845e257ef8df65f3ca63955ea967138ca5957c384824862764c3091d915f0618b8ba8af2b08fc90e578784865c82aaed3d520c12e461b0863917214d5e2999336894b12441b084a49723112c53545cd8792124431c83610ace55749879353109621244328815110e20bc57c83e707c21964252821f075603740a285cc902f0d8440b8b9093770ab44dd9356aecf029c7a844198e0e1062baec70524994906381924c90e716cc44e47d788a221cc3eb9240aea303dc243484190822be286fc53b21bd5d16154834cab830c9cae057438e0e3b22b89c295254d501e0b19406ae0718c443956d18fae1d32a03d6cd255e501a45ec66104860c6418588bd1a1d5ace0188035094d5ac61c384deacd3003c60153898dfa18c42dc9388acbb18c42cc88690e91588eb348e7cac170cb4ae0c5330ee5538637d94e12f9d350632a8657178134de69b8d410b6a34f269cd5c11a7136262dc85b31b1121463798850a6bb177c35448518cce1c3c9ae45cd90a21732ab6d7cf249f1154927555da61e219c5c85553887a4ece1d98392a73f18f435b86ad27664e7a9aec6430bbe58149b285890d424d7439b553b84b63d82a95c3bf2c1553a61e49304a90f19cc90d52b38c82029c95951418a764502a33c705233617bc3b286032485510e193911ea85f0c9ca3d541587964fe632f9304a7db1bec3b253bd82ba020c1d993a5877a10fa9b9c3bf27e14d7e45785ef264d4bd60658440a56b08a40f18279040d4a7604380baa3931bc43ad50d1a18a434424d8fd0a0030f2432080a707ca0e8ca4f4edb816a02dcb4896c32962008403b81252d613b4657c8361102d1f2e05386410f953a868308c309d1f02d4b48824d060139a61e493ec9c77008403b81249c130924a214d8daece22ba6c3d3112ab9361696d82270b55351e2b797c09a1f1bb4bca4ce382fe5b42670c64b2e0504be034812e98bb1c14b9d4b918dde521a2cec7030b392e0e323975095f31bbc94e4a6d8dde351a4d3d2830106011c21f48a78c8e1a8a451c5b51b0d225ebb880e9036d22061838b4290af4004869484594a24dccbea42c9855a0b245284835804203323eac1350042043406681b48ef30c8c97a46c18ee61dd4361860f244917ee248946f0e9617ec2fe889910924852169c24314d90ae638a9744855f11e4207840b2a1a0f44b0f956c83e709045a1416b9092213c44c93590c120bb20b4c4670879059603f8844823319d490d400f8922003c3748701055a059445a811911310596bca947914dd04662fd86070dd25054007c2b90e3605940b481650ad2003c15c8edb023231342728ed10a9650dc635411982ca003c76d85690ace0ae438d811909ca3b442a593c3286e31740b5807d02be054c1068e8f1c120b04734416bacba142c1e093cc823305940078569057204646234169838e14142748ed082cb003c15c86e90e021c6c1568899112e1e4c42488a3105a0b4c0e3850509d24b1424e816502d25f0c55341698dd2225c45192c50b6213a441a889910ae05ac16881690cce1914bfa86a082d30abc0b4416586ba16c438082ad189a4f3462281650b6a15e462381f3220d15ae0bf879c8a6b) (ReplayFast.packedGroup 6 0x3440178eab1dba0dbc70b803f0172186431084411c2a106c2db927d1d5600f436786db0dba1b54363806d270e065470d45b79c2a0dbc70b95151c320ea436786db0ade15c42b983732c3e49841ed8e1d09b637c409f84ab19f216dc67d587b8c32184435058799d56603e076980f1db960ce91e87d8b0531dc429e580f880602dabd3c7392f3318642b786110ae217b4c4b86a6ab5f56bc770410180920434080563b876e49f2ad7c18f1c7934462b785711a2234342dbc5b30b6e1172083c10724fa01fc09255a58d9e1b6cad1c049009a136aacfc33f310d5346135829aa6e70ef4add4e078c221b1c3ad457d81e20ff405b41ef808e381a0f6c5710ae660ca090c3fd0a3d04062ba8573006e60a207fc22904fe4c5a005c08901b602a2002c7bd0fda1eec3e187a5028600c410e8121023a0b54002800b020203fc38086e90f1a07b40f787930c76217c2be533f811e4e4a752c29314aa0a3a4afc6190c2262244af987f0d45257e4af861110365eec751c22d30e1257e36786c71d4e257a74ac6cf0d8e61e439b4dfb8b6a567a4afcdfb0e6d228e2d887368fcb011c025829280cb0194748895f057a15c42ba87e512be0c4c03288a31dca1864311856f0ae237ec14582a31c0617b26fcc2c71bf1388e36786c70e6e1ce40ac984e97c75e1c45b495f97c6257c1998ea49c071b3c2b785710d8e61ec39b4a558ae215d4114820a949729540258a4a97df2fbc7134a4b8c32188c1948a4b14ab1b7452a495f92be0c8c4518e029c0f00e42ba8573012e041c0164e038c32188c1458dfb1d45228e03286cf0c221b1c2d8881b0e6e228a4afc95f173537ee2b88575045a082a5f1c95f17c63a541918b9a97c7257c36e8be3173650d4c494df79bee381c2ca8dfa9a97186431197a697df380c7114be38c2256ba4afc26512be07f4c53495f8ae215d43f2c20f1cd50a36c078d4a80cb0a34772828d0c321844c428bef12be62145f182cf0c461b742b88295066e0bec0328d8f19661976385865d062a1f92032c23526e6057c16d8be30d8e1844912828d0c321a8403283bd13524b924afd885267e08d49b9815f05b631cc363861117c648949b9828d0c321a8440d82a700ca0ef44af9268a67f6214308828d0c322fbe3518c7297c70a347728ea72b460cc419e828d267e2f8c5f5ce6b315a3a925f1c56f0ae22fac5f785b317c54dce14686cf0d8e1cd4a689372ab471864311833d06620a2aa68c28d0c22186435186dd267e188c19b82fb0d8e1d74c51537391463b92730ce611d5d362e9b98e2e9147362c2b7857118de228c6c743ada9a20eb41d58ebaa9a35344767436f8ade15cc1b74e619d82165473053739c46165471c52eda5da3b929b3c6370dd658ec9714ea78ae215d450e4e4b9d4e15e472552ed9cd6165475b4a5594565a4a517cee51d5615e472a4a2b82da05bc97648418dde21023bfcded2b46387a146d8a10e6615bc2b8877f27e20efc1468a55067e15941988a2b303e08e44c291750c42188c36e861126ce0c445178302a6cf62842b785710efe4fc41df8a2b303e08e44c29175051a1ccc36393cb148a02dcc474a55b14215bc2b8877f27e20efc515981f047226148ba828d0e661844363922531461b1c30892250c42188c36e82fb06020ce42b28a2fa71e620a4f9d79918151dfec5087330c221b1c9b393730efe0b64153989531551dfe36786190c421b6c2b88049008e013452a844109b627cc3bf8a2ea6cf62842f4828d0e6615c42ba82390416186430886a71d5a364c9b395a50ae2012452a895f2a3207f45178e631bee12ac72f55a5b14217a414686190c221a9c24089a524d14d9e14686190c22628435384810ae215d411c820b0c461b1c9b3828b05b20cc4c55428d851a316a9b9c56f0ae24dca146c28d31514dce1df95a4851b628439985710aea08e410586190c4615bc30886c705b24dcc19b833106724d9c14692251d6603ac1df952927e14dce2b885750472082c30c86230ade0a2cc5282a326e562b61338e7ab1574894a9458a9b14e15c42ba8239041639ac0fe8b9ab14f15c463658a5b1421ccc31186dd0c221b1c759833f244a0becc51d8931d3562862b8856f047217cc03f82dab13f03bcc4ed5f924fd250649f8941309d626e1e09896a0af415c0bf81751bb5626611c9870b12f08dca7258958c32184419e86a6a67f1864308933eb12731e45a183091815624630c86110d4d623e3108611081a3b146de8eab250a623a420c63710814a169428decb11f0f7c6684e219b46389412c8e20ae7b15d42b9806f2e7962361168208a0af415c6ee588b84524c5a721c21d0442390ac44c5710aea0a941518208b10f1b3c36387389cbb39042bc8e5c9c5b38b471058858ade15c463285b318d9345632886551a29620e2068524b103395473d82591b7961fe1169316b03f15bc2b896ab80f601e42f84d938ae215ccc0f4d8b8ae2362c2df85b31b25362e2b785712d56362ac3ec6851cf53aa672785791d5161ee39c83c12729572e08695cab0f31b3c2b785710d8e17b4116873930ef0f042f85875abee61ce1de848ab0cf619c62b5871877e5392a4dc4f9293561be30b861f0d4561b62958772b0d72c4458d85b9162d61a606c814102fe0702c33c1c71a65619637d92faa6370ef498d5863a21e45dc12c8f64b0c3)) (q (ReplayFast.packedGroup 6 0xdbc1d681050ade15cc0448ebb011e56c40ab8db102463864afa92611bfd023e04495c71d62023c0828eab1dba0dbc75d80e11d9e15bc2b995bf1bce00c4a8187bd06e6100c0e58db0811f3aac76e836f020a06ec75940899d563b741b78105011e041436a811d1d563b741b783ad2b8e07bc08381490ade15cc27880310f124dbc1b98eab1dba0dbc08285412b5205241ed84031b5e05fc0449637034a373a278c1050daa150408e8eab1dba0dbc1d695c703de0524167856f0ae6569cad8815706e639342788daf07b6172e3c4936f0b951b56755856f0ae6431c7558edd06de04140478edd1d560dbc1d6811d2b8e1b540f7810502920b3c3c787a709e236f43c4936f0b9621ec6f1928d1c2921ee1b7887b02ae048c70f487b9bca376c20d8dc1034a37a23d3cd111d551e3e76e8eab06de0eb408e95c703de04140a4856f0ae600c43c687bd039656c46de41cb820a05fc0e546d583de04140a482cf1d560dbc01e856f0ae649f41b9806d00fe100cad984f10f12018c9b7882b08b63abc6d785cb1c9a385c0bf80ab2c6e000c6e784ab2b9637f22e5c1752c1913c6019802f301d07be753963a81fb05cc07e408f819e56d4ad9808f2c39041e755856f00a604147558edd06de3b0407095ad02920eb475a804503de36e401781071d1507be7558d111db904767558edd0ade15cc0f7811d09e256c46dc40fd81fa1e9a278ceab1dba07bc08e86cf0d8e1cec08295cd06de0eb42b7857306e6014c1ed84031b5a36c46d78da9008a1c742a080e118ae146c27892611b3a00c44808e790b9513c66d680451b621b3c36d84db1b3e12ac51384f283df15bc2ba821103de089410f81f51c8907be10885710aea3a3410b820b1ccd047636a81052b9a3aac76e836f075a0474083810501b200bc755856f00a613c475a4107820a3aac0bf81751bd6041c70e411d820a3aac08e81ef02fe05d46ef81071c2107be7558edd06de047436a810501b200bcae683ad19f213c4740411d8daa041406c802f0d9e1b1c39d95cd1d563b741b783ad0ade15cc08e878f1bce49f41b9805300fe0f6c75881232a0638643cb817503dd1e3e08280d9005e3aac2b7871d120205d40c1805318ae0dbc2b7857324fa0dcc03f83db0a3639342e580452b2649846f145cb8ade15c4031878f105621ec230845b0d0236242e58d9114da5d7a6c4cd891cc31bb4aae4e4d9bca048c70b49018e3a2404082411d8daa041406c802f0d9e1b1c39d95cd1d563b741b783ad02fe33e408e871d12032404745411d823a3ac236ac1052b9a3aac76e836f075a15bcad68e4d2b4e1b54742811d00a63ac208ec225020a05fc06c802f1d560114a818797005e1e243d2856f0ae60dcc1ed80ab000e047236ac1051d563b741b795ad1c9a569c0bf95a901b200bc36786c70e7657341d6803d0db615c42a08e830e3a089404495c71d5e0114a8187890f2e1e94a7c84e30daa49f46e7806d0102572ca0084db1cc2357aa7cd4f9034237f2ae3ccf91d550226082817f1d563b741b780d92b92022467c8eae81130224017856f0ae6540c3cb90c70155393608280d9005e57347558edd06de15bc2b9927d06e6014c03f83db02465724044817501561e5c72695031d6215047574e4d9c9a0894ae340af8f2a02ba6e8c47d303d07be0559637011237440f78e18b01f36944fe8da89c9b089410f8e8313fa3932b1dc0450086397aae6c1492b8b051c742531784224c5c4d755b581c257129b8c1c71869396e76795cd1d6937e672d8df91cfd384e2b88e1326e237ec2df8c66a18f0f6c1b94105820a38f48638dd6ab5f153c77053878aea15cc023808f005a1b6c36e81910316045a9b8c5712b6a384a863c1991dc1240e02392e48b6f1a8469f41058b6e0414755927d076e15c420a929f0ae615bcb0f89032a2a1b3c363987b0e6a2c2a481cec108363ad2471c8e32492240a67dc08705352b469768a22820b16dc0828eab2c763aac2b785732c3e02e430c8621218e110475a86190ade18442b88ad319f62b42863c6190c4218442b8929f08863e94350936d1a7d041675581052c763b1236ac56f0ae60dcc75e83db080658dc6d744d58ade15c434f9394820b0ddc2db80b90c3218842248441020a3aac1bb856f0ae6587c2b88ad30ade2b4430c86111c72362c2d98ad514aa1a92082ceab301e3aac2db862106ee186405c844908820414a8a818f0d9e1b6c26a818913322b32082ceab06ee188430c80b908921104474803d26e2041436780b90db61b1c47486dd007a1b549c3856f0ae6587ca8a8acb032a13545668ecd09ca1cd456b410586ee1b3c36d856f0ae6545408284db159a2664863854f06e62b2c56783db09c61e746d850c79d9612ac700505786121d2a67dc5b30d422b522dbceab2b5e16dc67d8e351a2315bc2b995b099f700fc05c86cf0c3218842b785730d8e368c017905701a2545471a8e3306de33e452290c71c62110471783732c3e389c39d841b07b638e40a5871d1a2116dead78eab0ade15ccc3c8edd2a2a0dbc67c85b719f6587cc3d98291d3605f46de58298d9e1b1c52283410e72386ea888c6f1be33b94c3e8ec499f73aac05c8edd19f216dc67d862106de186422086cf1be2153c0cd98289be337a40bc8db699f733e4a8a86cf0db613540ca84da99f315bc02945b79b42) (q (ReplayFast.packedGroup 6 0x28de1218daa93d707fc4a249bb8dda22c249dc70725c124ce332983c925f1b944cb49218dda18f49ea930e923b4cf412dd2a92a5907fe0ff825b10bf51a44bb425b933e15444c1885f122a25dc187825b0de24894326896b06c201c40378037007a01cc03a976711b1217e4b18a5910be267c12d86f10eba263a42fca5903fe0c5c12d830510be59949ac88c9123a27ac2a88a3d13764c7c51b491d860a07fcb3287f7055a1c1c4bb85670dde5d5a42fca5903fe0c5c3838977006e00f449d892f12665db42d88a4f10be2be448e8b832ef2248252cca59122929b622a91e094b307fcc1781ff00e201bc0398075118248ac3f188d8925f24ec2a8892e949f25dc3778567055a07fc3839556948f1c1c7644a298ca61a22513c6452391280e320931293f71bbc2e649eb807a291c3138a58937f05d40b98f0293771754bb649b5a86622ba12dc977136a096c96981fe9367280c00789b2936b096c509946903fd096e48a825b133d218638389ba84b7154412d8983132e21844bb89b50fea25aa4dac071007601d42879801220e25dc0ff8071006e01d428798012fde263c1518f5d04b245b2430c30f132e07fc924896284b7267c4da8997122a25dc00783610aa207fc01b803d00e601d44b1831d061e4f8c365875d0bee263c481865310c23d3c12d919e936b267c4d8c551130526b632f88849207260c480c5bf131d21ee32994e8907b0a8c2cd47d78d6e4cf23d6c6430b211e9e24986312a8907fe0ff92791349156e31887d6864b0d840538f2e83ff07fc192855a8f1f3bec7e381751f791cee0a38fe08dfb032cb189678864b07fc038801700ea0c9450981190a1e27ec9dd832f278627dc43f853b09ce281c1c987a713b90c9619286fd0232315a37ec3250232071a192c07100ea14fc28786fd0e761e3c0078075002e12a41c784e9135a0c9443f89b50f4f0de48f9478f801e4eec4d8473b8a764f0a37ec07100de004c00b807300ea0c949e1927110fe1c5c93d8a4f072604d451484e30a7627ac1bc913b208a0b1c8dd46d58dfa16e496241ff83fe2692195c6e52acd07fe0ff924b00e619d41958249002a0694149887f0415156e50d8a65001e26fa2a8c6f524b10dee1a88063101e53cc1bd44f181d25e2a222c16d05665a4a21cc0eb076210b4aed8390853309a414c442981ae58ca1b7c7ad038107d6c2e8ade83df141490241eda3be106c8ec405f9c1607bc0fa844503ea017ca8f965907fa10a402f81f52cb20ff4067927f00324e3ca8f843903de00dc2b7857529c6072c52a84f1035207b41b78e8689e3072c36786c7077a0574972833b0e6e122c0dc85372b3910e602f81f52cb20ff4a8f81ef068610a673a80d51ba507d60f7805f087213c40fa8429006e4e1a278c08906ba18843088409295a3af406b8dd283eb07bc02f94b1087207bc044835d0d9e186436d86c703ea146c2ac854f0e7213643b78065250a30cc61e9431187d07d60fa81ef0a4213be30886c7068248920fac05f2a3e07d221cc1ef00be033cb12951a88530d0c0fad5b91b92035c7394061885207d202fcdbd00be036c0688dc9020e38940cc8e7680bf018402f81a903da041c044835d0ade15c40e5843914aa0d0c6f98e331c72362c71784ab1aae27f47164439820e29545f784ef1c160b04735436f8d9e1b1c39d843906dd13be52a833b1bf110e6044835d0ade0b0472f8e671cba12ac38e8d5883531b3c36d81a909b50dbe74282c11cc501860308dbc80bf36f406e8ec500be36f406d80d1019e0ef40f7815d06de372402383ad0872122c27784d500e60044a008d4b019913be36786db2a16066426f44d58c321844c2786a288730dbc6de80db01a237242178e7686df07bc02f8dbd01a20dbc1d68dd686df0d0c21c81cb14aa37dc1b784d51baa37342ca8dc686df29542b7803b09de0dbc4c144ef9cce0b0474644398ae229541a184391312135602381cb02ba0ef436786db0d8e3b9c39b950b09be240c21795068873370c6e382c11b9507be0838e3c80bf36f4083805f00c215742ab8e3480c30374762405f9b7a037436786db00be136c26c852903ea3b1202fcdbd020e07bc21c806109aa017c6f9855b1c011356719855b1d950186044835d0c421844208855b1c79017e29f80db01a2041c02f8061011215bc2b884451b8a389471781cb01fe0d442558d8b06fa334c6ab880b06c220f427744458ab63b7221ccdbd01ba041c7188ebd0a9e3afa0f7cdbd01a203742b8857303da0e5c6e784391d7d06a61d89518820f018404480d901a6041c0f795b31b36072c07f8db91b4e0eb46d683510b2a06a46cf86d51b42040c26a84f106fa1114acc44f1875a36b425484ab1b6e36c42a883bd02b2141a26ac1ef01b206a46cf80612b66034c6cd810701fe369c0e58db9075a36b42ca84d501120d4402380cf1b3a13c42558db1077a4c541608da88dab06946db44f1ac521f6226ac0890ade15c401d8a370af236920d4c1ef01b2034c6cd81a91b6d07be06981ef1bad0eb621681f486df02241ae8e4b0b2a3972148c707055a0bba0fac5710ae60a420f7d33f020d072e1df84d4823b0d441bd410781be39ea044ceab2a2a3aac2b785732c3e0222082c6cf0d8e5e9a047c56f0aea3964a7189ae81130224108811d0ade15d40fa8ea7135d022608e8eab1dba) (ReplayFast.packedGroup 6 0x7fe1d981fe84ff09fc27849cf8e1e582a38bc71730d9273624b91d49397194c6a049c781a24a724d9c04120a526c60ab81590e7926963779688932f18d4aa542af8c8e0aba4c7d27d2521114e32a8452931700d4af746d59316263c32687f517f648945ff89970d861bc46058c07124a1dc4938887f180a19cc5c28c0317f20a5c36a4997932e262c4c7864d17f648948e984910de2301c37d98012eea472c5fc85370a09267e1178346932f262c3fa898f97ee2a4c053803d1e91262e8ce926b2b2207dc87d968f04ae4574b2782fd05fe1b2c30b922493130c34554498386164eba4bed7cf21ba54ca392c6f100d20134024806d0d861b2439249798c1e1854220497786c2477214cc21527ce0a624b8c149028e1c8a433d30f10ce2be2499c8ad17051a5e0b995dc80df191c4998f110ae203cc74e957500de4ad494a869692d717647494963802249a24aec0112a5525363838653062e5a7cbdb45cb805e172a002c14301b205fc0029298928b0e8c01a80e1028e1e224a0c02f01a21df249fc0d901c23d6a49bc64102ce0904b6b492f86f2537248ac6ff0caa0de42dc890b8b2e1db63b6841e8dab195422885b90daa555434749038c9a1bc439e833d24490ca6065867706524fea480c6e526612376018802f1ded220e1e38655083d09a613582692261217e7c68f8704ce3e5241fc635047e0a5c12f48399fe205fc7a14777804a00a40b8476b82ea4a622f8c0eb29fd0d8e1d283628baf035406d8ef08b6b00cca53403982ea00e22a8c455089a3222253c6f10b6216cc39a87111805127e25386b1093d121e3fd9359262222ec994851687b300440419315046e1cda1c9c01101ee499c98a8736864b19c4b5e822706a50c8632185df2ca90826008804926ed07fe261814f00520e4a03ad1c11e8a0f7c8db40738dda4f54b544071ae4230c2037c6470cca11dc2eb86a0807b52c4b61834a807300bc06c883e802f0c9c43f40158f9a22dc3a74013864e59fa008c011131e00e44d2806f002e01d4009801512fa00f44bc83270eee21fc2458971071e2624228837923d900f601c97611349005600980392b822692009c011131e07fc4a28039134a005403980750e2a1c3c1048989132e17d480c4011922a01cc0388039134a0f6416d8011133e24bc4cb81ff002a081c4a28325060a004c31f823f007a121c4b1832110fe591c4c4813503fa15444c186432e81154603980750aee16d42f9903111060afc89a44878022267c0ff8945055a0c5470643d980720f62192c039064a0f66a2189a4864b01c403982db122a00444cf8039134a01c4037807300ea614c03981ff002a081c8be9129057a0c9c8ce403d8d8600e43bd89a48077455c79b825d21d500de12189d48023240c008832712061c3c3788837006e15443a08071002600540398075223e51ec43f87710be2186439a82b5252e141a008c8dd120620dc4b18903106e004c008816702e200dc03880750a1e265c4be897709d2422201bc741007207fc008801700761bc4b21876b0ace00dc32291c9064a121c032895d13ae217c31c883912b627c41ec8663007a1124535823d047e1a5c51e403daaea00f241cc76b0076590c01c848713ae18e401b890b064a01c403785b11da2029c4a0403d8072294c0ff895d00de004400b803d00ea03344f8839103da20e49878713109628b49aa88ff83fa0b2a0f6c1ed1f3120e62a5930f0e6a212c2d897fe890f00ec01b864523921bc4387911f2cea199c2a6854b0d4e0cdc39c4325807600dc01c8325143500de3b5803b2c86154401c806f002e01cc03a80371436272c506870f273a23fc4ee8487140e0e442f8844d0b66526c8f5837913ed00de3b5803b2c8600e40ff806f00e620e44ae89d714be242c49f82a9052e00da41cc76b0076590c378855103fe01cc03a870f273a23fc2f8873509c2240441c9353129924069a989c6907300ec38788ff0cc620e247fd39d03fe005400b80750cda26c241cc49100761c3c3b596430de2154403980750be21cd4a4d84e126a627444e68839139d1dae01d8551007201c4037807300ea29242fbc70f2b810c9638793568077154401d8a43007201cc038806f00ea15445248837136500ee0ff894500722404532803b0ed6274c50986ef2aa100ee48088ff18de284c03980750aa217dc0ff806f007600f41548937052e00dc4e9851b22e2457c2bc90e6806f00dc01e8324920325dc480890380722692480c6e70aa2240caa8807300ea17dc48083611315240e2a8807100e601d452c85f72ec2142c481896b12f2146c9014a598ed625aa51ec0390d46199c49f49eb8c8a199c35149b1a86e14ac1c7958e90bf00e44eb83611435146618c82430a311dae28d9098807327ac01c8a590072217c4d8806f03fe01cc15485510e8200dc0088015007600f403a891521d63cdcc0b825d22f2455c2f8830f147a258c127896b0c9a4a4c3b54a59931e0a5c48a4a4f82f241b201cc03913d6245401b803b149e258c18d831f2d1d293e01c891500e201bc0398075060e236242fc85f133d00e642f899f00e200e401e80750aa2293cab58ff12342260c4bb8361093625ac8d487f50a1d28f64f5823f0cc223744b18a3d2db1293e4f5830f11ba4b044b14a3d86324d443e3476b93d60c64330876b11824c0c4bb906112e1)))) (q (q (ReplayFast.packedGroup 6 0x2f921aac3bb06aa0dc2465c9f3062e0c6c5c2445f81c21c8c38f897108bd220e32a84510b0118063018601282d1e6630a861d07e6579cb0c43dfac1e0f7c3cc48758ade1bcc3704867a84a5ed242ed77d2f692166433942d26a52146425884f26b25b6a421c0310282037c3be4833865a512a40bc7110ba61bcc39b4805876210b4b244801897614f23fec16724711ed6ab586450f691f3e35f82e88f97059c17447b7861e30123dac7110baa3a7419e93968f670c3c3fa479bae0e5b3a039c3cb00e65b3c2ff966c8f27059c4c145cf8cd21914350459d8e821994322862a8b2b1914353447388e653d22c5d23d2c0d16062a188590d0d128e9d081672cd90fe60e881cd01050f9e32087cd102a029c92e42e5852e5afa0c3c3d106b5031e32587450c560934670802c802b261c00083f9060a00544ce879b018e18fc48940c7818e2604466898d10a2177c32189a31036250c9af874e818f19ec1f38969130225ec3a788b90f6e22dc3e682e50b62236c379864b0b1633840178031030e058c06384a30066248c41f8950818f089c18e824904960c0c0f8925f056601ac14480c700590b963a788b7115e21f42f787210f0e25bc4d1870f2ab500564c383f9060a00bc0198031002a24144dc893904820b9452b86350b010b96a218a1714cd005600a88d51232232c2b48033006a4d9c49682e5127a49e43878851122224c4318874f21be22dcbc3891e85cb0b943fe44f58c6252dcbe342e5805e00c42ff82430e9e244445788b924f217bc3db893d263e0b940c34015802a1814120823f129249e44de87030a11005631f802f006600521f3c02f006600d431e874f116e20543e683e70c16098c49484f512610fe6182830f07f1160e2ef86a087f325d446d83f912c116060b382630f9e061a27ac02f006a3722258d1112202165487144a38dda26aca0f952c87f300bc01881670f661ed40c341d38dde54ba0e7c1cf03a6020a1b5c89d25e24e42171c6592a81017607782a88003261c2c080011339015e0ea853127e6015c2b140018f96000402e42c5b08621aa02ec5f71345016e08595d880af11ac4b14001930e160c3e5800100ae016c38188cf0cb201744e282c313ce4cf4460932f2e06276a161c6f30bbe5a84b398d110a06371202ec02f006618f497089e70bbe190c40d891f129e0c6c11f8767118a1f34131830d11cd016e3e589870b06000402b89750dda01644c386590e0615a402d8491135620b4417919b0bde1e4c45a921529121d9c15585fd02c60b8c189874b301626da02dc9870e064cf4461882f0dda26aa02cc5df2bbd015e4f28a010ad21c0c32c86ed00ae016440088c280b34cf451d846f03aa254a02bc0350062138427c8a1f091e128c41685ef10661e4c3b382c3095d00062c18001102e2802000c9870f96246c1bc86590e064e4446293550b2e16c44618489103e167447586f30b0600bc01889350002015c441805913922344325836b298648fc7aa900307f226c48f6868522ca355c4a840598912123c16296e880af14fc02b805900ba016c2e78957100a21743de884309620b1c0e481d506464302000c7cb130e0de432c8703272223149aa85970b6210542c1800100ae017402d802f0cf6189c321881b0b9e22b443a8f5526f256ac05d8f9e858b0b1425944b180b2017425984b1091e13d249ac31b14a5246e475924113e923ae27c871326ca26343c3825b0dda25d240bc6ed13564ce483047cb930e28442c08a630dda26ac41788b528f224d22c1c9870b02160c4ce46398e660d3a2c1c033006a4d9a2c0c9950b02372c01780311302236c4ba926b060a0c3ca4e816712c11606b2185810c7218ec48d4581805e00cc6e58581102e248a2c0cdcb0b020c1418788eb006600d43e588090b061ecc4b048eb805e00cc40b88ea8b03372cab5802f006600d4a4f88171026282c40485809b97590c4b44581806600d42d985809b9311541f14dc78d7e0bb23dac7b51003124441788008f671acc358802f0062059c0c3934f0f6526ae24888008f3718dc910879b1355371616c873c935700cc01a86eb0b05005600a82628017036c10a89ab00152076106820f010200ac1c844d58e120de432d83cb0926207420f4011802213526e1c0111c453706008931a949700445254a2b802228aa6dcc011309d36de008962e90a3004442846ab80221aaa6d8c0112779269e00889a69b5f0044a404dad80225f926d4c0112e91369e0089676871700441c54da5802249da6d0c01126f9367e00895ea9b3b00449334d9b802255f26c8c011295d362e00893849b130044a644d5980224e026abc0112789352e0088e649a8300447734d1180224b9267cc0112645334e008930096bb00449474b4780224a0a016c0110059020e008808294eb19845034a6b9e66459c1ef915e94a707f4529437b87360dea532cb4716ba0c2c53a4a5f9e86096487a4a5986365f02529c2cb25e23172521c20d289e08b439e4a3d839e4ab2516c011077a4d6a50dc53f2ae5265e32b89968ed7051c3b542ef8e0a0bba509c6392e5928360e39806940f1c14b1149f78dda5d7a4f8c6eb2955220e226888293bb1d147044429807e10a24ebc63f20ad274e3309250883b0f3c20e44a58dde12924e8c6391da1205e31c881689e31b94b2e42c9862a0b2208ec39b0239) (ReplayFast.packedGroup 6 0x4202214c21d04b2036c14e87db0fda0b52005d0ef1fca46148c38f3b20ea44848a68045073a09640bc800a80e34654ab589390de201c4389873929720d8c27f825f0aee0b4caa485e90bd619ec38d8429066a0d0487c915b043a0b543f787dd120609647a384310032585a214c2d30de201c438987392ad624e451394b906c61fcc27f84a904be15dcaa485e90bd619ec38d88072186424c85f821d06660b5485487ef0fba240c12c8f1f07fa547c86684291f01240e48b829d019e020a403c25f0aee0b4caa485e9221e24e438d956b0f6a0054187821d05aa1fa43f587a90f4a1a5c84791d30eee067c1c887d912051fcea5c901486c70d8c0a181471ff20cd47e74363a2fe3f9419a8141216101c63f98071026e04a41b18fe5028a462a1b1c1430296402a038c7410f6a55ac3228a2705a61fcc14285e9072a0f6c49c871b00e20cd40aa91b922663fe48de917f238e085c1a882d509360d8c40387ee80e31ed4b3a889b127201c48e98323033e423c0b38a9b15522a5c541893515410a162f58285041901c64a78070850b5eec49e83eb0509253e6ec8129024e01dc010884383625cd406640718f6a55ac49c889b04be0b4cb3a85e9072a15dcaa485eb07b601c23f9d64305a617a4283815d02a604dcab594b90f6a0e54b3a825f0aee55242f583db113624e4038c71b002a191433d80710af70c8c49e42858cd6257c1424071841a1fcc4d98567060a253c890918322fe3f9485891852072084c2bd833301f60e6c8a688432576037c3d4824113164d2c9ee812d109a01c24a7c21d12060b04899913d22724284199839b22320b5406f95010fdd240e10e89b3207e4124812904306660e6c81a82d501be4a8a3f9d0ef21c20b0481442d3944e590c12f89392ad60c3c4a782d312064e5c39e8713297214f43f98957810201f428347f38aee07e43f98333066a1aa41fe910f0ace255c2bc90c31ffa460c0028f4c92af435c8099193000a3d8a481c2d705b20cfc198833d0d5211dc23e80830ffb57f4afc81711ae11fce8dc91d10af243e2169c94f144e590c12f85770ace24e4ab583f508061aa4152833d06820ccc48181f9272e52e4389853d1ff243e485f917f000a3d1a12fc89b127255ac51383050fe60c842ef93cd03d60b4c4b4824102ce1ff43fc87fb0f9a4c444ab83f526ba0a5412f89718bfa14524abc89b12d224e4169956b144e1fcc32285df0ffa1fec9888305279a0d7419081eb0ff20f9c0b3897112ae234c65d49578bbe0c84aef895692e35c7428f95df181925a644d897104860b4c49c956b060a059c4b482ea92e31fcc32285df10362c7a4b4c7f30bbe253c5a19359119219143f985df103624e43da8969263e2ca24b4c96911350b4e32287f30bbe206cab5889b05a624e418292bd0f6a1fcc32285df1036253c5549359119224e44b8931f151525c644d87f30bbe253c55489698e0e4d64464979a8fe72a7c59c889b127255ac0b387fd0ff64c443f9911f0666522428a83c90796332c7958cec8fe72ce444d89390ffa1fec98887f302ce522469d47f38f6a24e444d8b3912d22b8469a87f30ff925be12086410c1925a654f889b12722596248894382ce219a44dc89b0bbe250cab5830f1801250e44d85b1128655ac18787b5180624e451386f1165a2a4ca218c0b12c21c0c24897752f6a147c5fc93110a225f14795860b170a2524b894961a79660245fb489baad60c3c4a78c0b128655ac18787b5180624e4381896112ca0c145968a93113612445fb977528fa2fe24b2c703144e3004248977517f251f4aef851e92c355ac18781eb25b630044a1956b061e1ed460187030c8a206c49c871b002a25849cb87130dde19ec4b28b85165a2ff411f89350b9a2fe4a3e8bf692c30cf435186692ef22fe24abc957067a497c39e802b2dc1255e35486a3076e19a41b68485005601e40f84951879214442498bfc929f55ac4f58333223d25260fe8b84928755ac1878bfa927b17a433582a32f76522c23e8047127924e6189911f2ad60c3c32287b5127217a4465866b05465eeca45804701d624f66dc8963039a0d3249cc313223e55ac18786451036232a498c315165524b6915930302ce59c4289860b1b8d24a60e681d11b71076680894b92409075e0ec81d7125236e4280855d0d5524a60ec81d71b3636e423f957e924707f4921491f8dda5eaa48cc24306320baa488c16706160c5c9144071986201c4ba340c7818e1ecc41b8c1f061e0c7c0ea83491686024c5228aa9014e3c0c7a1856d83023c82063c56d018d22a618787018a3e5eb21adc38906b515b61ed831f061e147c3af40c7906e0c3c0638c771222307a063c7010e360c3c18f891b2b2220dc4d48c5b183e3104a6584913002031c632856d286a0bec9658b9b049a22a42e1802d18e631b43ae86c31b5260846278505071214f49d3456d906e0c3c36582ab0eba536c63940c7906e0c3c6208491063e246cac889a919a6193403286f51232031c63692cb0ad20aac2b6491b856605b417e48a98b7e557c31788a910fa0b945a149199352334c24880650dea031cb94866f10923a82489c6e930a1244637893aa920b21f417248eb840e08ac116873691cf48c43b086cb2951236e30686bd2ddd235603f944691a3058cbe1463d8c7a550c9d048cfa9be3182466c6590ca6)) (q (ReplayFast.packedGroup 6 0xacc91b888f0e721cd41a185b114522234498825d04aa394c84a90fd243a060c1ee8ac292633d447ae8f211e06126c0c08ae0911f10a429f83130ab2155c27c854b29de0d24b0d888f12623ca47a88f5b1e423c0c786821f074603840c0814100823a2a498c25d221d223e888825d1ecd21ce378800b244a4eac935880724620c4c00887e9007a25d4439855909f2152c1a4961b242121ce18986f1275600f43f48807001648949358903002225d414a862d0c2e24f443980c705fe194c5148163111a222c98185ef0eca1adc289487392061bc40059231275649ac912860f0c2a185c3168313007a1fa440388730e720b6414a967f1816194c49c88c50f0e300c2ed97171aae232a439c2950da61c4c388872905f64e541a48c03077e0ed42a78651126210f4344888f25ae2fe4439844d18f924f68888f670e7a1cd412e83430da61c4486d82fb127a300a4bac6f124620c4c912861724d64eac2d889470e6a129c4b7c6d305f5251eb2285590a964d847a890fd04ba0b767a890c5030629ba008d7e1129e159c16f82dd0c1e0c4cb3f862d12de251c00889750ca65b5a4bac881150125be1838969862e2aa24a7d7e7167115e612e85791671251e18b8c40927b2ce45a78a710b66060c8d9493990fa1a2460249319eb644148d3825d1659245e03d8081055115462a88c7f08a231ea481c31306960754403489ba0da421c3429090900f1bc43f6d3ab05a51fa6189926b03f20b5c4cf47e5860e25ba36ac0c719651a5e7d089c71eb5172e30b860f0fc915ee18d8b2089e70c5c4984429806a00cc0178f2486c70d8c656831517bd0d8e18b831b17450b860b397ca85a7147c9184011862e0c540084299863e1b52142c7110de219242e98d4c84bf147ca01421383c21642082c7110ba63612008cb5924f22c8a005ca270022097c44d89392ad60c1432287b5001604145998a6f16761bbc24896f902ce0ab438596e2820b090408287f9257904163e68213020a308454c82e11d5904164328af9134a16c44ad8a968017002c12f856711361ed45978241182e303c08286ef055a1c2cbf642138c76159c1e397f92e165fec636927917250416ab5889b12720c1495e40118a3e002e12f857712721c6cab587b5002a0c3c322867b0e820f6c005841508da4b44795846728fa5a54be2833d06820ccc6889549026e00440448e7f1c8e38acc4581051d3e041c7d2963b043a0e8c22e40118cd254fcb5b8b832c3e0094015824e8017289cb21825f0aee24e438d956b0f6a005418786450de21d0416985e92a92002ca788729067e0cc419e8a45050a447c8e9853d0532004489b90c12396010c0a4854121f63fec8df915d2386084c1cf80df07fa4ac49a540118e821bc43da956b061e0b4c2f4800b0e521c6c513893929e20cfc198833d0c8a590c142911f23a614f414c84a9002244bc84d912d222a0e7c0a480df1cd90046169800b29e255ac19e8331223e590c38d87b5002a24e412f85772a921d048e9853d00221bc418785e90e520a6452285eb06c613ca008c2d92b4a62446e8801086c712a436f836309b600ac1048371019e10a2279c7410de21ed4ab5830f05a617a400587290e36005449c825f0aee5524a78833f0662590c88f91d30a7a0a642548a4505b217ac37083550852033c4b195f92dee35c2214c043237e10a487b8ff3236a084c0a2839f09e510a61cd804321f63fec8e582132dbd0d8e36f82b50266136a14cc4c70722364cb874071805200ac15a400b8c8a590c51382d300161bc42bd956b061e17ac2f487410f6a24e444d825f06c604a42e58807066606ac21485670e3600541829443034e06b429e82850e261ce44008903019e11f403886a70806193c30c929705560a64120863b05ce1fe49ac888711920f2c618931f18510a6653781671daa010c837901b20e23ddc833983907360a622e5c57b0bd217ac1828335223e07444814429801610a410e956b061e590c16985eb0bd21bc42bd88070fda24e409485cb0e360b543f587a50fd21ea40d59443034e14f425487d9204e1a5c80e4903810623644a392c11351201e1a682a70ffa34423f9d5f92bfa05c23f6c7412c86289c16986f10af604a43da864503560a143edcfdb05823ee22e5c143027a051c0a585cb066a06ac7d745cba23e3ecc7fa84bf0a7910a651386f12c8615ec12f857705a655242f485eb0f6a19143a0842907fa627c35386670a7a1c4c39c84bf050a438c160902a885310a4038c2a708fa01c2214d643144e510c29e86f10e261ce425f857b06c6097c2bb82d32a9217a42f5956b061e19143da8741010657e4afe804702e210a40388341066606ba214c57b0bd217ac041801d0d260fac214457ba88614f438984ff0e7110a62f485eb311a510c29e87130e7213fc25f95f9049e18ac6fa82c11c810d8e16986450f6a15ea038c2d32c86097c2bb956b061e191437887410d4e186433384130a7a587c1aa87132e1d002e12f857705a655242f48a2707b624e438d956b0f6a005418786450cf61d04038961f00a60fd420183ef24fa0094014802b0eee5eec1278127311a18ac1b18695001610a487c90ff22063c9c82f90e1066a01141ce80dd042e172c8494429843a10a48ad91631e6a41ac8b48335008a0e7406e85cb215110a610e84291eb23d4c0718045073a) (q (ReplayFast.packedGroup 6 0xc963fd93112fc50b4e1e7866f08810a66ac281b90366039c04141e783ce093c142c0210569097e120829713a909560b386552fc60f2c425884f26b25b6c17682431649015e02b8011061e2fecbb0825483e707cc60c425580ae0044182800b166630ecb7e8c4080af0b4c02b82552ec2307a12ac00b05a6004402b8c19061e2fdc14c8213860a5bf20e9c8530a8d015e02b82d305321c4c008800b0de21904109923704aa0d8412f93a903a62a8c3db8c73014e527c40892550fc5074e005801105320b4c02b87130de2084c91b825504be4ea41b086ef061e0c1422a8285014e0f8c40988092e1a074c2d8949518da5bf4601428580ae002c008829905a61c4c3788213246e095412f93a9061e0c1455496fd1525097e1b0853f090629b429f848306c202243a08aa30f6e30ac053824108962e447a589770c9e02d43ac95e684ab015c169829900220c3c182800b18be300454f825527525bf463242558482317c22a86410a7e120c61387d10caa0f1c4088ec32619084e02b853f05a6097a02bc011061e015c5ff82d305321c4c008830f060a002c378874110da13e42d8873906620cf45498967180a2fdc1e480a713a230043248589050a084c43a8963180650e42b497310b22265c0ee97911709015e16982990e260044378832509f21ce419887170482004418783050016129402b860718e60954b84405792da307c18b84910e0e5dd402b8c0c8c0f029c31a824107925be40b3884b109e20543e6935907ca5b6433f96da894b238455484910e0e0c5cbba8057152d0c9614c824105a60c946098a9d0a3e500cb7c8c510cfa212a192c00b18a90b4e005964305a63154008830f2c860b4c5ff82d32c865d8462d83172c860b4c0088305094a19348e4849102ce0a64bb08c5b04821d04b8d82eb0f365c043e387fb184a1f4c98883cf0a6e145c30382ad129a1bbc628856f10b22e3c33b92d5064a18aa42cc83f10f207ac1a98c52894b0b4cb218a9c864b0fd4123973085f3012c116808285a70b4c14c8011061e0c140058aa315265d84b7e8aa885a71bc40088713064a0a64187830500160b4c17c8c0506db059c120836c85f30cfc252976118161c1c17c92fb11822fe498185372912160680a817321b1129e06593ee894b0904182816706db5d4c90c42d38de20044389864d05320c3c0058741272e4fdc1b685b10e261ce42708305094e18d427f816705a6216445581bb094a194c2c044a5aec218d4389873909fe16c44d484a51b3a1fe41a6887d06460b945cd48ab82ce1c4c39c84e1278121661929009210e3b143d88777022a05c40488019013e10347ad961f02fe179cbc681d1219d0b4e0b384912ec21c4c39c84ff09c2112422882d3186225cc43393c1248e0c4c0dd8b891aae0d32169d7610c6a0f3c29b92d5287e0b4c2528b9b120a1fe2169c16705a6491c5c944a78c6a1244bb08c0b0ca6220c2c08bf908920f3c29b92d5287e2e1460182e50e0650cc44544a582ce5f0a1b6cc050922059cbb08c7304aa219a192d4b9148a1ce2109c0712d720db4109429985322ce4192976116850c96008830f165a002c59e83050ca60c9451b8b1e864b00441878b2d14de0c141928b3b05a724b44608786853300441878b2d0dde5d8420c8b4283e75bf460f40138792198411f88ab10962314c15851080230a6437892250c1e07cc0088013168500460058b3d0022194c1698b330df24f5a169d26b16721bc442c8b3283e707cc37892250c2e24c414c801100160b4c61d8c0504822a8cbf0970885a70a64008926b05a6129412084a7186e2a7c4a79708894f09041e486f1244a183c2b384a71532059c18387e528ae194c62044a7848219f4425930e894b0f24378926b17fe30045fd84910dde0d8454989611406129c40984e12e710a6614c84a492630c7c17f429980221bc49d5893112720a645fb49398de24eac0b38a94894b24e449841f382c6004437893ab03e65ed44339311092212920f9c6f12756002c4c18c7303e6307a4c1c6f1244a183c00941f3818e1bc4912860f24d607ca4c0c493256507ce0b1801318ca310460596cd109607cc33e497b8e0a4f5a4bac1e103ed0b4e37893ab0a7e0b4a4a3c1150dc224f6a1581709273004437893ab181e1244a448867109e031c9ac8bf704824ae2498c6f127562cba481c6570caa19445dc489f892612445b0488f830a060c7e7487388e211ac04148078dde31923ffca73150229f453b86530e0e4f5a3f4c7ff23fd1296b3d851487bb11542258ad485bb2bec560844d159d0ace2ac850684bb0c6c5414255862e3012129cf411fde05fc85c403d86c2212c4248815105e527c0c284a48023240c3f483130de24eac912860f2cfe48c4005880700220c4cbde8ff121ea00f47a18e990a7e0954129825d2176153c8d8425d82fe2a8c5548a951532194c44f959a84ab0c4cbde8ff1007a3d0c12a8343217605fc537425586265e7a008c313100e1bc491887e9275600f4935800b04aa317c008855909f2152c1a4961b128e4842008c6f1275649ac91286170626002c01e89030022095462f8c0505f61b4c91b87390e6a0d0c2d8825d2d020b741b08b5484bb2a8c61d980918310956378800b244a4eac9358903100e48c41898011052a1fa401e862d0c2e21cc59c8c01018e0beca5a86530da6) (ReplayFast.packedGroup 6 0x230c46393052f961f3441787850c16151c0b981752e32127c13186ef06ba07ac2c88c0086db194c33f42ef9686302c1b68aa8842703146208011061e2fec1098b3284ab19dc97a41f382ce0bba07ecd572fa50316008800b0f6e00440058057060a03f2038c317263d004e02b8011060a002c167833100e2004c06280fd98e63124baa8aa2818b49e443f8c6705922e52009c01300e2004419882cf00ae0c3c1828b3514de0314baa8b42818b49e443f8878802703140388011067a0cc418281f3002649e4b3f86730482608c3fd931101fa41845c440fd852e0c548ae40758ca60b82009c1f300e20904062801100261d6402b8305055a03f412a8075100e313c632848f0e1a159c44c87f72515095607e807103e60314008833d06620b5c1678057060a1bc46278c6d0ad20b243288b9b04aa316c9e587e5183d095663684e306ea0954618437588a2135212ac677094d07ce008830f00161924038801106620b3c182927910fe2a0c1648aa0818b01c40088331059e0c14062825503e62bac93c887f150a0b24571425596d249e443f8b2505922d8a0f9c0c500e2015c0088305048207cc69682ad020907ce0388011067a0cc4167830524f259fc43f8673055a07cc12a8bb483e7090431a8297062a0b245288e7119de5c843fc40c580e20c5c062410582ce0bb44cd8e7c818b01c40088305018a5bf453b40c5818a03f603882130021031602b807100220c144268b6080eb1bc403a407180220c3c0388bfa80eb174c0829427247e19bc30940718022291419f833d0662015c1878305001601c493c967f10fe513c3398c0315262cb45fe8c05170a2fe44a48635047e0a5c16590971faa21ac0bf87c880e3004402b830f001601c46058bfd10f63012038c011148a0cfc1988057061e002c6058a9317ee2ff460286530e0e590c2478bff2f8e138ca1997cb1186214c0b184890a8e514c0b9812b1ff624c4465401381fa004419886f10eb6183cb3f864d061e004c5fb8317183d004ea0186f10eb6193400995e100220c3c0388bfb27a23002038d4030de21d6c32680132bc20044198860f2cfe01c462093d118c901c618b80fc8027004419886f10eb6183ca01864d0c22291419f82d900ae0c3c3a080132c8a1cac39986e1050a02d4038850707660ef42d48375217a01d454a407180221bc43ad864d061e1d0430880130e561b8414280b500e20b5ca0181f9148a59147e987330662183cb3f8617067e0cf416c80570016140406281f305160dd485e8a83152a1b8414296450e36112c09a82b5003a0e3c6e087cb035d0e3e05a838e88971b8414280b52c8a1c6c00d9521022a06bc6e0838f94d61ffc11f829715ca524458b88fd0b9a2c0a1bac0110de21d6c326830f0e821844009872b0dc20a1405a844b06e90a160118284818b183c2d585a903ca2d741c788eb018a134a225c7410de21d6c30880130e561b8400883310c1e59fc3268617067a0b5c18781f3051621d4008830f06621bc43ad860f2cfe600c173c4f3102507ce0f2820a8027004c07ec0110662473a009c00b00221bc43ad940300261d04187864d089603f4b5580b703e503f60058011061e015c16b82d906620cf419f86f10eb6183cb3f80130e521d0430884a528061b8403880fd0bb65c5c4b187cb0fc503f6394860f0aca0efc9f8971712ba21cc075838f09a6502a009c6f10e6a1c4400980fd05ce1bc400883310eb6183cb3f8a45061e5dec620831717f50dd600883310de21d6c307967f061e25a454942e78de20044198875b0c9a291419f91c505ce42f454c42e7acb2159461a40fd80220cc48e786f10e6a1c4400982d70022500c0fc86f10eb61934522833f067a0b6402b82e72d2202d405b9659004a008403d80cf21aa5dec90281352be203f2173c01303e7004419886f10eb6183cb3f8a4505ce5dec0f942e780220cfc16c985683e700441878c41062e2aba009c6f10eb6185c3078011067a0cc416b94030c9a0dcc015820b05160cfc1ba83b70aca01ec05b967f148a0c3c005801306c642f432440138022500c378875b0c9a0dcc18783310c2e183c19e82d70056082c145967f002607cc60584a30da907ce02b8011060a0b9c0f946d580220c3c18b8bf6894700441878057001624e438388cd0eca2304981895085cf0c5442c41f380220c3c43a401380ae0044187830503e6004c1738b5116562a045b882ad0486128a173c3c92f6a4c449d0851514f2059c5a5401383e6015c008830f060a002c173864107925ed4988851127421aec0098ba12dfa2f3a173c1f300ae0044187800b05ce1b546528ab908aa2602173c305055a090417387fb2622361c9d08af6927b009c092493980220c3c6054931835e06cc065853c920b150484348ab88aa4aca43ccb1f16760b24596444b8e52112a43acc1f17ee0c645c3485989e6090418b82ad1522128c5ea48138af62d420f9c011061e0c1400581f290135a344d347e3853206bc061853c8fb715a43f24161839a05823e9c0e901051f463ed8fe681fb15040a4916b2096421c88291ed2012086c020839f01f91f2e08a893c8e2f42cc8c68541231119fe15683170e0e1d9c460922b0f9519f6329976e8c930c145518a9315525bf453745899ebe422c0bc900e83e72cbc0f98bf6894b0b64394952288970d74aa380892e1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7630797f08edf2654448455ba26e449415f90328aa70b1c16091808aa3147457144d58f3a3d8216fc5330cf6496c56185050ede13848a0851f2466154419382dd10fe528484291a323820b7c54e84d5155e2ab42ad8ab08aa3147c92d85510ede288ca5680b300420c9c1a481af02be04d22a8c76f0cf6154c282925b00162b0c8a083270a3a52848e791ad211a47f416f855096fb1ccc5714b7ba1aa2d5e8d6817721190f6607783d896ab3cdc7b386851eb52ca64c09200963f2c7c7ef476f8ede2c8e2998504963f405c34290089627409c85982c121452be609d8f61017e3ea23b7d4b90edd2b8e8fe91730d0a483a561c3bd09191dbe3b785332282147c33d848314f20b748fe476f8a66002c0f383c10e1e1dbc30f819b067e1cdc3658ac186060c4255dc0e907b12a2e7ef8685202d2a16867900902e6421a403c80721a929e680890d502e6423242fc89b14e605cc804426f8bba020a134c26910be09bc8ac4a73a50242aa51bd4412a392516010894488035454200498b8286262a4a2c9450361288e5118a371e7e05d483d4a3782ee28da536ca6d214d29be02090469407280c7b44a6d9e6605fc7ee4a6b8c2218842044875ab22246c43a4a63849a00b252fc6231d4909be137911694af1b94ab74a5397ee11545ff4a4f82fe0b724b4c04112d1271603d80770a151e5e4e2879721ca087c8a74807a5b23f040ba8efe87bf057c16d400d900e00341ef8f0f1f7528ee11b87d2946f060c7894a23a16e3c740be905a943f3c240bf8fb6815f02bc94c426984d2217a50dc11505e6027250bccbf1a0a32fc2268cda94230c9c0d94a0b9fd205cc83c49b1941626c47e64a0badaa060c0c08efe9363338c78e49818cf6282a1eec98113610b7633d82dd07ba114455d4a0bab422c4a501c17f1de12806b0181b683bf077c0fb49f58ca634523ffc7ff18ad27ce0a9960293d718c431a8b5689ab300c65184d5191d279eade822f13cb508437049a3806200d40178efc8b83268c2e04969808a25a24d8c9b11f5e04f47e249db8cf65e1422897ea842b08441068214938b1e5c4e249a381be268a2e0c9a301c6036c78d4033806200cc0178ef88b7717042e285bb1b05275629d95aa937326e41c849d18c2e60624dcc5732e1d26de02089b6928300d40708940932f01044dc499581be2652448c891132926060a089969123038c4c047978446086c11089c921e107760f8802b03ba53ea05fc087253222443dd82971f0902a6043802f0f1a02fc3cb8297015127164e289c98422565c10a49c5843a0894874494187463a2a12bc257167102fe4a09379017d26e60228043205926de021803f1ee126ce0258229010505160a1814523191cee12f873a81bb03740708f20927f24fc06e8f20930f261c62b49b18286050409c901e8fa7011c3e949ab935648041d091ec93570eac1ce91f8934b034406e8f8a9347268c06c80e11e61268e78b80dd2149267e67c92568d231a447bd80d11e2d26764ce899f01ba035c775499f9e3603447be499d81b203840698eee90f7050c43d4997828e04ec7d840e5808e03940414995a9a62dec7c549878b725e5a348c0d901a63bb2286c3c10a191a3e34885f90d1d260e91086eb29b125460a08950930303547be43af809a0ebc0414977804204d24b9c141038125b62df85b316f925a601f8f7292c3035406d8eea92bb0544b014951828a04e4810494f827605247da494d81e212324a2c15302691e963d28944929300d4a0244ab8956288a49cc15d2c2124c63088621081923ae20d95e50f460472466c8cd2296086c87648cd843a08848734215919a23ac1118215224523ae46691130432453a466c217044a088488d4899a24a08548a8489183824dec05d487b844a5cba43cc21d05a921d6a32802c90b3124450d4813b0ba34c2403c00d030622423ffcc6f08aa114466247f78e32136a3f1c31b17b51f2e053949e8f1f0c7cac843df82f605f477b400d9c921e3a003cdbf0936001c00683de8f93330c8308ccc8edf1dbc0cd87708f6f3bcc20d8f548dab3db420d90028cff087411090ea807700ec9c68a5e8ce7293c79b4649a4922c5a309c4e73089180611b8b468ba349240058c6e8b9b1804bbb45ab8c7e08fc1e586630b56221c42588b727061ac4a3c45ab8d761abcab444f183fa13c22d3c923180514be098816089e724a41a6441788a219541e5841f082e54b2253c5232359129609a81ae8947124c9f4934c889713e497f43e18a5e58021dbca4b13b90e3e319887d102a0f84bbf868686eb522495793d286cb194c1b2436d8c7e395a1b2c241061236aa177c0471b81098e0ef81f084bf05140a4814b1f89084e07883b72c25047e1d1836508b503ee25580fb023d079e0ae8506802301f42d3400b80220c9c005405783ce18aa009cb611a4e2f0c12f8d248017004c008870f27ee1bc439c927900ae002cb3f87730c1e47242a5925b0a0e01f40ae9744818b0a541a640118de2098c9e580c500220c14187821305de194c1b68bf70ba22cba1b6c011061e015c1ba8b3506da2ff21bac21300220c1418780c510f60bba1b6c213018a0044182830f2dfa0bba131c0c500160044182830f00ae084c177864904c60db45fe8bff09c6493cbe342638ca61bc41b68b2d17fa2fdc5ff8635091e193427197c7118a) (ReplayFast.packedGroup 6 0x3d402384fd12c6002c075873315150deeb64938e81eb005419f837b002a057c07a837b16fa00521bdc01507fe5ab41bd4683836e5a9c086802c87ff00540af83bd0a1e1cc4395837b07fe1a0c02484b90f563b7c76e89468d070cc40db4431882a162a1ffc1a115f10dee1988e2e8073598c28783bd15c50056a5c80152a3e00e200ac0150d0600e470a867b06f6384433d8e15007200543ca837b877a543c287815d0c35005601c951f149e00e419a868301da13fc27e801515160be48c891cf057a451200aca4f00720cd470a84ff09fa1c6c33d8a33129a2dcc1ff84150a6e56140dc843109860844b188457252600543b59011232245cc7d491f506f647923caca790ede43544b987b926f2013c8fe9011232245cc676879500620884227934a949f00e4a8f86831c2a38bc4f7c31f06211e5684694d51f511dae022803f1f390dee0a180d506f51a0e70387410072002cafb868302ba143c1de83b9288249fca5896c107a6193431546838016500c01c867b0d0652b4326875b0d861b243b589ef2b5614dc1e784090772014cabb476b877a543c216850f0a6e5cfa341c67b2806002cb798e151c2e186e29b8e1d03611546005850e89ab0564b284483808a29ba22bc61b0c4a111a01cd4b900710b763a786ed2f450a6653f924914e103d6b318ae28073388c07a8e150f2a0a6401c85512cc60574527403988160ee4287815d02a6201c0fa90d523fa46448b98f61211a414422b822100710a6607a8e1505ba13fc27e84d501ea38542058683032e06640c8848305311a0e26a834d035a483226ac0f51c2a135416e83db08161dac1dc962a89ab03d470a82dd01ea2b8ca868e1507b61dac27e951709fe138419a81d1051e0be41348ae30b6247f48b98ce309aa1a0c4418a888bcf1bcc2f387368f2b03d433d940300161e5216ed1fd19c60b723cad6f315c503d670a8e2301e9120e3898e010e6e179c1aa8e1881eb19ec07a8dfd09060f6c3b5c691211a435480891911ec258843ca876a9c7356dc029849709bd03d61de80f5091538d69e692db0772516ca104e2f835e12fc0da4e2d83460d32715c6c32ed13856906818f1c29388e29b920c9c3b14dc09884c3274a143a70cc05309bd385ec3a8ae2941b315c50698669c2b069c1a64e1182ba598c545458b9ec240447d4858b20a138368c89051058245122c5c58b0fb12be63488af89c135d8c26a4e018e261b2490984de95f35d8c86a8af922e537fe8ae9037057e45422d1c5a3103937f607598729bf337dc3a089469393188430c84428f2f27243cb44c5897a13140db4df78e8a520a3d5c7450f5525ce4b981c1028e3f8a3d5c2f514561b82056c0ad0fb11e863ec87a90f7225ca056c7ab0f5e4dbc3d080ad052e271a6fac2bf057a40ba6f9d19120a20afc8e74deba3fe54248bb4de7a0a6465415f91d289ab13547d44de5a386462415f904a981f500c1dc8c0f2c892fce33b97af2ca5296652c8bf3062a32da5f9ca5917e5238e471890e9bc74b7c9738a289bbf49840d94ddb8ae615c431086192aa5375e307861705151a168aa91af0d0a46926ead08b201e05cc8694dd3a8820c0a4bcc3cf12f210226e8d64f1361373e865900502fe3d5a6e5c62f0c6a2ce26e4c91b02492f5e7b48ef102f23de22d9cbd7052e16ca6e3c02324fd3716a2082fe9b8343547b08175211936fe1e0958d0bd936a61e092529b371bc49124d93864e0d325b9c3bd0aba543a4d2c0d701c63e3a4b6c9c52ee11dd64b68b388ee71dd43b947d581b6269216fcb7305be4f0c28289c5064e0f840ea977102a61f5241cc8392175361e1939600997f32fc5394d859d8e26564df89951f85360e196960b0eeb1dd436994969a9b3c340bf8fb89a6b087410b90e292c3002c188469192c21a42692d25b30e534560c181811e052be657c90509a0b050409d8fb887430e9c1d091da99db05040a38fe68aa319ec241855099c7423480881791ec12dce16f942e949f19ec2418a4e8b672ce42d98b7299c30d24591c23507bd0b7e591958b05bd336e825913f05824622131c2630c55305e7b390db02fe405a591cc17164532fe5aa817f163d305e2998c1692830224745894107363aba63fc9570551305e60b867b24b64504c3940d381a603647794bd9831e0d325ebcbd90b662f5a60bcc7f182e1ccc16f81a7031e32ea63fc70f05be069c3b8800b18fe148c65f4ccb82fe3cda661c16f056200b265fc70f05be069c0c7853b0ee254345274cbbac9e0d3260bc2df034e1c3c3b88c1718fe002cb278a8a98ff002c5d14c1785be305c92d94ea982f14ec60b800b0a3a293a62fd0cf1eb605fc8044a4fa1aa3d848fe8a4f2021305e0c782df8a660b7a607c40b0c9a500c20783d106e12f960f1820685bf0b7c33d925b30e645042824bb982e6060483e49d5879e594a178c2f12a490b7e282870f24b6611c16f92711772275400583270ee2303c4b183b917c9303e19385050016141438787710a42303c49c96c095171484571485f94e6226c42f81731515303e282870f0ee206bc0a9850707724fdc5f2c5212d812ee6282870f05be002c193877117471484a86467f8cfe22622fdc6ed0bf52e4e188834e92c3037c4b04ac38fa22b0c75c4b9182f205ec7a14b87aa3e06ba561c7d102e626560bf8f149123415481b86852095)) (q (ReplayFast.packedGroup 6 0x398205ec543017a214c35886ad28650a0ebda931120c230ba13dc63f1cc102f6b688542807332c418c8bec805f4bb451c4015802a00bcade856f0ae219ec19e83410666380c6a385bb0072022401a856f0ae219ec2548e551d2238f46a38ec5043e051c083898708aa02f42198ee0807319ec70183bd0d9e1b6c28781530daa253c1d6842f09bd00be01c8697005e005433d800b0daa388c3a087590a6e147c1e7827b2e5500e634b8283097a00e400a867b001649c436a42798fa64e2caca867880731a5c14194b904f212ec25f802f002a19ec1a083330016500c36a96f32852164433d94032de6138420580391b9e2ca201cc67b0ffe00e4bf78a16838307047f342798cf6005434b800b0daa0c3c199833d0e820a0c25e875729724a5c3ac8341097612fc01784e10a3e09e471a942907de10042c8d64f170d0fbe1dc83ef06e209ec3bb8e2e8803372c33d84132e9606bc13f8a0d158613544c0888284f312ec25e84b5078236a42c886710b5e0fbc13c84008b2308dc6d4965f0e3227942c847a18ce25d2a1e8c3d127265adc01295b72d811e5e7ad8ec3219e40248c4800522090a0e906851f0d2e002c3cb80150eb21d0433d86d504f6547c141827f0eae52e41999563061e0d0401783ef141a1e84b7393cd0f6e114426a861b8c3643623dbd2011eb6433c804817f13011e8600a867b078236a4b2f94750e32164425b89e68f2f1a5c3ab801506660d040db8e2f098a12e46fc43d187a2103a2b5c04715750f4e1e980cc807315ac01c8451198d0f461e896fa8eeb593c53c46d5922e0044287441b9f5247d48fe841b0b151a5e00a833d0666606c25f86738a4237ca30dd01502fe3d922dac52114f1168629097628b271b540bf87b68aa31c4c27f839284471bc4287402f8cf600541de876306820ccc01782230016143c03e853701ee06dc06582a88447005433d83bd0ec61484711402f877a054c2a884bf3035005601782230cf6164c6f883bd002a28842b785710aea002c0fb8ee531021dd22c9c67b002a00bca8a86c70c2215c41b78dbe813b1d6404e456b88aa00e2203cf9704ce09ac7c4437fa2a245ac7ef916522c226944c54041a0121a5cc19904a805f00bc020815d14e2598a179cffb1e9205e484140a98ce63f7a020c0a914e2297c00a851f002a29c401783c12b7602a433d966300fa17d40af834d2de6192c1ed82f30e32164c0a981370952069c0d18691009e14843a0875714361ec42cf866f0b4207c4c3a8cdb162600cc020984922ee2be4246839d06fd0b4e1c682d2815319ec00a802f14e2101c05444d595b62b5c9248aac880f0f04afb96632de6147c03e81530806101c2fa85210e821d5cc0a85910ce219bc06f95ab252e06c2054c0150a3e00bc538966302be0d34191867b078201f42fa96f309aa0054add864b015214843a087571586089c5f285a12e9a164226ac02f14e2054cb31448d844222620e0c17f1e7902b66658fde808312a402090ab1fa23c84813834d015a068c7c1404187ba0d340d180408277431447590c881bf08cca1040a987b60f7425480df21563c8406d80a881bf037c81b8f3720da036409d40df81be135424681c089ab037c7dc901d1e1a303cb10448d8f721ea43ec812d14fe040c77a442b9e061f6478640bf8fa205cc80e907705824192054cfd11e424174537902680831a448bb8f65017e3eaa017ca71002a00bc1de95bb0cf6288425495f730ea58b4287848d082a054c1fd83f50a6e010430d8691036e0bcc2b585210e821d5c05484c108565d2a020ca71005e19ecc3a8537002a0ef4afb848d07ea143c0a9815f292a58b4add8a21095210b47159715008238b426a456b8b6a409a26ac9950b6a3c1a020c981008103862b590da808345e482a90db202e037c3d0402f949e29c400a84a91bd600bc44880412bee13549c78b1f006204e43ec87af0f520384b16833f033606641cc87970efa26946f240e1963e29cc42f87b90062038406f81c0805f37ac5aa802f002a22440208a71095252e458f81390fb21ebc401962d067e06641cc87970faa4d22401c4a911222c7c3ec87a90f722d54c348a728f47547c9c781b88447148400a40bd808a1e240318803101e2dca054c22301523cdc8b29161017a3e3a111cf6723f247a405e8fac8153268c1d082230152000c0a08f031ffe3db405ec11d010e1e8c05e4003809e1e34001877d0f3e202c05e811d1f3502a602790031eaa2be47cf8141015115ae7b390170ad63eb2607d36f0f7661a25becf5102fe3ffa5b9c3512a0a0df257cd00302fe3d522dac8dd00823c847e890db2156431409c87d90446036c9e740e1a2d645e407083ab0efa16d410c90eb044e447253fc7b90f761ea49b795f3025929c600a836f8016148209dc13b02060dbc0964a6f8fb24dacb1046d9a6ea10fa02bc6d900ad10ce25d8eb68217042c2194a5fabee4e3a217c42f1bf9102e607840a949f12fc6f54a3382da330a4e6c5331b051cee0a0873a930718dc4c14879828621e24b9c2ad181511ce334847285cb18d417247218c621c824a7c61914bd1e660a0894e8c4b18943cc459d8ae216721b4c3d106d105a63348168921708c40f847958e26526a3b5c3d513990e4e1de839287ff14dcc1840f58cb6242a01ccd0b089a337a00ac015148a00540af8039002a) (q (ReplayFast.packedGroup 6 0x234a684763a35a54ec8b947298e5e1ca437043f7987e138c626435b8ec60fdc1ad488995fa2bfc576975d15bd220e0058879a6e2315a437c00b1419215e1488d8090832a7462c830d166d200ebe68bdc8fff2de418b8b4c8ffb53a466e42919aa632ac0b3829086cb2bf457f8a7b15660d9457d47f196ee09046558d811af6194c44a430998b22ffc1848b368fdf04fc3f743ed81e20fb23f7c14b203d1fae8569021058242723f0c237168e275415443edacb251041f640af81b202ba3eec31924dd060e86a81831ec11f6686a818120211f56bf08c048d2f1a5c63747d1963a262454047c98dda31023dbcc4109c6313a3cec0f129d51e2e37686eb186d1e1e124831d2c710a361468d988edf0c3459646d98926124469046d58ca65f2a358cd7f1a5a139c2718d4888fb11f423b80828d5b01fc67346a58a7a481a34bd8111a8910be2178b1a8c93185430e86a68c6f02241ae8e551cd628bc0ed462d8c461b7451592dc8c1f2fd418a8cb88887547c05a9659012a110a2f3c5e718dd17fe42b938f1ba917ee50f90228bcf192455a45cda11e3d940bc90148b771bec95345af94063dfa2d4cf2d1fb205fc84f45519fee41fc0bc8f4489e735f49248ca8898719a42ca442f885e2baa25fc64b2d3110463238629049a2744208847d24fd045e08b824b14c60c0a219c31f036510be0078ab8800b4424869918f201e3d7c76b80048837186430897990d41100624885cc87a319acb1e436d87820ef4352435f873a0e8c8eb42d587820ef435442a181120e9c1cd8eb484f3191c2194039801600e42908edc817b011c026843e8073002c01c80bd09fe13f413c428388261a8213cc33d054e34444d980490a42383201cc00b2ec202f401c8015068252e429082792a3e5d8c58b8ae528d22c5213cc3330a6e148420a84fd1c5e1b64b27951307b6382201cc0bd09fa1d8c01c94b90a4213fc27e84a905420a7c6ab989d0fa636dc024841a8073005418280391a8a350c1f78cf0807300e405e85210e260cf413c981b096a12fc25d82830e5a16a40048e0c85070ccc1a084ff0e2613f46fb856b1c5d09e601c80bd0a421d1419e84fd0ec60054270860f0cf2205c1e8842f080107660b3879a80735d8401c80bd09fe13f41a08333054e344415287fc8073002c05e84ff09fa005401c8d451a86325c5078d57178a0db45b24039817a13fc27e8015060a0d0419980390a6e076452d8d570505076627f871309fa0d7c27981631c5e15ac379888903b100e605e833306820054182827900721bb416a86f3287a2224633874b115e17bc3c38c7285ab5a9c27f871309fa15ac2a886d8807313f427f833306825a9c6ab8d97007232c44b28b1484f302f427e84ff06660d04b538d570e26005418288971dc6130c2d781631c5e1f4c13c95950c5a319c2b4828303b30b540ec42839b2e00e414145af8922522498888b9291e365c01c88668b230cb4ab244f38922616a26fc35d0c4d123665591f117b911ce239861510dd10ce20986a68817488431b8be287df4c1c984874c87c717bc91d43ada866214a1afc6b50d7a17ea16ac4910dda0b547308d19148e2d6a16ac5ff0c7e21845bf40bdaec202f213dc63f091907667308c8a817b0c14270843307c60eb40ec80bd03b20eb421983e30baa0c1461c9263166507661d6827b09fa1c4c21983ef060a13840ec86a90892137c54e835f116e2054628840b182507661d6827b09fa1c4c21983ef2c8a002c29394b909fe1c6c00a830509c217ac2ea87332a923f4c2d881d922e646448858221028621e416a87ef05f208343ee80cf25350eb613d84fd0e2610cc1f7800b187e002c270840085e309ac67d427b92c20f8c219830509c209ec1d682f1017b1aa422480bd1869123611f8d8c85e310cc1f1896104f60bc41d6c64700161c4c27e8a19075a1aa4c37881b08fa2f1c4b187370d960c7c29085e7063647321d6c00b14321ccc279427b8866191c74e8f2b0e2613fc27e830509c216441d686a91036112423e836f04f6137c24682d70662258ca2782ef04d22552246c7370de60d7c45b8b3718a630945c7863f0b5d09ee26f8a7b04f62b3a1d6c59112c20f8c21982f189fe13f41b787330bbe17ac795864701e6002c18284e1075a1a9c5d196c1313a03b41aa82f106990eb6224847d07590d7ea51922116710b568c89173228a123416a80430fd61fc43e194c503b609644c18f6106be547cc4e80f101da1dbc3c545918866191c74e8f2b07c6002c2c8881b0b761c0c6178b9906365de22f3c31f17b20c0a2ddc00b18d5164621989610e66002c4d084f289bf4e8ca4743e38e2610cc00584ff09fa0c144b08c790b22137c354844907de31045548b43294622dc40a8c65183e0d8405383e287df03cc379864307de575c2f344df8e66310426f806709e70c7c27945af847e5cda2c8c43312c21c4c27e85910d52229cc37847d0b5e0c84379873712c6007448545af80161c4c27e831f1352258c2908737069a1b2c181818f2d5a062471c879c8b2310cc4b08733063e26a427944df8bbe17ac2d88db9149221044ec4433802a10cc26f94691875137e005801518e110ce00a8c72885f0c14a4788af233624843e4440b86c21f82200cc1d26a6318a1f7c3210de6189ca10943a875b177c6dc80bd1462278c4ff892b0c76) (ReplayFast.packedGroup 6 0xc642d2891884b71b9412d97ce83cf18046568d811afa0c2c0f3460197fe315414885fb8e0e194c3b2830b257d16be24794fc83cf0ab449881e68b1f1bb424794611a1d16063768c3487e322bca9b4291862e0a421f6c6eb18a1025605b927f07da54741f88647012a102213dd63f1aa62f2c5b58d4f0dca09ec9d64005800a14122b6c9bf1e31134e0c2856c800b001419384d2800b002c0028888891b378471444279fe242ec0b9907c822f1c143818d4e800b001408b800b0a420a3ea5c8a7881a3008c952828e817f02fc5894005800a034457f88f115da12342138ab30e8a28ac29e8adf2eba2bf4ab58a2705ee54fc28f4427891a034457f8aed0e0a23c400281a702c6045c15684271512496c151858e891b03445768afb0b022bfa068c005034a069c08b984724b614f420a848d2b160684005858f0a42374419e964f07ba42f42d785fb0c020344b03448d82c612346999489262222e4a39800b1b0117e618586310ea512362fc836f000a14f4ac5925b034206940d38163022e002c9c789b1217a16bc2fd848d04ca166c19e83dd0c02271c068c0d126f21ee40e482bf215d180615f8f38891b12343f145f982c6002c1848965091b1b54246458f869a0b544b145858bf21d3a2c0c1630da912363298d530c624a82213d79b245a1f72002d42f00090d9628f96c3100d0ba62c0908e84a70ba412940ad815a42aa08ac7d92359001608b800b000a0c4c18f811506ca0ccc184848d084e1614a5c800c8b0b547c4a29392891b2bf45768ab32e3e2b7a213c00b0612562c153938f0666094a1b2c115000a0c7c005811705aa0d94246850702a605642c2842700161ffa2c2c1b12cce3caca56448d80160c221b2c11505aa001418f800b022e611c92d8963069e0c141b2842795fe2bf45768ab326862b7a1b2c11724b6562c00585210bfd04560028323022a496c63f42e9911e3c7c0c08f00822b045c08a8733069e001418f832306260c14300800b06ca215c31882e90e9e24c445785ef2af50ba631882e90e9e1acc35c88af0bde4b7c5ef93b119590456002831f022e0454213800b0a422dec1b2442792ae496c08a8005063e0c8c0058117060a14843008ae30b0a29e41b24115800a068c08a8117084e0d3c0af82d724b6141c6db93a4884f002c0028323063e058c189830512ca109c24686310d661ae4bb98972891b109c4b2863105d1109e2468d8085d31d3c45785ef24aa0ba4656957b195104566928005063e0c8c005811506620c24213450d913629cc0ba8b54884f1a143004115800a0c7c00581171725001608b96a70a1a0014396872707821ccc11b83490b1e0a8c34f80f30bbe175434d86951a22054c0d98897041a376c08a974b05ee0bd4aa481e91b5d03a650081b4800b143408b96a7001603a42c782a301e651f443a815302be06cc0db8349000a1a7439583630c5a0bdc213472b8a4e4732002c1172d4e1434074858f10ea51f4005815f0a4e056415380b70cd21a8432193990009163e074850d022e163c0af872b0e621fc42b580cb122d163e074850d022e24e4074850d022e163c0da80cb122e141a49cc1532f52004243ac2a5145a24aa074c50d01d20cf40058841021f14848d540e98a1a045c005858f036606d40a9813529da03a4ae88021021e0c0c06682a32a3e0d943ffc521100d163e4f98de68a1b045c28687330699143608b850d02be0b5c3f882ef0b1d1fc60da895d036d163e3548deb18a9143608b834c83cf1fc4a9b88af24aa0ba417682410ffd045e282811703a20ce41a184d303ce0b544bf896289a72604a3d41e7822e0b5c1a1800b06720cfc398873303ce611c49c83bd09a6063c2c782ff05fa21d4314850c8b1f0ef41848a8b12c9134e269959103e214842c78ae323c635ca269c3090d0a259208bc117063e14140058117066a066c269492b8cd202f430e983f0d55187630a861d0d4121fe14d8fa68c0335f457d8d5119522f6c38292448a1b1b7c9924117822e1412269c3092361045e08b800b3035045e4c18116888341048c082c1226d10de269933a822f14142868437068e07440c78199032a057443f82ff05fa372430f86290da61b7c08b8601088121fe005892b0a460c2443f492b8016079c49c8521076625e243fd19922f60afc81d450d886e063c0ae84e11316143429e82df10fe52844959685221a0c24253498b930214f24c3d19d22fa0afc81e4437886e260e1de81e69303138416f853b288621fc49549659afa35446bd8d31268632a24b0d33d0c6252da498c1671959045e39b81e7308e1b2c9928116886f10dc1b78504886f24c421b853d068206645f983b303cd10dea5c89310a7a063c21b8931068206644b289610a0a1c9c3548ae31afa2bec5ed831b0aa125864b0941903cd25961a0866f12c325844ab820c92c309a46718a8892ab19dca20828e886f24c429e8199086e03b40ae94b1079e11044ab8db6886f24c429e8199086e52c449c8978926314ec16f834109c221fc495944305aa542a495cd511a0e35dc38483790945248682691cb057e4632485c79912a23f2a10bc21704424472482c08906ba24c2050c24d0141229e67984e719d1226603f80770915225644a84e909c6312a44acc3309ce30f2448c90520b91fa679085411eb5178e3f490d88bc3178c2f08082811b)))) (q (q (ReplayFast.packedGroup 6 0x50dc6018245023214cca1b8903064e50dc60182c906f218c42b4826d0dca5e84434952c84db2ea438192f304da474a164cc8d09e22e7a122cc8b038f248c5d340d7822e01c42fb830b24365704327866d0cea1be406b8c6f0dca0ab434281c6806f00dc1648295059e364a0e3c2ad06162eec249831524c9035e185863101ae1b943a582ad0e85035e318830b0002035c45785f90e961abc679821917ce090c38140d78616466c92a8a51269a2ef2038c1c701ae01c46b48d6f194a340c6b189f506160f2c2b49537116e59ac5b8407181ae071c1228d011ac201c4651424581ae071c1228c9f30c2321a122c5fb19fa3574038d7e32622231c03840d7838e0fc406b8d951a3e299c65c8d9704330de432d87090ad2124c1e583631096212440f93550912108c20f8453113a12b42598681089e16f4b2b97872e6e1e7c12280ba81af0fc40e387cf1a3232cc18580d70a7631ba06bccb3061634646c783790cb61c2452e8a610e36124c1e5934d25e6128c42588492622207c9aa84891172107c44e82cb096648841d580d7043204fca6647cf8f9e324431889f719351f3e185849302ce54dc24388af2336145c305921887e30fc43e78d170cbe32c4be483628f9f071c1f889f50f9e610464747cf93ea1c143b288c126061f3c1b187e3860e29923e7c7050eca2304981849302ce145c3058daa87e3071ca3b8c030cb24b1c4609303269a4b1c95f830d14c9071e0e387cf194a35bc1858d6907e2340c1e5816728bd1f3e3e78d010cbe328c18b87070ece2304981971d1a551f3e3e78c9f19fa0c2c1f747cf8c6217ec9858c868f4f4924694474da49233520e3c1c7022d1bce35983ec8d3b1bb46104513855a1c343a1434582ee43620e3c1c7068a144c65c8d1f1b2e19540b383cb301a0d8a289c70d0de6323c32f85130ec90d161a2869d192232cc65b863114ad1a761a2869c82d70c2c156870d0926059c9a69273243205ac12086e517011a7618582ad0e1a1a7437294a50e8722bc8cd88b509265baa1a2c70d068a50c4a0a8c8c8de70ab4377c31703e51a761858c6f0f4e3472342c49302ce05ac1b1453b8dca4ee49a64513b0862302212d43118dd102e18d977486a7159c205424786220d220e3c493038d079e1858bfa838f079c0e3870d185e30241568c79187e318c9c886ef27f9079e0e381e7269a4c4445c88c725c64e4463241e7848e079c68c947107da322a123c30b17f1079ea9b88af0bde079cbe38c9083cf1c3415683ed13e231920eec5ef2f8d071e38886f3284e174c1a98817282608c40ee4117953a001608b8005106e045c13d8bff022e00140f380172886315c0e386450ef61b0cbc080c10a263482060c77b0d9e1b0c3fe83270cce1d0c40d97bb05460efc06083d1084a12140cc862b07ea364c12384bf2bd9144e24981670a26213c9ac8877171d079e08b81e704f714ec6c341e7800a1a7400281e70016315c0e38c9483cf00140f3800b18ae071c69881c71a5e071c0b3849319d60f2c28b8e052f41079e00b8116800b045c00287cf04f635e40f3874d022e354c68495811246200c5ee427b9082045c002868504f61d3629d95808db32e0c456816884f7045c34287e30e1e315c37287cf000a1d34457919b2b021b6413d88038f0e06949254685822e0014342853b0ffb0c9c42d4685822e1f8c3878c570dca1d34457919b0ffa1a1464e47fda3361a149a68c888fc700143bd81168f9f045c00287518e2a1dea3a7c7cf2dfd1a160b389710b0116ce0e38d30800b21e408b81e70e1e556c0028d7b1a62341c83093111172528c5ba400583ce1d3c29081170e1e556c196800524f2556430f86850b621cd439e86cb289a1bcc522833d067e0c0c57185b32d5a29b23a7c1170cda5562342cc430db2212c9aa86848db34d3461245818e9622bc8cd81670a2a144c30586bf1bdd0c26a1b97d51805079e62c8bff10f2045c184927903ce22bc8cd85810e9e059c36c969c8e9f0ab40b3874f1bde2f2c30595828e9f090c3a84117822e1d3c00581f48fb319bcb5d474f822e2222395c16b0a2d045e08b8c5a8e070f2c961934c8d730c7c18782fd0d961d72145c66129d1079e2c0874c822f220c38181e710821ae43238b370516354c31f94bb07de22bc67b85ef079e0edc5e586610eca47ec08b806f18ad0a2e0f38703166e0c7c39582490cd61e1c151859b0516547c29e822730c51cae0f38703166e1ae43828841063e1d14395816328ce22bca5d8a3517ba18b43308493260a4b1c1e283cb1186342424484672a7e09343a787538a425b723a7d51f2c2e06bcbfe812b297d1caebd988af2976200a35cc1e70e060c7c2918b370d72092433587870546166c145951f0a7a089c8b78f5f04b2442235ccc4310821ae43308b8e8d731c1435c469d8d3a3482381c88318861c0c420870512c23162381cd7b2eba34c235cd3450ff91a76005985c8d370eacb5a468598a6227461241e790de079a1f6c167020a1814be5436382ce41a2148c2a3059622740fd85b11bae206a0f3c1e7195a3274655975d1929079e0f382911b01079e1f68d550616079c156870d30ce34cc247971f13e20d8c6ba866b054658121f6c68503ce19ac15183ed2c0a1a6a1f6c30b07da5d0a342c30b0e0e1a1234dd24918ad1a1615694e7171d18062798c568b4b) (ReplayFast.packedGroup 6 0xa340b396e50d5e5b5a146c31902ce0f249368a750ace348a13ac31902ce29d43a64245848a18cc038c167079201c49364245848a059c136c5a50632090c53a879b19fd091666781670b4907ce0b388da83470b845d840b38c1a01c635782c280df01c4604806f022e521c0594105a1763d0c0ba907c816701c40378117016607540d1828d020a5b1c06585310a4a0c8cb2c83170689068e0ea96c70a4a032c298855f0a060c8c0744123ae66134c41c4105819614c496a83d507ae075419196270f621a0a05ecf61235a061480840b3816601c40d1828d02ce09b43308a07048902ce08b806f00e214c41d380bd08e2119429281a3055a0cbc08282430e1607f40598a43228902ce2ae8503024607cc09280270042083c831909f02ea02cc79641f396f6201c18294ad2d0e0b32091c7b10f3a048c10785a883470c5c30740bd822e01bc03881d5074e02f419741059ac207cc6ca40bd84860c5415685310ac2149417585630a0228f405e81a304ea258c6a581ff0192041411b85b1069e0c1452887f926aa20646b0884d1b2904160948247020a0ccc9c9800c820b0d3c42f8305020a359a0ffc1ff087d09d6061968d03ff07fc0d841a3862a14c42b18501017a058c3bb887727661fe49e3984b2d1a4aac32780b90346258c062827487cf0c1c5a043838cde0e0c2ed972684031c442ee82012bd10e9e33787112e2e14c40ea83a708e2119423589630a4a157c1978d9f0bba57a410096a3060a31e4528935911924c9a1d3c53103aa19bc38897170ac2158c2928501083a258c6a585dd2bd2080418896a2868b06dca7690bc865f0ab45fa86ef17a50c2618c82ed82ce29d2038c11700de521c03842eb8cd214c420e864708de02f451e952928f901c60378071022e046e237853103aa54e408d852484e311bc29881d50ac602f451e8db91255046e0b4969524ea535ca8f893280e30bac0388cb31ad20c2c0b38493090e0ab4176824116fd01c6175811700de14c40ea8071194a326c18496c7175a09c4232841507b61bb4318874b116a20bc45b887d0f9a195c24789c1137a158c270849d0942046c5a8823f052e0b9441f868d043e0e9cc0296b4861309c46418c9b0dda18c43a588af23360c24b1381632d990c2664d86ed0c621d2c45b87cd19062eb46538b5080e30c2c0388d2d0bf222bc92a8a5117aa589c4688b7080e301c4b63962702c60c2438682ad06165264457925524321824120858f16d10c261858cd116b217e4120912a80e301c45e486ed0a2617e2038c243062a01c2175c06f022e0bac1848c9f065e2e9cb638c81169e0c3464b86ed28d90cbe64f870d03aa14c4330831b192e1bb42478a750ece4f5c46188c1190220bc981932f08ca14442b185fd09c25fdc3a5430986120c5c38382ad0616349c376945524c90c260ea85310612032cb6383232c4e06dca76960300ee14942ff4309862e1c1418582ad2eb65fa2175c11700de17ec1758c9313760c6c5d096c72c4e501c63e42eb83aa194c29884f505930d14be541eb916e4d5432885b90b32165c0fd83770df901ce45e8c3a80e30c2c2498167090e0baa037c11700e21724038811700de0c44b37406f80de01cc65c8ca309261c145d5840b191d05ae2b3870280e701bc0398bf51ade0b2468f407382ce01cc6808bd30796274c28c830716dd01ce382807306c64c44463831718b901ce5df87e3248901be08b807100de01cc0b58ca5192232dc9a686e5262222e49d68b5082d705ac6438ba10b562d2a0b5d7f5286261046464073861601cc0b3816b17aa340c6b6866307961b941a98d5b05864fd40f58cd885871aec35a86bd0e5507ae372847929ae358c2b492f70c7e2dc20b5c16b1a3a1b9428989d716bd01ce18583ef00e633fc5db86e504860c643c9407386161c14a189245177901be08b807100e601bc6528c91269a212c98888b903d609c61868b5083d7270c9108caf0c4e0c841618b5106ba07ac1f38c8280df01ccbfa806f190e2e841e5870706365cecbba88c10d765e545a5406f80e61c140378493269a5dd44259311102a22e418d8271174a1bac9d6857a84e3252c31382c316420d745ce863f0f9501be38297f5173e124c18d8767118a2304955935526064e842888c7b0c1611e40378c0303fa2064b45827080e70c2c48883091a06059c15680731a590c26184830b02ce0d8c9399311305a294459543099782059c43b816706161fec9ac93111176247c67a42cb8e0a49145d7426da4922fc2122d2491ad50866672800f19a1035e0418d1112d501c608b80710a66035c10c8ca3191e32c432a8493079609145d5832f288a4fac37c870f180632d41bc97a110d621c498188211076145c21184b302c602e409581b8848b14cca1b85a68433086468b8d6706c6213c9ac941d02322fb210cc1190a6617dca1b82191ad62f4c1228d608433086413682c982ce0d8c4cd887684db346c689824582ce5e4a10ccbbf12b208645f440d7822e01c406b8245193e17dc65086e52a5a22dc9aa826d02322e82136cca1193e14cc18442458bee0914637826d02322f3a136c6e504860c543c942458a660464a1b89030a6650dc08c863105be0c2c0ea856308920914a5288b7115e21f48cd92550d0e16e45e68167062a1d3a122cbd1006e357a06bc11700e214cc06b85f70232)) (q (ReplayFast.packedGroup 6 0x292100c117021a14c41008271054e11ca100cc4f18e61f24a9688b7115e21f48cd806f063e045c086853103aa5a9c100844908e211942358963016e0d3414a868f2982155c01e42018e36045c037810d00ea000418f853103aa5a9c20a8a3d0ac6158407485012972149406480c307b6258c041834d042208a4117829527261e5c6c2856d01ba0674ac183dd0ab6180c021869b25d501d618f853103aa080423296590a4a01d2100c66f0a625a9c51e85630ac204a407485250192030ca8f93c71a9636141c4820102da00b2121cb9b18ee31b42788c72840b1b9462541db863e14c40ea96a7088a032c1949725040a05bc3418389133d0296086841504861b949118b9b0dca18c43a488b710fa488c05282e51685029632b86e50c621d2445b887d25561f3491185c50b7e2d0c186823f052e00dc41f8ca70d1a029422d882510461f149bc960703b609ca121cc7704332404911410d821a045c08c811700de0434299832d139e1dcc10c8533065a1dcc0b789cf03aa090c2b189f312d9090e0ea853310b611ecb26977101d200440a88d92843314cc0ea969b13e6225cbb896c91b2504360868c79021a31340869415185d07ce11f83cb03e61adc35d921f2e7507ce1e593832eea212c35a8e3e83b30934b0b410d821a30c4627934d262207620d1cb43034631da0ecc8b91686528c620410d821a50541f781c7861a2cd2086c10d00de308c0e394bd1661071e3828493115e466c73e81632d260aac34e946e83471b949d6410d8346313c5cd8c3116860f2c9a6863f10964c4445c810c8347068c6118b8d0b562cd20d1d4150e0a1a745c48b310cc2508a086d3ad0d5e38fa04ec4790c8e103a038c0b5016e547c0108077094901be009827b00e2302c0388bfd022e01bc00981a30cee032c298874103aa0c8cb1397a901d2253c4f9810d02a2157c04e83488347045c037801300e214c40ea800b27b6068c23786450cd25e744ad85632f0605ac15283c12c3652e44d3815317ee2cb405382531e163cec19982bf1e8d068e29881d527b6002c0b580b703462e9c64b8c81169e0f249878661047e029c3208db52585068e05b81a3266a2fda0d1c653168a1c144428b4880e3004c13d801300de01c408b40b384825b643e3919b24aa2292038c53103aa4f6c059846f0c8a5e74bdd829500e2220462081f32df2212c3e68831168501c600581a3001e071c5b68bd100e233520e3c1c70cc22e5a0d1c00b249230f2038c3070c8201c2059c1a30166002c0078c6e816714c40ea93db0016076400780b283e7002c10c40b3970202cc67241d98a6207549ed865305c2002c0078b6d016633520e3c167140e0c645cb41a3834617446a241a39882194c29881d527b6002c0b580b705c233245b080a71b761f920b5c9c527e501d62af803daec6562c6e04013822e004c01e8533023250dc60180750ffa322c0e38c9e80eb14cca1b8c03023217dc03a8bf917fa1c241bc934d0946212c272935511fe2ea203acc93190a326416297a0807b004c605801300de002c01e8075190e61946504075802650545fc403d9926505464240378c6a0a5c11f8260802701bc08b803d002614cca1b921b00161ff4ae0864f18de1b0c9e5800f199a2d943ed8d3c802714cca1b811905be240c2fb80750a6650dc08c81d5064e1b04182801302ce5c741e5884b10a24d5459d8b352f422cfa009c67b0026059c1e5836310a22c9401b8b6280eb14cca1b811903aa0c9c2af86c10a360c1403a816b0c0e2cc20b5cbaf006e330203acbb5006e33ba01ec06f022e00f403a800b02d6313ca658c4118625c74424886318e631dcbb697dd09ca1bfcbdc416b807a01d4005816b1846197c3d381672e3a0f2c4258c4918962cd4b5286e9060e090460882c32da505ae01e8075001607540b58779060a5d520b5d24918dd01d603a8c41186219545a181672e3a0f2c4284075801605ac32980751866059cb8e83cb2622214446397cf16d905ae03a8c2281670c1c303403d807a2e6c0059249172d00f601e8c410166146cb2187f52806532c1828c310cc6090c0b3971d0796212c1618887168618ec63240b39882090c618866300165c7498880b3060a49ac10c879118c902ce0b3800b04325bbc35e8937168500f601e96430fea0c1418c824302d60764059416b8632213461140b3ad2e07ca01ec03d0cc20c6400580b3060a49ac13a816b0346091437d9778848b002c4bd8c4a8347002c33083190486068c37d93d6834727b44f489fb1a1905ae18c969702d6059c4e99774816702cc37d82450346198418c824304da25ec165426dae1232f2122c16b03e7059c18c891926b22324b9d416b86320bb467440b380160c6412180b302d6068e0b3831904861e6a0b5d697248902ce6799709198900f64e5803d01662e6c4e581672f962e32059c0b30a36090ca018dcb18ca313c0b58c308167590c0d18167016609b20d1d6432d2e4914059c3050fe900f6005803d01662f045ea8bb3089a124c9598b2a8167272c0d180b307925be44259311102a231c0f9844d14265f3c1c78be083e75f1c5db40b3976a2f0c1e39304807b272c1218245016608643198307060a49ac0f996f9007a2ce20f9ccf51a5a05ac69d40b38486086431981f319ea0f1c0b380b2848b272c12282750c660c1418c824324d6) (q (ReplayFast.packedGroup 6 0x3b4c2a3981517063d741ae817502fe127cbe586611715037638284932866214c3e386450cd2037427382010a861b8c35984490eba0fb4261830f165a2fdc14a818281bb1c142498b3f03b2306a059c093006e059c0f587050a7e1054249943310a6228406284e70a8e150c05983db01ba046c6028991131a1bcc22f411b8ca6079c17086e917f5037632683cf063e0c3c1db85052fb63fac0b986d52f9619845ca40b38126059c382803703d6124ca198853018a139c2a381bd037e150c40887c70a7e086408d82650166194c06e40b3967a30144c8898d1832090405990012822489a10cc705092650cc42984e70a8e06f40df88110f8e4edc18f830f0f1e01c40fb8219167a26444c68c1929d2029c0c190010cc250447914219afde55b460a40c58e0a31bc32986d5018a058c9db831f061e0bf463082ab29be100461e420190a622842a1871f089216c42e741e78e0a139c24994331142079c39141eb8126059c382803703d607fc273943103ba124ca1988530a8e05dc36a97cb2892198441e8b9883ff4cb463a41eb812600dc0b381fb0e0a31d40f58493136907ee273853f02d5079e38284930ca65f1cbbb88c309120aea0d1c30b0edd059e0d180c71686302c4408167048239f442793592431068e01b809318f2068c63b86e53049076e273816a83b3029c3209433256639a43e3844911821a9c3b282950c0a09820b5c5050a69046e08d816b06122e520b5cc8105162e9a08dc53f0ca65f1c4638785018a5f7c06ec2e114a503161708c0680e749245fe40378126037406280370c8e119c9688669079e14fc039811b00160c440e380f31e5651f474d82a7125218ac9bf94410a4200f208dc64708ce4b44334800b2aea0c44795947d08da0804153892912c60d241898493128630246019321180101ce29f87450c8e4b4433483cf001618b4795862b054e093493f8752806f037401b800b00e6359c383924d1a4d01ce005803701ba071c039934716de5bf46514073818a024c00583cf0a7e0c7c03983b7149611142cd85cb02d6148409383410eea5d8a039c0dd006e002c0398b6f17a618d414b823f0e0e0c6c9538de303f607f42d887d91ac101ce06e80370016071c9a3403781ba002c3828073012600dc00586532f8e231443e86d505c24c140b185fd03b2046c60441d98b364bbcb498295067a1b2c36988a3145100de0058705006e01cea248493286622bc0f58c70806f002c039800b063e14fc29086d502c600dc182817d02f65f6c17f8b7b03b23bfa01bd7c7118e1e1446287cd09ea2d045cc83f7006e05d42a3411b8c62046a039c07303b62e641858b8483b72e6427a8b9480e71c14330876511862304463882f24564cbc3c2807328a2076c61f8c0907ee151c0bb81810fba1acca5941dbae06079a039c7050cc21d944638785118620bc0398c3f18120fdc247924729ce151c359971880e71c14330876511824cbc27a8073291e325a062c0dd0126076c062800b0a7e148c0e381ff062246b20ffc31f107a01c40ff8bb130062c9a0ffc1c70cc207fc5a98cd70e0e14220ffc661038e07fc62642018c86160a0ffd39f2689031600580c483075b6430294e8818b024c06e81db0a7e148c0ff8311018a07748d640c5830652c4062811483ff14fc291831f107a01c40c18c1d17322d049d083c90cc21904053823f109636cc44341838e0a48347b08493286622bc0f5818302fa063c84641eb8b0a4d12038d691296201c20e3c1c7189907761f38c0883b7002c06e81db1892024c32981dd038e2cd4608939f0a1107764f5865316de335c1e480a7115611541f286b7259d076e06e81db289231c431e8c1883b7194c0ed94e91839076e32984f529d20c34597411baf8e230499784f52a621dba06ec0930a7e0194005811b01e60374795953f054e51043a940dd989e037463c8b43183e190405393a128da212c375881518ca137ca4f416b864619dc1e792ef0b360ca49f189dd053e1b7c519921707120e0c12a835b2e4d046e6278c730126124c00580dd168618d463c87b718824be416e817306e9037663c898916850296052830f00dd032605a80b72cb25b0cbc18025004601ec03c86a90cca5ae42f940c5816a38ec05b4093822e0294049806e818714c4221866f0185024e0ea831f00160c3c3d997db012605ac09140c38a6252c4a8f96592d2207fc2b140a5822e0434a43800080eb19a4a8f927508850006086806f022e000418f81d50a620294b6380752d35029663c831f0a622e6418d91d28003045c086811b014a000406184251891030e08b806f021a046c05280010e0e030c102952d116a22bc2f792df18961efc9938c4703b62e32061c117021a046c0528001043101d60ea85312c4e27ccbd44001822e043408d8075189201d43188001111a4cbc0e3953680eb045c037810d00ea1c1c08d853103aa030c633865905924d12061c6310002077444540018ca601bc18f8117021a14c40ea96a700021124238846b0d1a258c0624001822e01bc08680750e36000418f853103aa5a9c20a8a3d0ac61584074850129720324061852512c6352c1ed834d042208a4117829527261e5c5148d8501ba0eac0ce83dd0ab6010cb5a40a5989e0804037831f022e04342988c7718e61b9437f80a52a5a090c0f58c6c814b0434037811703b6) (ReplayFast.packedGroup 6 0x56643d7934907420b3490442d1a03a05d478642cd873e0e948ed42cba11205d47ae42c9869a06ac1918077058a19142be86a70d521994beb80be82f313342638178858b0d3418f8b9284e354d413840c181de0304b6542c3ae460a72160d04f0582450a03bc129024e01dcb12427189b209b436f8d8a849b1c4c09740cd85fa1b4c17f824d25de56140dc82710199021e2a8840517ae088404694d1010e3c4a0bed17b20e605f479c42bba8824b2215cc6ad03524f82156c7450d9a090a155c7ad0be50a5e38c83852e2e17641fc4291aed660d2130cdc7281906f613081bd0fd50a3638c839085171d14bac413f8f3204fa13ad261001909ce9308dd90361047e1a8811e84e31e3c48d802d1ab25ac2137c4d7009a36220e9c18d0312074c26c426d8d861b2426c41d38dbe12640e9426387520e748f7425fa8ba0f7a09fc951121604fc7d74245863e547c0db4201a71e37120c0c1810401090639d825f048101ee94f8245081a01ec1ab41dd87021f4a0d1c1a303b909860a487ee84b730f463b8c07119e106212ac3bd2c59094e5968b33001e2cfa122d74f07a61032121c091045109068568143028e3f2a10fc21d043e3e42114c7b11b1204cc0b8421989fe13f404142058ae21e82101c5db04dd080650590b483f730c42288c72806f21e40fd81ff08a2152442a930320c200dc62041ff98e631bc61d867d2b0d07ee43c8c31185a308433e9801246907ae035806905b50286050802c83c325d40f084be83cf2d1c26d41df846607c2068c28901da585ca2080d083b7167c33c418183b605dc0c08fbe83b741640bd8fc8812731c40498c6e83b32e9c0078bc483a7024417d8170838f15c4ba5412f8252049ca5c812e82f30ed44dc410d821a5e120b3cc2b185a2fe45c488451851048e1d8848a823751746db410d8a7e276ca4240c181de28da059c5211fda3cfc0bc907a81633f9c83b81791e7901ce039907c814b5524119864b04c501ce5c88ff080e30ec4b25403788a2152442a885326060f8a009d43303a5001603980710162001405287f5006e004c32292250d963a3c0ea831f06965f6c1538122816301c403980b30a7e1914058803700160c9c41b80170ef65a1436183052f0203040868cff19422f441928a50821b20dc08d40b380e6002c29f80370a0a14f444a920680e302cc00281d500e600dc009831f061e0d24bed87b300e2002cb648122816701cc00580b10166312a062c70725f502ce0588037184631241018c32816301cc01b80b3021a14fc0058167038e4d3442588492336207c9aa848910a6141444a80b1002e0312058c00b0796124c058853f0e8231dc29e865f0e0a5dd476684af09460c4c095837706f231a433281d908925eec7d1938b0b2907662a2842103765b120e3c16700e6002c059810d18de195422883cb269a212c988881f118e107cbe3837918ee005c63441678166043403984e70dfe059c41b801709460de40dfd6691871059e0598073001614fc28284e7006e1a92086c073021a20dc0058037185a30840078bf8821b00dc059853f0a7a01cc0058505240e138c45340b380e600dc08b806f014a1fd493580b3181a3084613800b283630b2059c3cb27f2031a039c037021a02cc0398c23189a0c9c0b38c4703b2312c10281db18921dec36981bf038e52920dfc8af2336234c9c197e302c606fc5fe41db8b7254b4974872083b3510c624863113ee30ca0b3c3270cda1c54b3f877b040a312420b952d06ee22dc15c887d02cd01ce0598037021a01cc61781d918d61c241bc83f709450766193866d0e2a59fc3bd8c7518e211443094073816600dc086807303b24d3442588492622207c9aa887d091222e40ed81df03ce07ec062cc69018a23fc5cb41e798de24bc63341df879619542288613083e0de463441dba4f2510c0ed8b9511fe319a0edc70f05be1c84a9685b10dc61cd20ecc3270cda1c54b3f877b0796076463785e5187507669a6931111721144a9b861303fd01ce01b810d016614fc0398c2b2886076c6164073821a0764614853f05be01cc93c8b891852290c0fe8521228901ce0398c2c83b30c9c33687152cfe1dec6168c2b0dfe1b942738631092654b419588b50b62122416841bf87960c0c11e97050c7e227a0c1c2a3064605ae188834682cf16c439040c586460a42059c037021a14fc29e853f3035024ea288c05172a294496694a4806f09ec01b407389ce4e2201bc037012614fc05980c502ce191459a8c4b00e64edc18f830f0d72451c45481df2d2a141444a816f08ce3cac883816b27266072039c073189d05ae18786b9031e4dfa0b3c093189e2cd46258c492f9e23040b38bfd060e24b20b3cc4b276e311444a97ee823730cc0078bfc818b02cc01b81c7018a046c59a8c4b189a1bec372863f0a1216043308bfd107a2e3208dc0b3006e03146258c4d04b6312206ec70712390316049853f0d6205aa059c037012614fc0b381eb0e8202cc18280c50cd25eb43ae926b0d861b1c28f953f2f8a3caca3e82a5054e51045c183bb2c3e014cb3e40c581260c143828493018a50cc27388530a8e150c0bb84490daa219cbe58e7d0faa264c189866110921e3c48d8b95091233e49ff82548167024c01b816703d61d04382853f016619a43228493286620b442980dd2f8a3cac2828895054e))))) (q (q (q (ReplayFast.packedGroup 6 0x2664658253060e300c5c28c0b180e08fc0fe85ba812b00ac014833b039a07541a082a5012a0264039824b05fe0bf492f86cb0a42545c208869f08ee11f400f963480e7068c0394099805600a419d81d506820a9c6e281a3013206540874099805600a41a0833b054e37140d181d50a4245ec6fa9198812b0554014c02b054a0014014852d036201d60248dad1b4d00a601582a705460014014809500ea06ba04ac131010f00241c289b280eb0cccb518023004e4e4c093800c805300ac01496c300ea0ccc04d81ae80eb147c511402980560a940029761005206d46b881af069238bc09892610992134423e80750e82002c35c8a0d30b23acc3ab86e1050a4e4c6c240759ae200ac1528005035e04c423e82a7010606d42679261026638bc1a48311049618b4669807506ce028203ac7450c8e5adc34a83c3080629e2014c00500560a9c151976106260ccc18f8075001649acbd6875d141a1b0c3648029001a51041f9859d084e094c12d8307180206fc5c285c317f500a60029261297204a4139812709b601fc29b802907221994a35966126fe094c1838c01170a302c5fc97f50c7607ca03ac31f00560ccc0d18427063e00ac0d1833300ee0412015c099005606640aa951f0b9900ae002809900ea042433d802b296202540aa8086812b00ac04c81d50a3d02368b28f8f22c223ac836402b800a026403a81090c8a07440e6808d01460254a0180df019200ac01184772c2e0be41b896ed2ba5028ebb6843708ee0be204ac005013201d40848645012a5db4335829707a1025604c81d100ea19140028109011a025435c8155044e012c0e6867b019211f410885cd000a5d840aa819505e602c4054817905cd025615d83fd0191023604c807502aa0014084874103aa07440e6867b011a5e0470394030e4a021ca209617012a009401181f7025a587c34996c0811b02640aa808d0b9a001404c8075021202340dc86b9068e1d5c3a084a92c2e0ff420182850b2a186402a91e723ee3eac84788eb23fd023603a80052ec2026435c8109068e1d5c14481550cf6065405182f3016202a409e82e7042e060c0ef808c830702a4058821705e619ec35483f5097e07dc046c08d0aa6156a09ec099032a01d400297610d72002c084828902fa05543a081d1039a19ec17980b101520b9c10b813d02f30afc046413d94b215d4013801d000a57ec94b9287027a05e42f0954882f30af48a4413d8e3a22fc0df40a38132065403a80052ec2075435c800b141a04241a3875702fa055479583db0e8206ec33d961707fa100c01180850d52165425f81f702f2193c14480052ec2110452c867f08820a2400297610ab637fc05182672b0e2e6a084c1cd03aa066c0c983350eba035e13682d5044501d604c80750332078c906407581ae0d1c04c81d100ea257c0de8099039a035c03a810903c619ec0434109868e049409e81090c2e2b0209ec125027a11140c14087810e5aba0dec2bb062251043a2824b012a1994107413d824a009c06fc1bd040d01d606b81e3000a037c29b81b924c201d467140df81ae078c06f813d037249842c441e18c2e278206fc0050132035c1a381e303aa07440e6867b027a56140dc813306221d141258dd30c5a52c4a20961719a6025432380df010a04b4349840922ea0844134887f22dd04b609686a882fb199414b946a827b02640f181951c1904b611d847c81bf1b2c06f81e104261aa2081c1d50e2600e4b2084db0e7a013449440d783c6001404c867b0952065c18f8193066a0c8c06b817d03ca53dc0d188cd22a641ec81d90f31e7e175c09e8103025a096416141e583c6085404c40d7813252c40f283230132078c0e881cd0c8e11dc10a804b01ae371c1074215832638320f2c3230132064c0f181d10d52098470640a39bfe079414d84411eea0afc7c9408d811a028c12c94d11edd0236774808d1e090796203837e83c70264052c1d50a41026604c80a52419032635386a90cca5f5a04cc099297202941744099814a0d34191834f000a0b14322800b0eae078c9e5979d0ac603242408099013749846c240998362135c4218439013602620f1c2c5014a0d34191831f000a5d840f192611b0a15f400580f883c706c426b81e3100a17c421c83eb013302642ce41e380165d8407cc5e314190296052828f014a0d340d580050a6e0c8c07c82c50c8a5e0436186c909b6168c749881c837b25ac10740f9814a0d340d58e0c814b001429b852d069a0c8c18f834f2ec20dbc05284bd100212d407c895f06221d043ab86e103ca608410740f9800a14b41a6836f014a06aca5c80be814b001429b834d06460b143a0864501f202944af940d2fae00ac01181e30cca18ac7eb8594814b0d34002852d063e029400297611419029607c82c505920d340d580050a6e14b41a781a9014a36120d4cb1319b6150416540a58eae02941fa851e814b0efc0d486450e82029435684850572049403c8719004e5a642f940a5877e1a4c3a083eb02525c44052807d0e320aaa07cc2c50c8a0d3416483230d46199407c820d041e01f401381251b0903e61a680050a5a0c7cbb08a0d05923614002852d0a3e0d340d581ad037a0c8c16286450d46199410a86190d520d3c3ab87410592001425483f50252049cb8897a500fa03e426681f9085226dc3488b1305a2) (ReplayFast.packedGroup 6 0x7440dd80092ec2030c0468db103161732018c029017e032401881891bcd00c600280090052027c05f80c90062014c04a85cc80a70d1c187800b0e820744ab887a32a3e52c4b0b944112aa56143268023050a4a4c10780530afa118ca01809b07f1014e3268741087e272402a87570dea014c8cb4031816a00a40ea8005013e02fc1a3830f019202540e88009006217340c487b109ae048c3c1954f1bd500c601481d5017e032404a95712a3e013c8e990151f56423c8bb9195240e00c40a280d504d6573c1109379241a596c09091fe816b032404f80bf068e0c3c0058095005207540dd8009000a5d84061808d0b9a062c8bb9195044202d2046c00b18de0c3c3a081d103aa12a4ab887a32a3e52c4b0b94410c9a008c142895525260764107826917d6101c3ab81210806015404640c9813e00a40029761001206ec0ea800b0a6e00da061c1ff141902fe04f8029039a07540028193066a066c3f6826d1c560ecc11140b5a3a63eac1788f64813f00a404f80b183aa606a054d011211a05ec8d6409f8052066c0ca81d50ce5026e0fb85ed04750236046916a812b055401440798bc615f49064029812a00a430d809500520d3c162800b069a0c8c18f8009000a5d8404f809b00f25ab42be8a7880f3547c18285610eae1d6428d80b72d2202d40618079036200940118021029e5ae41039849292616b40b3409b802a31bc279809b05d1027e04f80a18ac615f42af409f80160014bb0809f2d5a03e204fc00b000a5d8453c857d01f102561a681a7035600142968029058a002c1918d85012a5174afb80bf1b8e081a04ac0050a5a5d84162800b069a0c7c0048537034e00a46c28a790afa2a145068037010f1504806908880530b141a68029000a002c191831f2ec237649308005036204bca5c871909ae10e490580f88053001404384cd069a069c29b82c5069e01dc014874106460c7c6e080950eae20742b8810b0dc1021e00294b9069a00a493083230fee021c04ac005058a52e4004852d0a6e01d41a681a700ee4984005831f2ec206a45064087841a083c03e893c80eb2264094407399da072202bd05d02763e0a015c719087100a636486d70da21b6cb884009805600a402b818906920014bb0800919760d3415280490262344403a8095061e1914930813302e2027c039808708fa10341dc85e2812b062493085a080eb0a9403a40578012001404a80a1054a0a9c02b81cd06821d741368db71c55015e05082a3054a0254004802b005200141a481b72d4e609c44b830f1bb202a402b80b108de369a02bc669001619143a084c1096e0ecc2f88435071a106c2e780570be61bd437040b1812a001400480a100560a8c44b86451c5605a49df40a989ae05840ee40a1805200ac1a380950c8a001413b8009069a073406b875b00160c3c0e8938f0a3e191406b875b031649d43bb80a90522028413c825509ad02a632287410e3219940e340a185220e4423b8278812b00240158029000a0254054804d098212dc1d980a1054a0a8c1538d111a820864a2c8349036e19a421684350622106c14587ab0c861bda054c0090056001405082a3054e02a40ea98552a7205a429240a98012606a051cffb1e9206148ce40a1812a0014015834d068e040c13b81cd05aa143a04ac009005600a400284d71bb2058404a81d501465efc29380a1068202f2050c00500124d04014802b1bb2058426b809503aa07440c580a32c2a149cbdf826d095202843c380a929ee1eb40a686a92dda0ec421895d4815300a4004800509ae00ac6ec8161012a075405185271c19028e002802b0012135c0148dd902c202540e8804d0c8e028c15283af168e11f4ab882828147002401480050056135c6ec8161012a062c93a864703aa013405087870a42028c064881d12d611f2051c2c1231d0286015816a812b01341a682a3112e0e04688407386920c3c4374009805200ac0c7800500e6002465d852d010f147cbb14009805200ac0c78349010e0c3c3d8834d05460a941038005005206940c7802b0012131425a81a119760d3415282a7010e376404a896906920c3c3d8925f0e8202844a387572ec5028601983dd120a072c02f82a1135e1e243e18636801300a40d281a1000a00ac0c78cbb069a0a9415380871bb202544b483dd07b60d2418787b124be002c151852d0cf65d840b087f307320e1423b8009141a1c5c4ce803318be34d422e8593281d0256323804d097605841d78b4708fa0a0a043c02b0052063c002852d19761684039cdd90051000e1cd8002805700a418f8087064600ac04a864500e5026e9c796ad2bee178a04ac7b104f9021e18f8087034600a419981a72361021e014831f031a2e4a03dc4f9268101ce3d880de805700a40cf81a70f0500a6002802b054a0a8c1538029008e547c0438095068207540e6819903220fe4066838502aa01cc322926b2f5a1d7428f96951c5611f403d40958052547c6c2800500560a8c1538029010e498409398371069021ea8f8005032e0ccc18f81ad001a04bc361875d03460412014c02b054e0a8c0028029039a021c015802903aa0d0404a870100560254b618029067607340ea83410136372429180bc813707540d184a6812b0014bb0802b052a0a8c014817d0676025400586b901320d0404d81952361026e0029761130e)) (q (ReplayFast.packedGroup 6 0x64006815b032a066c17e82d703a21b2c36f81e70e6900c60148019000a14b400182cf00160c440d180b28053001429680030052066c19f808d00620bf417f86cb0c2e489404d4031811a000c01480050686066c0cc815b003214e416d822b0512232c17940298032008e0468d8480330014001807501da585c00c8023005213f44b14029810a000c002852d00ea0cfca58802302b64eac111834305aa14dc29c8028804701d40768003000a14b419f819b1b8a0d0cb0b8023032a547c018800b05ae068c06882070a42449c8cc82c7207500c600180752c2e001419f8343004a52c40ca81bb0a6e02149d5864d0d861b243b084db0afa00c400285370a5a14e401b4085800601d4002852d067e023404d4075810a002c03a4085800a14b4001807504be0214b64831f061e3712042c075011a001429685390006021409884c903561344b6482db24fe08d4142834b141a29e43a0857d0eae3acc3704085aa3e000c0d78331000a01d4a8f81af0a5a1fb436186c909b6001403a852d000602343f686e30d8e2dec28f864d0afa06043a085370a720b3cb648a0d066e0c8c93f80252bce00c40fd81db01090256b6480b680eb023403a8004811b291400140878d2e31bc37d87651186218c4898c3a810b0d2c42f8313141a31bc37d87691186218c48987232d06224203ac52d0b6900ae13692250c2e00aa039c719040901c63b092252c5a09b202bc005025e361202ad6ad27b25a42029c71309f25232019c7130de2366c01c873880631aa435383b50cca0e42013d441004e06344b781d28057009c0c6816f2b220bec369826e804f135c0268270802b14b401540118bd636b2004c6cb05f9000e00a8009000a5d842548027002214fc0ea80310e82002c0388dd900ae0cccb27830f2d4e5d8c95b851b0eae1d643d8877724be5ae4019804f000613dc27d85571aae597c1738053026657fc25c8a6880a7317c49f83dd304e06dc44b824f04fe1f4c20a843b0422265c4d5877d2d6a1ea4053842a80070024018800b002a009c00881d500e237640028057061e593cbb187b124be013c28d87770eae1d64b5c837306664adcb5387410a7e5d842b1852f00ea04cc0ce8171056a021402a8002809f384c6a34003809e367412080330952000c132829f1aae50a41cc820b00a6034c57c8b7d00e60d443dc87bd10164de43c6837d0176087c258405380a64f7c637400381ee090452c891705524f7cba8821101a62be45be8415000501d63bb96a7304e06dc26b8229085a0ec41464071800a01c46c28a790a365b0a038d261050200aa018c01103aa14fc0138015001200140188dd900ae0cccb2796a72ec601c427c84f709f6155c1888d5718be0bd417b816d02de14941ed893f00ea0674aff814f09721eacc2486f70aee0da40438587011a2be408f8b7c811b432408f90c4810f013c49f89ab01c2116c412882b0f8201cc8598fd111ba21ea03ac93f2d4e0f740db889704fe1f4c51d8415042208bc2ad803303d2010cb5a802d070e26aa038c1d506665a9c6ec97610ac614bc07b80710e8a0bd417b8a2b02da05bc292846508ea0fac1fd8da51366355c315822f03d219e438c838b2b2901c60ea8333048d015e0ea964f0083015c41c403180220754013801500820ccc6ef8030808300440ea8027000a0d2418f83230056068c213402ba4c204a413994b9025e553401584d68023009c00a8005002207340e8833b06820104038800b0ebe147c9d586cb00ea062417e4071804e606a020c01102aa00541a0833b03a207340138009000a5d8425480870312062c046800b00ea4eac91292312c9e028c4658265053e172c1fc807109ae582412a804080e300142548071070201060868040811b00440aa80150682023429080bc811b0054b2780878022009c0aa85cd000a5d8400880150682055404d800b004e07340e887ed00ea064419d958503760a54004808d010e51746d88036811b1d843268eda810f009c002801500220d040aa809b0fda5d8400581cd03a201d40c8813324d613bc3a0833b2b0a06ec14a80090c4a1d54060851f0c3e0ff49c98023006e096c6c892d50fc20264bc4407584da046c7154053a1a234e486d4011802a009c004801100a6186a02bcd151e4206147e840538012005401380112c9e0ba2008d2610252376414080108063361499f81b4804f0234013830f002a0d04199800b000a14dc29680092ec228340188057034232ec95b803700a6070202bc741000a12a404a8d8506ca1d5c9c9951f0242100c14281af1c5e3acc5428055010e015a018c027002a0d0419980050a6e14b40049261297201d46ec80771242027c01890c0813f1fa40ba8890804f023400580050a6e14b40049761004e0d24014c1bb006d009e046800b000a14dc296801500125d8419d81a7004e109c01b8bb902ee3f0a013c0050a5a5d84046800b063e28340d381ab0646005419d8537001204a4a5c8075024e01f49bf8027040e027c01490ce813f2c4c2a0817721110236002852d002a02341a0818f02aa026e29080a8811b001429680150a42435404680951bb232ecbb1409594f201dc6e0408d8666069c5ab4053857e3532018c8910e2e1fa40ba82bf204d00a60bb9086802b027c005802903aa0734018850f00da517400280bf068e0054064830f012a) (q (ReplayFast.packedGroup 6 0xf41a789fd000e1ccc6f89891000602241ae856f145e2c0a03ac08906ba15bc74b8e751db2393c754825680833b7403a80070d9e1b1c39b8041077a184430c86a30aae2534013c9fd004d01e63638611007a4894293404180ea37c430c86110d4e000c0204075807a18e4003403d807a3b72020c0890ade2b945818361158900f600380390d9e1b1c01e8159148a01d4020403989f200e2020c50707821cda01ec007007a002c9b4403d80f21b3c3638737000e01e41e0808d010200f4044835d0c421844b27840d0082002c044835d0c421844b27840d0a4501067018007000602242b785030082344201ec00700f200f4046c6190ade18442b895bd04661a9cc3b4081800601e400380810ae215cc03a8039276600fc042408786220ccc1814085811238f47628e551bda387c748821d0f4a5772040c079000e00f61e086190c221a9c01b8045130a00f403c8e95000e000c2b885730a7e13e42a593b32c76022401a8e371d1237a40a18940804f02241ae856f004d01e603a85710ae6001c01c93b30e6627f4001808906ba15bc75392ed145e2c0203ac00700e7152c770403f807e03fcb1d4007800e3b72038c1071c4a036c6d140078016001c2904045820e38c40718e24800f621c00382d90892000c367856f0c2215c43638735142a16c40e5823927e23ab423c8da111f2569447788e911ca1c241bc83c701e9010647b88ed06c22392002c0050111001e36386cf0e72291429f800726da18642b786110ae20114080964f0d4e01049f840458e3614fc71e80890efe3b4a01bc0371c86086c722403b80765714719403f808a00fc6e6406781120e8c1d28eba80af56fcae1400781123b4c1d280030e3602247698ec51bda001c6de405581120d74942988114ed0106502839900061c6c044835d1da64a1475b8ded01f6382a01ec0390a0d00ee0a581491c4d00de7218e6e806312346f08e0f02f63772015c53f0a5a01ba014d2250a41006e00d80690249009e51798811671005630c8611002a1a8a011c06d00d6539200cce3d1bda05cc0bf8e1f2c9e36f200ad8990d4d003603f808105b500266378d650b6500161cd83a51d61000e00680150006002c05840038006005419f8339000a00243af80268013000c00a800506720cfc00c800912364f9405e4009800600540d18005067e46b2002c023002a000c19c81d5067e056c006800505b65174013802b0a3e062400493aa804f0014006801500060cfc19c834302b60b6c040822b004e291411880192ec200ec17380a2804f375c144819100e1008e052801480330064006920c80330054001815b05b60204a58962d000a00540068003067e0ce4013801902b60b6c1158081068619341fe840300e206441448003002a056c16d823906861aa40068deb0006291400a81d5000a5d8400682cf0d2e5024bf98086803300540ea80230a460ff400a800306720cfc0768201002a000c1a194f10d52003400c4023800a003400a8003067e0ce4011802781da009c0c48dc4804700540ea800302b60b6c11c8343001a148c1fe86a9003337ac00a8003067e0034a2891b0802b00c400a803d004600c400a800d000600a4a8f8055003100c6001800d002a008c018851b006e52e430d403780160252018c023002a000c014c00b04bd008e002800d0046093400a84f9007204540118005002a13e42904023802a008c01b803c804700dc00a8003164600a42ab8031148a14fc0af94f105b60844118852507b6008c0ce8cbf0b8202b460b8c5f0756118441487df053a617c6828826806f547c018c015008200f40208031000600540af8005001a0b6c1188b23005213dcb648b5d29e207ac52285570d5232fc01b834b036e13149ba82890972024c0b782f70f560bd429286f703d20da434140418006003401480410ac25ab400c4041802a000c014855706f6000c00a800d164629140da94f1063e0cc4354885f28a2109a014c01504be000a00ac003001a00a400a928d0c3500de1988040802b0014014800d006e36149309735002900de0148005001a00dc3898056806f00a46c2802900620014bb0800d000649849f281570366135c219802105b60cdc19182390be2143435485e30c0100c60068003036a06c4198827480530034050951f000a00340018079006e4e3cb2796912d5a019c06796c90e361c4c1b782ad04860c7c51582450696044c014807309961ca40184073800a000c25490d52eca05040394037800a0034bb08003036a006418f836f001a01e45064019836a0cc45bd400d806e001400c800d031e000c946852d0b420c3c0204037801a00640b7816d000a1d140d081a7031e000c946852d09524e3cb2796912d5a033cb64973d06961c6c389803902264cac09f8029006e1cbc9438073b0b2481486a91fd04c639b201bc00d031e6164002852d00632b8c62a4029a6ca1aa432486470e520d542044019800a006400681a7031e000c946852d00160c441a5836f1ba1006600c83110e82000c19e8005001a063c0d381a506f64a34bb187570eb200a43d8828900e62872014c005000614e4006818f034e0dec94688cb256d0066001800d031e0dec9468040801b001429680030052291400680390e621fb404d400d803200140018029148a14b4006800b067e1ffa006c005000600a40188a450e26) (ReplayFast.packedGroup 6 0x258c449873d15ea16c462e837906262c3c1a685d3052a2c1c317868a8053000c019854d089214941ed83f508ca11ec1f5847508f20fec1fe803f00b600ec01484d530c2179a014c707005261849268ae480531d145658ad515ae1bb401488b1116a09743df824915a619c4022403b88f21194224853f121224345758adb00762c5c58d88b70c62195443e86870d1a16c4c3585c70b7e171438c8b092e2a1634097981321a23694028823119d9016e389824d12c61ce429788930e7a01ec36286e301fa080c6ce85b10256076c1a7834d008a0c14189831f047a2a5c54983e900b66184572849110c1016e5488b1112e61f9a01fc53f00b643649038f650292036405781c5038618fc3dd803f26de22bc055919b0116145202dc9630e7a16c4030801900b61c1cc308ae528aa4e6cbba80b906260d240da830502c60dd453e406195d62b6c58b90610caa18c44258e6110fa0c14ab0868a80b72b2cbae8acc800b001402d405f800a5ada02ec0052a7d015e002811080ab0014a924045800a18aa019c0450065014e0078ab0809719843298a8f2d4a2c5201dc029162d00be0178ae6806700cc2b1804b163a14c4296803a809700cc29280530096158cb5284910a622aa4383825d2eea2a5a029c0330096158ca348b170a6218c456d87d11cc1013e4fb8ada8097158c57585310a5a2b2ca0a8adc806700cc022c5330ac5010e3239574806700cc2b140419142117a01fc7490052518a01ed249158d00ee57a941515b100de1e58914806714fc2968000806314fc00089cf00dd00be9248aae80571944be84029aa5a1bb43728ae680471bb454c40198ca6197c56a401580a600ca003c6830369001676e80070d9e1b6c31186dd000a01b400a80190ab2542cc1d818f0a72066c181800311c50056002806900da001c00a850f00330014ad280070046013402580490ae23b4c70592ed09563ada00ac007000a008c026804b00921b3c36d8571002a60ec00c855713322b4200cc005002a1b6c367983b00d201b4003850b0ac500562a68007000a008c2a5806d083600546f8804d009656f40174015ab4a001c011804d009215bc2b88a25148229346fd8e5a800b3b840158005003200542be95bd00e900660028341000a00a40038003002a006419e802b26e656f4003808906ba15bca888a2f1609006600a802b00c20a84002803f2b7a000c044803500320cf415282a312be4c5c0188a2d026e054c02f934b17dd00c600380890ae254445868ae71bda126ca67402b800e000c01880158c221b1c00a92250085005600280070396626c014800306823acc0fa4005807a010c0158029000e15bc2b886c70bda1d742ba856f2512001c2b885ed0d9e186431186dd0c22000c35393730afa001419a818f124a0c0c0208064800b001c2b8856f0bda1b3c002877b00c9001603880070ae215bc2f680150076186430886a700c20014751963b0aea4a2401b8003011200d4187829926963882021c0290a410106c408298805700a4003802b0c321844020836d0d465174a724041800e013a01ec003000e186430886a31a7d00ae30c8611007a1a8c015403d800e000c30c856f0c2215c42f686a70afa186430880070ae215bc2f686a730e208cc02a4029805215347704019800e006469f402980e600a2015c00701120d749428d47000e15bc2b88d39008900a630886c7005200ac0209224805700a430886c7244a158c28d830f005600f2014d5af0051010619f8341008100a60218077005100c630c86110b6d00a6014964f00620102022c0070ade15c469b40318122001cb64927e805300a431186dd00620c040038a931532003c55240298052010e48285248053001c30c862300522914020933f01de594452a807f00fa106c02e83330525010600386190ade18442b886a70bda386a014c5630a7e001c36786190ade18442b885250082593c0d381010d4e1dc42f68df10a6200a2020c6230dba021c1ed805700ce14fc003808906ba18642b786110ae21a9c2f68df118de54444fe8ea7011e01040218a3f1cba399a020c0070ae215bc30c86110d4e17b46f88045011200d4031882b08c23b12014c52d000e15c42b785ed0ae600041cb8b0b1cb62bc2003cedd000e010436386110051001e0ea800680831b3c363807900821cda03cc07907823b7401c800702ba0aca03cd59f000d010619f8006807b02242b78a9f15320d8454a4007800e009e00188e0800f3b7401386cf0d8e00f439b82370396380c3088007000602241ae86210ae215ccade80412b1210346e18219276600fcb278084808301e401386cf0d8e00f439b80070782380c2818d10805f02241ae856f0ae228bc017403d8c22001c013823502be000c044835d0c42010401e958914d60ef446c403d804e56f401e80070e665b0c03a4041804e08d4003815f059e0a5401e800301120d7436786190c42188c36e86110ae21b1c0209589011a0ef4753839305de0cdc17d8293010102360038027046a02241ae86210c22562439986190c46241435082a91d4e0cdca8f82928103259c46b865d11f101d6044856f1d363b946de85791ca9010601e86110d8e48942938027066e001c0af86cf0d8e13e4280854b0ad61fc2013c03d069e00f40038733004e27f403a4027807a0d3c020808107fa001c39980268103)))) (q (q (ReplayFast.packedGroup 6 0x2284b5988df08bd004e6378ae511fa23ec37d84e925f61ba424880330025002600480190062000c002c00503aa001a018c30f018e002cbd6884711ce31bc18e8dd92d221bec05e8a8315ca5ec45624019818e002c454881318de000c572803115ca21745624009861e002402d875d115200d400c86cb00963a3c8d89015030a3d92004c00b00a6147c00481ee806b52e40aa8006806750cc020801480631ba43838401056e2162007c0031579001654c84f909c2003c0138031006600d458d8b17163a18c49c48b11000a013a01ac52b09b900ce0189333155100c60188027154d00c654c92d3004e2a6427c94691631009e013800f063e211a013c00f09f21564013402d818a2a62002c5290009003e00784f91549003e54c800f1525009e18f830f19c20d2a002c38d0009006601380188053009c02e4007804e001a00ac3ad0a850046be786fb00a1001601880052f1e054ca4a96630e3219bcb8b949507824c7411680052f1e054c04185d50e5a00a4b46846905de48dca9384570ed60f5c02b8055005a0ac41ff4005a92a0f0498e822d0e3219bcb8b80112cc6020c39984b90dae1b2420a84a9006611a417780f12c12005428e80050b15004625c86c90cde004421e947f0c2a00d2008d0070d92525400895790d3200d69df878080231b5c3649495263a19bcb7a88d5079e192c2238045050e0042019c6c9006a10fa018d49507824c7411687190cde5c5c27d8873101100a61c694268033153c00c4025909623143eb8510803f000c552401d8442089434440118cde4c74022931917c9003627c8713002221b436495a30e7a0034354847f0902258a006c00d09f2004439e82350e2621b436495a305b2001c6d08038801b13e4008873d068613e400886a90aaa0032008c52d002217a42f585d509f2073c01485630e7e3682008c4f90a5a0122000c479003a17ac2f4800109f2112c2968049039d0006a218001003a17a42f585b108f2010cb2180f30062009428187270e5a1ccc00d801f039e0f6400889ef04ed009623c801b003e073c019401f91f223a4487836b11dd006e323866900be3caa006c04903ad0006b21800d007e075c00e85df055e590c23c800d288600fc2a7853f003e4b44024961f0002006c026804711da0094474403f88f200ca006c01d0bbe0abc23c80432c86138427c87270ab2152c99b86d900625a94b21801d0bbe16c423c804315060184006803f11de23e4474890f0d7e0b8a030cb1d15ea2b6449a8b0e807f241c47788f911ee23b447486eb007d00ce0198564804b07b47b5849b1f45007601281d72d4211e430e801d013a01a4035806d313d0096b5084790c3a007404e85650a061404012806b313d0096b508479003a1594280861d013a191c20480ef1a9608bcb2a8371004a4e4a00ec01d08f2018200ec4790c8e1a84b5085030a021aac152801f003a627c209837103e20c82030d6a100c2590c019406186864f2201cc73d0686159201ac4b9096e125c24c84b50dae13f438984ff0ad600e427c84a9082a10f430a8629079e48944c7851d23fa45cc8fa91e520a2120c1af80e3023a00d4406880f26de0184108806302725764808406189fe00e427e804701ca08643b18f6101ce6134728405d800e157a024c04926c5016e18797ac80a7000c02540138922004a028d4c72589012e0258a9900162a9454d93b70f662a7ca0d8a94809700f4549403f8ad21c242d7889c807b2a64007803b80162a92017c00f153100861bc84e7094500662a5800680231aa4b0d834e801b00342ea80070aae140428186aa801b001c28185010aae34443558733069a0c7c003854b0aae13e428085031a221aac2d88733069e0c141a6831326ba0784b3a80f30e8e0034b52805d006200ec01f804b00422a1a006c7470a49001e003800d0a661ff428d97610a66158c08c827b02ca0c9c074805b2c9a25dc508400d800e146c001800d00320044005802f00521c1c01e89ad09a9004655c8ac9085e00a456d87b500222c4457b85690cb64d3442597d9150100a62378952803300340018007003200a428d85e7005e014401ec03d155501463298707110900660068003005210ba006c007001a000c28d80c700160064187831f0d720d2c1a4875d2cde058c15282db15060974c098a75157d0066003800307921c1c18786b92cde058c54186610a2a4c44463825d0ecd00463da852d08961e5423f846f00220d62006c003000e146c0148a950792031c383830f063e0d2c1a48235001a5b24154820925de058c00c85632f525d4200cc5310a2a006497e40298016001e019854d00521ff401980070051008657a8acd15620d4c5774007800e04642a694370a7e50bc193976107c201bc02980eb2c9a5dc401080510269014e29f806f0a9a03a40db805180fe01f40a885f50692014418288b3156e2a3418a805280b7025cb26400782321534a1b8833139e0cb42c889cd2c160bd417b960110b605bc36186d12c9a03a403f807d02ca0e542fa820d07ea061cb8a800703f207a2029cb19156e5c7c573405195e6014c56e404b98ba23144609355265e22749108b00807f2b34565971f155900ee57b8aeb2e3e2ae2014c003006615342248029163a1494574846508f611d423c804b15b22c541e5906110964c4440f887d118e107cbe783771632) (ReplayFast.packedGroup 4 0x4009801e8003000402c800d152a1e2c9da8a9a80272a6400492d31551003e0048aa9001e48bc00480131551003e4609303001e2a549878a98801f006cb6e4009801209ec54b4009aec2005455182df002e2a74004800e802f006454197611536005455184510caa005c55083cb06f21db447f4019aec22a6c00a8aa308a249c43878715003e00dc5504015aec22a6c386801504f62a5c00c8a8324e21c3c38a801f00422a8200cd761153609ec54b875112462a8200ac66724362a72009c25d01960c5c3c38a92801f075401440098a66045a003c007018e004400588790012004c007864d002a000c573401587b618bc2b386530df64fb437385bf2fde25f446288c129c2139c27684eb06ba21949aa887d260600742bf86872de228a422484592bc600ac00a83c5079a10344a4951f13be27e41698a08802b221c2888251092a249c4a4400f90f218bc00784550792009440a887d07ca54f42df8b66802700449db800315c10046187926b0016001c43c8009018e002c001801f0922194c37d980110b20044ac380152fde08940a385c508b223cc47a934a800f0c7c0ea8847000e000c013804a8013000c54c80c7001600241ed87b303ea004c063830f0eba1b2ca1a8a830cc21b8c00581f50076124437d958709d24beca198015105a)) (q (ReplayFast.packedGroup 2 0x2a9a000c001152600bc00f80091552002c553801312762a8a000c00f000e0004551401380122aa4a189223003e1bac02c8a9e800f001c0098aa6801f001c553400d80122aa438380091552003c5498007001a2a9a007c00f007a2a9a007c00f1546004e011800901ba2aa2007cedf001d00369268a988003) (q (ReplayFast.packedGroup 1 0xb454b4001801a00040028a9315320044290400580020024554800d24920dbc00f4001801a00040028a9a800300340048aa900022a5428d8a992eba) (ReplayFast.packedGroup 0 0xc0048aa90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34143 : (runProg 6 (evenMask 217) (s34143,get4 s34143 0) p34143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h45 h46 h47 h64 h78 h79 h86 h90 h91 h96 h106 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7155 u47 47),(R u1 Z4 1)⟩,⟨Z947,(R Z4565 u106 106),(R (R Z7842 u64 64) u128 128),Z947⟩,⟨Z1967,(R (R Z5334 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u53 Z2726 53),(R Z6218 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3803,(R Z7367 u47 47),(R u68 Z173 68)⟩,⟨Z1163,(R (R Z4767 u78 78) u86 86),Z1163,Z1163⟩,⟨Z2076,Z5528,Z2076,Z2076⟩,⟨Z2871,Z6506,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z396 1),(R Z4039 u78 78),(R (R Z7551 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1498,(R Z4889 u78 78),Z1498,Z1498⟩,⟨Z2285,Z5723,Z2285,Z2285⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6745 u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z664,(R (R Z4289 u26 26) u90 90),(R (R Z7704 u64 64) u128 128),Z664⟩,⟨Z1796,(R Z5191 u86 86),Z1796,Z1796⟩,⟨Z2583,Z5852,Z2583,Z2583⟩,⟨Z3333,(R Z6943 u47 47),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,Z7197,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4599,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),(R (R (R Z5363 u26 26) u90 90) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2747 117),Z6294,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,Z3858,(R Z7420 u47 47),Z225⟩,⟨(R u96 Z1216 96),(R (R (R Z4794 u26 26) u78 78) u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2159 u46 46),Z5556,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2906 u128 128),Z6581,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4146 u86 86),(R Z7585 u47 47),(R Z466 u26 26)⟩,⟨(R u96 Z1583 96),(R Z5059 u86 86),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5754 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3074 u64 64),(R (R Z6792 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4308 u26 26) u90 90),(R (R Z7747 u64 64) u128 128),(R u79 Z744 79)⟩,⟨(R u4 Z1828 4),Z5226,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z5966,Z2646,Z2646⟩,⟨Z3386,(R (R Z7026 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R (R Z7264 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4680,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2026,(R (R (R Z5381 u26 26) u90 90) u106 106),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z6350,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3882,(R (R Z7460 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u27 Z1349 27),(R Z4842 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2223,Z5658,Z2223,Z2223⟩,⟨(R (R u57 Z2929 57) u61 61),Z6666,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4188 u86 86),(R (R Z7626 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z5086 u26 26) u86 86) u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,(R Z5783 u106 106),Z2472,Z2472⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6845 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4419,(R Z7783 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1864 68),Z5267,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6030,Z2678,Z2678⟩,⟨Z3475,(R Z7064 u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,Z7321,(R u4 Z154 4)⟩,⟨Z1100,Z4719,Z1100,Z1100⟩,⟨Z2056,(R (R Z5405 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u53 Z2821 53),Z6426,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3988 u26 26) u78 78) u90 90),(R Z7498 u47 47),(R u4 Z352 4)⟩,⟨Z1453,(R (R Z4862 u78 78) u106 106),Z1453,Z1453⟩,⟨Z2242,Z5697,Z2242,Z2242⟩,⟨(R u121 Z2945 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R (R Z4257 u26 26) u90 90),(R (R Z7666 u64 64) u128 128),Z595⟩,⟨Z1729,(R (R Z5148 u86 86) u106 106),Z1729,Z1729⟩,⟨(R Z2504 u128 128),Z5809,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3208 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4520,(R (R Z7807 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),Z5300,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2704,Z6130,Z2704,Z2704⟩,⟨Z3574,Z7123,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R (R Z7162 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z966,(R Z4571 u106 106),(R (R Z7848 u64 64) u128 128),Z966⟩,⟨Z1971,(R (R Z5338 u26 26) u90 90),Z1971,Z1971⟩,⟨(R u53 Z2732 53),(R (R Z6229 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3823,(R (R Z7391 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1176,(R Z4777 u78 78),Z1176,Z1176⟩,⟨Z2080,Z5535,Z2080,Z2080⟩,⟨(R Z2881 u64 64),(R Z6522 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4045 u78 78),(R (R Z7561 u46 46) u47 47),(R u65 Z421 65)⟩,⟨Z1509,(R Z4893 u78 78),Z1509,Z1509⟩,⟨(R Z2291 u106 106),Z5736,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3013 57),(R Z6760 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4294 u26 26) u90 90),(R (R Z7722 u64 64) u128 128),(R u79 Z732 79)⟩,⟨Z1803,(R (R Z5197 u26 26) u90 90),Z1803,Z1803⟩,⟨Z2607,Z5860,Z2607,Z2607⟩,⟨Z3351,(R (R Z6970 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R Z7212 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4610,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2008,(R (R Z5368 u26 26) u90 90),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6310,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z249,Z3862,(R Z7431 u47 47),Z249⟩,⟨(R Z1231 u86 86),(R (R (R Z4798 u26 26) u78 78) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2189,Z5568,Z2189,Z2189⟩,⟨(R Z2910 u128 128),(R Z6614 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4161 u86 86),(R (R Z7596 u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u79 Z1593 79),(R Z5068 u86 86),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2432,(R Z5758 u106 106),Z2432,Z2432⟩,⟨Z3087,(R (R Z6805 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4312 u26 26) u90 90),(R (R Z7762 u64 64) u128 128),(R u79 Z749 79)⟩,⟨(R u4 Z1836 4),Z5232,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z5986,Z2660,Z2660⟩,⟨Z3422,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R Z7275 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z4690,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R (R Z5386 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u117 Z2784 117),Z6372,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3886,(R (R Z7473 u64 64) u128 128),(R u79 Z322 79)⟩,⟨(R u27 Z1363 27),(R Z4848 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2228,(R Z5663 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2933 121),(R Z6673 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4197,(R (R Z7632 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5105 u86 86) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5787 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6855 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4473 u106 106),Z7789,(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5276 u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2689,Z6054,Z2689,Z2689⟩,⟨Z3528,Z7076,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R Z7339 u46 46),(R u68 Z161 68)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨Z2060,(R (R Z5409 u26 26) u90 90),Z2060,Z2060⟩,⟨(R u117 Z2835 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4008 u78 78),Z7510,(R u68 Z366 68)⟩,⟨(R Z1470 u61 61),(R (R Z4866 u78 78) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2254,(R Z5708 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2949 57),Z6714,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z4265 u26 26) u90 90),(R Z7675 u47 47),(R u45 Z618 45)⟩,⟨Z1744,(R (R Z5156 u86 86) u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5813,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6897 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z859,Z4541,(R (R Z7817 u64 64) u128 128),Z859⟩,⟨(R Z1950 u46 46),Z5305,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2709,(R Z6158 u47 47),Z2709,Z2709⟩,⟨Z3581,Z7131,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,(R Z4577 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),Z970⟩,⟨Z1975,(R (R Z5354 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6250,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,(R (R Z7397 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1180,(R Z4783 u78 78),Z1180,Z1180⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5541,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R Z2885 u64 64),(R (R Z6530 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4121 u86 86),(R (R Z7566 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4897 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5744,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3027 121),Z6769,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4299 u26 26) u90 90),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u79 Z736 79)⟩,⟨Z1814,(R (R Z5202 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2611,Z5866,Z2611,Z2611⟩,⟨Z3357,Z6990,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,Z7225,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4652,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,(R (R Z5372 u26 26) u90 90),Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z6326,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3874,(R Z7441 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1279 121),(R Z4817 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),Z5582,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2917 57),Z6634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4173 u86 86),(R Z7601 u46 46),(R u79 Z526 79)⟩,⟨(R u96 Z1633 96),(R (R (R Z5077 u26 26) u86 86) u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u79 Z2436 79),(R Z5770 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3094,Z6823,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z753 79),Z4386,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u79 Z753 79)⟩,⟨(R u68 Z1851 68),Z5249,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6010,Z2666,Z2666⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1077,Z4702,Z1077,Z1077⟩,⟨Z2038,(R (R Z5397 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z6394,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3934 u106 106),(R (R Z7482 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u27 Z1403 27),(R Z4853 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2234,(R Z5671 u106 106),Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4213 u106 106),(R (R Z7642 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5114 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z5798,Z2485,Z2485⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6862 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4498,(R Z7794 u47 47),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1903 117),Z5282,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z6082,Z2693,Z2693⟩,⟨Z3536,(R (R Z7081 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3791,Z7346,(R u68 Z165 68)⟩,⟨Z1151,(R (R Z4754 u78 78) u86 86),Z1151,Z1151⟩,⟨Z2065,(R (R Z5413 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u117 Z2845 117),Z6457,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4024 u78 78),Z7520,(R u68 Z373 68)⟩,⟨Z1474,(R Z4872 u78 78),Z1474,Z1474⟩,⟨Z2266,(R Z5713 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2973 121),(R Z6727 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4270 u26 26) u90 90),(R Z7683 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1762 u106 106),(R Z5164 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5838,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3259 u128 128),Z6904,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4550,(R Z7824 u47 47),(R (R Z911 u86 86) u90 90)⟩,⟨Z1957,Z5310,Z1957,Z1957⟩,⟨Z2715,Z6170,Z2715,Z2715⟩,⟨Z3586,(R (R Z7136 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7173,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4584 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1981,(R (R Z5359 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u117 Z2742 117),Z6274,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3837,Z7412,(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5548 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,(R (R Z6565 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z447,(R Z4133 u86 86),(R Z7575 u47 47),Z447⟩,⟨Z1568,(R Z4901 u78 78),Z1568,Z1568⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5749,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),Z6783,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4303 u26 26) u90 90),(R Z7737 u46 46),(R u79 Z740 79)⟩,⟨Z1818,(R (R Z5206 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2635,Z5872,Z2635,Z2635⟩,⟨Z3380,(R Z7013 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R Z7245 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2021,(R (R (R Z5377 u26 26) u90 90) u106 106),Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z6342,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z3878,(R Z7450 u47 47),Z281⟩,⟨(R u27 Z1343 27),(R Z4825 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2219,Z5586,Z2219,Z2219⟩,⟨(R u57 Z2922 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4181 u86 86),(R Z7609 u47 47),(R u4 Z548 4)⟩,⟨(R u96 Z1638 96),(R (R (R Z5082 u26 26) u86 86) u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u79 Z2446 79),(R Z5776 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3101 u128 128),(R Z6835 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z757 79),Z4413,(R Z7773 u47 47),(R u79 Z757 79)⟩,⟨(R u68 Z1859 68),Z5263,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6022,Z2671,Z2671⟩,⟨Z3469,(R (R Z7052 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3761,Z7301,(R u4 Z149 4)⟩,⟨Z1088,Z4714,Z1088,Z1088⟩,⟨Z2050,(R (R Z5401 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u53 Z2817 53),Z6402,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3984 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 Z1439 96),(R Z4857 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2238,Z5679,Z2238,Z2238⟩,⟨(R u121 Z2941 121),(R Z6694 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,(R Z7656 u46 46),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),(R Z5137 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z5804,Z2493,Z2493⟩,⟨Z3204,(R Z6871 u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u96 Z804 96),Z4512,(R Z7800 u47 47),(R u96 Z804 96)⟩,⟨(R Z1919 u109 109),Z5293,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2699,(R (R Z6100 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3545,(R Z7103 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3797,Z7356,(R u68 Z169 68)⟩,⟨Z1156,(R (R Z4759 u78 78) u86 86),Z1156,Z1156⟩,⟨Z2070,(R (R Z5417 u26 26) u90 90),Z2070,Z2070⟩,⟨Z2857,Z6486,Z2857,Z2857⟩⟩,⟨⟨Z387,(R Z4032 u78 78),(R Z7536 u47 47),Z387⟩,⟨Z1487,(R Z4884 u78 78),Z1487,Z1487⟩,⟨Z2274,Z5719,Z2274,Z2274⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩,⟨⟨Z657,(R (R Z4278 u26 26) u90 90),(R (R Z7687 u64 64) u128 128),Z657⟩,⟨Z1782,(R Z5177 u86 86),Z1782,Z1782⟩,⟨Z2576,Z5845,Z2576,Z2576⟩,⟨Z3317,(R Z6928 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4555 u106 106),(R (R Z7832 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨Z1963,(R (R Z5329 u26 26) u90 90),Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6190,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,(R Z7142 u47 47),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R (R Z7157 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z950,(R Z4566 u106 106),(R Z7844 u46 46),Z950⟩,⟨Z1968,(R (R Z5335 u26 26) u90 90),Z1968,Z1968⟩,⟨(R u53 Z2728 53),(R Z6222 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3806,(R (R Z7369 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1165,(R (R (R Z4768 u26 26) u78 78) u90 90),Z1165,Z1165⟩,⟨Z2077,Z5531,Z2077,Z2077⟩,⟨Z2875,Z6510,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z398 1),(R Z4040 u78 78),(R Z7554 u47 47),(R u1 Z398 1)⟩,⟨Z1499,(R Z4890 u78 78),Z1499,Z1499⟩,⟨Z2287,Z5724,Z2287,Z2287⟩,⟨(R u57 Z3010 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z666,(R (R Z4290 u26 26) u90 90),(R Z7709 u47 47),Z666⟩,⟨Z1797,(R Z5192 u86 86),Z1797,Z1797⟩,⟨Z2585,Z5854,Z2585,Z2585⟩,⟨Z3335,(R (R Z6945 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z7198 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2003 u47 47),(R (R Z5364 u26 26) u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2748 117),Z6298,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z236,Z3859,(R (R Z7422 u64 64) u128 128),Z236⟩,⟨(R u96 Z1217 96),(R (R (R Z4795 u26 26) u78 78) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2160,Z5557,Z2160,Z2160⟩,⟨(R Z2907 u128 128),Z6594,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4149 u86 86) u106 106),Z7586,(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5061 u86 86),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5755 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3075 u64 64),Z6796,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4309 u26 26) u90 90),(R Z7755 u46 46),(R u79 Z745 79)⟩,⟨(R u4 Z1831 4),Z5228,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z5970,Z2649,Z2649⟩,⟨Z3390,(R Z7028 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R Z7269 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4682,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2027,(R (R Z5383 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u117 Z2780 117),Z6354,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3883,(R Z7465 u47 47),(R u79 Z316 79)⟩,⟨(R u27 Z1353 27),(R Z4843 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2224,Z5659,Z2224,Z2224⟩,⟨(R u121 Z2930 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4189 u26 26) u90 90),(R (R Z7627 u46 46) u47 47),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),(R (R (R Z5087 u26 26) u86 86) u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5784 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6847 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4420,(R (R Z7786 u64 64) u128 128),(R Z780 u15 15)⟩,⟨Z1865,(R Z5268 u106 106),Z1865,Z1865⟩,⟨Z2680,Z6034,Z2680,Z2680⟩,⟨Z3489,(R (R Z7067 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7328 u46 46),(R u4 Z158 4)⟩,⟨Z1101,Z4721,Z1101,Z1101⟩,⟨Z2057,(R (R Z5406 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u53 Z2822 53),Z6430,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3996 u78 78),(R (R Z7500 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1459,(R (R Z4863 u78 78) u106 106),Z1459,Z1459⟩,⟨Z2243,Z5704,Z2243,Z2243⟩,⟨Z2946,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4258 u26 26) u90 90),(R Z7670 u47 47),Z599⟩,⟨Z1734,(R (R Z5152 u86 86) u106 106),Z1734,Z1734⟩,⟨(R Z2505 u128 128),Z5810,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3209,(R Z6881 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z849 65),Z4528,(R (R Z7812 u46 46) u47 47),(R u65 Z849 65)⟩,⟨(R Z1946 u46 46),Z5302,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2705,Z6142,Z2705,Z2705⟩,⟨Z3575,(R Z7124 u46 46),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7164 u47 47),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4573 u106 106),(R (R Z7849 u46 46) u47 47),(R Z967 u91 91)⟩,⟨Z1972,(R (R Z5339 u26 26) u90 90),Z1972,Z1972⟩,⟨(R u53 Z2735 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3826,(R (R Z7392 u46 46) u47 47),(R u1 Z182 1)⟩,⟨Z1177,(R Z4779 u78 78),Z1177,Z1177⟩,⟨Z2081,Z5538,Z2081,Z2081⟩,⟨Z2882,(R Z6524 u47 47),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1510,(R Z4894 u78 78),Z1510,Z1510⟩,⟨(R Z2292 u106 106),Z5737,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6761 u47 47),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4296 u26 26) u90 90),(R Z7724 u47 47),(R u79 Z733 79)⟩,⟨Z1805,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1805,Z1805⟩,⟨Z2608,Z5861,Z2608,Z2608⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R (R Z7214 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4611,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R (R Z5369 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u117 Z2752 117),Z6314,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z250,Z3866,(R (R Z7433 u64 64) u128 128),Z250⟩,⟨Z1235,(R Z4814 u78 78),Z1235,Z1235⟩,⟨Z2198,Z5570,Z2198,Z2198⟩,⟨(R Z2911 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z493,(R Z4164 u86 86),Z7597,Z493⟩,⟨Z1594,(R Z5072 u86 86),Z1594,Z1594⟩,⟨Z2433,(R Z5759 u106 106),Z2433,Z2433⟩,⟨Z3088,Z6809,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z750 79),Z4374,(R (R Z7763 u46 46) u47 47),(R u79 Z750 79)⟩,⟨(R u4 Z1837 4),Z5233,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6000,Z2661,Z2661⟩,⟨Z3424,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R (R Z7282 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,(R (R Z5387 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u117 Z2785 117),Z6374,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3902 u86 86),(R Z7475 u46 46),(R u79 Z327 79)⟩,⟨(R u27 Z1364 27),(R (R Z4849 u78 78) u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2230,(R Z5666 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2934 121),(R Z6674 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4200,(R Z7639 u46 46),(R u4 Z566 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5106 u86 86),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2481,(R Z5788 u106 106),Z2481,Z2481⟩,⟨(R (R Z3180 u61 61) u64 64),Z6857,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4474 u106 106),(R (R Z7790 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5278,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2690,Z6058,Z2690,Z2690⟩,⟨Z3530,Z7077,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7340 u47 47),(R u68 Z162 68)⟩,⟨Z1137,Z4731,Z1137,Z1137⟩,⟨Z2061,(R (R Z5410 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u117 Z2836 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4009 u78 78) u106 106),(R (R Z7511 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1471 u61 61),(R (R Z4867 u78 78) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2259,(R Z5710 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2951 57),Z6716,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u45 Z619 45),(R (R Z4266 u26 26) u90 90),(R (R Z7677 u64 64) u128 128),(R u45 Z619 45)⟩,⟨Z1750,(R Z5158 u86 86),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5814,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6898 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z864,Z4542,Z7821,Z864⟩,⟨Z1952,Z5306,Z1952,Z1952⟩,⟨Z2710,Z6162,Z2710,Z2710⟩,⟨Z3582,Z7132,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z7170 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4578 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,(R (R Z5356 u26 26) u90 90),Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z6254,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3830,(R Z7408 u47 47),(R u65 Z207 65)⟩,⟨Z1181,(R (R (R Z4785 u26 26) u78 78) u90 90),Z1181,Z1181⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5542 u106 106),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2891,(R (R Z6532 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4125 u26 26) u86 86) u90 90),Z7567,(R u65 Z430 65)⟩,⟨Z1553,(R Z4898 u78 78),Z1553,Z1553⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5745,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3028 121),(R Z6775 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4300 u26 26) u90 90),(R Z7730 u47 47),(R u79 Z737 79)⟩,⟨Z1815,(R (R Z5203 u26 26) u90 90),Z1815,Z1815⟩,⟨Z2613,Z5867,Z2613,Z2613⟩,⟨Z3359,(R (R Z6991 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4663,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R (R (R Z5373 u26 26) u90 90) u106 106),Z2014,Z2014⟩,⟨(R u53 Z2756 53),Z6330,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3875,(R (R Z7443 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),(R Z4819 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),Z5583,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2918 57),(R Z6642 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4174 u86 86),(R Z7602 u47 47),(R u79 Z532 79)⟩,⟨(R u96 Z1634 96),(R (R (R (R Z5078 u26 26) u86 86) u90 90) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u79 Z2437 79),(R Z5773 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3098,(R Z6825 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z754 79),Z4398,(R (R Z7768 u64 64) u128 128),(R u79 Z754 79)⟩,⟨(R u68 Z1853 68),Z5257,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z6013 u46 46),Z2667,Z2667⟩,⟨Z3451,Z7044,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3758,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1082,Z4706,Z1082,Z1082⟩,⟨Z2040,(R (R Z5398 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u53 Z2808 53),(R (R Z6397 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3963,(R (R Z7483 u46 46) u47 47),(R u4 Z339 4)⟩,⟨(R u27 Z1404 27),(R Z4854 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4220,(R Z7648 u46 46),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5129 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z5800,Z2487,Z2487⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6866 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4502,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u79 Z793 79)⟩,⟨(R u117 Z1907 117),Z5283,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,(R Z6086 u46 46),Z2694,Z2694⟩,⟨Z3538,Z7087,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3792,(R Z7349 u46 46),(R u68 Z166 68)⟩,⟨Z1152,(R (R Z4756 u78 78) u86 86),Z1152,Z1152⟩,⟨Z2066,(R (R Z5414 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u117 Z2846 117),Z6470,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4025 u78 78),(R Z7527 u46 46),(R u68 Z377 68)⟩,⟨Z1476,(R Z4873 u78 78),Z1476,Z1476⟩,⟨Z2267,(R Z5714 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2974 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z653,(R (R Z4272 u26 26) u90 90),(R (R (R Z7684 u46 46) u64 64) u128 128),Z653⟩,⟨(R Z1763 u106 106),(R Z5173 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5839,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3260 u128 128),Z6910,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4552,(R (R Z7826 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1959,Z5311,Z1959,Z1959⟩,⟨Z2716,Z6174,Z2716,Z2716⟩,⟨Z3589,Z7137,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7177,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4586 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R (R Z5360 u26 26) u90 90),Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R Z6282 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3839,Z7414,(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z4790 u26 26) u78 78) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,(R Z5550 u106 106),Z2151,Z2151⟩,⟨Z2898,(R (R Z6566 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z453,(R Z4141 u86 86),Z7576,Z453⟩,⟨(R u27 Z1571 27),(R Z4902 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2388,Z5750,Z2388,Z2388⟩,⟨Z3052,Z6787,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4304 u26 26) u90 90),(R Z7738 u47 47),(R u79 Z741 79)⟩,⟨(R u4 Z1822 4),(R (R Z5207 u26 26) u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2636,Z5954,Z2636,Z2636⟩,⟨Z3382,(R (R Z7015 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R Z7253 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z4677,Z1018,Z1018⟩,⟨Z2022,(R (R (R Z5378 u26 26) u90 90) u106 106),Z2022,Z2022⟩,⟨(R u53 Z2760 53),(R (R Z6345 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3879,(R (R Z7452 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R u27 Z1344 27),(R Z4838 u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2220,(R Z5653 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2926 57),Z6654,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4182 u86 86),Z7613,(R u4 Z551 4)⟩,⟨(R u96 Z1640 96),(R (R (R Z5083 u26 26) u86 86) u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u79 Z2447 79),(R Z5778 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3102,(R Z6836 u47 47),Z3102,Z3102⟩⟩,⟨⟨Z758,Z4414,Z7777,Z758⟩,⟨(R u68 Z1860 68),Z5264,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R (R Z6025 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3470,Z7053,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3762,(R Z7303 u46 46),(R u4 Z150 4)⟩,⟨Z1090,Z4716,Z1090,Z1090⟩,⟨Z2052,(R (R Z5402 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u53 Z2818 53),Z6406,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3985 u26 26) u78 78) u90 90),(R (R Z7488 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4858 u78 78),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2239,Z5687,Z2239,Z2239⟩,⟨(R u121 Z2942 121),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4246,(R Z7657 u47 47),(R u68 Z589 68)⟩,⟨Z1706,(R Z5144 u86 86),Z1706,Z1706⟩,⟨Z2495,Z5806,Z2495,Z2495⟩,⟨(R Z3205 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4513 u106 106),(R (R Z7802 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1924,Z5294,Z1924,Z1924⟩,⟨Z2700,Z6106,Z2700,Z2700⟩,⟨Z3547,(R (R Z7106 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R Z7358 u46 46),(R u68 Z170 68)⟩,⟨Z1158,(R (R Z4761 u78 78) u86 86),Z1158,Z1158⟩,⟨Z2071,Z5521,Z2071,Z2071⟩,⟨Z2859,(R (R Z6490 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R Z4033 u78 78),(R (R Z7538 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1495,(R Z4885 u78 78),Z1495,Z1495⟩,⟨Z2275,Z5720,Z2275,Z2275⟩,⟨(R u57 Z3000 57),Z6738,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z658,(R (R Z4285 u26 26) u90 90),(R Z7693 u46 46),Z658⟩,⟨Z1787,(R Z5179 u86 86),Z1787,Z1787⟩,⟨Z2579,Z5848,Z2579,Z2579⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨Z917,(R Z4562 u106 106),(R Z7834 u47 47),Z917⟩,⟨Z1964,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2722 53),Z6206,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,(R (R Z7144 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7159 u46 46),(R u1 Z9 1)⟩,⟨Z956,(R Z4567 u106 106),(R (R (R Z7845 u46 46) u64 64) u128 128),Z956⟩,⟨Z1969,(R (R Z5336 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u53 Z2729 53),(R Z6224 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,Z3808,(R Z7384 u46 46),Z175⟩,⟨Z1166,(R (R Z4774 u78 78) u106 106),Z1166,Z1166⟩,⟨Z2078,(R Z5532 u106 106),Z2078,Z2078⟩,⟨Z2878,Z6514,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4041 u78 78),(R (R Z7556 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1500,(R Z4891 u78 78),Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z5732,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3011 57),Z6748,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,(R (R Z4291 u26 26) u90 90),(R Z7715 u47 47),Z669⟩,⟨Z1799,(R (R Z5194 u26 26) u90 90),Z1799,Z1799⟩,⟨Z2598,Z5856,Z2598,Z2598⟩,⟨Z3337,(R (R Z6958 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7199 u47 47),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4608,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2005,(R (R Z5366 u26 26) u90 90),Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z6302,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z242,Z3860,Z7428,Z242⟩,⟨(R u96 Z1226 96),(R (R (R Z4796 u26 26) u78 78) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2161 u46 46),Z5558,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2908,(R (R Z6598 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4150 u86 86) u106 106),(R (R Z7587 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1588 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5756 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3076,Z6798,Z3076,Z3076⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4310 u26 26) u90 90),(R Z7756 u47 47),(R u79 Z746 79)⟩,⟨(R u4 Z1833 4),Z5229,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z5974,Z2658,Z2658⟩,⟨Z3413,(R (R Z7030 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7273,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4683,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2028,(R (R Z5384 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z6358,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z317,Z3884,(R (R Z7467 u64 64) u128 128),Z317⟩,⟨(R u27 Z1355 27),(R Z4845 u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2225,Z5660,Z2225,Z2225⟩,⟨(R u121 Z2931 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4190 u26 26) u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1653 96),(R Z5103 u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5785 u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4469,(R Z7787 u46 46),(R (R Z781 u15 15) u32 32)⟩,⟨Z1871,(R Z5273 u106 106),Z1871,Z1871⟩,⟨Z2683,Z6042,Z2683,Z2683⟩,⟨Z3491,Z7071,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,(R (R Z7331 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z2058,(R (R Z5407 u26 26) u90 90),Z2058,Z2058⟩,⟨(R u117 Z2833 117),(R Z6440 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4004 u78 78),Z7501,(R u68 Z361 68)⟩,⟨Z1461,(R (R Z4864 u78 78) u106 106),Z1461,Z1461⟩,⟨Z2245,Z5706,Z2245,Z2245⟩,⟨(R u57 Z2947 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z607,(R (R Z4259 u26 26) u90 90),(R (R Z7672 u64 64) u128 128),Z607⟩,⟨Z1735,(R (R Z5153 u86 86) u106 106),Z1735,Z1735⟩,⟨(R Z2506 u128 128),Z5811,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4529,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),Z5303,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2706,Z6146,Z2706,Z2706⟩,⟨Z3577,(R Z7125 u47 47),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R (R Z7166 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R Z4574 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1973,(R (R Z5352 u26 26) u90 90),Z1973,Z1973⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6232 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z186 1),Z3827,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1178,(R Z4781 u78 78),Z1178,Z1178⟩,⟨Z2082,Z5539,Z2082,Z2082⟩,⟨(R Z2883 u64 64),Z6526,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4047 u78 78),(R Z7564 u47 47),(R u65 Z424 65)⟩,⟨Z1520,(R Z4895 u78 78),Z1520,Z1520⟩,⟨Z2293,Z5740,Z2293,Z2293⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4297 u26 26) u90 90),(R (R Z7726 u64 64) u128 128),(R u79 Z734 79)⟩,⟨Z1808,(R (R Z5199 u26 26) u90 90),Z1808,Z1808⟩,⟨Z2609,Z5862,Z2609,Z2609⟩,⟨Z3353,(R Z6978 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7220,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4618,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R (R Z5370 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2753,Z6318,Z2753,Z2753⟩⟩,⟨⟨Z251,Z3868,Z7439,Z251⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4815 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2210 u47 47),Z5571,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2914 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4165 u86 86),Z7598,(R Z515 u15 15)⟩,⟨(R u79 Z1595 79),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2434 79),(R Z5760 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3092,(R Z6814 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z751 79),Z4378,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u79 Z751 79)⟩,⟨(R u4 Z1838 4),Z5234,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z6002,Z2663,Z2663⟩,⟨Z3425,(R (R Z7036 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z4696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R (R Z5388 u26 26) u90 90),Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z6378,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,(R (R Z3910 u26 26) u90 90),(R Z7476 u47 47),Z330⟩,⟨(R u27 Z1367 27),(R Z4850 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2232,(R Z5668 u106 106),Z2232,Z2232⟩,⟨(R u121 Z2935 121),(R Z6678 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4206,(R Z7640 u47 47),(R u68 Z574 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5108 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2482,Z5796,Z2482,Z2482⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6860 u47 47),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4478,(R (R Z7791 u46 46) u47 47),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5280,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2691,Z6074,Z2691,Z2691⟩,⟨Z3531,(R Z7078 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R (R Z7342 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1143,(R (R Z4751 u78 78) u86 86),Z1143,Z1143⟩,⟨Z2062,(R (R Z5411 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u117 Z2843 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4012 u78 78) u106 106),(R Z7518 u46 46),(R u68 Z371 68)⟩,⟨(R Z1472 u61 61),(R Z4869 u78 78),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2261,(R Z5711 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2952 57),Z6719,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4268 u26 26) u90 90),(R (R Z7681 u64 64) u128 128),(R u79 Z637 79)⟩,⟨(R Z1760 u106 106),(R Z5162 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5815,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6900 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z885 u26 26),Z4543,(R (R Z7822 u64 64) u128 128),(R Z885 u26 26)⟩,⟨Z1954,Z5308,Z1954,Z1954⟩,⟨Z2713,(R (R Z6166 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3583,(R Z7133 u46 46),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4579 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R (R Z5357 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z6266,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,(R (R Z7410 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1182,(R (R (R Z4787 u26 26) u78 78) u90 90),Z1182,Z1182⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5544 u106 106),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2892,Z6534,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4126 u26 26) u86 86) u90 90),Z7569,(R u65 Z431 65)⟩,⟨(R u27 Z1564 27),(R Z4899 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5746,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3036 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4301 u26 26) u90 90),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u79 Z738 79)⟩,⟨Z1816,(R (R Z5204 u26 26) u90 90),Z1816,Z1816⟩,⟨Z2623,Z5868,Z2623,Z2623⟩,⟨Z3373,(R Z7005 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,(R Z7235 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2016,(R (R (R Z5375 u26 26) u90 90) u106 106),Z2016,Z2016⟩,⟨(R u53 Z2757 53),(R Z6334 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3876,Z7447,(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4822 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2216,Z5584,Z2216,Z2216⟩,⟨(R u57 Z2920 57),Z6646,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4177 u86 86),Z7603,(R Z543 u91 91)⟩,⟨(R u96 Z1635 96),(R (R (R Z5079 u26 26) u86 86) u90 90),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2444,(R Z5774 u106 106),Z2444,Z2444⟩,⟨(R Z3099 u128 128),(R Z6826 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z755 79),Z4402,Z7771,(R u79 Z755 79)⟩,⟨(R u68 Z1854 68),(R Z5258 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,(R Z6017 u47 47),Z2668,Z2668⟩,⟨Z3454,Z7048,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3759,(R (R Z7292 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1084,Z4708,Z1084,Z1084⟩,⟨Z2044,(R (R Z5399 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u53 Z2809 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3977 u78 78) u86 86),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4855 u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2236,Z5677,Z2236,Z2236⟩,⟨(R u121 Z2939 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4228,(R Z7649 u47 47),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),(R Z5134 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z5801,Z2489,Z2489⟩,⟨Z3201,(R (R Z6868 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4506,(R (R Z7796 u64 64) u128 128),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1909 117),Z5284,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2697,Z6094,Z2697,Z2697⟩,⟨Z3539,Z7095,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3793,(R Z7350 u47 47),(R u68 Z167 68)⟩,⟨Z1153,(R (R Z4757 u78 78) u86 86),Z1153,Z1153⟩,⟨Z2067,(R (R Z5415 u26 26) u90 90),Z2067,Z2067⟩,⟨(R u117 Z2847 117),(R Z6478 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4027 u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1479,(R Z4874 u78 78),Z1479,Z1479⟩,⟨Z2268,(R Z5716 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2977 121),Z6732,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z654,(R (R (R Z4273 u26 26) u90 90) u106 106),(R Z7685 u47 47),Z654⟩,⟨(R Z1764 u106 106),(R Z5174 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3261 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4553 u106 106),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z914 u90 90)⟩,⟨Z1961,Z5312,Z1961,Z1961⟩,⟨Z2717,Z6178,Z2717,Z2717⟩,⟨Z3591,Z7140,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R (R Z7187 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4595,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R (R Z5361 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u117 Z2744 117),Z6286,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3840,Z7418,(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z4792 u26 26) u78 78) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2157 u46 46),Z5552,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2901,(R (R Z6568 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z461 u26 26),(R Z4142 u86 86),(R (R Z7577 u64 64) u128 128),(R Z461 u26 26)⟩,⟨(R u96 Z1581 96),(R Z4903 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5751,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3072,(R Z6789 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4305 u26 26) u90 90),(R (R Z7740 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R u4 Z1825 4),Z5223,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z5958,Z2639,Z2639⟩,⟨Z3384,(R Z7018 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R (R Z7256 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4678,Z1023,Z1023⟩,⟨Z2024,(R (R (R Z5379 u26 26) u90 90) u106 106),Z2024,Z2024⟩,⟨(R u53 Z2761 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3880,(R Z7457 u46 46),(R Z303 u15 15)⟩,⟨(R u27 Z1346 27),(R (R Z4839 u78 78) u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2221,Z5654,Z2221,Z2221⟩,⟨(R u57 Z2927 57),(R Z6658 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4185 u86 86),(R Z7615 u47 47),(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),(R (R (R Z5084 u26 26) u86 86) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2448 u109 109),(R Z5779 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z6838 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z771,Z4417,(R Z7779 u47 47),Z771⟩,⟨(R u68 Z1862 68),Z5265,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2673,(R (R Z6026 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3471,Z7058,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3763,(R (R Z7306 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1093,Z4717,Z1093,Z1093⟩,⟨Z2053,(R (R Z5403 u26 26) u90 90),Z2053,Z2053⟩,⟨(R u53 Z2819 53),Z6418,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z3986 u26 26) u78 78) u90 90),Z7490,(R u4 Z347 4)⟩,⟨Z1449,(R (R Z4859 u78 78) u106 106),Z1449,Z1449⟩,⟨Z2240,Z5691,Z2240,Z2240⟩,⟨(R u121 Z2943 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4250,(R (R Z7659 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1712,(R Z5146 u86 86),Z1712,Z1712⟩,⟨Z2498,Z5807,Z2498,Z2498⟩,⟨(R Z3206 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4514 u106 106),(R Z7804 u46 46),(R u65 Z840 65)⟩,⟨Z1931,Z5296,Z1931,Z1931⟩,⟨Z2701,Z6110,Z2701,Z2701⟩,⟨Z3548,(R Z7114 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3800,(R (R Z7361 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1160,(R (R Z4764 u78 78) u86 86),Z1160,Z1160⟩,⟨Z2072,Z5523,Z2072,Z2072⟩,⟨Z2865,(R (R Z6492 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),(R Z4035 u78 78),(R (R Z7545 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1496,(R Z4887 u78 78),Z1496,Z1496⟩,⟨Z2276,Z5721,Z2276,Z2276⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z660,(R (R Z4286 u26 26) u90 90),(R (R Z7696 u64 64) u128 128),Z660⟩,⟨Z1789,(R Z5184 u86 86),Z1789,Z1789⟩,⟨Z2581,Z5849,Z2581,Z2581⟩,⟨Z3323,Z6940,Z3323,Z3323⟩⟩,⟨⟨(R u27 Z935 27),(R Z4563 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u27 Z935 27)⟩,⟨Z1965,(R (R Z5331 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u53 Z2724 53),Z6210,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R Z7149 u47 47),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7160 u47 47),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z4570 u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1970,(R (R Z5337 u26 26) u90 90),Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6226,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3809,(R (R Z7387 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1167,(R Z4775 u78 78),Z1167,Z1167⟩,⟨Z2079,Z5533,Z2079,Z2079⟩,⟨(R Z2880 u64 64),(R Z6518 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),(R (R Z7560 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1508,(R Z4892 u78 78),Z1508,Z1508⟩,⟨(R Z2290 u106 106),Z5734,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6749,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4293 u26 26) u90 90),(R Z7720 u47 47),(R Z677 u46 46)⟩,⟨Z1802,(R (R Z5196 u26 26) u90 90),Z1802,Z1802⟩,⟨Z2600,Z5859,Z2600,Z2600⟩,⟨Z3341,(R Z6967 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R (R Z7201 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4609,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2007,(R (R Z5367 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z6306,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z248,Z3861,(R Z7430 u46 46),Z248⟩,⟨(R u96 Z1228 96),(R (R (R Z4797 u26 26) u78 78) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2162 u46 46),Z5567,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2909 u128 128),Z6602,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4151 u86 86) u106 106),(R Z7593 u46 46),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5064 u86 86),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5757 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3086,(R Z6803 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4311 u26 26) u90 90),(R (R Z7758 u64 64) u128 128),(R u79 Z747 79)⟩,⟨(R u4 Z1834 4),Z5231,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,Z5978,Z2659,Z2659⟩,⟨Z3417,(R (R Z7031 u46 46) u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R Z7274 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z4686,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2029,(R (R Z5385 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u117 Z2782 117),Z6366,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3885,Z7468,(R u79 Z321 79)⟩,⟨(R u27 Z1358 27),(R Z4846 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2226,Z5662,Z2226,Z2226⟩,⟨(R u121 Z2932 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4192 u26 26) u90 90),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5104 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5786 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R Z6853 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4470,(R Z7788 u47 47),(R (R Z782 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),(R Z5275 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,Z6050,Z2684,Z2684⟩,⟨Z3527,Z7072,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,Z7332,(R u68 Z160 68)⟩,⟨Z1134,Z4729,Z1134,Z1134⟩,⟨Z2059,(R (R Z5408 u26 26) u90 90),Z2059,Z2059⟩,⟨(R u117 Z2834 117),Z6442,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4005 u78 78),(R Z7508 u46 46),(R u68 Z365 68)⟩,⟨(R Z1469 u61 61),(R (R Z4865 u78 78) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R u57 Z2948 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4260 u26 26) u90 90),(R Z7674 u46 46),(R u45 Z609 45)⟩,⟨Z1739,(R (R Z5154 u86 86) u106 106),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5812,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4537,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),Z5304,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2707,Z6150,Z2707,Z2707⟩,⟨Z3579,(R (R Z7127 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R Z7167 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4576 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1974,(R (R (R Z5353 u26 26) u90 90) u106 106),Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6234,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1179,(R Z4782 u78 78),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z5540,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2884 u64 64),(R (R Z6529 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4048 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1530 96),(R Z4896 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2294 u106 106),Z5742,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3026 121),Z6764,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4298 u26 26) u90 90),(R (R Z7727 u46 46) u47 47),(R u79 Z735 79)⟩,⟨Z1813,(R (R Z5201 u26 26) u90 90),Z1813,Z1813⟩,⟨Z2610,Z5865,Z2610,Z2610⟩,⟨Z3355,(R (R Z6981 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R Z7223 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4620,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,(R (R Z5371 u26 26) u90 90),Z2012,Z2012⟩,⟨(R u53 Z2754 53),Z6322,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z254,Z3873,(R Z7440 u46 46),Z254⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4816 u78 78) u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2212 u47 47),Z5576,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2916 57),Z6630,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,(R Z4166 u86 86),Z7600,Z523⟩,⟨(R u79 Z1599 79),(R (R (R Z5076 u26 26) u86 86) u90 90),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2435,(R Z5769 u106 106),Z2435,Z2435⟩,⟨Z3093,Z6821,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z752 79),(R Z4382 u106 106),(R Z7766 u47 47),(R u79 Z752 79)⟩,⟨(R u68 Z1848 68),Z5247,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z6006,Z2665,Z2665⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3741,(R (R Z7287 u46 46) u47 47),(R u4 Z144 4)⟩,⟨(R Z1070 u86 86),Z4698,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2036,(R (R Z5389 u26 26) u90 90),Z2036,Z2036⟩,⟨Z2806,(R Z6386 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z334,Z3930,(R (R Z7478 u64 64) u128 128),Z334⟩,⟨Z1394,(R Z4852 u78 78),Z1394,Z1394⟩,⟨Z2233,(R Z5669 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z6682,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4209,Z7641,(R u68 Z577 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5111 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2484,Z5797,Z2484,Z2484⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6861,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z791 79),Z4494,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u79 Z791 79)⟩,⟨(R u117 Z1900 117),Z5281,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2692,Z6078,Z2692,Z2692⟩,⟨Z3533,(R Z7079 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7345,(R u68 Z164 68)⟩,⟨Z1146,(R (R (R (R Z4752 u26 26) u78 78) u86 86) u90 90),Z1146,Z1146⟩,⟨Z2064,(R (R Z5412 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u117 Z2844 117),Z6450,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4016 u78 78),(R Z7519 u47 47),(R u68 Z372 68)⟩,⟨(R Z1473 u61 61),(R Z4870 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2264,(R Z5712 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6725,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4269 u26 26) u90 90),(R (R Z7682 u46 46) u47 47),(R u79 Z639 79)⟩,⟨Z1761,(R Z5163 u86 86),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5816,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3258 u128 128),Z6903,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z888 u26 26),Z4546,(R Z7823 u46 46),(R Z888 u26 26)⟩,⟨Z1955,Z5309,Z1955,Z1955⟩,⟨Z2714,(R (R Z6168 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3585,(R Z7134 u47 47),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R (R Z7172 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4582 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1978,(R (R Z5358 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u117 Z2741 117),Z6270,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,Z7411,(R u65 Z212 65)⟩,⟨Z1186,(R (R (R Z4788 u26 26) u78 78) u90 90),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z5547 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R Z6554 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z436,(R (R (R Z4128 u26 26) u86 86) u90 90),(R Z7574 u46 46),Z436⟩,⟨(R u27 Z1566 27),(R Z4900 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5748,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R u121 Z3037 121),Z6781,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4302 u26 26) u90 90),Z7736,(R u79 Z739 79)⟩,⟨Z1817,(R (R Z5205 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2634,Z5871,Z2634,Z2634⟩,⟨Z3375,(R (R Z7008 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2020,(R (R (R Z5376 u26 26) u90 90) u106 106),Z2020,Z2020⟩,⟨(R u53 Z2758 53),(R Z6338 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3877,(R Z7449 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u27 Z1342 27),(R Z4823 u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2217,Z5585,Z2217,Z2217⟩,⟨(R u57 Z2921 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R Z4178 u86 86),(R (R Z7604 u64 64) u128 128),Z546⟩,⟨(R u96 Z1637 96),(R (R (R Z5081 u26 26) u86 86) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u79 Z2445 79),(R Z5775 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3100 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z756 79),Z4405,(R Z7772 u46 46),(R u79 Z756 79)⟩,⟨(R u68 Z1857 68),Z5259,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,(R Z6018 u47 47),Z2670,Z2670⟩,⟨Z3456,(R Z7049 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3760,Z7297,(R u4 Z148 4)⟩,⟨Z1087,Z4713,Z1087,Z1087⟩,⟨Z2047,(R (R Z5400 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u53 Z2810 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3982 u78 78),(R Z7486 u47 47),(R u4 Z341 4)⟩,⟨(R u96 Z1438 96),(R Z4856 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2237,Z5678,Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R (R Z6689 u46 46) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4237,(R (R Z7651 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R Z5136 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z5802,Z2491,Z2491⟩,⟨Z3203,(R Z6870 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u96 Z803 96),Z4510,(R Z7799 u46 46),(R u96 Z803 96)⟩,⟨(R u117 Z1913 117),Z5292,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2698,(R (R Z6098 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3540,Z7096,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R (R Z7352 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1155,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1155,Z1155⟩,⟨Z2068,(R (R Z5416 u26 26) u90 90),Z2068,Z2068⟩,⟨(R u117 Z2848 117),(R Z6482 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4028 u78 78),Z7531,(R u68 Z379 68)⟩,⟨Z1481,(R Z4875 u78 78),Z1481,Z1481⟩,⟨Z2273,Z5718,Z2273,Z2273⟩,⟨(R (R Z2998 u90 90) u106 106),Z6733,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z655,(R (R (R Z4274 u26 26) u90 90) u106 106),(R (R (R Z7686 u47 47) u64 64) u128 128),Z655⟩,⟨Z1765,(R Z5176 u86 86),Z1765,Z1765⟩,⟨Z2560,Z5843,Z2560,Z2560⟩,⟨Z3263,Z6921,Z3263,Z3263⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4554 u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z915 u86 86) u90 90)⟩,⟨Z1962,(R (R Z5328 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2718,Z6182,Z2718,Z2718⟩,⟨Z3593,(R Z7141 u46 46),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7191,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4597,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),(R (R Z5362 u26 26) u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2745 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R Z7419 u46 46),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z4793 u26 26) u78 78) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2158 u46 46),Z5555,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2904,Z6578,Z2904,Z2904⟩⟩,⟨⟨Z462,(R Z4145 u86 86),Z7580,Z462⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5752,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3073 u64 64),(R Z6790 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4306 u26 26) u90 90),Z7746,(R u79 Z743 79)⟩,⟨(R u4 Z1827 4),Z5224,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3385,(R (R Z7021 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R Z7262 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4679,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2025,(R (R (R Z5380 u26 26) u90 90) u106 106),Z2025,Z2025⟩,⟨(R u53 Z2762 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,Z3881,(R Z7458 u47 47),Z304⟩,⟨(R u27 Z1347 27),(R Z4840 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2222,Z5657,Z2222,Z2222⟩,⟨(R u57 Z2928 57),(R Z6662 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4186 u86 86),(R (R Z7622 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),(R (R (R Z5085 u26 26) u86 86) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,(R Z5780 u106 106),Z2454,Z2454⟩,⟨(R Z3104 u128 128),(R Z6844 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z773,Z4418,(R (R Z7781 u64 64) u128 128),Z773⟩,⟨(R u68 Z1863 68),Z5266,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R (R Z6028 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R Z7317 u47 47),(R u4 Z152 4)⟩,⟨Z1098,Z4718,Z1098,Z1098⟩,⟨Z2055,(R (R Z5404 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u53 Z2820 53),Z6422,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3987 u26 26) u78 78) u90 90),Z7492,(R u4 Z351 4)⟩,⟨Z1450,(R (R Z4861 u78 78) u106 106),Z1450,Z1450⟩,⟨Z2241,Z5692,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R Z7663 u46 46),(R u68 Z592 68)⟩,⟨Z1726,(R Z5147 u86 86),Z1726,Z1726⟩,⟨(R Z2503 u128 128),Z5808,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z6878 u46 46) u47 47),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4515 u106 106),(R Z7805 u47 47),(R u65 Z843 65)⟩,⟨Z1937,Z5297,Z1937,Z1937⟩,⟨Z2703,Z6126,Z2703,Z2703⟩,⟨Z3550,(R (R Z7117 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,(R Z7366 u46 46),(R u68 Z172 68)⟩,⟨Z1161,(R (R Z4765 u78 78) u86 86),Z1161,Z1161⟩,⟨Z2073,Z5525,Z2073,Z2073⟩,⟨Z2869,Z6498,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z395 1),(R Z4038 u78 78),(R Z7549 u47 47),(R u1 Z395 1)⟩,⟨Z1497,(R Z4888 u78 78),Z1497,Z1497⟩,⟨Z2278,Z5722,Z2278,Z2278⟩,⟨(R u57 Z3002 57),(R Z6744 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z663,(R (R Z4288 u26 26) u90 90),(R Z7702 u47 47),Z663⟩,⟨Z1790,(R Z5189 u86 86),Z1790,Z1790⟩,⟨Z2582,Z5851,Z2582,Z2582⟩,⟨Z3331,(R Z6942 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z944,(R Z4564 u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),Z944⟩,⟨Z1966,(R (R Z5333 u26 26) u90 90),Z1966,Z1966⟩,⟨(R u53 Z2725 53),Z6214,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R (R Z7151 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34143 ok34143)
