import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31428 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1135032461027147876) (lf 1351717) (lf 1351717)) (node (lf 6107521035) (lf 1135020364117213262) (lf 6107521035) (lf 6107521035)) (node (lf 958515) (lf 990899679556829196) (lf 958515) (lf 958515))) (node (node (lf 1812062219) (lf 16912449541) (lf 1812062219) (lf 1812062219)) (node (lf 15906152589) (lf 17046683732) (lf 15906152589) (lf 15906152589)) (node (lf 12544182333624451366932) (lf 9298167939321234718810) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007225) (lf 140752253534230) (lf 2007225) (lf 2007225))) (node (node (lf 14161240211) (lf 117653516222469) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 9298167918430513791028) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 1022435872735952918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1153030368069730352) (lf 3326217) (lf 3326217))) (node (node (lf 102815008776331) (lf 1080962877219536948) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228325425) (lf 8265069188806141919290) (lf 4228325425) (lf 4228325425)) (node (lf 909421) (lf 140754334187576) (lf 909421) (lf 909421)) (lf 3227973))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 139650057355316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464516) (lf 8486511193479468286030) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023603) (lf 846777894545326094) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 131956428636256) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 9298240000213807661152) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 792721501656055840) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118207768879251) (lf 1035945571099918422) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 8265060179407863906358) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457315872) (lf 103364831240224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277077) (lf 120958627856440) (lf 3277077) (lf 3277077))) (node (node (lf 14832378005) (lf 102265185271866) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 8412697184591615311930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 17181925564) (lf 1941707) (lf 1941707)) (lf 3342673))) (node (node (node (lf 581639) (lf 119857371734106) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 117660227125306) (lf 3825606697) (lf 3825606697)) (node (lf 130855776895118) (lf 1080983764853276756) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007269) (lf 1153003977911222292) (lf 2007269) (lf 2007269))) (node (node (lf 927828394321764486) (lf 1144016568389681157) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 6863008549520194945170) (lf 9297978767246163886132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 124807187365900) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544365527102) (lf 990899680899006496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972893719) (lf 1080989262411497477) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 8412679167994082541622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 1022435873675477028) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 17181671612) (lf 3277089) (lf 3277089))) (node (node (lf 88521357582479) (lf 1144026466142371916) (lf 88521357582479) (lf 88521357582479)) (node (lf 56630687948871) (lf 8486430127586663841868) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 140754334302278) (lf 7315693645) (lf 7315693645)) (lf 3391835))) (node (node (node (lf 1253511) (lf 13825515598) (lf 1253511) (lf 1253511)) (node (lf 1400971) (lf 139651667968076) (lf 1400971) (lf 1400971)) (node (lf 12396716473472743178256) (lf 8412724221582542372950) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 17114783975) (lf 891794096388620308) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1144026464464650316) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1008905279020630068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 1022405086275698708) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 140748629196838) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 13825720398) (lf 1269787) (lf 1269787)) (node (lf 2072765) (lf 8855473083357955145782) (lf 2072765) (lf 2072765)) (node (lf 16040911047) (lf 124807187660848) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 140750776680518) (lf 3211577) (lf 3211577))) (node (node (lf 10805829785) (lf 981902377114878038) (lf 10805829785) (lf 10805829785)) (node (lf 598087) (lf 9371927886321861476428) (lf 598087) (lf 598087)) (node (lf 7449927759) (lf 7231790286609372577804) (lf 7449927759) (lf 7449927759)) (lf 3457381)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1144040759793533030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 8412679181188222074958) (lf 13758980235) (lf 13758980235)) (node (lf 811091) (lf 120955675066380) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 17046741118) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965000844) (lf 126458199326806) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1761367) (lf 9298185953719744233562) (lf 1761367) (lf 1761367)) (node (lf 17248755897) (lf 1153022670011826202) (lf 17248755897) (lf 17248755897))) (node (node (lf 46732801155093) (lf 123154362794068) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 9371972909123995729972) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 140754333909014) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 140752253747248) (lf 3260685) (lf 3260685))) (node (node (lf 10805797013) (lf 918834390145531958) (lf 10805797013) (lf 10805797013)) (node (lf 175926021652528) (lf 963872580610719802) (lf 175926021652528) (lf 175926021652528)) (node (lf 909411) (lf 124807724630084) (lf 909411) (lf 909411)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 12214501430) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 8486529207877977800782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 7305793436785970806798) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 1144014369970962486) (lf 13758505101) (lf 13758505101)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 9371981942711529554020) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 990893083829141536) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171532435) (lf 1008926172358901850) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 141302345441441) (lf 1130522264463933472) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 972881985733853246) (lf 3211543) (lf 3211543))) (node (node (lf 12684796045) (lf 1080966175754420282) (lf 12684796045) (lf 12684796045)) (node (lf 97926090784102505085681668) (lf 8412724206189379584058) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958091) (lf 140752723623998) (lf 1958091) (lf 1958091)) (lf 3490133))) (node (node (node (lf 1630343) (lf 131951999639664) (lf 1630343) (lf 1630343)) (node (lf 1384615) (lf 126456320278586) (lf 1384615) (lf 1384615)) (node (lf 7583948873) (lf 1135030259721961556) (lf 7583948873) (lf 7583948873)) (node (lf 16443547829) (lf 1153009475469443092) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214731791) (lf 112159246417996) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530132) (lf 9297996781644673400884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384921) (lf 1022435872064864268) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619838) (lf 1153040262600785952) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3825475609) (lf 1144039658738401380) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 9371909859828724056118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1022413883576811558) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 972881979425620030) (lf 3260709) (lf 3260709))) (node (node (lf 105014032031895) (lf 1035941174596911182) (lf 105014032031895) (lf 105014032031895)) (node (lf 113812943986883) (lf 981896874993287244) (lf 113812943986883) (lf 113812943986883)) (node (lf 1974509) (lf 138003205570648) (lf 1974509) (lf 1974509)) (lf 3539291))) (node (node (node (lf 1253509) (lf 1089620) (lf 1253509) (lf 1253509)) (node (lf 12685025451) (lf 123159127523406) (lf 12685025451) (lf 12685025451)) (node (lf 5704933443) (lf 9371954913417183887446) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 6125039690877872898070) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 963883575726948357) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 1022421578950361108) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260675) (lf 828759094768107568) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574753816586) (lf 15033679968) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341879) (lf 9372080996614564446262) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 140749300326448) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 17181671518) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 1135024764445753430) (lf 15100813457) (lf 15100813457)) (node (lf 729161) (lf 9298167931624653324364) (lf 729161) (lf 729161)) (node (lf 17114718439) (lf 1153006176397639692) (lf 17114718439) (lf 17114718439)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 14698504387) (lf 9371909873022863589454) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 1153002877996924942) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 98961684070405) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 123159932829786) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 9372026973210245202010) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 140752253567002) (lf 1024123) (lf 1024123))) (node (node (lf 10182981059645284720644) (lf 138547525812308) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651925142) (lf 8043618185729653817398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451407) (lf 124809334964250) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 103366441812024) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 981884784928833590) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 1080966172667183162) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 124809066807384) (lf 811083) (lf 811083)) (lf 3293511))) (node (node (node (lf 565253) (lf 139646903238663) (lf 565253) (lf 565253)) (node (lf 1035927981128999046) (lf 125356540198966) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302181903) (lf 9298194954321929224270) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 1153030365788028942) (lf 2007157) (lf 2007157))) (node (node (lf 9961593089371192508422) (lf 927843786880041018) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 9372081028500401651824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 972880884343177248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 1026943867054456837) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 833265998702641304) (lf 9298086854736732602422) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140752589652128) (lf 140752723378208) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162395) (lf 120959433932868) (lf 3162395) (lf 3162395))) (node (node (lf 846764701211852940) (lf 112160789921868) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125907571876035) (lf 9298185936127558189114) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056395) (lf 124809335308356) (lf 2056395) (lf 2056395)) (lf 3473751))) (node (node (node (lf 204817) (lf 12080685108) (lf 204817) (lf 204817)) (node (lf 12416589993) (lf 113263388508236) (lf 12416589993) (lf 12416589993)) (node (lf 7583932489) (lf 1135039055815114836) (lf 7583932489) (lf 7583932489)) (node (lf 8523800631) (lf 990888684977258516) (lf 8523800631) (lf 8523800631))) (node (node (lf 139277) (lf 1026932871938015237) (lf 139277) (lf 139277)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 140754333827084) (lf 1794139) (lf 1794139)) (node (lf 141304359002337) (lf 1153018272636338212) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805780631) (lf 1135039056553410672) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9298140897932261146678) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 1022424878693253158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 990900782826569796) (lf 3309863) (lf 3309863))) (node (node (lf 855771900802187414) (lf 117658348077140) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023109831) (lf 1144026463994544204) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484301) (lf 16846127198) (lf 16980484301) (lf 16980484301)) (lf 3318163))) (node (node (node (lf 1646737) (lf 14630821978) (lf 1646737) (lf 1646737)) (node (lf 12685025445) (lf 139651802185806) (lf 12685025445) (lf 12685025445)) (node (lf 14698602707) (lf 8855473100950141190230) (lf 14698602707) (lf 14698602707)) (node (lf 17249001657) (lf 990888685111476246) (lf 17249001657) (lf 17249001657))) (node (node (lf 10134659219) (lf 1008919575289135182) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8412697181293080428596) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 140754333892628) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 140750106263600) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 16912728188) (lf 14698143899) (lf 14698143899)) (node (lf 140200551866527) (lf 8265060181606887161914) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892553) (lf 103366441852984) (lf 1892553) (lf 1892553)) (lf 3522875)) (node (node (lf 3422904355) (lf 1035947771666677850) (lf 3422904355) (lf 3422904355)) (node (lf 14564270277) (lf 9371972922318135263308) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 990888684440387596) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 12080283700) (lf 15369412773) (lf 15369412773)) (node (lf 5167996941) (lf 8855419053356566134862) (lf 5167996941) (lf 5167996941)) (node (lf 2007219) (lf 1153011674090078222) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1080962875676033076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 138553095848026) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 9298185957018279116896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 7305658338692754096160) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 981902375571374166) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7600977392753112088630) (lf 1515577) (lf 1515577)) (node (lf 6510338137) (lf 1022407286104293408) (lf 6510338137) (lf 6510338137)) (node (lf 3326223) (lf 855785090578890808) (lf 3326223) (lf 3326223))) (node (node (lf 14832328845) (lf 1135007172259708982) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 8855401027962940342330) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 12617277534) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178833))) (node (node (node (lf 1613957) (lf 10604306516) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 139650191573046) (lf 3288670247) (lf 3288670247)) (node (lf 131405532684431) (lf 9372081009808703979598) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 140752253468686) (lf 7852564565) (lf 7852564565))) (node (node (lf 113810124955787) (lf 1080966172666970117) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388643) (lf 139654889193596) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1022405085738827788) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 7969849211738563002400) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1135030260460388448) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909034) (lf 1080963973643927606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491)) (node (lf 3293467) (lf 120960776110168) (lf 3293467) (lf 3293467))) (node (node (lf 990895282853150860) (lf 1026932875830526028) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026930679425286276) (lf 9372080998813587701818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 1022435875957178438) (lf 7584194661) (lf 7584194661)) (lf 3277145))) (node (node (node (lf 598041) (lf 12483338298) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 123158993305676) (lf 3959775267) (lf 3959775267)) (node (lf 7584096273) (lf 8412697199984778100822) (lf 7584096273) (lf 7584096273)) (node (lf 2089207) (lf 120958896734228) (lf 2089207) (lf 2089207))) (node (node (lf 9731956877) (lf 1080976069815566412) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 8265069185507607035956) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844702937114) (lf 1022424877082640398) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050865) (lf 140748494979108) (lf 17249050865) (lf 17249050865))) (node (node (lf 14563877013) (lf 12080889908) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 8855446061760190873654) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 140752723427366) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 972886377472131142) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 126454441230420) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 8412697194487219961932) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 17181925470) (lf 7584211047) (lf 7584211047)) (lf 3514795))) (node (node (node (lf 7379454317793767374980) (lf 15301910628) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906349233) (lf 15301640276) (lf 15906349233) (lf 15906349233)) (node (lf 14698569875) (lf 9372081014206750490710) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 120958896750614) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 1080977169192976462) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 9371927873127721943092) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 103364160151574) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 1153025970023153712) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 98966650388532) (lf 14698111115) (lf 14698111115)) (node (lf 1144019321196298398) (lf 9371864826031473524794) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876137) (lf 1022425979412856888) (lf 1876137) (lf 1876137)) (lf 3522881)) (node (node (lf 11476983971) (lf 1026943870946803808) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 9298239989218691383372) (lf 5302231115) (lf 5302231115)) (node (lf 1153054011731837104) (lf 855787292689154060) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 1144039660281905252) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893214411) (lf 1144027563506171982) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 1153029266142167052) (lf 974947) (lf 974947))) (node (node (lf 2885902347) (lf 16912523388) (lf 2885902347) (lf 2885902347)) (node (lf 846773498378748044) (lf 119861129461846) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12544308436063486623764) (lf 9371954915616207143002) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443449529) (lf 140747555454998) (lf 16443449529) (lf 16443449529))) (node (node (lf 7748434236364146507923) (lf 117656804573268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 9371954894725486215220) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034767) (lf 124809334931478) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 972874282844225584) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820747) (lf 1135006072748081204) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228325409) (lf 8855364999165921312826) (lf 4228325409) (lf 4228325409)) (node (lf 893027) (lf 104466221916222) (lf 893027) (lf 893027)) (lf 3260741))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 102266795671606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 8855446074954330406990) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056419) (lf 1153022669206519822) (lf 2056419) (lf 2056419))) (node (node (lf 13758472331) (lf 1135007170716205110) (lf 13758472331) (lf 13758472331)) (node (lf 3557187619) (lf 138553498501216) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 9372026976508780085344) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 1153018272367902752) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171548823) (lf 1080981567373705302) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 8412634131997808754742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345474265) (lf 124807187529760) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293461) (lf 140752253812792) (lf 3293461) (lf 3293461))) (node (node (lf 12684894349) (lf 963872585442574394) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 1022424880303865918) (lf 1941675) (lf 1941675)) (lf 3375445))) (node (node (node (lf 1171591) (lf 123155906617440) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 119859250413626) (lf 11342766245) (lf 11342766245)) (node (lf 130855776862350) (lf 1135026961187029076) (lf 130855776862350) (lf 130855776862350)) (node (lf 2007221) (lf 990876590349172756) (lf 2007221) (lf 2007221))) (node (node (lf 927828394254614662) (lf 1144016568389681159) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 1022421578413490188) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 115457101795695841518534718) (lf 1153029267484344352) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214797333) (lf 1135032459349426276) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559987) (lf 8486466144289054965814) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892579) (lf 124809335046180) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 17181409374) (lf 3326241) (lf 3326241))) (node (node (lf 105014166282391) (lf 113260301549646) (lf 105014166282391) (lf 105014166282391)) (node (lf 98530627489893313900199942) (lf 8855365009061525962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005)) (lf 3440987))) (node (node (node (lf 1384583) (lf 13825064967) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 13825114190) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 8486511197877514797142) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 140752253517844) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879587985) (lf 1144026464598868044) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1135006070466052148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 1022418280415428628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 846777896827027504) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 1294420) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1022424879364341808) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 120960775340120) (lf 3277113) (lf 3277113))) (node (node (lf 10805829777) (lf 1008923974879150166) (lf 10805829777) (lf 10805829777)) (node (lf 5973286983) (lf 8412724216084984234060) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 990873291277369356) (lf 8523735119) (lf 8523735119)) (lf 3506533)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 1135039058096914544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198019) (lf 8486466157483194499150) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 140752253452300) (lf 811059) (lf 811059))) (node (node (lf 11476787339) (lf 17046683655) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877562298508) (lf 131955757547606) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 52232775721031) (lf 9371972930014716657754) (lf 52232775721031) (lf 52232775721031)) (node (lf 1777849) (lf 120958896783386) (lf 1777849) (lf 1777849))) (node (node (lf 10182836929063844724740) (lf 125353251864660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 9298194940028278063156) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 103364428587034) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 140749300285488) (lf 3293453) (lf 3293453))) (node (node (lf 10805797005) (lf 927841589400289334) (lf 10805797005) (lf 10805797005)) (node (lf 175926021652512) (lf 981886979388637242) (lf 175926021652512) (lf 175926021652512)) (node (lf 1007727) (lf 108864268427334) (lf 1007727) (lf 1007727)) (lf 3211591))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 819747502366670982) (lf 117659958689846) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1062970472097415308) (lf 8855464089352839921742) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 882783598598979598) (lf 1859763) (lf 1859763))) (node (node (lf 1679501) (lf 918836583665713157) (lf 1679501) (lf 1679501)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068102) (lf 9372081021903331885156) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 208915598835820) (lf 828750298675085344) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 118209782145171) (lf 1080983766396960858) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 7896134305132256542774) (lf 12416639129) (lf 12416639129)) (node (lf 140752589652184) (lf 124809335013408) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227927) (lf 120959031279678) (lf 3227927) (lf 3227927))) (node (node (lf 14832279693) (lf 1135009371282964538) (lf 14832279693) (lf 14832279693)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958059) (lf 140754334236734) (lf 1958059) (lf 1958059)) (lf 3539285))) (node (node (node (lf 204807) (lf 138549069406332) (lf 204807) (lf 204807)) (node (lf 11879653541) (lf 131953878499386) (lf 11879653541) (lf 11879653541)) (node (lf 7584096335) (lf 1144037459110920276) (lf 7584096335) (lf 7584096335)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 963882476215304197) (lf 3288473615) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 9371783757939645825076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272265) (lf 124809334849548) (lf 15101272265) (lf 15101272265)) (node (lf 1153061709118554302) (lf 120957017243680) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5972959257) (lf 1080990363466727526) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 8265123229802647207990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418382426180) (lf 1022418281623388198) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309861) (lf 1153040264614051902) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031887) (lf 1080977170870698062) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 1008918473160163404) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 140752723837016) (lf 16980484325) (lf 16980484325)) (lf 3162463))) (node (node (node (lf 1384581) (lf 14362001415) (lf 1384581) (lf 1384581)) (node (lf 11879669901) (lf 126457662455886) (lf 11879669901) (lf 11879669901)) (node (lf 5704933395) (lf 8486529212276024311894) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 6789122477532624715798) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 963883579015348302) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 9298122882434240004148) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1022424877485293588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 1153022671488221232) (lf 3293443) (lf 3293443))) (node (node (lf 10671579283) (lf 15302115428) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 7600977394952135344186) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 140752723509296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 1008894837821472912) (lf 1144031963700510806) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 9371954907919625748556) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 102266661453876) (lf 15369281699) (lf 15369281699)) (node (lf 14698504331) (lf 8265123242996786741326) (lf 14698504331) (lf 14698504331)) (node (lf 2056437) (lf 6124994650483552600078) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 98961684070407) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 125358956118106) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470487) (lf 9372081016405773746266) (lf 52232641470487) (lf 52232641470487)) (node (lf 1040507) (lf 140747823890458) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 139646433132549) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8264979114614571089974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364418639) (lf 140747823931418) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 140750106329144) (lf 3244303) (lf 3244303))) (node (node (lf 12684845205) (lf 1026920781202620470) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1135009369000935482) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 138003206340696) (lf 811051) (lf 811051)) (lf 3342663))) (node (node (node (lf 1155205) (lf 1294469) (lf 1155205) (lf 1155205)) (node (lf 1035927981061849222) (lf 126456051843126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989263) (lf 9371981930616901648462) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 972855591146553358) (lf 8389566565) (lf 8389566565))) (node (node (lf 1216014781417381894) (lf 102260219002885) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 16845865059) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345000124) (lf 120958896832544) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7896026202252887867526) (lf 1026943869403299936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9371873831031705026614) (lf 1531963) (lf 1531963)) (node (lf 140752589619360) (lf 140754333990944) (lf 140752589619360) (lf 140752589619360)) (node (lf 3195163) (lf 140750643232836) (lf 3195163) (lf 3195163))) (node (node (lf 990879889287708812) (lf 963882481047224396) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056363) (lf 124807723860036) (lf 2056363) (lf 2056363)) (lf 3178841))) (node (node (node (lf 335889) (lf 12214255621) (lf 335889) (lf 335889)) (node (lf 1450153) (lf 13690896460) (lf 1450153) (lf 1450153)) (node (lf 7584096333) (lf 1144046255204073556) (lf 7584096333) (lf 7584096333)) (node (lf 7986798679) (lf 1153018271562596372) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1026932874152804428) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 8855355988668131672116) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909905947) (lf 1022405085873045518) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067249) (lf 120958896865316) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416393367) (lf 1144046255673950320) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 9371927874227233570870) (lf 12685107381) (lf 12685107381)) (node (lf 15369543845) (lf 1022425978204897318) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 891820484667686980) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802187406) (lf 119857371365460) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7896134315035445444742) (lf 8855401037858544992332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2072813) (lf 17181728988) (lf 2072813) (lf 2072813)) (lf 3375457))) (node (node (node (lf 1384601) (lf 14630838362) (lf 1384601) (lf 1384601)) (node (lf 11879620749) (lf 14362001492) (lf 11879620749) (lf 11879620749)) (node (lf 14430134467) (lf 9371981935014948159574) (lf 14430134467) (lf 14430134467)) (node (lf 2023641) (lf 1153018271696814102) (lf 2023641) (lf 2023641))) (node (node (lf 10403094675) (lf 1026933971449659397) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 8486484157588052852788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853197) (lf 1022405086409916438) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 7969849220534656024624) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 17046945918) (lf 12550627475) (lf 12550627475)) (node (lf 140200551833759) (lf 8412634134196832010298) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892521) (lf 124807187726392) (lf 1892521) (lf 1892521)) (lf 3350935)) (node (node (lf 11208532131) (lf 1080983767940464730) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 8855473095452583051340) (lf 1646789) (lf 1646789)) (node (lf 7584210993) (lf 1153018271025725452) (lf 7584210993) (lf 7584210993)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 123157382692916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167947789) (lf 9298140911126400680014) (lf 5167947789) (lf 5167947789)) (node (lf 2056439) (lf 1153012773601722382) (lf 2056439) (lf 2056439))) (node (node (lf 1207006482449645572) (lf 1144013270325116980) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131953274978448) (lf 139652607492186) (lf 131953274978448) (lf 131953274978448)) (node (lf 103367511432038939215151126) (lf 9371972933313251541088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 846773497706709024) (lf 2089211) (lf 2089211))) (node (node (lf 10256632912558071889926) (lf 1008923970718318597) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 918834385179476022) (lf 3825655861) (lf 3825655861)) (node (lf 53332690018337) (lf 1022408385615937568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 1153025970560024632) (lf 3178773) (lf 3178773))) (node (node (lf 14832607387) (lf 1144014371514466358) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 9298122885732774887482) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 16845865054) (lf 1958125) (lf 1958125)) (lf 3211601))) (node (node (node (lf 122887) (lf 117658348478550) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 112162668904506) (lf 3825541159) (lf 3825541159)) (node (lf 130855776895174) (lf 1080981565829988436) (lf 130855776895174) (lf 130855776895174)) (node (lf 7852564533) (lf 140747018584078) (lf 7852564533) (lf 7852564533))) (node (node (lf 711647915559436422) (lf 1135009369000722437) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 7527091336166825705524) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1022408384273760268) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529118) (lf 990896382364074016) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910037) (lf 1144037459110920199) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909018) (lf 1144014369366638646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 103365099675684) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 118759873036376) (lf 3178785) (lf 3178785))) (node (node (lf 88521357615255) (lf 1035940075085283404) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026932878448541828) (lf 7896134317226884448332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389533805) (lf 124809335324742) (lf 8389533805) (lf 8389533805)) (lf 3293529))) (node (node (node (lf 598057) (lf 12483354682) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 126457528238156) (lf 3959775243) (lf 3959775243)) (node (lf 12396644405983100600336) (lf 8855419057754612645974) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2023655) (lf 140750106034196) (lf 2023655) (lf 2023655))) (node (node (lf 10805715087) (lf 1135019265209892940) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 9298086853637220974644) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 124809334865934) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050849) (lf 1153018272770555942) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416458905) (lf 12215107638) (lf 12416458905) (lf 12416458905)) (node (lf 1548469) (lf 9298167919530025418806) (lf 1548469) (lf 1548469)) (node (lf 13208400242012121219142) (lf 140754334040102) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522869) (lf 1153040265150922822) (lf 3522869) (lf 3522869))) (node (node (lf 6509830169) (lf 131951999451220) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 8486484170782192386124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751535) (lf 5903597691702104670220) (lf 8523751535) (lf 8523751535)) (lf 3375461))) (node (node (node (lf 1138699) (lf 15435874309) (lf 1138699) (lf 1138699)) (node (lf 15906250893) (lf 15435874388) (lf 15906250893) (lf 15906250893)) (node (lf 981902380672499858) (lf 8412724223781565628506) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248985305) (lf 140750106050582) (lf 17248985305) (lf 17248985305))) (node (node (lf 12013723795) (lf 1080977169327194190) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8412724202890844700724) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 124807187447830) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 7969876242132420296752) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 981883685417205812) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044446) (lf 927843783457488954) (lf 139650796044446) (lf 139650796044446)) (node (lf 1974473) (lf 1022435875017654328) (lf 1974473) (lf 1974473)) (lf 3547567)) (node (node (lf 12013854883) (lf 1080987066475348064) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 9372026965513663807564) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 120958896668684) (lf 974965) (lf 974965)) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (node (lf 10773132748219717271556) (lf 1080990365010231398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758980291) (lf 8043744299713359953998) (lf 13758980291) (lf 13758980291)) (node (lf 974931) (lf 1153030365653811212) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 16912539772) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877965000868) (lf 123159664394326) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12544308434414017740820) (lf 8486529214475047567450) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105561) (lf 1153009475872096282) (lf 2105561) (lf 2105561))) (node (node (lf 1220629) (lf 119852807913477) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8486529193584326639668) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 124804636852246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 1153040263674527792) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 1144013272002838580) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228259873) (lf 9298086856935755857978) (lf 4228259873) (lf 4228259873)) (node (lf 893003) (lf 124807321976894) (lf 893003) (lf 893003)) (lf 3293509))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 112162400469046) (lf 100616656707747) (lf 100616656707747)) (node (lf 1062962225558880396) (lf 9298167932724164952142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 140750105985038) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 1144014369366392837) (lf 1187981) (lf 1187981)) (node (lf 3557187603) (lf 139653010145376) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 9372081019704308629600) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598884980) (lf 846777895753285664) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 118209782161559) (lf 1135024762902249558) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 8486421108292781178934) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890961569) (lf 1022424878290599968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326229) (lf 140749837156408) (lf 3326229) (lf 3326229))) (node (node (lf 14832377997) (lf 981886983952089146) (lf 14832377997) (lf 14832377997)) (node (lf 46734412128323) (lf 9298140900131284402234) (lf 46734412128323) (lf 46734412128323)) (node (lf 1958115) (lf 1022435875420307518) (lf 1958115) (lf 1958115)) (lf 3424597))) (node (node (node (lf 1237127) (lf 126454441230343) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 123157785346106) (lf 11879653543) (lf 11879653543)) (node (lf 6510207053) (lf 1144034160575987796) (lf 6510207053) (lf 6510207053)) (node (lf 16980549861) (lf 1153006176934510612) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 927853682484691020) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 7527109350565335220276) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1022424876948422668) (lf 15101272279) (lf 15101272279)) (node (lf 141304358887615) (lf 1153030366995988512) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825410069) (lf 1135032459483644004) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648939) (lf 8855401025763917086774) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 140752723410980) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 990899682912272446) (lf 3178789) (lf 3178789))) (node (node (lf 105014166282383) (lf 981897979068366926) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217785703672605851654) (lf 9298086866831360507980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517101) (lf 138003475005528) (lf 16980517101) (lf 16980517101)) (lf 3473755))) (node (node (node (lf 1646727) (lf 13825531982) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 8855446079352376918102) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 140747421237268) (lf 17114783927) (lf 17114783927))) (node (node (lf 792721505079378060) (lf 113255335444485) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9002857884217955877012) (lf 1144013269855010868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241098) (lf 103364025933844) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 7969822198936891752496) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707979) (lf 14362591318) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 9298239977124063477814) (lf 4228341815) (lf 4228341815)) (node (lf 16577781927) (lf 1022435874480783408) (lf 16577781927) (lf 16577781927)) (node (lf 3326265) (lf 140752254074968) (lf 3326265) (lf 3326265))) (node (node (lf 15100813471) (lf 1035945572643422294) (lf 15100813471) (lf 15100813471)) (node (lf 598085) (lf 8486511192379956658252) (lf 598085) (lf 598085)) (node (lf 17114734831) (lf 1153002877862707212) (lf 17114734831) (lf 17114734831)) (lf 3359079)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 10773348927599102173188) (lf 1144046257351671920) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14698537163) (lf 8855401038958056620110) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 140746884366348) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 17046757502) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877964951692) (lf 138552827412566) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 65427317923927) (lf 9298194960918998990938) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153056760913395896) (lf 140750106083354) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10182981044251920580612) (lf 131948912214021) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 9298239976024551850036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909938767) (lf 124807187480602) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 855787295641944120) (lf 3326221) (lf 3326221))) (node (node (lf 12684894363) (lf 100066162016310) (lf 12684894363) (lf 12684894363)) (node (lf 175926021586976) (lf 1008908577555513402) (lf 175926021586976) (lf 175926021586976)) (node (lf 909387) (lf 124807858847814) (lf 909387) (lf 909387)) (lf 3227975))) (node (node (node (lf 172037) (lf 9060384773) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 119858981978166) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 9298185947122674466894) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 918836587491065914) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 139653278580836) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 9298240003512342544486) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224522429) (lf 1153022670414479392) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118209782210711) (lf 1135026961925505114) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 8265069186607118663734) (lf 12416622761) (lf 12416622761)) (node (lf 123709823844512) (lf 124805307940896) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277079) (lf 104466221875262) (lf 3277079) (lf 3277079))) (node (node (lf 14832607381) (lf 1144016570537721914) (lf 14832607381) (lf 14832607381)) (node (lf 97926681115941660810297348) (lf 9298167921729048674362) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787)) (lf 3408215))) (node (node (node (lf 598023) (lf 139648580960263) (lf 598023) (lf 598023)) (node (lf 12416524453) (lf 138550948364346) (lf 12416524453) (lf 12416524453)) (node (lf 7583948817) (lf 1144039658134208596) (lf 7583948817) (lf 7583948817)) (node (lf 8523800679) (lf 990882087907393556) (lf 8523800679) (lf 8523800679))) (node (node (lf 139279) (lf 963882479503720524) (lf 139279) (lf 139279)) (node (lf 101716973740181) (lf 7600977391653600460852) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272217) (lf 124803965763596) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678910) (lf 140752253616160) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5973155865) (lf 1135033558995271782) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 8486484158687564480566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382426148) (lf 103365233893414) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162407) (lf 140752253861950) (lf 3162407) (lf 3162407))) (node (node (lf 105014031999119) (lf 1135020366399242318) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151171) (lf 1026932871938080844) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 140754334449752) (lf 15906676941) (lf 15906676941)) (lf 3244383))) (node (node (node (lf 1253521) (lf 14362402902) (lf 1253521) (lf 1253521)) (node (lf 12684976293) (lf 131955220676686) (lf 12684976293) (lf 12684976293)) (node (lf 6107619411) (lf 9298185951520720978006) (lf 6107619411) (lf 6107619411)) (node (lf 2105591) (lf 1153009475603660822) (lf 2105591) (lf 2105591))) (node (node (lf 1812127763) (lf 981897977524863054) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 124809334915092) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 855787295105073200) (lf 3326211) (lf 3326211))) (node (node (lf 10671579275) (lf 15436333158) (lf 10671579275) (lf 10671579275)) (node (lf 105015911309471) (lf 918836584202731578) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892581) (lf 140749300523056) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 1335331) (lf 1008926173902405722) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 8486529206778466173004) (lf 14564270279) (lf 14564270279)) (node (lf 17114718415) (lf 1153009474932572172) (lf 17114718415) (lf 17114718415)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 112162266251316) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 8412697195586731589710) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1153003977508569102) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1008905281637974068) (lf 1155085) (lf 1155085)) (node (lf 1369155862660448272) (lf 126458467762266) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 1153011675298037792) (lf 1007707) (lf 1007707))) (node (node (lf 12147957909) (lf 139646903238740) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932668993614) (lf 140752723329050) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260687) (lf 7969849224932702535736) (lf 3260687) (lf 3260687))) (node (node (lf 14832328853) (lf 1035927980457377846) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 1144016568389894202) (lf 13356277955) (lf 13356277955)) (node (lf 1007659) (lf 14765490275) (lf 1007659) (lf 1007659)) (lf 3457357))) (node (node (node (lf 1220741) (lf 113260301967438) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 9298239990318203011150) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566549) (lf 1153040261392826382) (lf 8389566549) (lf 8389566549))) (node (node (lf 113809185431691) (lf 981886982408585274) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 1022398488668962828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513899808129212) (lf 103364831199264) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7896026205551489900678) (lf 1035951068658057312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576050203) (lf 963870381587464246) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214430691488) (lf 1022408385884373028) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244315) (lf 120959568150598) (lf 3244315) (lf 3244315))) (node (node (lf 990895282853200020) (lf 981896879556739148) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 918844288368394372) (lf 9298239979323086733370) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 140752723673156) (lf 1663147) (lf 1663147)) (lf 3211609))) (node (node (node (lf 598033) (lf 12214902838) (lf 598033) (lf 598033)) (node (lf 1515689) (lf 117661435084876) (lf 1515689) (lf 1515689)) (node (lf 7583932433) (lf 1144052852273938516) (lf 7583932433) (lf 7583932433)) (node (lf 7986798647) (lf 1153022669609173012) (lf 7986798647) (lf 7986798647))) (node (node (lf 270353) (lf 1035940073407561804) (lf 270353) (lf 270353)) (node (lf 103916265447573) (lf 9298077846437966217268) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002698) (lf 103363623280654) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067233) (lf 140750106165284) (lf 17249067233) (lf 17249067233))) (node (node (lf 14563877015) (lf 1144046255808168048) (lf 14563877015) (lf 14563877015)) (node (lf 1548475) (lf 8412724203990356328502) (lf 1548475) (lf 1548475)) (node (lf 134705543946405) (lf 1022435873809694758) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 120959433162820) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802154638) (lf 123155906297940) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486430125394151096454) (lf 9371909871923351961676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941709) (lf 17181925596) (lf 1941709) (lf 1941709)) (lf 3408225))) (node (node (node (lf 1646745) (lf 15033475168) (lf 1646745) (lf 1646745)) (node (lf 15906250917) (lf 14630469716) (lf 15906250917) (lf 15906250917)) (node (lf 14430134419) (lf 9298239994716249522262) (lf 14430134419) (lf 14430134419)) (node (lf 2023609) (lf 990893083158052886) (lf 2023609) (lf 2023609))) (node (node (lf 12013707411) (lf 1026933973798649934) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8855419039062914973748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 1022407285433204758) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 990896383437815856) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 837768497341087796) (lf 14698111123) (lf 14698111123)) (node (lf 105015844192414) (lf 8855355991966666555450) (lf 105015844192414) (lf 105015844192414)) (node (lf 1974501) (lf 1022421581366280248) (lf 1974501) (lf 1974501)) (lf 3375425)) (node (node (lf 11476967587) (lf 1135026963469008986) (lf 11476967587) (lf 11476967587)) (node (lf 1777865) (lf 9298194953222417596492) (lf 1777865) (lf 1777865)) (node (lf 1657386792662171696) (lf 846777894411108364) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 9371927887421373104206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 990888684574605326) (lf 2023651) (lf 2023651))) (node (node (lf 1207006482650996740) (lf 927841587856785462) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 9298194964217533874272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 7969786161343779700768) (lf 2056411) (lf 2056411))) (node (node (lf 10256777027746147745798) (lf 1008923973335646294) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772813353) (lf 7896125297933001785398) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338081) (lf 1022413883174158368) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 990899682509619256) (lf 3195157) (lf 3195157))) (node (node (lf 10805747853) (lf 918836589168787514) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 9371909862027747311674) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 17181409379) (lf 1941731) (lf 1941731)) (lf 3244369))) (node (node (node (lf 188423) (lf 119857371365381) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 113262180548666) (lf 3288670245) (lf 3288670245)) (node (lf 113813011087502) (lf 1135024762163740756) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852433461) (lf 5903633724897170210836) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 1135009369000722439) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 8264961099116549947444) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 1022418279878557708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 855771896439357472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 1144037459715145824) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957843482) (lf 8043744286519220420662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 124807187562532) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 140751985410136) (lf 3211553) (lf 3211553))) (node (node (lf 88521357615247) (lf 1080976071359070284) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026932878649892996) (lf 8265069198701746569292) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194637) (lf 124807858077766) (lf 7584194637) (lf 7584194637)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 13690830853) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 131955086458956) (lf 1400995) (lf 1400995)) (node (lf 12396716463577138528272) (lf 9298140915524447191126) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023639) (lf 990896381558767636) (lf 2023639) (lf 2023639))) (node (node (lf 11879456911) (lf 1135019265344110668) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 9371873829932193398836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 140752723230734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248952545) (lf 828753597209968678) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563942553) (lf 12483543098) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 9371954895824997842998) (lf 16980091061) (lf 16980091061)) (node (lf 13208400242012121219110) (lf 1022418282294476848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408183) (lf 120959567380550) (lf 3408183) (lf 3408183))) (node (node (lf 6509830161) (lf 138549069316180) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 5903624713299868942348) (lf 7584211023) (lf 7584211023)) (lf 3391845))) (node (node (node (lf 1006739467) (lf 15436128358) (lf 1006739467) (lf 1006739467)) (node (lf 12684927117) (lf 16107044948) (lf 12684927117) (lf 12684927117)) (node (lf 48933972254741) (lf 8486511200076538052698) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248985273) (lf 990900779739562006) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161207443) (lf 1135020364855738446) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8486511179185817124916) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 1022424877619511318) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 990899681972748336) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776339) (lf 1008905283181477940) (lf 102815008776339) (lf 102815008776339)) (node (lf 139650796011678) (lf 7896134307331279798330) (lf 139650796011678) (lf 139650796011678)) (node (lf 1974441) (lf 124809335210040) (lf 1974441) (lf 1974441)) (lf 3178821)) (node (node (lf 12013887651) (lf 1135030262003892320) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 9372081008709192351820) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 140750105968652) (lf 958563) (lf 958563)) (lf 3359091))))) (node (node (node (node (node (lf 548871) (lf 3539315) (lf 548871) (lf 548871)) (node (lf 10773348921001831055364) (lf 1135033560538775654) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698520779) (lf 8265105228598277226574) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 1153040261258608652) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 17046683653) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280492531852) (lf 125358687682646) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12544308436063486509076) (lf 8855464095949909688410) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105529) (lf 1153018271965249562) (lf 2105529) (lf 2105529))) (node (node (lf 46732801122323) (lf 119855827861588) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 9298185932829023305780) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 140752723296278) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 120958090985520) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 837769596852715574) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825606689) (lf 9371873833230728282170) (lf 3825606689) (lf 3825606689)) (node (lf 892971) (lf 107764756799556) (lf 892971) (lf 892971)) (lf 3342661))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 113261912113206) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062970472097464460) (lf 9371954909019137376334) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056371) (lf 1153025967741452302) (lf 2056371) (lf 2056371))) (node (node (lf 13758505101) (lf 1144014369366392839) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 9298194966416557129828) (lf 118211661586583) (lf 118211661586583)) (node (lf 208915598884972) (lf 7969822190140798730272) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 100615985488019) (lf 1144031962157006934) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 8855355989767643299894) (lf 12416639157) (lf 12416639157)) (node (lf 141302345474209) (lf 1022435873407041568) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162391) (lf 891817192441036862) (lf 3162391) (lf 3162391))) (node (node (lf 14832607393) (lf 1008908581716361274) (lf 14832607393) (lf 14832607393)) (node (lf 55531042086981) (lf 9371927876426256826426) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056431) (lf 124807321206846) (lf 2056431) (lf 2056431)) (lf 3473749))) (node (node (node (lf 1368199) (lf 131951999623280) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 125356808634426) (lf 12416524455) (lf 12416524455)) (node (lf 7583948877) (lf 1080987063388209236) (lf 7583948877) (lf 7583948877)) (node (lf 16980549813) (lf 6789122476433113088020) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 112155823800325) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 8264979113515059462196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 1022425976460066828) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619886) (lf 990910676015448096) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 5972893717) (lf 1144039658604183652) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 9298122883533751631926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 140754334023716) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 882809986878046270) (lf 3195173) (lf 3195173))) (node (node (lf 87421577519247) (lf 1008919576832639054) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 9371873843126332932172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177933) (lf 124809066037336) (lf 16175177933) (lf 16175177933)) (lf 3490139))) (node (node (node (lf 1187973) (lf 688133) (lf 1187973) (lf 1187973)) (node (lf 11879669925) (lf 119860592590926) (lf 11879669925) (lf 11879669925)) (node (lf 6107603027) (lf 9298167937122211463254) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 1153006177068728342) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 113258758045774) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 8043744285419708792884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820241050) (lf 124807187431444) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 990893084902883376) (lf 3227907) (lf 3227907))) (node (node (lf 1270046982567772170) (lf 14631026778) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523341883) (lf 9372026953419035902006) (lf 8523341883) (lf 8523341883)) (node (lf 15503777959) (lf 124809335144496) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 140751984640088) (lf 3359035) (lf 3359035))) (node (node (lf 15100813465) (lf 1080981568917209174) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 8855446073854818779212) (lf 5973286981) (lf 5973286981)) (node (lf 16175194319) (lf 1153003977374351372) (lf 16175194319) (lf 16175194319)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 1144052854421438588) (lf 11342749859) (lf 11342749859)) (node (lf 13893197963) (lf 9298122896727891165262) (lf 13893197963) (lf 13893197963)) (node (lf 111830139851395718072385586) (lf 666610816484802574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 918833289090400308) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 9298239996915272777818) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056315) (lf 1153029267081691162) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 131950455947348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 7600896327959819272246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 1022424877887946778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 120958897029176) (lf 3162383) (lf 3162383))) (node (node (lf 14832378011) (lf 963870386419318838) (lf 14832378011) (lf 14832378011)) (node (lf 175925618933792) (lf 1026922976333430842) (lf 175925618933792) (lf 175925618933792)) (node (lf 909355) (lf 118759873077336) (lf 909355) (lf 909355)) (lf 3260743))) (node (node (node (lf 303109) (lf 131950455947269) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 123157516910646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989319) (lf 9371972923417646891086) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 990900779202691086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1215980696489771014) (lf 918836583665713159) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068054) (lf 9372081023002843512934) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872513900345131228) (lf 855787294031331360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6715326495144419672198) (lf 1144034161180262490) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 8855364996966898057270) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214430691488) (lf 137999447474208) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326231) (lf 140750240579646) (lf 3326231) (lf 3326231))) (node (node (lf 14832607373) (lf 927853684028194892) (lf 14832607373) (lf 14832607373)) (node (lf 97926681115943860034904068) (lf 9371954898024021098554) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859755) (lf 1022435875822960708) (lf 1859755) (lf 1859755)) (lf 3424599))) (node (node (node (lf 204805) (lf 139648581034110) (lf 204805) (lf 204805)) (node (lf 1384613) (lf 139650460008506) (lf 1384613) (lf 1384613)) (node (lf 6510190665) (lf 1135033558256894036) (lf 6510190665) (lf 6510190665)) (node (lf 8523800663) (lf 6789194534027151147028) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 1008918475777507404) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 918833285667848244) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 140752723214348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249067261) (lf 140748226543648) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893333) (lf 1144040758250029158) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 8855419040162426601526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604253569890156580) (lf 124807187578918) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211559) (lf 140750239809598) (lf 3211559) (lf 3211559))) (node (node (lf 720663361889681550) (lf 1144027565653999694) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127007486173379) (lf 1080976068271833164) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941733) (lf 15235514462) (lf 1941733) (lf 1941733)) (lf 3277151))) (node (node (node (lf 1384593) (lf 14630469637) (lf 1384593) (lf 1384593)) (node (lf 11476967565) (lf 138552290541646) (lf 11476967565) (lf 11476967565)) (node (lf 6107586627) (lf 9371972927815693402198) (lf 6107586627) (lf 6107586627)) (node (lf 17249001689) (lf 7305658333195195957270) (lf 17249001689) (lf 17249001689))) (node (node (lf 3422773267) (lf 1008919572671741959) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 8265123228703135580212) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709890977997) (lf 140752723279892) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 103365904941104) (lf 3416479) (lf 3416479))) (node (node (lf 12550660251) (lf 16107421808) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866551) (lf 8043699252721969889338) (lf 140200551866551) (lf 140200551866551)) (node (lf 1974503) (lf 140754334122032) (lf 1974503) (lf 1974503)) (lf 3506491)) (node (node (lf 2617548835) (lf 1026940572411920474) (lf 2617548835) (lf 2617548835)) (node (lf 1646791) (lf 8855464088253328293964) (lf 1646791) (lf 1646791)) (node (lf 1144046262788341966) (lf 1153011673955860492) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 12148088997) (lf 113261777895476) (lf 12148088997) (lf 12148088997)) (node (lf 5167996997) (lf 8486484171881704013902) (lf 5167996997) (lf 5167996997)) (node (lf 2007251) (lf 1153009475066789902) (lf 2007251) (lf 2007251))) (node (node (lf 1206973497100812292) (lf 1080962874132037637) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 131956025983066) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907479) (lf 8855464099248444571744) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007675) (lf 6789149504627947126816) (lf 1007675) (lf 1007675))) (node (node (lf 810731505810817156) (lf 139647037456468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 140754333941786) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 990896383974686776) (lf 3293455) (lf 3293455))) (node (node (lf 12684845197) (lf 1080963976731164726) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 15235514556) (lf 614443) (lf 614443)) (lf 3490125))) (node (node (node (lf 1351813) (lf 10603888645) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 138550679928886) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 9372026966613175435342) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 120955809284110) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124972175) (lf 1026922976333217797) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856883) (lf 139654083887216) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1022399588180606988) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 140750106132512) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551422750854) (lf 1080987064931844192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 32439015923739) (lf 981884780365381686) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 1022413883442593828) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 140750777450566) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853200012) (lf 1008918477321011276) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8412634141899923931268) (lf 9372026955618059157562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 140754334285892) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3227993))) (node (node (node (lf 335897) (lf 12214255623) (lf 335897) (lf 335897)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 7584096329) (lf 8265123247394833252438) (lf 7584096329) (lf 7584096329)) (node (lf 7986667575) (lf 855787293226024980) (lf 7986667575) (lf 7986667575))) (node (node (lf 401425) (lf 1080976068271767557) (lf 401425) (lf 401425)) (node (lf 101716973625493) (lf 9371864822732938641460) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002650) (lf 124807187382286) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358904033) (lf 990896382632509476) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416393365) (lf 1144052852877934716) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 8486511180285328752694) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 124809335062566) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 140752253911108) (lf 3375413) (lf 3375413))) (node (node (lf 855771350710796430) (lf 125354929586260) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 8265123241897275113548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 17181728862) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 1646761) (lf 15033491552) (lf 1646761) (lf 1646761)) (node (lf 12685025421) (lf 15033172052) (lf 12685025421) (lf 12685025421)) (node (lf 14698569923) (lf 9372026971011221946454) (lf 14698569923) (lf 14698569923)) (node (lf 16577667257) (lf 828744801116946454) (lf 16577667257) (lf 16577667257))) (node (node (lf 14161191059) (lf 1035941173053407310) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9298140896832749518900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103322218701) (lf 1022408384944848918) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 855780692532379696) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 927840489888661556) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044470) (lf 9298077849736501100602) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876169) (lf 1022424879901212728) (lf 1876169) (lf 1876169)) (lf 3408193)) (node (node (lf 12013838499) (lf 1144034162723766362) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 17248952497) (lf 1153022669072302092) (lf 17248952497) (lf 17248952497)) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 10846928731713944436742) (lf 138550545711156) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793800333) (lf 8412724217184495861838) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 1153018271159943182) (lf 2023635) (lf 2023635))) (node (node (lf 9731940491) (lf 981884783385329718) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 9371981940512506298464) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 990888685782564896) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 1026938371845161046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655849) (lf 8043699250522946633782) (lf 3825655849) (lf 3825655849)) (node (lf 6510288929) (lf 1022418281220735008) (lf 6510288929) (lf 6510288929)) (node (lf 3227925) (lf 1153029269094957112) (lf 3227925) (lf 3227925))) (node (node (lf 12684894357) (lf 927843788423544890) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 8265123232001670463546) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 17181728956) (lf 2056429) (lf 2056429)) (lf 3260753))) (node (node (node (lf 319495) (lf 119857371365383) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 12482936890) (lf 3825541157) (lf 3825541157)) (node (lf 1071970524325265550) (lf 1144031961552699476) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072821) (lf 6789077440436839301140) (lf 2072821) (lf 2072821))) (node (node (lf 927820697673220230) (lf 1135009369739460666) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 8855256909476329340980) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 103363489062924) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902398014) (lf 1153025968949411872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825410071) (lf 1035953267681312868) (lf 3825410071) (lf 3825410071)) (node (lf 11585104749883086422042) (lf 8265105215404137693238) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 1022424878559035428) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 14765490270) (lf 3244321) (lf 3244321))) (node (node (lf 105014166282395) (lf 1135019266887614540) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 8412643151291691417676) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 140752723689542) (lf 8389501029) (lf 8389501029)) (lf 3359067))) (node (node (node (lf 1187975) (lf 13691297868) (lf 1187975) (lf 1187975)) (node (lf 1532075) (lf 138552156323916) (lf 1532075) (lf 1532075)) (node (lf 12396716473472877395984) (lf 9371927891819419615318) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023607) (lf 990899680093700116) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 1144026463994478597) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 981883680853753908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439179) (lf 140754333843470) (lf 121510733439179) (lf 121510733439179)) (node (lf 1157564759124345056) (lf 140750106181670) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14564139161) (lf 13691502668) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 9371972910223507357750) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 103365904982064) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 140752253927494) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455625232) (lf 139648580960340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 9298140910026889052236) (lf 4899528773) (lf 4899528773)) (node (lf 8523735143) (lf 6051198665889813790732) (lf 8523735143) (lf 8523735143)) (lf 3424613))) (node (node (node (lf 1812045835) (lf 16107217008) (lf 1812045835) (lf 1812045835)) (node (lf 15906349221) (lf 16912449620) (lf 15906349221) (lf 15906349221)) (node (lf 12544308436063486623812) (lf 8855446081551400173658) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007257) (lf 1153040261929697302) (lf 2007257) (lf 2007257))) (node (node (lf 12013756563) (lf 1144027564110495822) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8855446060660679245876) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520908) (lf 1022425977131155478) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293449) (lf 1153029268558086192) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 1035926880945750068) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019321196298398) (lf 8043708259921224646714) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1080990369708572840) (lf 140752723574840) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195205)) (node (node (lf 8338730055520019054755) (lf 1144037461258649696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521091) (lf 1080977167783460942) (lf 6107521091) (lf 6107521091)) (node (lf 958547) (lf 1153025967607234572) (lf 958547) (lf 958547)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p31428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18426684c902b233c401680d51baa3f24846c42d07b237642178dc09f931a742d884ff033610540d78d1719a2109403f83b901320e543828dc1101e0f843cd845c9287186c309838f0d1a12dc2ba89430d3a1a6c34785b11f9213342648c6f189a119431a8dd50d4a13fc40b81af101610943d29089874611fa7e4c38f0aea1a6c6c0857b0afa251c1c382991add2fb6287851118112dce3a386f8871f15bc2bd8575071e2dcc6b788d3053209c46a382371ab63f241958fbc96e708e411e8d5b1a8e0b4c7f5438f8b4e0e3c2fc46fd8dfa04343f88720871f0e3c0d78dd4871f15d4469868b1b9a0fa4147856f0af60c644a1868f0b6217c4668802b01a22dcc1de8415084e422431a83b90d4a0e544098dc1102a01043bb838f0296147c02e846117da1bea844c4152112069c699508987d2052c28f84c308c2421e3db8bed90121e725b9ccd10d3616c434f84251b6e106c5f68b7317e20d9c7ba903691a716c401c8033084a36dc668841b11a5251e4a3894900f1250e4a18a00928b1a6c34f837a9287169c30d8613210e1a342be857b0bf225144a1908921170a6403c50898d3a322434d8cab099a32642828dd8a10f169c2fc828f06321a6c655869f17620d9c34e8c890ade1a2c65385df210e32643608f759eea0e22843c1e50a6542160af8078a107144460746a19ef618d42c286a0a10305bc7c2c3551f0941fe15f82bd20451dc63b8877b0f9141f634b836b0fad1b0634a85050d8141ee07181ea8f5f202c3d750798ef61dc283bc7fb0fd13fee34b836b1ff51b061b386c0a0eb207c3b386bd8d261af43038338a0e71f5429050719f5a2042837c69706ca3fea836c46d0a021352835c3c11b7d41a640a87d4a0cf19342ef86baa0cb0f042ad506388061082830c3f300f1417e34f8f6f069a3dc415e82bf204d1cc640687309fe33fc402e4f6f8d3e16d413182651edd1fbe2ed86ba8b331fbc2cc505d8bca1b1a82dc5c9081a40fa82cc6630d8d415e348864f0d7d409634f862d057a0afc81284eca0ab1a7c278817b09d2139c2da862d069d1bbe3778812a01b1a541fd85c32019414e81185b6a08305bc820504f8baa413a828c25f06aa413e05582888f7f20843df504d8d261b02825c5e30d8141262f286caa08f204c40a87768faf194435f46f18de21f5a822c0f9026d410e25c849aa0831a7c15b836d069112ce34f83710d9902b605681ce895b12cc30f84aca07f179c2db503d881e102c014503b8d261a8481cd001206f1a4c32685df0d79157e29d855ea06b150c2f583d10cce15aa808c40320211fae2e186ab8c6a1aaa37ac6f50fd61662819c599102220843f550318a86151c11647c78de21f1a807c69f201d40be2e1902d8a221a4c81586a110221bd43df881f0ef140ae28883fd0bc61a4c2fd85ff0d763eac26a5029902a1f02813c413204b104401450238812101401450218d763eae7d587c0a03f02441cf8101005140761ab85d30509406e2a285470051406632785130d751e563fd8794a02f05f40c08028a02b17d440988150fe91b8e371870f0161404e7b987f2a02317547e7500f86b21ada806c8230dde1f0440f86f510221a842ff84d4a017176c804c6930d79401e2a085cf1f9d4016335812d0621400e0558286a0033fd440f47e790161f9a3d8c7e90ff61ec27ffc0e105353ff6055828a9ff70a9c19c4ff988e219ac09684b48d771a4c35d4ff78f7e3fd641088109fe703c408b422b808e08aa7f8c7f10df93fbe15d862f01fa0c427f6c39507a9158e023856304593fae01b824303e6086a173c2fb06610b7616e861905cd3fa6023824504553f9e38e8fe5901e1cf27f1c47109cd03d607b80f50c5d3f86000800302cd3f7e15883469fbb04bc33581309fb70abc1884fd9806a055c03c4fc78ace0fbc7e34fd78c860b827eac0490736100c1e94fd39f9e16dc34e81869fa3091412182849f9f1a7c12f85b69f9b057c1fa8fc89f97100c2db4fc7808e3f1a7e4c047048e01e27e3c22f004e0f5a7e2c04907de01e27e1c19d03460b923a3c80f0e8d3efe1218fbe9f83056c0f54fbf808e07cc1174fbd808e09141184789901a1e227ddc6f510221aa27dcc25f051606641a64fb79f6e1aa440886f50ece1ff419c85930c1d3ede2c185870c1e0ce4400880b0ed53ed603684ce9f67119425c84989f63197426384aa9f5f05fc0c180289eff11c434e8f7f09da10441ea4fad90421d9a7d5c6ef10453db67b684ec9f530f340144fa786360e2a7d2c12d095d3e8e05681d29f431efc23383a70dea1e8c23f4f9f8d32174c1b0863f0d613e7639588090e253e6e335862e9f331a740b88f7e8ef31a4c2f183fd0d76181426a46f38de61de27cbcf730fa53e56353858706713e4e10b80789f231a74238840d09c93e2e34e8f7e9f131a4c7c847698d263e2c37a88111f121da437788231f231afc36085fb0b021a8a7c4c33b0c023e227c7c8231f1b20543b44f8b8d261d9c40f833b0c0e1afa7c4c33d0b0e1a8a7c3c6930f7e1f0437a86ef1022208c35085810d753e1612f834a9f071c3c40687989f030adc1be4f7f881a3df623884ec8fdb166441188150fd93dee34a8f7988ce13527bbc39507d619041dc4f758eea3dce410881e9ee313ac316834c9edf13ac7b6c47708f200a27b5c6650d9930a62ec85dd1851) (ReplayFast.packedGroup 6 0x1b8400950c98176022c046c08d0b6d431e1eb8545073a18ba862c62f0206368a861c5af04ca098c31790c188e611d40144da38b5e4302674cda51b4633a43f0c14700621f82860c5ad0126406a85fceb71e260e1c778455d8bbe157285ec6950d26324a85dc049095942e629c853b194d42de14c8cf0a15f3c941c38ece86530cac19450ada15a142c2848c0ea15b30942898c66a1270cac0928312a11b424c84650a98cba12bc30b868ca14f177c55850938a16141460d508d984a14446405075881e02e404948bf899622fa834c15502a61a327fac5e71f77100c2204e61899212b2194c32900f1383e70784311cc11d9e34887669b9b3dcc3ed4813a0d2204a470c69111c1207e410881f206d370631985bf0d471a44351475f8ed6202c3af82f49b6f3b5472d82c51e251e6e3cd88509b570ff47bd487d806600dc145468f910615d40f6868f071e23542b7887910fa36062df86332075351e32b8fb69a671cc40b3468f8d1e2222352c6910d4933c62f385f897db11b428784d6922b15bc43e48e18d46236e7fa907491ab0d9c42c48ad8a1e1aea3b3cfbb0ecd227e40e86f307111f8623e90a88f83127c317479b8c861e6a3d0c5ab0bf11e6e01a8037055e0c9c1714743a14e0172354c05d214e02721c7c033006e097c1c7468f8cb241721c7c355051507b60f6838f006600e42d884250e0a236a1c7c1ed006600e42b7838f0d361a3c2d8869f0b7e18cc21286a90e0a2354456836720751aa631985bf0a72238448a83a70d521edc2a5470f8ff61f82382cdb708363342371c03b0dc51bee2ef855a88c3202437d805c88bf1e840ef87730e8507b623086130c3615ec2be85a70bf20e3c3e0889f216215bc2f88d3308be1a2c3828079099205540ac8cf10f3637041f0802d1a1200f46c0814901aa169c2fc870f03da2fb46a3823f058a2dce02e8b7304092fb61388da08f6f1f7c40588168f370f5c013870f9b021a6c313861b0d3e08b41898377070636aa382cd810292035407080dd19a2337c03e803b01621c3c406873b2126077a22fc6130c3642c469980d50d1a37341f4814b0a3e117c3ce87990f362024406880f0f6e1c3c38284c3098212245f683d7072a36dc01883a708fa33c46ea8fd9035603746688cdf00fa02625f6cdc100821244684815300f2038406e8cd119be01f405844618c26186c2bd857d0b4e17e41c787c1113e42c42b785f1085a34cc06a8bed0d1a37341f4814b0a3e11841ec90ad1b82037402080791fb2054c67890af1a1111866e683e9085a189430d848909821edc404879d08c2423485684b101ba42d60a98078a11b3fb46db841b19a237540d78da097db4234264807901ba2fb2859c4a303a93de67bc84c0a163234c454868ca15f03a424884c1023a356e3d98727901a1c9a45fc4cd00f122a60ad88be913f169c2df85b10086012421f889f0d1622a48568d5a8fff20543ff860ea15b37042188cde9ab7189402280490c3612c44758dcd09223702454c0451a11227e2d880430b4e012421f8047008a1a7434d86270c360c4c44f8d0911520bb46c048a9808e356a44fc89f113a40b445446fd8dfa0172855c1df129b253439550a9a15204343da871d901e1c72854c3e70985429e49f86f8a14b03a408e50a3a146140428185051821428e8518c270a1a31a2851c50f0a22301a609cc130a26315a850cc5f0a0e3072602c5090a1630123e0c5a70f8217e284fc155025d3f967f28704a13b0d9c55c509b86ca2da284cc2a1054e2b0284bc2f5104a4256405875ea11f18ec400c80b1002183a845c8090f6d420e39d8fc9901a1c3a7bcc7b7129b202439f47e98fd2420c62e47e98a1e144c60d47c18af61a6c30d869f0c261f0434687e9129a0cac60a83771b5530561b38369162925362be8299110a01e23f4c69b15711f062be87c10d361fa44a68ca48f63194c24c87b10ab5253634d869d192616c42d38dd90a06140461c8c790876110426480dd1f891fa62bd857d0d361f044ab869d192616c42d384cd098a01e463c80dd088237642868c388f8315f42bd869d0b62169c3e084cd098a1fa46ec49438f3624fe40787048fd31fa42878511124a303c03c80dd08811fa64968c5d00f2144c06e844118351f062be857b0d3a16c42d387c1190224b46ec850b0a12306c62e84410992037403c47c18d1615bc2be838f0a7215ec34786270c361a7c3e08bad193a177c326893f099205546338c490a1e11b431c83670d86209c41287fb10161fa4400855d0c1e0874153831316b524fe49c908a8f831a2c2b7857d0af61a3c313861b0b62169c34f87c111a624c68498d3291eb04b418948d382ba22fe07180788f8314140228043008e012445f894d062610fc2ef864d114623f41b583fd0d86208c40a87c11ef224421c7cda10c36184c1c7868d1262234c0ae8d3291a724c42bd857d0aea34cc2d885a70bf2234c07180791f8a010c6e0843f19be10c447a49318c26186c1c7856f0af615f434685750b4e17c44a1908f0bf2234c06a9093127e1314498893300f2375406e8fc917db337c2198dd8927f234c2d885a717da01e47e28043127e247c6e0843f078223d25f6c69d0b62169c06e8cdf1bb211042198bed1829424e28e8dd8a1231c14407872898b3141462c508f8c26186c1c7856f0af61a342ba85f100d2)) (q (ReplayFast.packedGroup 6 0xd4c8b7518984960a6a8c3d03d0b6d43f632490fca30b1a8c80086bea307199c3175181880644fe2f5913ea2ff164426a517d8cb21b228bdc085005145e632d856aa2ef0a7c31b9170a2eb170c86d4c718caa195c6385173829e04ba8b8c53b0caa20028b7c2b1069145b631b86a4a2d7160c35151698dfe2042821c4652085459e2da8288987711b42338c3aa2cb0a9c19d516382aa04d28b0c0df0849457e2c486baa2bb0ac4170510d86aa443213fc27f0b6d456e0a8812ea2b308648abc5cf0aad45562e683b8a1bf18d486f8ff71151454e0bd905ea2a3101c89c514f8ba60d8435b514d88ca11fa7cbc64f09721afc7cb8520a297097c1a35149880e13cc2755147856218ba409c63509721a944098520a28b13f435b514384be3f7a8a0c467225d433e20390cea27f0f4421d47d38c6a193c25c87d30a4144f61cc83b4a27719842f486c6a273175405584269f0f3e1c26a85850b1a44de35190010d7544d631e8800a25f18d43508f8709aa208c89747d38faa1f4c3778f7322671a8c2c086baa2633dcc26a912f8b1a1aea896c7c709ad44ae80086a2a2531ea440d51278542448a892c39507a5448e35186afa0e20cea27bc4f70d5d4486124822aa23f07ec115511da052135288dc64306614466406843ea22f1ffc4115115874e43fa889c0890175444607c8153025d435631f90d4a21f09542bf510d84be0d32839c4b90d4241ca885c353069944261288330a20f12643d787c2a20b0a8419d51038112030a880d0af1e153ede2e08fb6a1ff41b445450fd84320b7a87dc823205222a2350d0290dde1a8287cc021017543de1d384b908ca18e423f50f58dca1c42879c7270dd93ee632e807309923ee434650f189f61aca357c5d10d5d43be04480bca1db100c21d50eb8cb21b1a874c3fb0fbd439e2a590e588fe438e3d487e2a1c313d435750df8b861a8a86ecff70d49432620690c8a1b73fdc35150d98bda416286bc4fd0ba21ad286ac5d109fa1aba869c46d21a30fec26a50cf89de1392864c4f109c94296129857ea1270ff426a506d88fe1e943e150658b8640ea7fec47109c93ee6320857e9f6f0e9c2a54fa58cb23e562f686c69eff0374060443d8b5210f27b8c39507ad3db63e384d497db1b8437648a987f63dea354c02b0d51208634f8fb8902b1a447db480f8d223e52406c04321911ec629d87b08d431a44350480b8d3a3db2404c65320c9201e0248f7e900b1a7c7b847798a221de22aec53b0ab9200e3358fa48ff7197484947f9807a429237dc53b0df51fc612888a88fcb1a4c5f647df8d2a41b2173c15305cd1f762ea8ffc8faf1a4c3eb433d8d2e0cf22a5c5390a95042e016810a8ab714ec2ad420b805e082a103c02f040d08260178208840b00bc10243ab80620eaa1d4c03107510eb601883ac813700ac04d40978056025a04cc02b01310276015809c823f00f408f411d807a047208dc03d0235043e016810e815f00ec05740b1807602c2059c03b0165088601f8220843f00fc10f4223807e088a088c02d02210ebe01883ae841b00bc106410d805a04321e2c04107890f1e02083c6878701041e146bf8d261afa3ecc8150fb91bfe41086fe8f3f20843f246e98fe21ba23c1c7f10f051d263f887488e131fc438447158fe21c523c7c7f10f3d1e363f8878e8dcf2024373478190121e02395c8090e551c7e404871e8ef720243c6475b8ef61d6a3d4c7d90f511e5e3ec87968b331fec2cc47d18ff61fe23acc80b0eb11e9640587a48f0f202c3ef47738ee61e1a3dec7730f791e4e3b987928eab1f443aa47518fa21d423a5c7d10e951b9640786e48eff203c3bf4733901e1cca370c80d0dc11f2e40687ca8e9b20343a6460f900e183a3fec8050c1d1c06401860e8dff1ff4307405d8e02017237cc6ff00b91bde37c805c8ddb1bdc02e40138dda004a374c6e900251bae37580128dcf1b9c00946e58dca004a825c69320950ce634b833886831a5c1a0433b8d2e0cea19fc697067d1a9e34886a68d871a4c36144d98d2a136226ec69509b9135634a84d489af1a5426b44db8d2a136a2a6c5390a99153e29c854e8aa314e42a850b78b9242da84fc045213d43362e38cf0a0a3175482841ed8d3207b27c2c69f1f09420634f9080a0931a6c824505d8d36417282cc69b20b13f760228fdc8ac709142b150cb848608aa7f9c0351fe53fb60248feca03b097c80e5045808a411280cc5e320313df634e8f7c9fc71a747f14fdf8d3e3f7a7e3c2491f8d08b6023822c845f011c1174233808e08ca1ebc04907ad0f6e02483da87ab01241ea43d380920f4a1ecc04907b11b2634d86c88d971a6c36546c78d361b1a366c69b0d993dae34d8f6a8463011c11844e98d3a13a2273c69d09cd0d3e34f834e89db1a7427644e58d3a1392275c69d09d51ace34c86b283ff151c0ff43a18a8a0e8205fc043017d030e02180c28ad7150c2b54131808a04c2099c045026504de0228136826b011409a40c18086030205dc043017502f602180bc822f00d408b412f808a04ba10dc03704350ede01c83b6876b00e41da43bb80720eea1dcc03907710ef601c83bc868f1a7c1a343498d3e0d221a5c69f06950d3634f834c8aaf15042ab46b78d321ada35ac6990d691ac634c86b08d5f1a6435750bd8d2242f2818c04720613dde01c8f768dc3) (ReplayFast.packedGroup 6 0x12aa456c64f1159468632f869f23414aae83c882b20114aa61b49008a54f04b425652a5a012163c19c52a3856e0d1a950c593066e1ffa94fc5e520b14a7689e83b5072a12aa3e2c70f0f891e5e3cb87e2a5370fcc1de5299a1264a5e3e3881b0d4d4a5634d866525270abc3175291851e17d2947c6690c5d4a3631082dea51708642e782848fb31f643fa52899ee64022943c2b502260b82942c28d051208441308028a507197c1938fdaa5030804142527f82b2133a93ec17b24f711c48a4511f8ae6447c2b5527982620dcc09952778afa1a3c03c527581f603f4939c67f0ce618ba090c023003a04848ee5271858a0812937c13324db03f407d862ea4d70f0c38cc7930e3149a600f926781b649960e080baa4c705542518130a4c303a4087525f8b3616a42125179a2f215fa215c42b0b42108a22fc0d508be116a92ec2bd04c60d3292dc73f03bd4966067802b0286044439087091fe2000404c4fcb87720ed42e68fcaa4af00ac06886ec8ac3158421c83d4a4ab168c2da8426a4a70b5c08b52438c92155a221c7930e5d10f621e8442a15f17a436644598df21d5414a40a988b2490c76780a91e1642bc928c51f1ecd02a6054920b80ee01c42f8829a8153116492180a91d9e17c428b851f1ece42bc9058f0aa49f0ea4926c7730e1942be34590aea4871164054913b2486147422585191d923e9428b83d914ca3b1424a84cf02aa39b2921c4590a3a14641fa8ec8a47f3c0421a8e1ea417454426751bb80ee01cc267515180e646ea73fc51d1bd937a67dc810c88b33e9422589610cb21b2422c80db08a6112c06f80c5037e37a47498e0d1c76020490591e49bd3196436481c301523e9422c913b00e20f640368517099e39fa22cc6590d8e16a43648fa50152145c8a8815d03d606fc0e181c508b12eee388893f012d116691f844b08b2114c5dd81a5034e3894921920f1bd1490e8f280810e2224fc04c8dfc9777114c22c844b1c723a047488081016203b4388873302d244e42808bbaa47f3a4c71d844b08b2114c8f280810e2224fc04c8e0d034a3da28a8cfa50152454428c923ea2a33d9c2258a650972298a7adc4f322a139fe225851914ca39fc7ad4fbb8bda3eea920c59b0b52109a91fcf3d034e3d9273fc4951cfd3ee63b987249dc33b84280850714cd3b86541850314c9218e0759208815302a4770828f20b216a42d5859b21b2112c2298a51015648fc89c46a983460a1a054cee120b216ac2cd90d901520a3c2258453049e400c52840a9a1b244ec2f880a90d523b3c225851910c2219476483f50d163ee403c46a99dc20a4c14890d903b614747a1844b08a6115c43186a91ed206bc70640a99dc241642d485ab0b36436489d8071051e17c422584530afe294405484250aa60a1a770c4590896114c77046e381021b8a770d2411dc241642d485ab0b36490c89c90d914a1490e2f8924301c6069c0d2924b85364926125828aa48717c4921924784a60a6a922c1ad03560a2a921c0e101ba37b49078e16a4833b8482c85ab0b363a8c78481a51e1248fe0d38288a3fb16ec8fe4ee19dc248f628e8f0a9dc307742f8923d053608d4122851d03ba076c770845308ae00fc3548f4304ee383291ec0e101ba14747068e3b0896114c907523b80ee0a6a823cfa7208e48e62dd92378c6e1a8a8fdc2af23f548d62d085b5050948ce2e992318c8e1ada18ac23f005e00f409f8ff0861b0c54310830ca45f1754214522d877a0ed4267801b0af222fa915c0ff0c5d48a6074810ca44f07dc10d522586020be4317470b8e961c2a911c55307714886075810ca43f022c05f521d8e3a043290dc00901314866074810d0e361c9c3fc521784124856110874d0e891c8e3a58722a4270e547b8856d0771483e03e920ea423042c8e3811ca41f02c4905d20b0e2148360768169023a1cac39a520b927e0262904c07f012e05a43988702817b021406c80bc8d7b3dcc7d686bca40f18ac30e8312a40b180c3059203a0123e3e7c78338a40310342764fa9a182477425581291f5147fe125821aa3fb405435151c5a07a4712163c29f06360b1a8fdc65f061d3f060718fc0a0c300e483051f98aa60ef28fbc0b706f547d620191f389f244e28f8c471095d3cee236846518853ac679d851d1d6147be284850f18f547b62c09008a3d71edc2a551e98c0e0ce26cdc5191b35479e076811aa3cb02040584efb87d20f9477d494581ba251440651e38e961be28f0c46d08ca31128efc06d0175477686084aea3b718848ecc62d095d3dc61f58f70a3af07bc10251d58c6e2bc262ccc6f18b231821a5c25f0695474e80086a6a3a3119424151cf82a204d28e6c0db0181472e2f582290ad5472608591c78e3a1ca28e2c5eb0b6d470e3ac82c8a3830a7c8b851bf86320e2a8dec5c1231946ee036829aa3730fec20e51b79ab612fa8dac5d306ae1ac28cac65f232946ce2e186a6a36303e409851af8c0a163426a4b0d864e2c3217ac31b053e0bd28d6c327233d46ae12f8355068d46a62fd86a2a34f2e0c2228b74a34b16ac1a751a38ba61ac28d0c2b70c5d46563219194a33f0abc7eb519d8f8e206c8cdc6350d49466632386b0a32f0ae41165195864e1a328c9c5870d454646157832705bd463e23384d6a31b0e9c2a8518b84320b928b7c37d22dd3f7e1a98fdea2df))) (q (q (ReplayFast.packedGroup 6 0x4c8e22183c6a51f0574991521d804608ac11682bb251d12fe25f921d0f694b6696c81dea6c70fcc1dc536187de0f5a9afc51f03bd4d7603e8096a6b70e541f583b4a6b30fc4267532781a24c9a9abc07f01314d563319320a6a70f841e15351827a42ac08e534f82ba036c0f5534d818e106c9a5c433241d4d260dd91b0a68f01f406380b0a68b49b409850498da641229a1c3ed07a54d0624a83c2a67f03c40e68130a67b093c7e2533b8bda1b2a99cc1f705814cde1cb83b685b3045c16682d90c5d4cd60a19220a667154c1db5331886602c2911c3f324454cbe21880b08dfb00b437e532d805a051c1f486fca657072c889532980fa4c9e20d8098a5c71724971532582aa46c2991c03301be01e2990c5ed0d994c7e328836906363dd4804523386ba48ca90cc399077510de21b84390b6d475e248811c8e17026c38591d69fcf03ac162810a9fa3009c01183b900ea045a7dac0270435371e09e80ed2156046a6d3c0f9213d36960388fb49ac304ec90c44298b8e10a2674c1df1fce0432563c03107ce3fc255fcfd104592af66b083871ae52aee044901a930f16bc990488f864e38d229bd31f0ba618541b086b10d9e1b6436d85af10fa1adc31584fd09ea4c9429b828b261e092c991819505ae044c886888f260a368c4bac045008e481a447c24b0b5a16bc447898712ea406a4c3c8e312aa114c49e488f83b216b42d7888f12ea406c0228043039d25d69828092911f0de44478d8480bf017c14d4899911e26b41b2899a911f0d9c1b489868a6f15042a283bb264a16bc43e86290c5618540cc80a1035609cc88682e5264e371c447901b01ce040c29b82510d120b9c0a98331024e226455d897506ce261255dcda70a36369244ccac716060d9c674488f91322254229888e8a6f4ca430a862b05ca14dc2a085430d0a2aec9868ac715f62c0c57e8ae115de1a5c1b582a7206e194431c8467222d2aee55f8abb08a62af2994c045203618ac30e830f024e0dea6e3c6150c560b942d7887d0c52150c2a380471fa208bc80d8103024e1a146e3897ca64f09cc3438d3d9a7a35ca992c5af05120a140d592eb264718ac30a868705c14c7e2e9861506c21adc2d7931f034a0a2498f80e30ba60d8430a86b70d621b6499185af034a0a2c10b829aa64716bc0d2932185164c3c144531f86c2348a98ec78907894c6e20d80d101394c6609d80e902354c5e30e862b038a070418b531581b2021405d5313819e4c4603f8096a61f15042a391fe9a7b339c1628d3ca61b147c6c8530b806200bc69f530983de2dca088c6f70e3a0442983c02d006233aa982c0dd05354c0e16b8e34a603021405f4d2d9b8e349c28c8d2c9b8f147c28e8dc6a5ff1cb408e52fd81d61f8297dc0cf00fe025c7f2cfe503bd38d62a085471c694be67d68756a5ef35dc20d8cbca5eb04f408e52f3808200f467f52f1816e1102977cd2b0a3e370a976c59709b54bae2a08547049e086a873c5c1074e439a974cdb508fa372a973c50125cb11b426b52e3853217e296bc5410a8a0ee296ac5410a86443c8528dbca36f372c28f8d309c3700d470d4f7790463e3419d4d678a82150c03280630afd060e6958d7d070e359a0bfc18302fe406a71ac24d0435304e35c90a31825338668f8d19058a33826decd311afe0e1c6b54d059b7a371c2488d049c5b09141164e1b81e6021c80d4e198a82150c03a80730afd38461b08cdf8c8a1ada0bac17902ea00a2449c5ed1ed503fe04880ff030d07ee19882e9236e047a026c03d009a3852087c155094604ca026c1fb0c8607ec026867f1c6901367f98e11007e386c02682fd1c4607ec449847d021e38b2449c03f1c36224c1628e190ad319047f5410f83f601047bb8e30809b07ec0208e31009a3ddc716404da5aa38440208e310ad2128c71a8e3b091207ec01f8e1b08fa0134449851919be15247f58e19058a1a04711404d88fa38ec244800300960134161810f0e4a1ef428c84bca5ab07ec3218ff29c4f0e541dc4cdf800e012c02684bd075a1e0c3dc4569807e386c0208fc71c6107ee01f8e1b008238c466f8cdd03f6055425183ed1c4e04cc012926d0ad20f5a713c04506160c142b390c6848f103422041fba5ae385c01f8e1b008238c496a8567007e386c0208e3119be33740fd8025004603ec11792e100ee0f5a0fdc151007e386c0208e3119be3374099812f25c2070c0fd8e27045e09141238e1f0702388a96ac03f25aa386a96ec5e705354b5e0208e3119be337496e92d725c3129c254862ea5bb00fc70d92dd008238c418281fb25bf159c11752dd848a091c96dce1f070e388a96cc73d0e3a042a96bc03f1c3601047188fc725ab0c2c17e868ca5a7091c1174ff3829e3fca50ec6370c6628721a3c2bd04c60d1a890d1210ad54b46229844b14a14b3e2e683b30aad4b362ea828aa597038421252c98ce219f4317505f82f613cc82f52c7808a010c0eb52c3830a409496152c5880e13bc27452c3830a09941a750258c5a4092132c5b504c6099440552c182c211b426e512f88ce144489752bf8ca2402295ec40709c94aee011821aa36b18fc8da51758cbe0c427c3c64f08da3e1a869d17521a5202629d8808a573054409852b78d464ad67fb9092a5670a7c32b86fea563054c09a502589da104c81252af88e212aa956c3d10cce) (ReplayFast.packedGroup 6 0x1e62a28d3c32285513e8f98ad6a4870e9c921544d8a1a36aaa25c6571029512618d82c88ad7011c024856aa88f16d4143544582e226a2a06c4672819510e1aa943c9deb05ec9df4e9f9d3e3bd24a1c94308b551060f9822ca76b0d4c9da543f89e205ec7f1543d89e250ee0bd93f2a87302c4841d08303bd50de39d81de9fcb01fc0678fe49d770e041c38ebaa393472408d543581d6042a96cc0eb02864b62a19c02d00621212a18c29d069d4a8e1b792a28f3f17843cf85f4a82f14eca0b46eb8ea21baaa17c40d09d11f6631c85bd0fb23eda921c4852372041404a81b0842b05c49e4821509d21684921542d8c721c3c7db51918c86464274fc3831d3d50ae1b291648f2f1e5c8dc47fd88fe1ea43fe542982e2139aa13c4710c5d50961ad91590432192487e825507e60a0c0528fd8a84704b40e85421857600a2a0fc597067d50761dc842aa67f174499f50e3a1c61212a0dc1712589506612b906ea82f194c400541589f202ac920541389f24f3aa08c0f3022d503e1f883b4872f0b941cb540d87fa136aa05c39928090e5e2a085cf22b20e5ca025409806e00cc1415243a806490aa03c399280550168ac940387e60ed2a00c403084d462e08081868c9319248c543f987f210729ffc19105154ff6108828aa7f703e49be53f9856e46aa9fbc4f9015606e28a1c35122854fd61fe84dc84cb0994812834ca7e7139c274862d0b6a0d329f8c34f0b5616d4366861f09d94fa631c83a727d24fb623393eca7df197425753ed87f6136a3ecc7d90be94fae37f87daa7d31f142a84397872e16da9f3c59b0b5210829f2c3f107714f8e36a86db15714f860ac8116a23316a4276479f8f3e1fca772c5ab0b5e16d488c4ea782aa04c274ecea707020e0c74e4ea79dca0e1475353df88ce136a1cfc39f08f54a8e95185ab1ed54f7621584270072408a9edc69508ce1ffa9ecc369257d4476456846d0a1e447441153d78b9217e2946c61125194f560a98130a7a702dc21e53d181e204c29e7c0ab03ca06da9e6c6511ee63eb4804858f20dd4f2e6e088111f5a3dcc31985bf22460cf4303858f2011409e2df86330a990ad631682b5204e13b29e4c4f1278a05d427384e908f2104c01453c7845207fa9e2c47708221392917c407015648ba9e1c37d06ee4f060b793bf8562443291ac2dd246a0a0c0c884eaa77b17249ddc25f05094ee635188111f5a0d9c328906f0b1e44aa967c8110b1e4b3a9dbc47110054ed62789152a19f11c486752cd856e0d328ffc5d5259a47fc144512ba25640229d9c6e90e6e05a29d6c2b7221949de2bd9276a45b0fc491651c58a8647123f6c6930fd94e8e2dd93ac897f051c25f470b846e1c2a16cc15705b1017e031805e99d3050c67452998a064a6288fc621223d3e5e2848f96a1871a7c86150c78092431a955c65125550b961ad82e4813b0f9404e535187c64e8a9a5c0cf2695453631a914ca54303b49a8521da0624872090c13d03bd01a603481208b2b165495052058b124812839c50120e543fe23390fea22b18e488a53af8bd24eba95fc5db257d487e1f1921e9fcf05147f3532f819a4cba998c0cd2661475e0a091d6a653033499453a982860432907c0c7241d49c611f9270a4270fcc90943af82aa0eba9d2c3ef27514e3e12793a4a67f0d7c9c75333829e4cfa96fc3f32665494e12492de9c23172c70849878b3a261a8fdc15724a515861f7856090130c9c8fd45e18bc220228e5c66923951576326855c8ff304ec3fc46fb8c9a1bea27bc6db09ed013601d804c9c4f0fac713530181b24c02449c37311254ec61f892d6a15f198485751598c924562892c3eb224907b62cf81eca19707cc8654fed87d63fb2955c36b25563fea9d7c66122411fb629d87ed206d4e5e15a9396a0ff408c83f817306994eb689592be8d6b0d8435a53938cb24e4a9d5c1e303c201e2967cfad06710b9632482190fba4b3c130825d00520ad408982e4a333101c27984e886bb0d748cc52038b02161c901524d8cd215aa842c25121090ebe2528132813b034420d83af249a027290fc48b085e0f0a103c1ef040d023606e80bf243e02329d4c56707a94e9e26284aca3f30fcc8fc53a58aa6086a9d1c48b0a3213029d0c0dd22253e0e063807d086614749988f8308b54e7e49f937aa73b006c1dc40918cba12d2047c091011e16da9cdc41526b54e66124822ca72f0acc01453958bce100c2e385b6a5f34be416453938da641728a3c69f228d4e4615982b520794e3e27e9230a71b44347e7938b82ee05cc80d480d81ba203227bc63f09ed4e2630b861f0d194e1e4f589cf0a1a27da9c2c0c90e2602ca37ac53b0bb21bd266fc5cb19bd4e0e415904ca703084c0ff5155a2aa109a211c423084e173471350ef90321c3c2a8454b8b72152a7acc0db21dd024e13080929c6738cc2188f58a6ff0f941c9842f268148a609d9228a6fb054c17d812e85030ed49ad8397087509be140826ea45724fc9ab4101820248aa9bdc07d018e02629bcc39326a54dde2179352843f07bc10f537580620f947f8537387da01e2997c081265d4dc601580d5027a00f437b936f927e4c4a9b6c6770d0603d29b5c41526ad3f967f28098a6d33fc43dc84c0a6cf3fc43a0c74103bd4d9633d866f24d90a3603f80d10e864c9a141c2830b460a32137c26f0b6d)) (q (ReplayFast.packedGroup 6 0x5ec27a93f2a93305ec7c554978cc61b329e8c14f27a152561e886670bd644823f6c5df0fd94636a4489b6a043408445450e38b82438c8c654938f8e22a23ccc799221952462888daaa91f2004a46d02922fd183e349860ea917480c9dc548986b24102a2ec6971f1a5172a43c50f22814a962ed85bb22554a269448810a40b3eac849460fa40a183c4009079104a4a92902c59324094f6e9ed8822a90b51cc52254838bc629a2a40c9ff13da14444e3547f9e7a3ccc23e8e5aa8fb0fcc96b547b87de12b2a3cc4af095a11cc1ea54779d9a3c8c1c38f08a8eb4c040e7547386ce2a92a38c0ab036d51be0d38da0a8db101c2798ffca8d7198c364523b80e248eaa34c66506e61b22a32c35320bd3dbe0bd8f6ea7e30dc40c293f0a8bb51743ff54638cc612caa2dc4650dcd46660b89198a8af171ca00544f88061092a25c403227150961ad82b104be4e343ee821120fd4a761d38ba887634564a0283b125393dae1b98f6aa39303a409d91c8a1e743cc08e514b86ae452a9f1c15d03d50c961578115064a0b829e7c3f107794b1601c80370aad4a060b0810503b206c288ac37121013f862818daa9e4f0a0c0d582dc9bf3119c88a42158dba08526a3c3a718dd23d62038426914f055c08b48a5825611d4081488b8cd623d2443c6250c524e523ccc16f06f91cc62fb94248dcf1a441b282a71a8d136e2d6862e867f0a9c31a944a842b085436a8ab68593197432182b12186442a15ac2b30569085639893e30daa16ec31a86a310320b24a2c817109e2205c10a92c51fc61c3c5108a61151e0a84a308fb728c50cd60e981d11fe64c040d9421582e2221c940817109e24b140f29457278a223410a8aac85930b2437386d5066a0ff47f043358daa2a6a164c73111164f8c31a85bb0d4620443df86d505920cd49ef8a9a85935164164888b06c607949f186d50e6218d42dd86a310221efc7d686e7114a0cfc0b0942314c22a6c547944d0f310cfe19f860d0542136a445c6e727c618d42dd87310d4620447d686d51116165c1fb83390542513c9f185bb0e6218d435194590dce222c4088fad0b2e0cf40b086d5110d222e373945927c618d42dd87310d46205c3ac86d51116095c4538df902c20cdc0f286351442298427c85d5015647d48f981b30b6216a42d681051fe60b2c0e78201011a0a1a6fcc6350d4620447d687bf2246441430684db89b62be2453c6350b761a8c40887bf114b2a6c23384db02c2221a445c5bb0d4620447d68339067a0a840b08a21110f29843e5c4f906b64f3a164c7310daa229437393e30c6a16ec39886a310223eb436a82c90b2e0fdc83791f316510b2639893e30c6a16ec35188111f5a1b9c36a87cb110e516c19b93e30c6a1b5439885bb0d46205c3ac945903ca20447d6945b02c228845308a39063613e405582c9020a06ca443c73127c61b5431a85bb0d4620443df833306ee2a6c6fc93de8f9741bc51c46e78daa3c9c39893e30daa1f2c37386350b761a8c4088819110e1efc19a93ed1535221e2dd86910dea5192373c6350b761a8c4088fad0dce165c1fd833905422be2373c6350b761a8c4088fad10321c3c28b88a704b2096c7db8a210542441431a85bb0d4620443df881710321e5454d888711162ab44548163088e1b9c28a9467a8c23cb62b68ab2914f3eb419c82a114411f2e3e593e30daa229a793c3fb1535229e19386350b761a8c40c9281055e0d6c87e8aac8f971cc436a87cb114b0d9451c47cb8daa1cc49f186350b761a8c4088fad1e5a1efc793881710321e5428b87cb28ce22944538b53158622a40b2816305420ce412c844728d22d7c373851528c215b45b146e78f9a1f3c3738709074a107422a8096a8d318d42dd86a325022062a33c2a70c6a16ec351881710321a4454d846722e251969409463956615b455647cb8e624f8c36a945903ca0d6c9e187caa8574e5c317535182964bea796c59707f641bc5a94f27a8564fb45a947cb882a18d42dd86a31032145c7958eaf0a463cb4794814b08aa111c0ef873b0e7e1f2c845851526a211942468f27102a4d6c153942d22b22d7aa30c6350d22517e2329416a8bb164c3058338a8b750ac8828ac2a8971194a2554598daa25ca72bc2c70712080414782869bf3145c161835b1e56148c2938f291d5e03540a592d925f6395c0d58df8a8a713148f8c65d23e11cc639886d5149d1cc6a2987309dcf3a7c7735457806600d40d954538daa514aa2ac4cd098a04caa29c363210225ca885c2b122151cc636a8a4f0e621b54a218a9a8e631b543988a4ea5031c3c31a8fb68e631cc49f186350b761a8c40887bf0daa0adc886816127da50347f0ca610f3347d4538455b8caa156a398c6d5149e3f8439893e30c6a16ec351881d0de60e241c6814927c618d42dd86a310221efc36a851706aa1e6418d8b2909f247d40558b331bf63f94a0647998c6a16ec35188110f7e1e627f0c7310daa0a3c527905114c11e663cc846702c2136c1fb91f314c11cc69f186350b761a8c40b87a508ce50cc40e86f310221efc36a851727da4a041c4838d08aa05240ef873b0e7e1cc47f0845108c20c7c51c52818c6a16ec35188190e1e3edc527828f10221efc9f6816128a60d5440b87590c6a28e455682c704be173c9405453949e1e667c293c314411b8e066845b0dc6) (q (ReplayFast.packedGroup 6 0x1ff2adbcf7d0b52525a976c47125d956d67988e5908fa3ce2ad9c46d282d460e18781c90625104e7fc91831efa104ca60542b854218dc3b344ed8c861a742d684132855136e34e84db09d956c6232864f0c1d56be32686c2ab5b187c36353b984524932819c4672269182e29c85bf20663702301c6090bfa180c30588148f6f1fac3db91bc9f1f18cc9dc48e191c256b43008f8eab5b40242fd88e0ab570dac95f55a98f8e20a43e490792afd021e0438028a84f1a74a1342cb820a0b2a302c60d0c0a17fc967c367246b480c91a92cf0d45569e3218037006a0b8aad2c16f2215428685190a0ab47269428089a2a61300fc98454ff86b653fa88cd1190d99400e2ea9002ab43183426e559f8b3610ea8f5c5bf23d63702acdd59b084156762df92b6ab3706bc2125591ab223edaaccc24505353d660de8f589ff34edc7fc83ed100d565e285850916f956561b3912aa29b0e9c3f591292299564e541851314cd56463db87ea93a3274c28789d0ab1f0efcac6c5e7087544c63df9130ab173f847d5cfab2aa956260b0916eab0f0f3421d55858bc628f2ac1c5db14f956061b487d6aaff0d9c8f4557da0024132abdc5bf0d55474625c91d0aaf30da481b8a48a39753b41e8913f239604ac81e51e9a09a1afc2c791e8aaef05ec27655759b82205c3d28467074e437c28c847e8daf1b5c82e55738ca21b0aab5c4652ad545260b89148aae3119c1d38484aadf07240d8556d8a22412aab5c4b908fd1e5e1d3879723794f2e1b393caaad30e9c7aa507d8ca241f2a43c64f290d559e2ed904ca56f119c95b54b7a96e1aaaab2c4670a064ada921c467248544861e79120aac7558c366548b8ca2522aab1c171223155762ea955caac305847fb555f8b761aaa7fbd3ed1fee1faaaaed4152849157e020803f0abd34ce699871aaab713e405595058baa5412aacc3672012555e800919aaaab178c28886baaa870ff4aa1555386e21b22aa8c5dd14e1553e5d88df916ed553645487c52379552e2798f90aa9317b421d554787da0f5aaa2c40d09c9462e2e186050bf6436c868408f811e462aaa1c5e3223955062ed911ca1c3171436c863f21c154fe32c86cf1f2954f6284953b8c9e1fbaa9cc0ef054654de1ff84012a3154d60b89200aa6714148a047ff853e18f43ff55318a0a54be82686a1104554b636e9526aa57057403c83ed08794aa632892a8aa5313142955527898a14caa92c6cf0151548e32c86cca61308dc984552180fa02ba96ec03f1fe1203606e880d25ba030209ac135025e1974936494d83be253498c551f9e0a394c23e8efe9e370e1478d551d9f6e0e9c3cb551b896e14ca7b7c80509ea3dbaa8cc6e90e6e059aa8bc5dd23f91e663cc91aaaa2b11b42869092aa27409c3db8dc0aa231434869550f87f616628c9cf8d0dde464c8374f878a0a3e1a034c06100d150a62789428a9cb193ca7251838d3a460a8dec6392379157e326855eaa03171ca274fb78c723eda9e3c2b9278d201627a835902f60d3430c9501100954367e280792a17010c21e41fb828207eaa84ca8d15620f0453755078ba61ad2a82c427085610149b1550386ea1b22323c35f09f6191a24ec041007a1272962c46708ca317a7fed0590b5213c47fe45cb8b964b12a80c5a10d6d53fe0558282a9fb1b5c94f54fb8f7e3f82a7cc1050369484609d9210a9ef05c40e7521181d24842a38c17128e11abe35786a4a9db199ca7654f59882141462354bd99421414647422b84ba08aa1dbc395076d4a460f294bca51702dc07251878bce461a17bc03f007a0bda359d2912515191e32386b2a0fb0a9c34b850508ce41f2566c4531599539e285904aa1f743ec3615205a9ce144490254f386b6287aa78d009206e178c61854ef8a0a4342a76c3d1096953ae81b8aaea9d3106c7f254e78bc6144436154e58bc6144c361548b854e0daca4554e384ce09d42db54e18bc629baa6fcff3039d1ff629c83a70ff9537627894ae855314fc15486fea9b7053c09954bd89e205c4a5e54a5a94a416291ad203225547b62338582a307150c8c14c95992a0e9c5f247678ece0ce22c1d1ed0b0616248954f279e4e48d2a38c4f328e145162dd86a28ba317448a251698a7245a46e054d9879a0e828e1d1c3102d460e238918298af119c2328c56a2ff205c40888010f7e45faa6bd001203153567c686ef23260ce2a69c171285d53460a98132a747176c9d152ed82e253421a0d2ed068141f683e948f104a162440053f386b24fcaa68c66707a24ab46d384b4a99f05c47be51ed8d221ffc4008823102e47b23f2c7e5299b3eac45654cb8bb622b2a47c6950d762094a478822a9930a84165523186be48c2a63c8010f861352a62cf91031e3e2aa61c5ab05114af627992bca98318b4a10841109d952fe40b87a5090547b68f686a2a97b06dca17930103a552ee1d983a082f305e420984eca9731724144455f8bbe157a4f1c50f13c548be279922ea96f3fdc8c754b597d230942238ca0a947528c56854b3856e52c60bd910ca8430ae4a1054af82e23f8aa4ed49d20b205c4a5254ad8192077a3b4c3670ed152ae7fe85a920b152a62da8411082621f401454a789ea48caa52c5a91ef9528e57f844715b152860c28fe2a93f198c317549d86ea51aa78ace9d1e290b3e167862ea93713940cd84eca7e7) (ReplayFast.packedGroup 6 0x30a62d7862b195d253e343868b185218742d285ad0c52150c02280430092253c21f84b111fe41ac4934c299852080e343868b0a8215149b18202985315ec34382550b4a4b8c7ec488f8b4a16742fc4831813e16bc31585470a8a222451c888d06ca293c80b834e86572a04552832b0d0e1a2c04f837d10622a3c25c8dca90631a1c34591b70c3a18a40e184ae86570cac343809f0b5e28e47ef8a4f06ca36a2275c68704aa18742a085430c2a443c85884ea86571a1c345809f04aa0cc40ad91b71549080e5e88a80813f14dc1958957111e027c10185a50b3a1a1c41880e10bf113ae2d2859d0d0e17e2195cc29013e095444780950066080c2d686290a820cac2bd81af032e02ac05284eb0652251c497891711c616fca8e4c29911e34dc0708c289a6f574404f4d1d9982106c6c4487d8b5a16742128ccf1b6a21f45e8d2e919dd223e101809f111e2f44614c09f04061674446883097a316bc2ce8299050d21f620d8bd090630cac3439276813f21f441895d5013e06bc0c1409f813e20c44bac5af0b3a0a1a418c20312ea0d54101809f111220c243ec5430a8e3474716887c92eb17dc6cf487d9a3a30a44ba861d0b4a16b42d7862b0b3a0c3c0e18d3706f621f49c64d379852070c0c693ad06f5347604f8d1d1a4716742d782849a3b341c04fd2eb013e0d6c30a8324813f080c30e86151a3a1a342fb857b25d600dc4ba862b06b60b84089809e9a3b080c01b89750c3a16942ce86150af615f434292e30bf201e48348c289a0f16bc2ce86a899c7150c2a284a307ad1fd607187f499c314741c64cbd8a86151c716483192ea1874315829704ee40c4418830e813f406c2ce8545250a027c7c9489f913e3702657d38b069930a62a185471c5a481a55ed30d1a4524ee0d78c28906318742d7862b0b3a0a1c418829706260dec8c18127039a368a418c5af0b3a0a1c14b90308f3f093c63283f522f117862ec8ab2840715042a185e10406443c3458687111e0fcc6e58db50b5a1e7c8f98bd11b3e106c6e981af199d1e7e2d7859d08fa374c9228cee8ecb0854540429385421bfa101ccaf0bc21a2c1018dcb0a32375a101c5e10a861504447910f07e64c2c1f783dd064e1a2c55b85af0b3a326c49d8c9f160616e42ec8dcb1a8a36fc1018537194a48e46cf88190fa217d41478293050e1d940d18d308ecb052c1c293691b52124417d8d068bc3187431586151c321e7c61985e10d1a57341fa830f06261d9496a87f5838607aa3b2c5430a8a187430a868d098a4d841fa87650a4a4b523b2c5a50b5a18a46de81c309ca10ec9c38dd68bc330cc3cf85430a82386455b86850fea32bc28b85270eca35946ae8d1d029a085406a83e909861ee42f0857f046a093c1248d371a9200bc96e45e18db616942d683ef087617823b2c5270a2e25d41748ce10eca034c10a8291070e2af46bd883107d24bac12782db04fa41846718cbd25ee49623b2c5171a3e349c1f48241029a0c8c3b287bd042a130a670c5270a2e0b0c975821505260a44418838719c206b469148319a7235ec68f802f02960fa426187b91fe2010401f88311af2352c1248fc4995f14dc36f4c4d8c3a18a431586230c2a070c0df90c48feb14dc3fa4c338a82150c038806f0afd1fd636f87e70dbe15043cf8215189a16bc2ce87f50f0e409c1008285050e30a60d181828feb205c6e047e7842a31523cfc5430a822adc2d285ad051e094c852930507de10fc29b85e18c5215042a18fb10bc232a46558c2f185231bc2dd879e8bc317846578c330c66545a2f0c5b90bb217d43fb87f50fce1bbc6e08c390bc231e2aedc215189957662808c8aabaf0d6452451838c3a18ac2a18547045a0c3c8c1837aabab2af469155d3842a314aae8c3270b5e167471a8284ab9f4a1c050901a957703e455d55cd8c3a15042a1861504921a34ae5c3f50afd572610a86dea49b17ac1e8924c9da70b1476955c78b7640b2ae2cecd0a3a3da2ae1cf091e9a0e1476655c182de0db415b825f069d470e8e186a29f3750847cd46c78cb21b543634f5d8af615f403c4e379c6e10c47ae55bf87823d7aa85c0492a1556f67b084311c750246024804508e20242addc66308e256daa22c5ed288955de8338a48a943179c0248043288b100c21f46618bd219842b5533d87da10ea632c03726790f4e1f6810f094600941e94849909214242878c7e909331942828c5a84cb51144248265294250fcabb55b7808a012425a48f991f623e40145577941a27ec2859499139552864248265141a52844f3850913f552861328849288a05ec50693f113ce144c4e5495384324292132d445109252844aa818512a60992a50d445030a55dca50942f1516144c5365577a88a13c40c28aa10a12142c5458f8b14d943d687a80b0a88b21245db9445175614242858b9913523e645c1544589e221245db94451706144c4d494dd17315116a22942ea0ab19ac15c862e9093415442383711495211e4d48849108e05ec132c35504c9558e0bd93f189e250ba82ad3f12ac641540bd95b6a0ab55dcadd905513f556ee28389e6aaef272c990840d0c3e55daab1c9a927e34fc432c9562a7e3446435c861f08e21b249908b9917222e0c2838215175544660c293f10c4218b488c543980fa50e2adcc3851e5d45ce0789172a6e701249b947fd8c72))))) (q (q (q (ReplayFast.packedGroup 6 0x21a2347c5c90d1d245631a8511256d0e3e43f838f233620447b988d5206e24521c7c5c9071d36262e384249b0b0a7c65d4d7ba00245126bbc435241d35d601b80390b9a155a69fcf752099338e2ed85f48d6b171435a4cd38a0a56a4a774943806e00e44a14ccd86d24e8a664c5db0b7644da663c50f21a5330e1fd911c997714e48474cb98b761a9a65bc19b1f1532d631a945a967f18d42dd92b6928719048ab472380fa031c5dd95208d9b18e487346b58db21ad2322c66b0c860abca1346238b7640ea2e5c367206d12fe32285ca87ab011c022862d0c3e0c5a1dbd37b0862250a1a7c3eb076d0cae93887231fcd040e21984311ea500d619580d5006a06740d58d2a806b0cac01a818b01aa0d3c1ea403586560354314862b020600d41ea86290c56040c19580cd006a069466d43d5819a334a1a7c32b00660314314862b008600d40818831222500d601985470a8a00d2195c0d11a7e331c19580d519720d3c2948cce869f187431485430a8a12bc9b0432b865634fc6638cb701aa32e430e85a50b5a18a42a18545097e12bc6bb83ed07aa110402480d5197218742d285af0c56151c2a281c5037a338c05c8cc3069e1b3401488d5013d12fe666861d0b4a16b431586230a86151430a83db218e110403b83ed038a40c46648cc319764c5c247851905de2cfa195c0d5197235d46668d3f198e32dc06a8cb900aa031430e862906564f8c257432b996a03a400083a30c3a18ac31185430c2a431c1f6832b1992123c25f4d3f996e35dc6668495196a03a40008393085e34fa6bbc0d5197235d60d08cca9ae74c8c3fc4d63891e047269fc05100aa34fa6a8c1cd017534fe08e872d0f1a0f0a692c3e11fe10006a3e80009a4703749954d0fa4561bda4a7cd05129e4bca37ec0eb0df934060a5813d1a013416020803f1aa533fe00e8127017533166628dba99fb05246bd4b5f8a82150c5af4cfb85863fca675c2db25d5338e314862b038206f40814cd9885a142ca40483182d620c238bc7510e2d253e17e894e998b370c2488d02985311942424c059b9e36ec24a8d0296e730146094abb8c6647aa44dcd051136122c2478cfe913736e424a8d008e3705449a442e1823a1cbc001c7bd098100066d88003000233ac0d08d2505c2052c6d785231b690b860008ceb034234940d58cc5032a343c989893f0e7a033c001851703bd081606792a0823f18743148045009212c201ac04322f5000e0018db0801f010c44d40039b66003c08f8d2501aa000c687803519fa348c9504035800618ac30a861d0c52136c0008ceb006a16b42ce804501e2406c1028085084a08ce29b84fe840b000467580f1006a01140018c28823f00040d08cea801f36cc0008ceb0a3a06846924005927e4c42001c001032a33aa000c00119f635dc0828241047e358c5b48d3e800333ec6bb8145000233f40748005198a003c0858d730005003e67d8d77058a34fc13e8d88800b000467e80e919f635dc0a280d10006042c16182c525d634fa001c0e9007a33ec6bb8145005a150c2a2871b0e421c9c7f883dd07c236b41eb8489023e0ba417682331aa1000667d8d77028a00b467180010e4200140018cd900761bdc3a382e11a7e0b14085800f0409021e2a385450066021a170ccfb1aee05140008721020a18ac30a92eb05860b8408580eb1aea343a001c0010e42011467d8d77028a000c69f80371576343c075810b05864baa001c0010e4200146718cfb1aee051401682c50216000c0078b72800b031406680d101aa33646628d25010a4992000cd73005a338c67d8d77028a3fc400280010e921c240828db124e2025c69f8cc516d206940d795d499c70f741f483e119c636ba6bcc18d051124ee075893a9aeb066c6d84d7381a203546628d25034636226b2c4890ff1357606395209a9f0da451a41eb838207aa691c4890a86151424784951b5e551c6d64cfb8d0e36d2005c00b012d338e6718dac96d318ac30a827105c24c3a5afc2530bee15fa49dc143021520c60b6901a83030da4511409f813e0d8c4188972813f06046cf8181013e36a4101c35506ed060604f854303022d8c2a08b5f0a6e2da42df8dc110321f44101828f0bee353c5b342038b5e167404f854103022d7c29b8b6919f6370440c870f204e08041438203127533ee04f818119f6027c2a18b630a822d7c31995130402348c14785f716ce35262ec91fc99f714dc5b4489f8636227a44dc0350a8e151404480f30051060644d83550301226e04f818104060ddc6ba831b06b62882119c5430a8e08ca0c0cd850302226a614c1ab1b45226e04f83768303080c6b98cfb013e060418d889b1851060631585af069a35cc67d85430c2a569c16f82e103023efc6a44cfb808a011c67d4d4f8bb217d26a5c62b2b4e1854ae74d49a2e633ee67d82ed1a9d0cc603a8077066134e62df863321de37024a7c5430a8e4b4a43ec5ad0b3a566a195ccc5199211f465a418182fa060480d4203813e095434586870656253c70c833110fa080c16b8d370c5618540d58fc30a6934de2d7859d051521f612a809f129e38641988d6718664184343868b05aa34dc13b887c9a6f253c6b38c3304aa3864830809f06620b5416982c30d0e15042a1910f07ba1a2c2a3822f1a8a35ac98380d71b9635646778147261132be67792fd1a29) (ReplayFast.packedGroup 6 0x19f60188abb2ab2234447988b709f219f2417c0392ab6380446f47ab90ce1d6c4a085bf0c6620c43f187a923ba24323adc039116613e441785750056243431a91dd0f560b94055875b112e37ec8f58355117120be2ba882e916715d446b486790ce224631a91dd22524512440cde71c0e1244702483786ce40244118f8d105b1bbc407c6a50c02203a1fcc86910f60fe4482882d09e22204489864d0bbe232c36e890d0b7620dc31b8891230e22cc3538367251120de2dd85df0c9a20b4311959506c622cc88d8836919713c4015802d1c16398c0d48f40910321ec36a8889295623949e2890107b656fa1fcc8690c6a00c4016919b102e1e942409433185212dc231886f09e2432495e88811fda47b446583f911d1380632c86d6910300c47008f308073170c01c91b890d321a4440525986d24812922c4fb0d6948b636e90b71eb948ae1b49036a40f177c1e085130f6147f607a93e0a3e7154c74a51ed8cba4aba8dcc02b006246e28f5c02f005a532272fc5d30d6d38060158031005a38040d48e5ea3bb119ca1943f98b861a8c40c8795005600c41fc40398f2a00e28e5c63508ce50cc3d38795005600c42e191b8906300bc01886330aa100ce0198830989b00cc62644eb806613aa7aec0331eb913b601984eca38b00cc9d551b780664dca7cdc0331f35104e0198412a2a700cc8a951978066472a8c3c0332769460e019955ca2ff00cca954f6f80663dba8bdc0332a1945e60199186a2d300cca104faf80663eba8aec03329810b2601982c8a28f00cca3251378066509288dc03325850e5e0198396856b00cc15a511980664f2283fc03320fd444e019939085cb00cc17250f180664e5a842c0332109417e019905e82eb00cc0ba417f806605fa877c033250940960199024a1cf00cc91650db806647127d4c0331f51435e01991dca18300cc86050c38066430a6d1c0331b45407e019901e865300cc19448bf806622fa469c03311a51fc601987f0a07b00cc81e50238066408a405c03310153f360198fcc9f8b00cc7e24029806600a203cc03300f1434e34d949e8c4f00cc31382bf057a097c8c350c58b0e163cabe86a2a16b55f48a2422d8bd208b2858c13f0235428631c95749a4b0104692485987d22162819c6952065352e1ad8d4a8c171a44305508f8a2e4282835c6392b39415631a92b6a0a718d4ab24fb18c663ec2772c5b31dc93e3e2df8f8e99b31ae466c50318a8e415280dc40325e1405e31c9570a01f1704a8e47978b821e5a800c5c127d11f4e28487d2821704ec0854d5181ba354210fc237043d00de32c80369fdf0dc488c4fdf88e65362452c5db2aa10aee15d88a4864b190c1924fd98c8645727e5c643228d3f0e32192868c27190c94a42df8c860b7a308c6130c2a185c30882d89f631a448b44f938c6a47b27bcc69522fd3b962d18ee49e4f0d6c7934f75a5ae3f2a75dc5a129513a7e75d8e9e9ea70da49e64f1b80660fd412988d29c5b4cc428e9082821703a40854e2b87324d8a714c5691bbb159c86345698c8615a2692c0d51a49250e20d8942801b04ec0748495001a4bfa42cc51910b136fe75b83831e2536e63778f8d054248dc2c383389b6b193c967484f8086012421e884e9b6718fc80746b78c7e1ada66fc35919bd25562ba8954909f213c42188350a1636ca258c65d096136ce02480431c6d1f1645487c51f6d19f62e385e7080610841d1800120210c0e181862e865707bc19542e38c860b8a338c67d0ce249b26d8c0331fde414a6d7c42d19b2520428189f69b5b12549504d0f8af2389a3c6c02b1a1d003638a878d016200341e14da9849a0b5c95d91fa9aeb0f9401880d502921bda6adc30d232e0c424a1c0cf26ad242e016802b1bb923564418ebf07023ab2441c3871e35028e2ea826101460a1a43fc0330c4218b4adb94d9005121e60a9911b026921d60e493fa90e3050408e448788a6111c5c04481890e17fc24048618b0a1a9a42fc03304a601e242cc147091e13046ad87f8906700cc02290b48d1f033421880b2871f18d486d93de80d7166c2d5828a80cf095c1434033871e1a3c033806b053600cc1ad94088073206435340378daa554a019c83310be019c0358879053600cc01b80390baa215414348339066218443c844710fd21562da8424906720cc1c7485183363c22419c83310e2220c46a890b051e17b44288033006e12cc444885510b221d491c88111f5a41bc12b82870baa114c42f44b38cb212ca485c8711106214446a9239103a1bcc4858389063620cc42ac89310a9242e2f683632a45235643c887e9113196436a8f9490f31a3c1c7c38f11111a3e43886d30d1d21c6033806b06c2502425f829a8207040c715842f1c5121a627d86db2a0d1e6e31f86db21e117167bc81de897f171431f84be8c630b1472944bf8db21ac21c7c63110fe0e3c44184bf10f200e43cd88690db23ccc1d390d710bd1e6e1c78361110518c6033806b0be20a6c1c7888306c250221c7c38f0be2250c6d686310f3621641c7923910223eb415089430baa17c40338033006e01ac46a833904ae36a2318c90b128618c401c886910b22154153865106d647b491788709217250c1c785f11b5918c631886350c6635d44854dad80ce00cc01b806b0baa097c6d4c29b050d250e42f88691286564443c438f871e)) (q (ReplayFast.packedGroup 6 0x1e296ec177005139be020803f1cdd384e01f803b1c254b563a38208808f011c122807883d7036c0a881eaa5a3114c22588c4a4a314749284111805a04421e7c3cf275d4b3e03e93309cd705140a1813b1cd544b6021912ca5773a1c4a1cdf312863bfa95bc04700f13a667568ec31d323a140a2828ca1a71b7c71fc6592641388670f920f1be537d630995029bd703540688dea9bab03546ea4ddb88a6112c4d74dd581a203346ed4dd1829204f471f4dc98086036403c4dc5849609441714d9b83ce07a403c4d939dd63a8c1c18ef89aeb167c2d884269a530a3c85f4af98be24b448698a5887d701241f58078926337d43918e208f0703e409946fd8e3a35d21d4c5c720c5001e0a193350dfa1c8400387830751186e57c851d15f2186c498851f0d0a372257cc61b12621a146944ae795ce2be26b2c7271aca133a30dc61b0d3a1a6c2d885a70a2e366c28c8b731b2605746ea4d939b8a069c6c94d9b8c36145c95b91611b92366c6e852b79ba21a742d8859f0d3213fc0d28424a2c305749ac4dd5a67a133a30dcdd50d32145c34d86df25764adc312861b2b6e16c42cf8685095615bc7ae8fed22c21a7434c851709fe374428c8dc4a587067414452bb8b62169c312861b2b6e110406d92b70d361a6428b8dd51eba1b7a6ead46f1ba94ade312861b02a205742574d9b834e366a324c64915354abe521836b14590a361f2828c9a5f16742d6842486130c241d74d299a5e1464694529788624cbc38c9378800b0014388529581a21bb42308fc90e0e4d1c2228098a5131a6c1bd42d18c860b443174e99808200fc74c4fe983e63fa28e6c2fb29a146a60aa91b691bf119c46f430389420c0a474d1a91d2500460e291cc80131f8423e8009002223a2006c3e1085e0032943ce0b08363d5a718d5bd086610bc71852858b12523a883c46d220e54524a0c94120110b3e2a085cf0b6d08361fe85dd0c15082e32182ce80a7193c28486be8017042c39087090e9208341058053001549de1f09340a4e313fc23d839f03560e64212526588624cbc38c83c4a49f147c9a8470d8f261c32926c1f30ac6011c1f9855329c6408c99b51eb81f24f528eec0e925e946e693692b89daf05742674db5854218dc6da4e5d9dae3c5c1628e5ca35f143c45442c1803e0b028d4c51d1d092b0e15082a71585469e542850f1521465e328864d0c9e2d0a8c3cb9d0a022e9a896c0dd00f1439685389e313fd1d7e15386510ebe4592186c045008e0c32160c01d058142a6023824900f13e8628289f899b343948544b038c723e849f64aef8a2e3362574c5dd0bb229aa573cae90a0a14245734ae995de143c5744af996062be42808aeca21f18e431e8b08a1cb12b4a3d83d1221d278e4f189eca1a72a842238a68a19318e42a64b6b890e469c5d54487890e2dc42258b6aa14f429c4fb850113d5429e284850513c1423e7618ded269a385a83ac1c703612dce8518b72a04f165c19c4cd999b214144e24b7396e6423c6414b17962e0a7c5654fbf86b21e6a7cec5850bfe1352726c6372915392e81987c29c0f11c486946d185420ce2276c41109d9191e36886468693009c011847a82fb0afc0be83489c0b119caa6851910ff0e9c87291bc869f0d3c43f4e0186d219441538f53240620443534dfb8c7a0a84ad84d7b883637926b1cded08363b0a6aec5c3252e43a2614cd7b2a792eee2ef88369283177c2ed8aae922709749c0490d87320ee2170c14105c12416068935692030d3492e862b057e45e2479c4f5229d1bae2388f8b0dd64bb22c4c58d0b12531a474d3270836493a472c5410c8218ba46fc76f0a0a44b246bc76f0a0a524a468c5050ede1afc82687c7235d232e15782de916f05649ac48b381da358a059c4330165225e06390831ab921ee1bb81d08faf19443b787c70a0a1a4c23384d50b1a164436187ff10451dbe28288290d7e1414414904d0a0a20a443d95670fae1dbc55785e30c9e194446547d79052206c2828f888edf1dbc282882910f615bc558476f8d6a1f5c44b88b70a0a20a443d876f23d215bcaeb47d78fae141441488b2916f225c3eb8505105212fc459d5832099225e28288292ace206c45986bf209a17ec2c086a3112d22ce2828829209a20a440d85050b02429c8d486be8faf1414414881b116e1f5c82688b30ade429a459c7d7116612fa3ebc8290a0a559c43d8aaf20961afc3eb864f119728d453682291515231e08c9042916f54c42c086aa916722dc40d919b0a0a20a4ab3887b0ede47a482688c711662922463c51709a2231c1ab90a6918f22e42eb8543202122de40d919b0a0a20a443d876f23d2412c8269585116e29aa45cc35909fd22de282956706b2225a459c56f1495225e2b78ab490f7177cad7434f869e48649e784aa90d33fd498a945690cf0d8425f483184865102417d34700fa2eea3d5cf9d268d05b613080a102da41d2114c6690bd615ac92682290dd64304207913e8dd719a42f5856b232d1926281850514e1087e01f86eb043d0d461a893bf04be0ac432485cf04324ffa2b2c5651f7d0c3e18981cd061d1d6e34a950e8cdf19bc8fe467d805600bc018802d1c9a377c20f8e4a87f318dc8f5403990d20fe443d88670eb600e401787ab105e193433e9555104e556c387902711a119f641785df0c9a00e433e955b118d) (ReplayFast.packedGroup 6 0x1f0621e87c10b5a16942204df19be239c470e8ee91ca11926324850b0a0a299a774c7f9273e1ca2755c8d51d4500367248e171cda3b3c0068ec48b3f5004920859f24a93a868a786de9cdf4b6c1c3920f1bed395670b920f1bd9390e7918f0907023d32462c8c51cd6567a71dce3b241e3832065ce631c723d7c7848e811ed2032c0064e099c12106c7aa4e2386ce28ea6facea11dd23c641c28eaa98b331648f795d91935378e8058953a026338a462ce6b050e16ac21d46199c864c446f1459ba59a0df213fc149027a39d2031c40f012500463428fa50be200440ac827f00c623149c540638d0a39bc13f801127a217c403190eb0b4a1a6c0d685ab0b360a2c30c936d23f51866875824b045a48ec2d286590d3606b40ca85ab227618644a991fc80c717c434280111cde09fc711815901c6018c83d427f802237d40d580110d0a37d4737819d260244ec13f8e549beb1a1487585ab0b3600446fa81ad051139563428e549beb3dfc00881890d0a43ac0088e6f27a216942d485ab0cb2056434d84e9272e132c0f493cd0cfe42a48fe910b1bea4d04a814e6f8d0a43ac2d5859b002205642f89469261e39bc91d90e7032a06b40d581a105164c240e750e7a1ce067471150e7a1d6166c2d58e23033e038c925508f927e4aea737c0111cde1a1487581ad03563742737ce6f1eff1a1400881590a623a261fa84ce9cdf00440ac83f503ca133a008c01102aa1a1434d917d21d649e42d29274918b038403140118d0a3e940089301227609fc4628e6e9cab3e942988e310152271a30cc61906260d34a8148c5802202ac46245578426155a6bcc0cd01ae387a462c68500223a244628e551af13a267d29300918b39543428531118939560f293969af300440cc81ce8d97066c85f44ef86e2554c365862123490046345801085831bd452440118d0a44ec00882c105ba0fd42f8824f043215fa160c35b002103062179276802300442f8868521d6497c1f880c122a2505426740c38396440a060c68521d616ac2cd82890d0a43ac008925f1af2490406084f91b4903068be8fa50186196434d80c1017e51a4010801d05824f9499b88e48187196434d834306e203040618da50042007427793af27c935e6342917d1caa00448759241033635e272ac6590d36055493c802501fa03ec9f44d798d0a004487592411af2073c27c80a912d135e62d4859b1af245842124d798a4a4902008c5f10d0a45f40088d791d12454472a913b1f4a09fc91d84cf09e213ec69181611c624e1c4d789c51fee2732744c5f10d0a39548be80111af2348c99290eb0b56166ca3481bf247645446ea84cf2212145c1ec819b051647e474481df0e7a24fc6fe931b1e653a268478ece9cab1a140088d7921d616ac2cd85f11c46038c14d818d2491388e91d91510a62133a6bccd790d0a004487585ab0b3639526bcce8900221a148be8d79264a1a2c7d291031c464bca744cd790d0a45f400893251f4a1a2c0e58af91c47145c1ec8ecd1e120e1c6fb88971c4539560cd82889c83050c09e8e409af31a1400890eb0b56166c6bc40118cfe004201cc14302923952008c68522763e9413f85f10022231401c93ff1efe39be718896080731a2c00888c50d0a43ac2d285ab0b363a248b390e70d0a44ec01c90eb1f4a09fc2d5859b1cde0a1a873d1f9050d3a2634286590022231489d8039099a43ac2d285ab0b363e9413f869b28d249bc14391f91cdf093c1168e6f07b23a22462c6851f4a2be2008c5f10d0a45f49cb81e900c6149487584cb1f4a00440ae85ab0b3644ec13f90e7250e38c414388c5049e366a9ffc4cd27fe037403153ffa1d6169432c869b28d249bc0e74063899a132c03153fb849e489a9f4c8e527c94f560af84ce87330e6423d53cd8d064db416c91fd08f60cb400d88bea7930c6c38f893aa76b0e1c7664f1f87063baa744ce9727020a441c38df71e3e0a347445381a7023b6a74bcec31bda3a8c7428e9705194ebe23d88e49d333a646f653ab8baa0a2210fc0ab036507be0f7821ea34718fc8d1539787ea3b5a9c8d28710bf38e49078e0a80c7217c031829aa71b038442f538ba476133a9c3c9c3088e26c29c0c03f1bc237cc77f8eeb1d0e08ec146537386c213fa9b4ce49070e39529acc32922d242a418953518ae601e29a4c56706254d063168312a66f13cc23d52558856495420183f11eea0e5421d532583924c9242ac5a310a94cc69d89322a2ab10ac010840922a939f601e8e7ca64716742d684209d370e0474d531784ba202a989d0f11fad4c3e07894daa5ef376c97b8447138d3c5e0aa87829dcf3b9c74f83851e2d08b60f9822ca61b112422b89c6a2cf05548b3530b84a644b2984c24b22594c1e8d692271fd60c4a13dc26b04f616da8b3c69b0262458c332926c9c7b16848b34dd18b36530a1eccdd11c7909fe1f683d884db09b413f4ef78baa109a750cea107020e1c75e4ea19dee0e0c75052ffa07a10fa735c5a1288d391e0d982770369378601680310056378271ece6b1c7a04fc72352f79bb626da566c5f12946112c5664e69807e00f47344deb81ae37aa6efc02d005e00ac6ef400b858a002a979c96925db114c4af4e97848208e474b474181aa00f409e93750e81384e01e8e12a5d3110421e840b07ad39be01e8e6e9ba3050c6e852e3814a))) (q (q (ReplayFast.packedGroup 6 0x211486c843d0946571476c89ff13fa27544f689a708aa3b3474086352916371c7fb478d88e2526a105c5bb202a32e2065c471080e526a005c0cb0016167431485ad2762082c356949b0cfb566c27f46318c3a18a4315861509b60cae43e84fe8417032c0cd85f10196002c70c83f5186642a42a085a50f3e1a2c0d68d7f1ab2351468a832b19dd002e06581a7001504a6094812d0415169e229842286ff0f846b9406f87c24992005c0cb035e002a01cc0811c59002e065819b001601bc345868506fe00e40e68eaa8073032c03781ad06fe242c01c84a3008a1a2c34284c907ea03948548079046a15e494d8e991c910dfe005806f0d161a141bf81cd11060dfc3458685001601bc0e68e1c86ff00e403780cb035a0114345868509920fd407290a900f215e494d8ee91c9e4e0201cc06f09461a1420a803906fe3b3c7628ded1aee385a1bfc03900de128c345868506fd15861c983df078d0dfe20a8df08073002c037868b0d0a0734755800b00de073406581ad0d0a1a2c01c841511060dfa105c20b26710dfe7438f0b22ba37ca037c0cb033601ba181c51d03bd01be065800b0d161a1426483f5060612240d78deb035a0f6432e8e7100de3784223845308a20dfc4778d6303be4d9c39e8291211d0dfe0e780430cba39c40e890d925163e2c05c8fdf11724d641bb43458e761cf4393893f068a4dec8e18e14868b37943fc8de68607105406581af035a1a2c342848900df0f646f58303220214740ef873b0e7a1c9c49f806f26d2394a037c7f91cce24146f3400b8196066c065800b234a4bda005c00b082a19fc342865d07ea032c2f881ad035e066c279806f0afe0d142518daf23020dfa1a2c0cb035e37ac0cd81ad082a1a2c3428489068a0c0e7248ded1d0a4554736428d86b63faa037c00b019606bc037828d09460c0c32e86850cfe36bc279819b035a10541bf4303860610f21bfc56115de3b3a181c4030876497c87c9362851b1a1406581af0492066c34581ad07b2093c33e800b0cba3c641bf8e691d2d002e06584f3033606bc0d685cd0ada15e433f868b0d0a132432e83f50be2002c14680450942128c03c90ed01ca36bc1818aef1bb10c0e25084c90cba0c0c09a8f1f2062022c2f78db08ac32bbc9868e651e1638347b08e9300821e32146c4150d161a141bf83d912163a8c7248ead1bda3a147368905048200f4383828d0e3e3b0c7f391f286ff1a2c3428345a20202d628e89688017032c0d785cd0af2152420a867f09920fd420184250aa60ecc0058045094601e421d843d016a169c78f400b885a032c0d781ad0d161a1471083451c923ab46f68e95001639b21a2c4c907ea010c03c80b5068a032c0d788c4868b010c06581af1bd6066c0d6867f0d161a141fa8489093e15841a28d170c364a846844345891218c486c865d0c5e3dd47cd834506fe220a6d7cdaf0d9138867378e209c9f050c0a48e4e996f32dc27f478d82860a443c651ed883e4d6a8e1c73b0e7a1c9c49f921b023946967c59372a2cf03b48b0c11d26de1ca28aec51d1fc945563fc909126ad44f607692f4a16b100caa4484d82f24572422d0b30879157e426855f10893b66ae289b69da33b641628e64862345a41884daf8cc61a6c0aa8303a4da0c0c0974aef9b5e520457789ce8c4f18ac3134e2d81aa38b2626c5db21690ede1f083b6838b07146264b1782863b42561cac3162d44de2f392f08167033405948b3829622ca881c13b24c1081e11b8206a1db1014a5d50e78bce43b23fac4c523d9090e0a887f4845b090c1164fdf88163f7a6d8c30d1b6141fe2e092428f1b033c3c643b781a20eda7bfc63723853b4606794389aeb175489b47438b6a41fa211cc27088e2faa0c3c5050c9a4502065c68b01961a140cf947681971a1406581a328ed032e0c380cb0d0a108c7918d75031a1d0a6bac42d03664d3c21e935b272123d621e87c108820124889443f8c9a4082211c18701964bda0c3c1870baa23d20c3d241098e032c0c3934f1aea100c211843e9ca3468409a4d7586c2032c7bf41878cfe032c99884c722aa35d40d9865d02020d540c346319da239443188eea9e3f132478f5013844a0c4a7bfc97112d225844b189671eab16ec8294f1f808a04d42508f9a81971a2c0654e91885a1eaa3a1d3b51e11032e06581a30d0a51da13fc3610dbd032e3a1819f1eaa032c3428ecd1bd61d0c32e83f51e3e09fc73895c503be1cf449f8e0b1d224a1c9ab4e7d808239f27aac743085635d41f892d70cba19fc1ad91fc9e3f0d6c7f94e438d4e18d4a5f485f887a128c0e7474390be1d0c6bcc685085a122421e84a30f551d0e3a1885f8d0a032c0d981c51c851d0e57c8685019610540268e631e463c247058e9110be35e42248905005a09040a287429c7319742bc8e2b1c713c669f28e2708e612d2738d13d26b612d20dec25d2181032e06581bd0d0a072cae14e399c4e12d23d5ce0b1cc638e43d58e809cdf39bc72a47ab8f561fe2065c4c9098e1a1406580450376128c0cb80e500f23b346f88415250e15e494d4df19c6239bc73840cb831a065c0c986851be23b340658e391ed2382c9ad9287269537c624484151be139c6785923f1c4137c66f88e711dd34b6c1c387231bed39c670b87231bd9364e0e488d591aa364a728ce732422394a70ecf1f1df1) (ReplayFast.packedGroup 6 0x21f65f48bad0ade327429d85df0c9a21f42ba8c9890fb119c31c83a70b822c0c3fe847f066e1d6c3d346a18f9e30945c0919b06ce20447b990370ade3082123c4b710fa13fc12386a10c6a466c40b88110f4a3dcc52183670c0a40dc23f85750ade2f6c1d38c848d4313fc1238c1b0b921a1467842478a0a091c35090df1046388c46842478a0a12dc12383670ede22e637885211ed23c1c34483871e41091e2ba824690fb12dc3e7885f18362dfc8cd836710223dcc81b856f182d217e2e38505108a2e148a0864d0ade2922422c50508ce0d9cad4876f11a213543d488230b2e0fdc7c683392b36180484447cf8d0a433207fc08f01fe1f3c54848078b8e15d47ae80a7008d1f3e28894910b4e56a45d640ff811e178c28580ff100e11145ef8b6f0c6a466c1b387ce900f142c7f084450b4e56a45bb40ff8196023c342850b0d16171c26484c70bf216a4acd80ff03c6440228ac50b1fc2562cad4864d1491023e34280cb0992131c0478807184e433428a4807811e032c26484c7096e201c28a85751089145628a91370b4233c228ac51512ae3d72422cc1d18722f1c8508c2e900f433460e8c3911fe119c31a919b102e1e9423f83a31eba171c053925f0bf1023e0478aa48f6f0e9c2ba8c9a811f032c04784ff03da132432e84c70cfe1a2c2be85750f6e3d748e2835b014a47f40d980e50396201c6fa408f899212dc0474807885a1922047c575011d1f061968078811f1edc2e38f5d014e17e492f83a3011d1ede4ab8949125e16fc829408f885a1edc6558c8b0c6a023a3dbc6390f6e2aec64947b788ce41b47f047aba33a3f823bcc3cd21cd169e81586a510221efc7b9877882531974263869d08e252bc0b8949b035e39ac2b78807096a04a49394343825a4a0a065c355019619ec36f86ad1d41032e065800b096e0d842d381d506860d144fd43438b4e0754238869d09a252bc0b881af034e3df404881791bd6104473582010f560d0c6238bcf088a2ffa1a1c343175632845f38e010f6e2d6464b86411f350d0e474834306ce1f0431a919b0c0a205c40887a51ee63eb424191e901d6482473f47c197f2111461a434386862ed23d5cca30d8b30dc2228bfa8b4f13fc2cf800d156e3da4a7a840f23360d9c70088110b4e1b1213fc229155d032e13f83550196435400587ab13b6282c4f98a0d135227ec1b386188f574354263800b096e167c00687ab121e314ca7a8b911c023da459c81af034e4a2c19491008f57002c00687ab174632448cd8e0106ce2044362c6c5169d1eae005800d156e1f342d3c5a70c3238048cd8b5910221b161148f7329d5186628287aa8b4f2eac20787aa801b00346298bff29ea2e4462083fd0c0a56a426a400d8d8a00342d383671745169e2d3836708ce18645c1400d8d8a18d43e08ba3183200348cd85e30f9f431446d47c18b4e1f043d58baa8d8b1b1464847cd86ce292a3e0c4670b4e1b143d58c232b52424a3d5c6a10f3f208c46846c58b4e119c61b8619a56a466a2d3c5a70a0a144461145a79946140c61b400d9922003463f440f9756103c5db459f996232846288bb5191e52f41b384672b5223443b784d510461bc42cb858d1f1a1484955833903b22d941508b0d220114562ba857d1eba251cac888e2881f14145d144098a0a27ca1a2c9bd088a272a1a1cb75088a2e0c0ea8ba30a0a437a123cba50a0a553c5d241d5996e3e4207fc575273a3d72047c46708fe1e8c3d287bf102e3f846e08c2e801b142c60c400b801600342a085430be2131c852400d86c20032023c1d5084d00360058047011e4e84047800d008e091c7c5800b01ba10142f89315053602ec13c835b003a103c71c93e101fd091e0068f8b011e17c4005804701ba101498a829b017609e41ad85790042103c7f993e501ff19f40d9408f801a03fc9aa85f10dbe10b4244843d0946023c0cb819b03261eaa047c00d1f16003407f93550016011c20285f10dbe10f4251842d091209dc1aa8dd50f3e10540478e3b1caa06b47208345060503fe023800d001617c420486df0d8a03fc13c894481ff17c4006804708121b7c331869b0d8a19ec00584050a2a3eec12384410f8209dc8fe84ff068603fc0d94409a1b2102228ac6430dbe1b1434d88f4808f002c2f8804701ba491a211c4032b35011e006843d0946011c422818d03ad011e02381970336064c6bc800c808f003442f81a70346002c006885f01c6067c21e804922fe092c6ef84a307da05740238e13046a1fc40ec8363085a0a3c2f884890b3e4d6c74886df0d72108c229845108aa169c28a8e088b4f1f343e7872b08c21c2430c87f9028a39d2211c38d0eee1bbc65c8a5e88130d541bd440582ba41ea047c00b0be2454483d8279227209dc1ad83550cba16c42d4840508564f94320808f23fa391a006c00d07b325a4225896080bf169c211844b178d003657c800b0be2003406e80bf053609e42bc802108124f94acd400d801617c4342800d00be3c6a0eac40528390036005887d051e0034859946b03aa5714718812d06b6309c5968ad90bb64c7a006c87d001a09dc005400d8856490482c8dd52b8a10542448203025a19ac0e78f19032615b43458fed07b200341a281de90fb1a1443e488382863f9243ec1a70336074c0e784a31c62073c0968203015229a23cfccb71f22)) (q (ReplayFast.packedGroup 6 0x56e477844238d3a103498b8422938f0bac858420f841e07fa15ac2b51fad269e24583e30981155e14e8fd68777173c2ab4077877a0eec03b8fb4928f008c08b466d8cf219b431746bba32e1aea362c05f0d89251615c865f11c924d631b863515c924ce32f8d5a9217190c9494909a32e1afa482c0a501c923762ed9020900f176ca6684dc8fcb18fc8d047b7854251722cfc5db0fc9053e72f814f11b9109e02f8ca2829f167c8a98905100e167c0b89471285e053c5cb8baf175a2dc45c0901910461bbc3f58b8c829f24142cf8171036e02940da942f28e2201c79c8eb31d16053c73c8427121231a45f58c4b09223cd489287b71e61242670080d51b8d109e6338be91892124479a91251e6215d42134905900e269c403837b28e63caa0a7c14f1eb91f0619787c091d3241428e88e8920b3b1c28c8eca91eb3fcca3a48ef84ba00a2474c51f1ec5238e34e905a91bb1b7c7a048a1a2a24422447d02b1f0d217e25c8e32908743a43e3876e8b3f167c403cf390a3e3aca318c0c92106479230cc57b100d167e55291a71e7d14565c2844516ed108e2e4903e881f16842d485f886573a7c7738ea884ff2cb42888b4a838b1414233928483070f841f28f50811f242449983a7119d00360478537001903fe20d83b6813f000401880351a0600f404f408f801a16b43c6808e813f04fc07690f2811f1a1432e800d0c5256dc00084c9098e027c047930b271a336c665934d1b9d023e006888f011d027e263800d25ae0caa047c355001a023c2d6878c811f131c00685410a86217c85284c7001a4b5c2d286290cba002c25b808f20b21a24adb9523013e060c0d1819f0389027e0198630811f150c04f86df155e167c32685df1bae53d4aac840e801b03fc006808f0992131c005827f154103fe28a8359001a03fc421861881ff003453b8515001a108c1a980ff2b82186449c893d1252228444a887d8ca20da414f8f92908b41e49c1451586c2023c211800d272615bc28a8939127a216c49a881f8c9a2eea30cc423011e145626484c702f1108e005800d154103fe2f29462801b0d5400680ff0da64a7a07fc36110be0034005868501fd1016536844514b903fe86c9469293a03fc40f400d86c200320eac12d06ed0036006808f0992131c13f81d5080a05e442d89070c0a2442202c4c70992023c006827f03aa05e442d856f06ce10143028872880b24b446b851511ba528447e42978746108a13fc09102f1075626384c9011e00344468179852e0a6403c400d86c2002c36f800d13b6023c36f800d080a002c1bd8a0b02f2466c4d487cd10223dcc7d681d523d105e60058a0c801b023c005800d18a631445c8860518820d9ca5781a702f209fa006c08f001a05e4005887d0f9a3d340d3827e82f30244238827106ee09a4a5781710f1a05e40d68ff9057610449e3802884ff3d3c0eac51d1d7d003600581d51922323c5d1919b0c6a522c4088b4f1ee600341b3903704fd075600581d5108a21f43e6861890fb002c55b484599622ed4a5e83671e9d0756005808f096e0d8c0ea8619156d07561b18cb1176a235c5fc82791089023e047887d03aa002c55048c593e6140c4e541d586c2023c0ea887d8bca1b4c9eb41d583aa217e005896e83ab023c00581d5103f4e4c53e41d583aa023c0b8868529490756047800b03aa1a1486c41d5a72603fa094c373068503fe55a919b10221efc065ca971fc229b2047c0cb01fe438409480ff011e207c4ea927d03aa270c22289b0903f04a404789d501fe207c047812913be26844ee89c306ce142c82588231b720d6c4bc481faa960752094c0ff0196438409446a186ce2572094c129011e25a2213c3a7193104a607f812903aa109c04783550d42466c4088f731f5a207cabf899f088a267240fc50b12c11a864df84451399109e04780ff0252270422281d5139d04a607f80cb0b8e101c279927b032e109a07fc08f019603fc350812906b2274c4ea850513ba169c4e1856f0f9e276446289b0825303fc1ac808f12ce032c04780ff0d4204a423384b713fa207c4e3863523361f3c40b89b70f4a11fc1d3857513f104a6282885f12c215bc3e781292a66437c32689ba8253281c09489be90bf169c4b846a193be0d6447140ff811e23a407f836113aa274c4d0860513b903fe47480cb011e0d8407f89ed0d2612dc40f86a110f9207e2d389fc81ff03fc4fa89a5233615bc1b38811103e27c207fc0ff10be141423388ef0c0a437c4ce48ef9356334c4df485f896e1f3c42f48e9811e277c1b088e88d6b13f435a48e9811e032c471c8e313fe27dc50789cf0aea1f3c50190a11381238e4ff89f71fc21f1c40d919b141d236e3538f9d0d4922e631b8ae090c3194492c408f86aa023a21fc6930c9a445c83342478c7a43fa094c5df087d023e1b080cb011e04a45408a77048e22e446d8a750c0b18141b3850511a256a441184d50dde218246dcb8b16f614142b787cf14922db4462d00d20cd22e625b8b93188630041b385050f9e1dbc27f88b8848f142c2f18a7f0b4e2e2c1b38837209617ec30394d51045023e0658129011d03fe2b78514811f42f406584b7011e03fc12386a110fa2f5c6408b9f0b8618d42b78367207631f243ec46710fa18d48cd881710221e947b9847f0aea23141b390370ade3252462d29d16e1) (q (ReplayFast.packedGroup 6 0x1a1478d808f1a0d00ce01986150c3a027c34680f396be17dc91d409f806600243f880e302b63d7491d40338012067c04f80330c5635f4171409fa5d616bc2ce828703460022019cd790012150c2a384eb0d0e0fbc4a7803305860b548ca82d325a60442019c0090b5e167471a86a8801300243428032811f16942a0859d0a86023a019cd9f00121a1401940879fe64c3c99988088067374c0d68032801b1314006403380660024342809f0336021a04fc5a50a8216742a18b69011f093c2fc95ca810f00cc0048685010e150c2a2808f001a551c07980011a6235146778d151afe08fc37e8fe6811f021c004868507ea133498581af000234c46eb8cdd199e0f9420d8f82810f00cc00486851b7900ce34580098066365c0048195013d00ce0048193013d002600492ef011e00cc3158fd725d6027c0cc8d368067002404f819b25dd002604f808f001218ac0438fd725d634f444a803312f9021e04f8009033600041d18d792646021a04fc09f1b2e023c0a0809f25de33cc13b85348283023caea85af0b3a35f4143809f25de06a466940f3997a341204fc08f01e6027c0a081ab0c2a187434685f71ace094c4c38113260a368a0a0c09f011e5752079c09f011e575430a861d011e1a342fb828f0c563f5c9758d3d001214dc55e85410a862bec57e8ae115fe2c0431c8d48813f185430e808f0d1a1ab40048001074616b4314862b0b3a136c33e408f813e4c0c0ab800900020e8c2a085430a8e15140a080f328220b0c19392d3076e4c8c9778191011e00a403d8d431996355c20d870a8283027c0ba83b725de06dc16a8ff3028214d60008d2b1a2253a466543b782ea0edc67b809e876f06b404f41758d0e027c0d58dd2813f002400083a31af2027c99192ef02ea021e68f80010a82023c04380e70fc2370a0baccd3013f34b404f800900020e8c2d685410b3a151c2a28199084a023c0ba8232813f34b43438bd112e900d60008541119a240c1d3891e801f073c41d40098a2e18743158615013e002434686dd1c3230cc6b380350a6a003c70d941105be319400083a31a3a330466b83b71b1914d601a86150c3a002434686dd013e145c3158fd725d634dc6b3808701ce33aa01ac6150c3a002434686dd1ace027c2d7862b0b3a00d416f824f1a9635dc1444035813e4bac69b800925d632bc2d7809f0c2a187434686dd1c3233cc6bc85170b3a150c2a381ab1fe6045c01a80e72baa2d7c55f83ef1a0a33f429a8ced1b1a077c39d872719ea475c11b8d408013027c004930319ce34da67bd3031a6d33d66a991d71aa933b667a823719ed339e00481ab0a5914d668c82371a35002604f85170a6a35e40008d911982002467347e18fc233b2657c09f0a2e25d229ac6870a6a06646574ceb800236443f08ce6995f145c3438001195e372a4bac0011b22339c97e8d0c813f25d40c989751a6a33ac0d6835b1fe6027a0a0cd01028133f6000803126ce34aa679ccf319fa349a4bacd6b1a061b74619924712ea35f61ad92ea9ad7145c6b54d7987ca00026b5c197035e334a69ac6871a05347e0008dc319da00246654d038a6a06b429a851717a306bc18ac0011b960f9c0008dcb19de0024667411180020e8c6e58bd11ad633bc0a380d71a6a044204fc0350002150c2a28dc31a22350c6be8d0307ce08fc18a80ed0e5a027c8eb848926c236ea679c14d0296347a0a0cd27028233ca6bbcc33053534d611e82391a69099e108826722f135ce1b395769ac7388c53049fb8a3e3d2a1a2c34513f5356e8e391029ab3007c00a801d04c245e2115c249045527ee97b89fa9a5f002c00847a18cd60c4a3afc36b0ebd168e2d187a09a2f147c7574c359d62146461a4d099d7a146475c4cf1895a012486b4cdb88664792669c00119da344497e8dc2996f10bc2198e2e992f19ac64b4c8f87d2116c8438c8e99631324263807899470da43289097255132862b89350992f04b48ec9004989704b4a3a46c58a6e312a0c0c3670301109e3628426992b140c75a4c8f87d2130263ec3712091312e12f85d31ba238f42db4c4982a249ba623d0d32675310e1bb8f4e98831cb408d4c379f1a1b4261ac51f1d6930be7258daa879f198444985ed0d3610342db826104ba202c1e78fae984f11b42808f78830b0db40c2480788da201a612d5930a1e14445324c23842a31125b1c6530cae2d8a610c3691459307632b8d8491bb193c28788dc97ff176c5ff4c1986d22c3a5c6c64f06ce2e34a724b778a222dda5c6cb8d104510fe29d843e982f0d9c6fd4b7787fa2dda5ffc64f0a1e43ea5fccc1521352fa605b917a97bf422c2604bc7843a20225bbd5a92b422dda5ddc64d106d2e3e31a8633171d2ed62ea826f08492eae4128823291a40ca0c2c185258e446a5cfcf3d1cf6123c7a14b8d88ca2e0245cc63511712e0631e87b696ff195c153880096f70d5c1a54b7786ce3ddc826431186223ad20bfc6290c3a05fa5b8cb731e8510a6203842882ff18ac0bf84da86233c441c38eee861b0c34188424782764884123943496cb32e48cd89da96b300041d18d2e965b25741b2895a868b376c1a249ff965a49444ff4b2da4a23b22586c56f27312c0e30f862d20252b6632f890a95773c5474e8eb9070e3bca340c6b70dbd19d634086750c5d27fe28c8ece93ab3abc74d8ea4939f) (ReplayFast.packedGroup 6 0x193c8044439966e4f6441186ef277e1692140cc230a6507c615d84f90fda27a40f88ab705022f3c5ba8635290e0d9c5e986a50b4e04b44088bc3095a3dcc1e8903717e50a062e18a7d0c6a0a048168ff702c2508c1b1903b14da2b845574281a90e2a2a0f8c9e90fda0aec27c89af03e2294ca4395c714aa04b42568a3b05020f4452842818bb62eec52d41f189e20aec27d90bd0fda27a44d795c709f2281c7fb81610c6a14d4401812d0cd6508c31684ad039e0d8c311853303e229ac343934883e304b425684730cd60f448fb83cb087202e4194828103e22c0c2bf45358fd6204440b8ff70bb6330c28b8a0b10d60d9c0778a890ada14d2505c5db19862902503c5db1986571c539812d095a28fc41b864d14c60f4453d49e98fda264eae082ba8fdb13c427d82bb09f214cc4c989e90fda574a4f4c4fb09f213c415d8533132626bc1a089e88b1318d466643418c6a45144088fad1ee61efca4384672b8e06041bb93a32016181c511834102c207440e985891456289c2b8857302462fa24f4c181145216ec8e992be93671bbc35349af8eca14ca4c9c9932ba629f44d5d4870c6a353c4d58b27168a170c817903b165e2d843cc85eb07a2447a4d5cd4f0ca23e4c14e879893271d944c98635228a20447b985db217a4aa451285db0c6a45144088f732552205ca4384672b8e16ec0b783fb15f6261c15e8798932728a44bed3d910461bbc65c47ed946a17e67008a4a8b972ce47008b908b2b2c6c7008b6c85770aec2afc6d50a6513ae1a98fd88777143482a42bb857613c44b342818cbe19042bb82811fbe0eec0f843b18bf618d441b8b8a857713c427d84f909d6264c15d89bf13ba119c1fd8a0b1356176c2de911d13d219741b388a912fa0ec45708a070b9619343f6882320522e049f689830b2a0abc193835b0c7243f450043b186ce0fec88e89e908ce17e44cc8827104a208c32882a70f2a1e948148f8d17020d044c1816106b605fc1d88a0085772b8ca4382bb15aa26f44ce89b30bb6571c4d78ae113761934aac42bb95c6521c31a90bd0a2e170c81782bb1352272c4f38e0106ce265c81d8ae114090aee3f588111ee640bc57e82bb0abe2b844b0455fa90e259215dc7eb103241dc40888171fee521c2af80ef12d907c60148cf101e20aea077c5db0f4a472c2e183fb0c6a119c29d864d0dea2004aac808303e203bc0b395190e6a0e94845847f090a0fa40a384c095fb4f644ad4ae3936240bc57189a113b6270c2ed81ef106e27443268ae113b1264e27d897109d613c427d90bd09f2258c4af896f0fd6204440b8ff702c2170c1fd863508ce2bec9d687eb10223dcc40c870f27b226542b68fb713252bee7b9853b0c9a40dc37a880106c6095ca184ae18bd644fc95683d1277211d481e44eb89d614ca454cae111512b8e4c68e0113412b564de89b115aa26241b5899c95c31f1c414956695bf18dc4bc4ad9aac245ba56ac6352746262255fc5db2a5d2af6236920493cb08146f94987944e28aca4a8a3292fb14444e6400180023562133c00104cd25d60008c48879f00041e7494f80022ed2211c001084519d6000867485a30004168491f80022b62336c0010cd909ee000827a91c70004471490b8002242a480c00125911f9600087e4919b0004728489b80024d1244ac00124dd09be000826e84db0004136487f800246e243cc0011c0d2136000924c907700048fe466f800219ba417c00110f119c60008670901b0004a71480b80024892322c0010c8904d60008134900f000440647f180024042046c00101191f8600093948e1700047e541018002040221bc001086d1bf6000936485b3000416c46ad80024db2354c00125c119f6000926c8c270004309462f80024682315c00124e903d600080f48c5300047e7462780023f4a2dbc0010b6d1876000862e8c2b177caac460b8a223eac6d545cb9356172c50345f9a55226622e2d0370aba0d8c5e345af8bb6082a1c9c393078d16b62d288111ee654ec4f045a5a28a48e431a8ade88230084013841110151676862860a8b17178c9544589830240dc51945479c0255e22a2c5db2afa32e22a1c367134915067c78b7c8a6f193c4f245358c6a170cac8912b0c9e2a1a275c21513bd136e8cb9008876f143c40343158c5a213216ac0c7105d0b4e263947a850b172431342338c9e2d8a0f7d00d23161fba0d1c03b252905fe31c907e82eb197c983415781ee49c20a0c14b0b89047e34f890081e7162c2c4409f8c723812047c3ef1c5100d62869106806718e443f4009805e07ba000c001011e00cc032809f00110006079800107464c8c019808f009201142628c05006903ce004808f00661494032809f8c3a18a4adb8ed6811f023c0198049008a002408f81a516b2226c01a408f80020e8c9918033008a012408f8cc5006900ce04780331b2d023e0198009013e18ac0d081a516b2023c0a080090a4a00cc2ce86150d123f04358817f09fd027e019861d0c2a027c34680f30b3a00242d7862b02ae3f5c975828482af16bc2ce92c282833f5c4c3411195c62b541d38b06813f00cc6cb800902b618540888527034a2d6404f907b02fe08ca088c00902b600cc2ce86150d62027c088907b034a05fc5ac84fe8223002428b81a1034a0c5204fc033011f167400485af034a0a22019c0330012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0636a917c86531b3c8da430d82e24fc216fd0dd09a90b06280846d208612e48e4848285670acc16f428982f2172412f8355277a0a2412792e2855305841db428da15e4d541eb422d83021f9a0f7c26111dd03be8e48e6481074d0c79b4037851a05fc2918037010613e427895c128d2133426584c5096e07bc0778a810c6a4b148a288170f4a11fc54d8a61074e2a3c31a914510221efca268ff702c2205c40c8a4f14e22ab4116836303a602dc985832911a908b6301822d0bb23cb2116c5bb0eb60cdca3340ef8a2e176c3f6822d0c6a521c233914514aa205c4088ff70f4a11fc1d394870d2221ac54380ef0ada2a22116ca53198629ca0f7d469156e2a5c545948714f9020e01b82e9051a05fc26684c50a46145c04182b706aa3adc06a910d032a46c472d8e7b1c822532041c4f9006e0a340bf84cd098a148c1168083035607bc9f08025281e00747f9865f06f60c34356870512bd020e28b8523098a1334278822d010607be008896e810725bc4b981ef01063d0a0f7c19b035e020c2d68ecf1cca3a4c70681ef1105020e4e8808312c908b615481ad27a24644941928904590aa61ad91ac845b0c9c15786430cbe18bc44d837b062608b48754083a90e259a01bc28d02fe131425b82c1006e0044278834109f20d24540828d02fe12dc26282c1006e0044278834109f20d24547828d02fe131401b8011096e133416084f1068213e41a492c50c6a0df451c86910cae451440b88110f4a1ebc3df82a908fe120c24e944d0b2a05bc19981cf14c218d48a28811112216ec34883fb1fee0e94075951901061bd4538843915650df60088a9a869325f42ed816f0b761a444828635228a205c40887a51ee614d4a658467163a11fc1fd83a715f62d042b68b42868313c4146817f098a00dc00882c1096e1a441a084f9069227dc4e089eb13be3fdc8a687eb08ce18d40b08a03102e45bc4c291c10ada28221a4c58906910d0627c899b0bb60df44824037851a29f4160828d02fe13c41a084c5006e13e41d88c5b135631da1d8c28d02fe13c41608341006e0ec455b4595a8aa0afc3cc4439816e32821d8d48707610d062628523096e265c1a08889227620ea1a0c9db13e6168c50642c1851a05fc2628523096e13e427882c1111245f489d801106c60d046388595087218d453e459597322e8c5c18035149110e61a08c71054e2a5c61d881486832ce45a28b27169e2cbc31a95108583172c27884f9051a05fc26285f90682165454084c50b2a10e42dd84b70d2218d496285a511862de45ce88c107f6195c8a28ff7229a205c4088161176621ec3d282a928aa11fc07383a52a3215b404182c08b4b0d9415386350b7632d45ea86a7102a205c32a87a518e611fc2b68d468b2b176c2c485a50b2a330c7008b88868328e426285db120a18d48a288111ee624cc1a08b3c9267193ca4392af2015241658d8b3719862cd22fcc4c5120a17e45db8c53196a31da2fcc5f9120b2d9c59c8b45164e2d3c31a8cc68b9713c4146817f098a148c25b85cb111244ec0088997107731c44f989e7139600d450245cb851a05fc26284f109f2172c41d89df0c6a4b144cd89ad0dce27aa41dc3490c6a0df444c93a28b9728342e589f30b47521c4f3437d9322521c4c7434993a226c40f789d2861f170c2df8bee851b15bc31184cb099a05e436e8623099a0df41a4857d1eba1a2c2ba85a30cbe1724052890529720a1c1ad828d244e0c3a1a4c37d0c46133426286dd09e20d22339c5e725d118be32f864311364a0a1a4c65f03da19fc345889b0ce60adc317831306922c32339c65f03da19fc44d868b0afa4e4c1bd893286fb188c26684cb02f2281c31184cd0996131436e81ed0b4615f433f8673112a0df40b795a5039e20ec6e4835503610df631186dd0d164e4c1be88d4806b0f0401a4a078c46133426581790c464e4c36e868b06ee23524f4d17325623f5a4d7d03d2b0e00a24c9c36718311f9e51c8365149d08be013822e8c4705fc15dc6dd0a650a161b4899083e30a143cc417f8abe07c40bf84f109f62a62140c1611f4505fe27d81f1156a07c427d84f914be13ec15d81f10c4605fc1408a7f11ba293484e88a90a222a34401862d14de237454692a707a21f9c3268ab08fcf237454692a7079604b432f84672016208c8148b8127da05840e780b9016e3ea41948a1f29e60b7e10882de850307c427d828082ff13ec0f884f914be13ec0f88623050229fc60a817f11521444537417f89f607c431184f905760a0453f87e70cba30541bb8a4d08ce28dc32893d9104e209441187950f4a40a45c093ed143e53cc0b081d302fe02e45558fa9004e50123f3cc1517fe2a32311c1f109e213ec54c81f109f62ad415d95c109f613e40f88a5f09f60aec0f8828114fe188c27d84f1217a05bc2338a3727b2209432882c9143e18f48e08d85156215b4555462391ba2a32140c7e70a6507c627881f105022a5a1d8c4f1152d0a060f884f1057613e414083b115361fb409684ad14ae290c311864d152a0f442238a668fdb290c311864f1505188e2ed88368763264c140c1f1057613c414084390bb60ec48a288111ee6188cad58a2c8c474f6458845a5966e38045c54439974e31145a98c2306ca0cfca938c5e850313c40b78281087218d461093a3145914d62ed8c211506) (ReplayFast.packedGroup 6 0x387c1f093710fba39ca2d6c14907c216b2402c1d9100920ee78481d90c4e201618c81af217d1f9e78487e71e0206643ad8df31e1639cc24a87ff0396387c21a93470e261cac8ee81951ca51ffe0ec87ed8c4e0c6446a47e78c4e0c6426c8d928fbb073446a475b89b23a8a3a0c1911d0d189e12a8eea8c47123c785459d8b3a3a1a26ccef1034e3c2224bc4a105b1022678480890133189c75140898a2e125c1a386231d0e06646f980cf03be1cf449f84d9092e188c74381d9013239cc04491df2a4e46c2311c497068e145c97d8df3035e3bc224bc0991ce6145c24b81c71d0e188c72981430e8206bc97d8df28e83026473984970d6307344e74623813239cc24b81cd0c2306b44e744979c3e125c0d58df31e1610cc16a44979c3e125c74380c90a2e394c0a181df0e763f248f284331e15125e04c8e73033607244e74039828600e2249c19503562794743409989263c240d58df309261ac475180d5027a3c2428b81df0e7a24fc308932701323bfc20a935b1e023c2c6d684968c233c2403f8497832a3a1a249c6b11d460354784813d0a2e35b46b48e5301d2124c6f981df19d21cec39e8727127e1c7497a93190216119432b829f0c7a1bfc3d1935d1c3e010c31184b7263611fa249ce5301d21ac475180d50a2e35b46b4875b1e0a3c2c3ee812125b21cec9508dad1b8e33a47e48493092e3c0414f863d07da1bfc3d1847f0e8208d418e8eeb02be372430847dd8e0a3c223adc6b12a351c160cc8e868d63167474380ed1e1214947858f05091e21c4394893f0d0206946f9468181a24c42313c1a71de1184666d8e1e8b3f4d6c77f459d831e3c2226cd35d1c3d10ae6b2873a868f35bc0a58149027a050c7828eeb1ce6394c178d17301e24f4418082f90c22128430e42bf83323c22121d0bf10ea273a0fbc2551f8904be15f801f04be0d5492e816f02e6175434086270156417c3f886ad08560d1c82881f7048606e427e83f706c605843ee8213025e2bbc3f382f112f6274c4fb89c513ea27bc31e85e30b390bc626c87c710361dbc507919b13bd04be951812f208a4544369905883ef0d5415f825f24ba05bc2ea86ad08561f741099051015607dc0dc804700ea41ea0fbc59f0baa0d5415f925d02de007c82893a104be1f740f9905f0d021fc40b986270d5a10ac1fb8161042607dc27e818f0e0a02ac1aa87e70d624a8c17889c3192a274a358c35504be1f74828824b0d611c162ea8355057e49740b7801f20a2063c12f81730d02189c27e905f0d5a0fdc0b087dd04261f9c38287ec8b3f0d5482f82bf0d02007c12f925d02de05cc2ea86270d5a10ac1fb81610fba084c05581d9037213f42cf875b0fce1fb634589fe8fcf29dc4fe89ed13f216fc1c7475ba0a202ac0ec8355037213f4382c70525464e4c4504705a0a217dc36f459f83b202ac1aa82bf24ba05bc82893a104be1a0482f87f10d5a10ac0dc84fd068e0d8c0b087dd03e6084c0fb824b12d2167c358c1750f31167e951828f05e227744c68979113e275a178c59f133227344c189f514020c6c14f85030a7239dc76e82f1185d167e9c986b10e0a167c4cb4705863624c2358c97b13023d544bb442b86aa497412f87dd042602ac0ca842a8d5b0afc12f83550fba084c05584f90d5a4fdc215cfd108551ab624f81e906aa097c3ee918920a11a061aa82bf04be1f7401380ab2446497a15fc68102e70afc0b9910c8d0302ac1aa825f23fe1f74828824b0baa15d43a191510536045c07192cb03620ecc96e45f9898a4fba2e5c57d0b4215ec6cd952c8b43131422e449f815615d427c95048207040c707847d1c65060e250849f08e611d42388625098e1324985800d098a1224216843b0b4216d420186b11eea13fc7848f5f1eae3a0473e818301ae4de4018878b0f2624fc2e5823500ba04ec09f8e631e460cb49f045cb8992131c6e4931b1c15015602a81de8b5b01f401d80cf0056068c9b345a59e86147475b45a38bda56b4aa2459f8b7626444c5898d0a0652da2cac4c500211626311852e8a6b41a444d44dd8c4614b225fc433162d12766ad87f888bb011485d44398d9e3e7a1ebd10d1f023e121dbc6812a0d0ec68d691950af649fa1bec4fd229d0cde19b84dc86bf36ac82a87c90b0e41e483741d583a607540e7435988e213b47be434986be0d643cd83b106be0d248c68b2086930ec452a864f06fa0d248058823205220942ed835f04be20141db93c124664efc27d816117ae2f2c4f1918e876f0d64327869307ae11941db8d850ffe10e42c88cdf09f644745eb44398f362f8a1ebc64f0d262f2c5e48acf09f611b46c28cdf17990ede3cd8ad08763174c1d8835f06fa0d241ac895f0bb6295488e83f70c52167c0b085ab2b4a0d3414e8a5308da1424327900b175628521d8c35f27e6295a1bec35f06b20d2452a84bf066623647b78bdd1f7e2f9c327850f0d7e208c81488250f5e11b426b954309aa2f3c2008f9720863ecc0ee80ed07c2059c22e878f0e6d0d7e51d83b106fa0d7c25f8a5c876329541a48a3b06fa48cca5384fb0c9e402c4118f8d205220943d78a5910ba294c52b850920863ecc7cb88df02c61f7c09e85970b0a378c1488d251ff631021bec37d14290e96300833886fb0d2452a8dfb14a50d2635c83691ac60d644af9041144904de09b80fb13d1)) (q (ReplayFast.packedGroup 6 0x290c31b829f063648e42338817212a4704524903507a21a1410e84ad02320bca221cfa5088610ac32c83db0bda1a1451f86350926114c51d901b1a92216c52483d11942048c256449390b60a3c249849788a628ea249c35b29fe413c10882611f51110e21583db002228fc52085bb0d56205c3d286352ad60e8c2f6869b08860a3c8ac8a4721ee28ec201894f29fd110e40b87a523a2041423284b91126288c32b85ed08a628ec80d9199148614047bc8f03053a371414d442b87b6222452243db8bda12ca1d7cf712169030e7f78a4d233205c453780c31f162a32061c697075e3fbc4428a7f14de297c20884b9112628dc15386570ffa2aac2b68ab10a7650140618a1f07b6224c53743db949a29bc150869d081a17b4623836307b61dac51b8a7f0cae44d21edc2a10da228dc53f8a5f04ae195c25c87fd059e2aaa1d7c46308ca480460040c389e2030a1a3c63d28bd0c7e27484e70b5256b2061c6d52276168c9e294ab07b61b1c2d484e509d2187c36480c30bca0c7c7188b84863f1b5436385a909d20584272861f0d920d8c18f8fad0eea1dac34b85a30186118c89d93c529560f6c1a382a1075e00446288cad0c7a505c63a43af8a5e4e240ec91be868f38c456d431fa20a287a000c5c90d3a0004211430994be114c55a42f98ad2187215fc16f09dd0a060bf852c848f09042fa422f93f63afa0cdc2f9095d065e2b69226823703e48ad40ad8aa638ac168409981e204cc1d78496800f3c2400380988113037c9f1400783363c240cb8e73000e3c1408d8e87032a394c0af822f1be6033c056834701123c2c28e81df07ea10aa0cdcf0903b242fc08d819b1d0d08be784870502373bc42cf811a832f001c78280ad1ade0c2208dc0071e0a02b40448d6f1be6046c0ac82431ce60c7c14084ce823708bc6f98161000e3c1405683471ca603ac1238e73057e110c1ee92bb26e21c1c39581970235110e0038f0501120a049ea42bf9dd6394c1238e73045e250c38382bf0e5606fa123c161000e3c140ec808902aa091c18fc00707ea3c12184c1550cee1a0c29a81350942202a117cdf302c2001c78281d9015a02246b783f1045e39cc0aa8243048f133c00681b0845f03b40038f0507e20e8c06a80ad068e022414091bb27aa22dc7758e5322ce091c08d859d05d23b6c15f9357082a4f3c1da856d045d0afe9e48706848f03b403f87290e4e24fc38e87330e764d5c0b481df0a02091a140c0ed015a0d1c2449160848705649e8917301e23fcc7ee84a11215065e18f868b1dd5064e93591e4800f02b400384891e16123c73993d109163c0428d84b703b2064c6f982811d0e47ac3658f0883273c2c28d80ad068e001c244848b1e0203540ef873d0e3a123c73993d11ca612dc15f8e87266a547c8f68f08800f3c2c28d80071e020f8c06a8140800f3c2c28d80ad1e120d1c0ec8055032639cc0038e870336090a003c0d5096e065c1408df31ca603ac0a08ce900b6547c003935a8503394c07580ad068e033c7f28ce9082a4d6ca8f4197835a3bc20c9c4930501015639787270f7a1cec02a84c0815b02b478283e909b23a8c28f81931be6033c1848e731e16123c0a04193832e02b478284d91d460c24739813d08861c9c39d819288870c2473984d91d461fe489e87411ca5065e1848e73015a188c782419381aa4d7a056c4d91d4648f426c8ea3061239cc09e80d50326394c3ad83091ce6064c72984d91d4603540568e1f032e072c77c83831dd6057c785813d0112125478081df07da10aa0cbcf0b061239cc0c98e5309b23a8c06a80891d0e4b646e38dad25423c0424483ed27aa0c6c77541939e1602b470f84d91d46065c74381cb0325065e0ac84d91d460c24739813d0112065c6f982051fca122420d88b71dfd065e1848e73015a387c26c8ea3032e03646e491b707e23c0477f849526fe110c89e4309815a387c26c81cd0612394c78486111d4516b624581408613136475180d506121364751814306063c2a184c4d91d46050c08280ad1c3e3c2c0e38e870e7a1cfc38e908b266a0c24782951f0a363c244d38f0126b6105420f8fe51be50c260568e1f038e1364751893f01120554184800d099e0fc495d859f835e3c22184c4d91d4602b43588e1e815b136475180ad1d0e0c240e48e73027a3c2c78481990fba37ca0c9c193139d0c260568e8709b23a8c42889ce85031fe472940ad89b202b4140859f09b23a8c6b780f10b5a052c0a48f051dd60c2424b91cc8b5b020426c8ea31c5a3c2a2cfc4d91d46394c01c8f0a8663057c19884ce815b0584056428189b20a022cec2ed037f04f48f341978b3a1fb42d68e530c4e065c782814d0b3e3a1c0df81c903963a8c7398f0b1c3e123c28d80c90eb742ac8ee45ad8b3e3a1c0ca8f08893b0b0c24e41978b3e3a1c31385ad1be6062c0cb8319217d16b62d686270eb6128c739859d027e1f9a2cec59f0b391f9e785859f1d0e3a8c3ff81cb1c3e1f7603e8e2c8eb702248dd459f8b3e02248dd800d1de1167e2cf84150c4e08d4782814d09b23a8c3ad8df3000e3c223adc4d91d463f9428d8f0a800f105420f81ab1dfe547c72980d51df6001a2cfc5ad0c4e136475181490eb637cc785851d1fca106c2cf475b8c4e136475188051e1116b63ad87e71d0e3c043138319046a076441d8df30b5a) (ReplayFast.packedGroup 6 0x6400d8091111e521c53b40918a1a24f424480610092010c03284cf10be245a00dc0190536003c00b8015003624f4281891720d6112c4aa894880370a6c0078017002a0b04ae38923120615bc897864d1241006614d800f002e0054024804500324e9c0248043124e40bc52a84f90305006614d800f002e0054136850d07fa010c02294872032208c41c902903ca4b040e74017802a0ff4021804512ae005c2d089250dba212c4a881e50552073a00bc91112ae24e400b8fe12b16249432e87c70ca256dc3b782cf1145005eaa18956801f0a6c00b892d002a01240218911003224e40078182803300644254017802e0a6c00d8a77120e006441c401b802a01240218183120e13cc22288c8802f0a6c00a80610092010c03280170a2e060c007892f0a160b0448c84cf10bd003e00d806509e60ed4048800f0a16141c493400f80ca018428b84cf0092010c0228e33020612e40d08195001d005e14d8015002e24f44948091123a406441186ef0fd6233c8cc84f3109d005e14d80150092010c0228017125e21040f281cf02c205bc45a8187274e24620c3c5130ed10066021804503ca53da00bc049008613c40c140158086012421e8017002a006400d88ff11fa061c478831111da0cf436e88f8867b010c024843d11ce010c024843d067a23ac32786350bb616ecaca944311610cf6a6e88348623010c024843d11fe011418893a711d50c46a4388e6830f010c024843d11fa23fc18888e7008601140c388eb290e1f4c47681d929ee20d20c3c56f012223dc0c388ec862323f447f88fb11ce18d41888c290a0a23ac04888ec8623176c31a955f1852204466488eb1ee6192c328904d2b6e2274167c36307a90a6e14d86cf11190ab649195bb12550a6e36d8043009210f414d88f10db223ec31f8043009210f41be92d085371b6431f829b055a0b06342845c855b010c024806100ca133c71982ad08960aaa156ca77123a23cc327860b12510aae49184b9121d0a6e28585130a222474048892884db085448b424787fa1804306850305bd089e2819092830732dc71b41358cce17ac2b583f5206a09240c194ed02aa01e4114867f08764f4c2d88134830717ac3428617030610f210ec5f1015107769c980a9aa7e02a2061d40b22b102a644980a3146a0774061935506c617b482c8f9901460f6c34d86b9152e08742a48a7d149608540548aa12142297210ec1dd07b6030c051935506c6292c53e8aa9054e18d4233856d102a195455741dd81462ad2061c0a3156a028c1ed8893149629f4545863508ca1b9c51a40a9854e2aa431985bf0ece095c24940a38bda222405180a9043a224c34d80c314f228a453b8dc110223eb48378257092608c2061c5ed2a460d8c44480a9043a224c0618a2f044e077419f8a84818702a410e955f10223eb440b87af0f4a18d42f6952306c6028c44980c3048e28c41368a25214243dc5168f99145509b62ac88930bda10b434d8403096617542498987079e095c51683390da2096630382c0848f557c4088fad112617b434d906f196a095c0ee8493048d077609183d127a5030e054821d2abe20447d688190e1e205c31a85ed01461a5c449869b01860a9c8378cb504ae124c0ee8f99048f114c52a41dd83ba2a9c52d90a11529077631a917108ce2a4cac88a56818728c42a583a3074e110c51240a38152087444985ed0d36077471f83630cb215b4a858227014628a415380c30463114c52940c38b9e100c80d84b30b6e095c1308339076641e450c881d2471028e1478247146615e41188259053a0a8447289131422456410c94070146030a12cd55f102e518451582cf08a62892123d55f10223eb440b86350d2e0a9c65a906f22ca096c12c824715120b3c2298a5a848f058484a865522e20bdc231846708d611a4900886f2765089e44485bb0d2e224c53b8a2f153e557c31a82a7102e448c8b8816108c6119c9008a9083bb087405485ed2a460d8c4448227071a0e242b68893048e07742c7820a848f10347cc953508ee4d84aa441dd829216ec34b8cb9103220443e88fad067a0ce483782ad055628bc4298857146628b40ee85d90dea059412383ff08ae2fb2113c5bb13661dda061d01b076502a625a8517044e2a3421580a90c82542c00885ed085a1a6c0618a990a0229fc2b684b91ec615e427f83af0806406c2bb915705364714343826d062112d64448aa2885722245518227043a1a5c2f6842d0d36030c21582a7151a29fc55586571e7612e431c85390ffa1bfc52f87a3080655ac05585d5074621542db430983ca157a113c88926aa0d8c2f68663043a224c34d950b0612100c80d8123044e0efc1e685d5037a16dc13084b5213217542db825706721db483b8a37156217642ad44b58c8643c430e44b38baa09742db44438baa02aca2742278bda0c24201950b26aa198c34d9445039a06f425a4123a92a40d41e88571044e4adc0918e6086130c24551442b912628da167c40320360b3c2bc826104ba32c47d441bd8baa16dc13081bc876715dc32091590f8208641d9802921e203d4171421d87b629342158517188e0d8c1ed88930bda1a6c3488443043a284c511885b148218dc14f92390cae205c6138a43081a54d423b847908c607bc60e82cf148d124e20185d50b6d08767d288931f321a445098a23147e))) (q (q (ReplayFast.packedGroup 6 0x15446e69580854701dc21c94a714ea43443e3822d0ede2a0210bca7704560e9c10b8c7a84570d245f54217874e0fec109cc9b2a8231820bbc0770ba61a1c1ae411780ee0d8410b8117065a0b7208bc0770ba648c410b83610356094c141407786c2156c1b085d30d6e045c0cb85f109fa0a8c08b819916f60d8c0cb84fb02e602841b0925d0052443415b862d06ae029404a83290bb604bc9f9901d00ee0d249fd856d09b6209c3ca907702ee0e8c229841715f22a44080911d18c6157c1d041778b7a10741fd82a480ef4974014862d0c4217c40bb80771fbe2be20bbc5790ada139c11585ef200e0e6c255411786520a8c097825f02e64fcc0cb85f106c2174c34c86c505160a3c91d91510496045c896807901c606e40d884fb02de05dc31f91a307fa084c014834d0fca23343cc856d0c4216841a485bd08f516863428cf088f7176c87289530d750d360c3839d06990ff61b082a302e6065c2f886990d8a454408b923b04be174c145824b00f2038c0d8816f02c206e427d8201051e0ca409793f31fd6489c10d914b0f32009c1b187e508f616842de85b907fa294c46f8be28b43176c6718de30fee1fcc2fd864d0f0e3dcc2a6904d1f422bbc81a8c8487fb16f42dc8bd886530a8c1fe879906524fec0cb85f10546097c1b085d327760a2c27ec2531ffd0ff6151948907ae058415b8329025e05cc9f981970be20d842e986991f7e1adc3f28821033208047f586c5051e092c10d802708f60ff481a842687fb17841fe84fc8a6b29dc64d900117d513f653a8be10fb2322a1fec9df13824004501434d8c5210f42b685ee86530a8c097834d065229821a6ce1109f62a92151c2a306c20ff41a6855b06c2174c29a879b17d50d361fe82a3032e17c428b8439069a13f453043fd85460d848d186db0ab62a94194c453032d0a8e0cb83610ba60ca431f91a30db6174415185a106ce0ff42f2845314ee119c454851112d20d9c8d38a691436048c31e82a10b462a7a2f2c36714a6119c2ec8a5887fb0d9c1b085d3234618fc2e886db032e176c2cb83fb07fa0d242f286c1206e2ef44db812317c917961b388231f1a1b4450a45d98a0a3db43b745a38c9a183a2d0c361234618fc2e886db032e295c152c45315210a8e1948a43147e0a8c1b091a30c7e174436d819712d2114c4ce42a38b420a941b085d3234618fc2e886db032e176c1518a490246121a152c361234618fc2e886db032e176c1a483fb223a114c5cb42a388ce14ec32690672042209441188ab115e2b14819902905460a948c7953709a916861b091a30db61414522419786c21e6c0cb886715410c06157864327a2226c1808fd689eb2aec28f89d4832f219c0cb43b78cd6242a08fc16f04be047a0cbc3610ab629f455b819709ea13f41db8a5d11ae0d8c1b3908114950ede28b83b7152d08ae27382a8824740d41148123219608ac052828a8b3f145c4248c910a0231da27ac51706990ede27a834d86c2174c1db4197832e27cc194c63f11e5065e0cb89db06c218fc2ad85d1137a28343e688d6832f276c1b085d30d32097c194863f1b6617441a6816103321b14145824b137a4fb43e38829141a141446b906706c62abc8d59143032d0d361b0863f0ba20ca412f89db277e2dec1a68363056e265c2cf8bfb0fae2b4a2cfc8d7141916761b38a3e8b371314184458982e20d622b5c1711ff1159e1a9943a8abf0efc37d455b8d9e468a29ac4fd0d6d0f6e1ed8534826b0f4409a45598cda0fbc33c8567094e431a2a5c50912d10d5e12f83570b362dea291c5270a460a020dec0f5114d003e00781bc8003003c0004281801e0a0229ac00f0d59137600784dc825f003c0974359801e0d62290c00f0b1107be00781ee89df003c4d74289801e0a220bfc00f02fd07c600781f0806f003c01b4411801e104215ac00f056913b600792fe84cf003c13344e7801e32c2211c00f0845139600787c0829f003c0a744d9801e18620bcc00f02f10c5600783148977003c9ee44b5801e4c4a259c00f2719047e007811e88d7003c9164469801e4a3a22ec00f1e35110e0078f5c8857003c2764413801e47121ffc00f08250f6e007918287ab003c8bf43cf801e45a21e0c00f1d750ed600787308593003c16443b3801e451a1d7c00f1ae90e5e007839686fb003c88c433f801e1d0a19ec00f22250b9600782e4863f003c8784311801e4212167c00f21dd0b060079024855b003c83042ab801e436a154c00f1f510a6e00790c084db003c8614187801e407a0c1c00f117d040e00788d28203003c81e4091801e408a014c00f005101e6007807880cb147428f8f4880c3003c2f28d748093040423d40158cae0052022c4bb03b61482021c365144d006e2f687f080333b7c1768f12802f13c418f400f801e542c432400f801e010c0248e30802b48e431b829f184d003e00786d50086012421e8865001e0124022801510ee005c2838019095a21b200cc8770a0e4e4c15680112b7621ca00bc00f002a21dc00b844b00c201240218065125656ec26782ab1c65005e369800e802b00542818876802b012402180150d0a38ca00ac29b001e005c00a8049008a12dc256844b0da6248a00bc0150896005423684890cc254543e187af0da6252c1e086530556126200ac939272629dc59f8936801f0a6c00a800f002e) (ReplayFast.packedGroup 6 0x1de51f811312ba045c525809f148202845228077149e048c2b78a490c9a54cc7cc8a42824701dc527809f148228f40918a3b28da169c5214123814211145224117813e29044ae8117148611c4a3695351476111c51e41178246293408b80a1148a01dc5278505147e05dc55f412381422914091811682ef027c520895d00ee293c1b183430301048e99f8496822f284c08980a1148a01dc5278505013e29042dd902d0c6e28f466486510c9a29241148a22813f01dc52780a1148a14240108a4d0c9e027c52585bb0fde208c37786ab147d027e03b8a4f014229140108a4d12ba027c7c38a4302e2045c2798a3b088a28f40b68422822f25740508a4500ee293c04f8f87148605c4a178a3f147a535c8cd409f8c66027a050c0a10227008452640a192ba01dc0898a41014228f4527901910461bbc51f94870fd6290ca0d8a3a8227028451e895d00ee293c2e58a4b0b765374521851120aa28fa050c95d03ca028452080a38b96131414040a180ee293c4ae81e5006e534c5219487147d027e2ba8a4680ef01dc51e93931496027c36780a312b9027e03b8fa51479024e13d950080ef4e4c51f8077148a292c2ca809f10221efc03b8a450daa10b40498a430cb25134520895d28d644ec29081c305a651e204fca4b013e284c050955f1499028603b86471489027e03b8a45149648e452684f7088e28ea049c95d2726292c0499525014601dc51e4093812625749c98a4b00220c245224093812628f47cc895c812701dc52286d51ff901de9c9844b1495018e112820e806708a4872402180ee4cfc21c809314c2008403b8699032e17c42e9923109f610e448f809306c2045c01981ab005206549df81a1267e0d2414d80a1260a018c2f881d50689024e010807708720d84089809f0066041434c8a8101262ab2089c2192321027e0cb85d300ee48c427d809f08a629da04fc19700ee00842e98361246200cc0d58029032a4efc21c84fb294e1a6404f891f08a631eca4288dd115225a46308511053605b460f409f804201dc019810506c21a64049c3a70c72464448f820108c6438a010c5d306c201dc9188033035600a427d933f032e027c10082190226024c32e802115f1044e03b809f0432174c1b09231006606ac0148105087213eca53933f032e17c40898021084d044e32e8212813f01dc019869906c2174c1ae923103560a0c04f81a1267e13ec0cb85f100520084035808d032a10e49e181d30689027e310861f12024a32014c25d27f9008603b85d3246200cc08981ab022a041408b843909f6529c99f81970be20d8434c809f0052008409185ab054a08ac1098093040205dc1e4857e82ef0a0c14582a2812705dc049428ba4760a0a115c0211fbe0f341de93cf00e20aa47724213851629dc1158c830426326a152c21922b215dc141935b054744b4276428b88a62982109d42d0f4e405a091c0770ba648c40198195277e06ac21c94a7267e065c1b086990516080410c82d10536024c0bb845316522de4153812282ef01dc99f819708a60d22049c033261e174c03b92310342065421c84fb294e4cfc0cb82132786074487240298d32174c03b80330226040491881950356045c1b08029059e05b44038092813f0a940f782aa806710e42e98077246213eca53933f032e0d848d6817709d60b747eb820104320844310809f0066176c1a482a308a629dc1098329237a304c87283670fb605b47b9831f09b60a962f5912085470d2462c8453042500ce04f836100ee05dc7eb829d05ba086410081970ba648c427d8439235a529c99f81230066114c64d4033832e01dc99f85d32462529c21c836109f646b40bb82dd040208647eb829d013e048c27582a5006629d461f850123c20a8a091ca5317aa2ca45f88be1258a195c29c85b90c721a54196409f80ee0d840bb82dd0422065c2f885d3246213ec21c91ad267e027c0918b29067a19545fb9495084d0cf603b933f013e294ca53843902462f84233869506c205dc16e821917e218e40cb85b90a723f5c14e8201065b1bfc3ed90c8824701dc99f809f14a60d840bb8fd7053a0b7410882191f86065c2e9923109f646b4a5385db065a14e431c812316422f5c32893db2551048e03b933f013e294ca5385d3246213ec1b08197235a05dc7e184eb1fae0b7410c8211065a18e414e8201067a2c7c2828467087e2624592812308962c6219ec6390b721a4c32881c516de56ac413870f21910cb6529862117c62c8c5ec86512b162efc19e89b8813f065c03b933f294e174c91884fb06c246b40bb8fc31fae0b7410c8211013e0cb4229862114ee2d5463d86510c1625a460f833d82da0cf41a7432d832e027c2ed807706c205dc16e82110432080427585d3246213ec8d694a708a629dc19491bd06ce1f6c7b99037209a56ac13f949516ad027e21c8a810ba60d8403b933f294e48c427d8439022e46b40bb84eb1fae0b741008219065a2a6c100809f15590cb614e8a77175e320c5ae853519361a5c233942d0f2e058429c86390e0202540d889690caa104c2b88c9e8143008400e80a1059d0ca62ed8ba9162650b441392a880674b1404f80330972317a152c53914ee2ebc5ae8c6918ae46f431c86970cae0a9c9f5421794ea43a461f421394ee08ac10b85bd054a0fecaa68212854b320c63d8b4b0c72)) (q (ReplayFast.packedGroup 6 0x3fe0278d8f07ce015c6a682e90a7e14ec04687850ea2088a013c0571a9a013c6c782e90a7e14ec6b8823b04421d3c3bf80ff19ca009c6c3812387ce0232013cd7100ae353411d82e90a7e14ec110874f0e8e03fc67281011a76467c1f98553271e009c1dc41018a7e14e4162820881ff35c402b8d4d047632cc07e8d871fe602b6465865f015903f6174853f0a76015c6a682210e9a00fc0278d8f009600c41f386ed1b2a06840d58d21019e32fa046c53d0a7211f41d64057860e360c17e8d71027e03f4095812d00ae129c6c5808d019a034407f4057809e363c07e812507d2122402b8249060e360c17e8d7106160c14659853f0a7a14ec29c83b70c3a3fcc2b48ce51a760b1410487450f120f1c6c583831f8a038c69040fd80ae0bf46b8830b060a0ba40258cb30a7e14e407e861d121615a47f98d3b19ca0b1410487470ec20c8a07ec30b060a32cc30b80fd020202346c583ef1bb904061858cb301aa03346908cd5038221fa07fccbf262a3352046c04f1b1e0f8c020805705fa35c40258cb30a7e14e40468d87109a232c69d8ff3005e339437b82c525a902360278d8f07c60104174804b0a7a14e40188ac700ba1d8c3b983ad08fa0c8c67d8ce480af0bf46b8823f1a7603fc07e8cb30482357c4268d8703e6158c30b830b060a013c34685591b1609d44068057030e04042448d0b011a4a5c66a4057901a0f041cf404f809e015c0918d4d05fa35c48cf823f1a763fac0f9856d2731048e02b823b00f71a2c6b8405780f63484174853f0a76048c6a682210e9a015a03dc2e90a7e14ec0918d4d04421d4c3c9853d00f612242518d9926ee362a03dc2e90a7e14ec0918d4d04421d3c01f804f19ca00b429e871b1a1603ac372807b0102499c66a412385fa0c1c6b88d830246348409c871b1a16055429e853b0702357c6ce80e3048a14a48db81eb1b1601bc66a4139824634841838d8305fa35c40278ce5005a012c29e853b091204b42518d8b008204e46c383df078e1e2437680c51b2a14949f1413987e204e409fc3811abd04e6122810282470c1c6c182fd02370e0c6b840ff996608ec11f8d4d1a760c1418582f8811f0fc422e938f049e009c0fa846927564b7a027c04f02360424690404f809e35c40aa8cb3046a090411d823f1abe353469d830506163fcc05683f505a2361c03c912d094203846d28cd5011e32fc28b80ff1b15046e0278d7105d214fc29d80570e9a08846a68307015f0e0c6c1405780961cec6cc805181aa0c0a027c2fb05fa20247f9404b8a7e14ec02b804b1a42050c0a4813d19ca35c467c805105d20bf47f98d4d242a013a028c04b1a4204f467c814319ca05246b8814b1b1e04e465980988097012c028805919f204ec0c48ce480b306ec08d40518096014402c853d1a1602bc6b8814d028a04fc6c78ce519f245cc9878d99038212242518cd51b1602ee21a8192815f042467281470d16363a027c53f0a72013a025c04b1b1e051c091404f85860b5c05d404b815e33e409d8ce500a2013c025853f0a7a06240ce8d0b197e03b403f86e10e064c420e9c07f032f067465f41778312342a05dc2091a7502be174805100ae14fc29d80bb037607046858cd5010205dc6a682210e2e02ba0bbc2fd1ae20514091cce5021306846ca40bb85d2013c02580570a7e14f429d80bb19aa042407380f901e2342c6728081028a1b946b8874f05fa08846a6410985d2016402b8139196614fc29e853b2572498c7ee84890942362c48583c70f221d4411081088177016402b8139196614f429d80db19fe4ae49318fdd091212846c5890b078e1e443a880bb0213353417e8d711fe6051467240bb8a7e14ec11082e90176007484f409b8642076c1c54097a3c60822049c0970136127c04b812f154a152404b809b0212179c20181770ef2186c09193e501261f3a0bbc1770a92025c540809b02121ad48878a210b8e119c268819717722e748c385bf0d4652dc40b8e43102605843d2810503b2083c05581b0832f2ae415086950b7e1a8c40b8a8f068e15bc55941778a92025c04d8109096e048e2f384030b8e1104873861b086e389c42a90632b36069461a41098136025c35a8a810212370455c410994e220443df8fe11549026e04d8097025e01da04dc5491502443c04b81810b7e25cc0cb8ab7154a152488785bf0d4620440cb81d300421b7c40e86f31f5a205c3ac87a50156119c20a853914420a84819810902ee192c0b0816302ca07546fe81230e46026c0828e250e0e06c439581d9038241cc08e8e7a83ab05b401086df015617541078a8f001607541548a3904ba045a107c2972ad50756096800b19b1074e2df8aa520a629c20cbc6a310223eb43df88170f4a02ac0f284f923ea08540cb8105036605840bb940d05422b720cbc467090612dc297418180422ae20bbd41f071d048e2ea84850746513a08bc3650636395a084c32102123dfa04bc0971501041e1aa93bc812f298423381230c7614e434a900f0f8a3edc36687db0fc60fa428c87bf0f524fb480b811700fe041c04b87b90e6e1304246829302cd025e06880968247152456b8ae5221e403c7db80d10fb61f8c3df87a927da405c08b807f286a1c8404bc709012d045e23383a7202e051c23f411383ca14c2050c0a1081231fa050c50512d1027e257862d0f41) (q (ReplayFast.packedGroup 6 0xf1204ac01319f24c64174823f047634ec7f48d4c811b008c06a8d20810b004c67c87f909124c641748725007a012c02e807b1abe02146c18d231a1624ec09082c3063a145c1988d70810b03740098cf9263203a44e382ef1ae23f346a6407b848201ea013c0231a421dcc392801319f2009c67280e908fa4ea2037c191197d009e3be80231a42009c685804f832a3652013c727002633e44598d9880471df40188027009e363c23e802319c9013e3c08707009e036c06f8cd500af4ca465f404f82ba0f943be87890062004c67c80390077362c9bf8d9880731dcc0098cf9007a012c1f691b7046a017406680d719aa4c2c6af40278ee61c940098cf9004e48a467240278efa00c4011c01319f200f429f853d033a062465f8d0b00fe03b437040138026339408480388027009c01c80591a16008c6c380310a7e14f4075804f0382335401d80810dc21b943be87110246363c6ca852500263b5c1f6932f1b15004e0118d870a7a00c4013803900b2342c075804f0382335401d853f01021b843be81231b1e004c3c9853b0912128c2b08d8a809f009c01c80591a1603ac0118d87009614ec8e78489009e1e2c2b08d8b0946363c23e8de90245013e013803900b2342c07580231b0e00c429f853d0efe048c6c784a31b1601046ca86e500fe069465f40399b3200e428e8d20807300e4013806f1a1607246c18d99009e339498780950912015c6c5404f807201bc68581c719aa008c6c3804f1b1e0f9c690804b011a1dfc39e94ac80df008c6c3804f1b1e0f9c690806f19ca11f40468fb9266901be0118d87009e363c1f38039004e012c29d930f0912021466a81cd1b0601bc04ac027261e34846598ff30c861aa4166811a810b009c98784891b32008c6c3804f1b1e0f9c6908031009632cc29f853d0a7200ec0648ff30586190c05d8d8b0952129c35482d1059a34ec6b8823f012d01be2608d8b0f661e241c9404f9b320554013804f0f06342c6908133004a00e40118d87009601bc6c583d307da10b43188cd5039a360c0be828d045901be025853d0a760f7c028842f263a1cea027cd210046361c29d8489094636646c583df07261e2439d804e80af008c6c383df0a760e4c3bd80391a42071c66a84352709013e0258050807334840118d87004e012c29d80391b1e458c25184891b32362c1ef83930f121cec02840398072009c8b98ce50046361c02583e708fa02343bf87730f6a1c9425e93350912411468540398072363c28d8d988073009c6598085213d008e013803922e6013c6af806f239e456c07d80570e920074011802519ca32cc04a8d71096a0904080938f1a75015e01c802700de456c07d801d004600948e780571a1645cc6728cb30e4202546b884b5271e3f9c69d409588ea19d2037c039009e357c6598d21070a0e1c6c18d711b3a19c49be4057804e00e48b98ce5005a013c6af80d7009601648888da7208a34846b88d8f0912147c12083e900ae1eec3dc874b1a4a3fc40808d8b007e34ec6a681f324a500e60278d5f004e00e402c81c900dd00e601c8d9880df025469040399a1601bc6c783e90a3202bc6c5803903823354219939b0dc500e6685806f1b1e14641f4804f1abe035c013804b1a4202cc0e68cd5007210cc0408ce501624c3c389848917bd02ce04a8d5e815f01bc6c7851907d2012c29e921f09161e243d984c080df013c6af8027196605540378d210166342c0578ce5013202f2059c0270a7a03e478b81c71b32043c2448cd51b164ddc38c868e815f01bc690804f1abe02cc04080ae816703ac0378d21005a0fc40aa8027009614fc29e80b319aa3664028873b0dc2010401f8d8b1a9a0f4c68780b7256d02ce01c8d9880df009c29f853d0a7601640e08d0b1b323354037803b0102362c059810f0e22039c07886e5005a339205ec3871ae102be66a81cd012b0e146c140858dfa367202bc04b0981013e02b80bd009e12246908d8f0a3e0fa406a8d8f02823482027c0571a4202f46c7851f01aa009c025853f0a7a4c3c672802d010a335401d804f01ce03e468580810189013e0428cd50076009c9878ce5005a015c69080bd1b1e147c1f480d5009e35c4025925b009632cc230823f047634ec4268d4c810b025465f80571a42013c6b880851aa202ba04ac027261e015c05e809501fa335407f9045036103fe987907481fb3484013930f19ca363c28f8b17085a10c48928d8a818b1b84a1b40bd804e32cc0aa83f104a64c2c1568cd501c232fc05e862b026502f629e8489094636646c592cf0e324dda02bc0e302a20fcc1298078809f009c659853d0a76054c128804f10660fac1f88d8b00ae348402c8d0b105e01bc0e08cd480af094441983dd1b1e147c06a85ad1b31013e07180dd01c2348466a8cbf00fa012c7168d98804f012c0278d8f00ae3534013815301fa361c05e82350472357c15680e301ba03846908cd5197e147c44b40bd81fe339401680fd1b0e009c0a980571a9a00fc0278d8f05d2012c29f853d0a7608843a9874d0ea21e4c095824d07d2495c37c8cbf018a035406683eb1a4233546c581c1017a10b41e2412b85d214fc29d80571a9a08843a787470a72081c69d40ff804e015c6a682e90a7e14ec29c80f11fe647ec1618d3b046e485a07ec02700ae353407f8ce501e203f411b91fb1a75) (ReplayFast.packedGroup 6 0x3cf428d8489003a009c20a814b01aa323a013c027009f122400e80251e7a0f8c0028eb702963d0c28d84c10f661e241e1839126f23ccc3dc878f0083035422d8415280500960028eb71e86009428e8040804b001475b8da10292050c0128f131cb604b417840418912128c0208f368073001475b80391cb6050c29984a31e6e145c244804187c200740028eb71e86014422f873b082a1e249bc93531e660e44a074039800a14cc2518f3707c2010425084a51d6e035429885171b4203c412182d91fe606ac0968f1305a237f40128ed50056013a012c155000a3adc6d0814902863c4c04c8e5a803b009400e80051e8601ec2994025803a10b40028f4300ba14847538025268600e202ec005003a10b47a18da10a6610bc2198f371c4a4d0c1e981cd073a3cbc02e8dbe803b007472d842d000a3adc7a1807900fe01f474681b101d60354217843319d23cdc712912501b251fc8dd91a880fb01f47a181c70866389203fc0050b4901f60028eb7016a3d0a03cc0051d6e3d0c28e801d1e8629dc03c807b894600e203cc42d28fe01e4713856d1fd901e601c8f42809b03541f48140803b03c47a18da11fe6190c00e9195261e197434682d9094e00e200ecff3085a3d0c6d0801d007310bc79b401d89464d0c1e9839d123d00160258005003a00e479e8e5b028e12241f48f430a3213043da893f1e8206943408dfc803b01e4002852b003a38940d287231bf9007600e92b9009a473a03cc01d000a3cf47a1851912d100767a181c11c4a00747a04027a6b63cda00ec433034a0b546fe4005800a004e2928f40800b004c02c8e8d000a128c79b84891e860f8400e81c11c4a0334997929701761c447998391127e3d040d28dfd26d6503a00ec013213e36843154013800a04b404480271d1a37f403f800509463cdc2448f43085e004c79993790e1a4c9a009c0050942128c79b812d1bfa009c746801d1cb625a41f0807f1b42004c02ec6831015004e0158f13002605140d1934f1c490076002812d1b42090a002c1511e861c6c002813102660704712801d1cb622dc799805d269a37f202ec0050e3605440988133038200740ce8e5a803b017474680eb1c4a0204a348f431bfa078c00e90a316e205a4208873726861c547189346803b46ec1ea40058e363a347a1805d003a458c002804d81b633fa002cdfd004a38940029347085a10d404140059bfa38940638004803b1c6c746805d1bfa03c472d81511b420704093804d1c4a031c03c91e50e26007478986830cee25d203ccf43085a10d41e98f36803b00b418c8145003a11841ee84ce803b3c4c11d8241047e004c76f8ef11daa0074799406f81a237f202ec1a51e81004e789823f00263b5202bc17f0a5d004e7898da10476090476f80131de1013e11f9366809706847a0403ba68e389201cce8d004f063c7a0401d81ce15a41d1824b1b42038c22e8f3d07ce009c72d947f003a3c4c0ad81f71e6e00e433e8e7b092212740fd403985fe1592013c5690496368407b921c803b117418c801d004a0e8c12584b528fe09cc6fe81f30436152404e40238496040a009d223004a2132001c003005a00ac0138ce4800700ec69080d50006363c0118d87002633e4025853d1b32147401c8ce501d2077c39d873d0f121c9c3a380c125ea362c24480568073013c01c4057872a44949ad842d082a117c02d92230d16015a01ccd0b00ba01fc65f801319f2008c6c38d95083e06ac9ad8ce51b1600e424a8d9880bb00ec690801319f203b401e853f0a7a1b94374873d0e521cdc0df803b1a42004c67c80ed00961644304859300a2059c0b4906f0ee2135201dc0231b0e000c6c783f1002633e401e804b0a7e14f40ae805d1a1603b40378cbf0056034403f86e50dc21c0c01d8cd501b601e411a86f707c24d5c9cd8d8a8077004c67c80ed007501be0d28d9480bb008c6c380031b1e0fc40098cf900ba122476b85251b3212546c58e2726b644942e6818b280101760098cf90046361c0c48ce501d200b401e853f0a7a1fe439486e5031e00e46c58e2726b617340c58cbf280201f47ac8cd4807314f429d837e8007000c690803919ca004c67c805d01da05da02ec0031a4200e4672806f00ba06240e98d0a80df004c67c848f1b3101760098cf9007a14fc29e88710e521b940158196807703340118d87002633e401e804b0a7e14f4372803b0e5210b4218811d1b16122489240398072366201dc53f0a7a43d201cc01310b233e2001c3e9002633e428f803919ca3664247801319f21fe4397804b000500e628f80d507d2008c6c3801319f2012c0ef873b0f1200e46c5935b082a117c216912509124a848e1806f1a1500e629e853b09220f1a011c53d0a72008c01d8d8f07ce048c1d5803919c9015e6b881011a7500ee3428d9c8073106c013ccbf03563652011c3e50046348406a80310ee6009c6c7801319f200f4025805d007201ec6af4039802633e401e804b0ee600c402e8235004e363c0428ce502b21df43c4803919aa03748db803a8073009c6c7808519ca05643c087070efa1e24018808d1b1600e40708056811b14f429d8096810b00c43b980231a42009c6c7877f0e7a1df43938789002633e401e804b0a7e14f429d80e90dc2023402e808500f633546af807d197e038404a8d7106220fb46c580978862))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe0108ac0827b0084575413b80422bda09cc021161504de01084fe826b00845e241338042297a098c021191104ae0108aaa824f0084616412380422c1a090c02118d9047e0108bb0823b0084627411b804230f2087c0211725042e0108c0082134c040d840e59a2e3ca2043c669233e4f441bd8fda81030c9c040835b233d020608482db04220c9c32f82af07620c9404081a1035617dc2218b0d01ca021c189408182120b6c1d88685064e042416d8fc3064a0ec436982af029e15ec144844303c64ae40404109864e0d6c465404b8572012a081c6d520b253f40f492470206069c0d28dd082071b54a944101826a1372047c08f1cb103fe010897081fb1b540bd801681f71b540b8801681f300844fa89f7134a38044c840f788e64e9425640f5969214045a940f186364be483740ef81262c22076c597066d03064ea80c107060e1c77640e98bda124a073c4df0855038e0aa889480a3119431c805081c3010c03b40dfa96205ec16040db80164eda06cc6931ee6457c37f40d7857a0aa206ac36700ed00d6329803481a30d6c00240cf8c8a0162035d18900d50166a2994dd09e23f8c02c8da70a5903360da88f5036d03262f18b76818f0d6c014c5d5015600a425d40c58bba285a060c9d51e1a0e1477140bd8d4225ca05dc5f1050102de01989f0816b14242858a6481674f0409740b18b2a0c22057c2c12219027e11483d1026a525421e84ad24d21372018c0ef1d0500be36b84fe805b0cbc08a8fd8805700ac016802f1bca00c40d78e5a806300b4731802f806200ac057802f1bde027c1388004806300c4057c1a9000900c6015802f0062380c6f78cd10d160b5c6d491fb015e155407a865d123502be2448ff324262202056c2e71bcd027e0158007013e37dc05683871bd902b60cf8004813f001c0d4819d1a5102760bc93d6813313e44344097902e209489940478baa011a04ac62d0335023e7698f0e811b148c36f408989c213fa032c0651a11020e15d86dd010602160d3800481071b74295408186f645d203ed24500f901fe1168c4280fb149401b9393096e127c03f84f100fa324c62a8bfd1bf215d4655407d8b96127c36e84b7099a132c292803700fe13c4040807d0aea020a03ec4b71e76193c03e8a7514a643443e187af09320efc2b78c4f006a30049e9844280fb3cec25b85750ade021403e9207178a30b46fc8c1a810b15bc339807d2616177c3d8840f2b1d020e62e8a55187a37e4636408180fe149401b84b7093e26fc4ee89f51bf215d4500407f80fe149401b84cd0b9613c423587e880ff149401b9393099a172c63c84f1192614342358c3880fb32346538df917e901ee180813680f300dc298406f8c9e11b489888110d4e16042c2911c80c70f4409a84ac80bb3bf478e83871d81016e056919e80ab0d5408f40518d2e2dfa027c66b013d00ce0198aee809b0ccc5fc400f8c4a003a025c25d00c501062dd830e80770ebc0974039826a4ab2013c65b2691009634a81c4804719ec337401d9956024c64940198b8e1082009c093140500160028027000a3d040d2806e800b004c79e80050a323d0a002c0131e7a008c79b83e3003a396c00c80051cf603a4170402380263cf400e8e5b0032008c7a0947f000a39ec9ad8415083e37f41f4802500723a3401d87070f3a4dec22d8e25085a3d6201dc0131e7a001473d801d1cb604ec5ef403981d24d5c8488870804b004c79e804d1d6d008e0028e7b003a358472d401980263cf40028e7b003a396c074803d00324cb40028e7b003a396c074813b0032043439287bd00263cf402d84c28033004c79e80051cf6124479b8489003a484ca3f4013800a39ec00e8e5b0276008c28b80131d6e035400c81df0e761cf4393871d2632042c18e80248033008c0098eb701aa145c0028e7b003a396c09d802d007a4d9c01180131d6e035428b80051cf6007472d813b07c23cdc0ef873b0e4e1fe498c84890031004e0098022804b1a2c789402387ea001473d801d1cb603a409d80251dae122408e872d0d16484416180051cf6007472d813b007a3c4c6db8023000e035c1209375011e3cca012cf4100723a3475b81991bfa001473d801d1cb604ec7a1851d00a225a425f873b1c4a1c9c0e587f926323cbc24482eb004900e600e816103623adc06a80051cf600e424492a10a3a3d0a01cc01d1cb6001473d8da527aa00e48e490bf04e636da01cc0051cf63c4c17482ed1dbe42fc7de856f2b3100969ea8f12803b012c75b8f430a3a3adc7a1801d1e82001473d81951d1a06ac6fe80cf040a36b46e384891e6e006617480051cf61a2c7e38018803b00145cf8f3d1d6e001473d813d00aa44f474681951e810016002801d00fe00942998a76804f035475b402580fe007401284cb14ed009634580051d6e3c4c0a483871de205540028eb71e864c2c2598e250fba37f200ec0051d6e3d0c28e8025003a3cf40aa8e89003a3cf40028eb701aa0554265868b1e2605241c381df1de21cec98584b31f9200ec6fe401d800a3adc0a584b7004a00747a1802728fe484c79b83e30916269c3d987b90f121e3c1e183910081009e98791951fe500966d08025009e3cdc25484a7004e00e4a3f8ff301e2190c16c868c80733d0c0028eb7004a3cf428d803914ed00ee00e803a804f3d0c0028eb7004a) (ReplayFast.packedGroup 6 0x37400d80a0810f2a5c2338147006a18d404386a510221efc8c782270a0a2e0c0548bb6810f00d428b80b3026d01061938086806b2a844b7803501f6051c31a810100821a8c4088f73018613c418694af1516406453640c3828e030c54b891514d9030e0a38635030a030c5454185828e570411480d520762aba061d487152d0106550810112de00d407d804123ea051c2e185810b0e466cae0881116ea0d9c35e4041828e170c5508101008213e4278824e8083051c2e18aa1020225bc01a80fb042a52bca0d9429030a295402080c316ea305c5694215828e16fc2e18aa1020225bc0f2824f042a092464383db05ca2e8c57a8db50146316a124c1470b7e16042c3919b0b4e204461586bd05ca0922127c14717ba169c5e14215828e0d9c53685a707b62e8a080c14712de079401b896f042a044a07dc1e501f613c418694af2852093c2318363020208542984101828e18d48cd88111ee60404606858b168904060a3864f2032415c2c18b2f054e099207dc147152e079407d8b670b4e521c8cd8b2f168a20440808f731a9e40dc5b040fb828e2a5c0f28ab72336169ca4383690ca220445368a8b1ee604044a0403592de03f407d86d5061212dc89d80a928d2051c2cd8a8b058a32d45d18b83006a2922162cb2f058a2d82169c3b3025d09260978b8281bb0994124406b80d603746e842d18d1230d20bfc4c502fd0b3e7138fd508490b360ac91b6858b00d45a742bf870a204a15ec15b06ce05da15bd4df036504d6229844b026902860508a0c8447088c03b40c181821a1c00241e983d21b7403c42398dba3c8c00383871d9a07a60f381e90885063601989e081f3196411c40cf8c5a52c204cd20d05e901661ba8340806700cc0678059013203e40c685a71385063601980cf00b2026407c86b92336169c408898b0f7e3dcc7a9836910fa1944804899f12ee1634ac493de81f30a144c88a75138a194431a85e3291644ac07c89a4813300cc06780590d720264142899114ea18d4a4593a3134a07c44f94099831a00cc0678099103e0adc4d0898d2456172c41186ef0d72276c91c945112f10ade8cd88111ee648ac4ad418d813e00ca04cc033019e1ae44ca89d906d221f4328863512fe4a94a458a051492026456c89ba819f033c15b818c819f033c2d38960856f207c03b8033056e40dc41186ef23362d948d9809914a50ade1b193f8831b08a44b6417b8c9a1852067c9670066433c3fa935b28a6033c7f984c508e21a740bd837d09e225147f18161056e56d40c680a2856f26849e589d682f700cca1f896681f3170c1ed89b4806703e44b38969006605ec15b8505054a0d8c8d5417b92d203e401986b902f60ae60f582ab86aa00120bdc03910223dcc155856f02f50aae01c88111ee6141483395810ade26520bdc9f12456264207cc033296625a4019803910223dcc19980f91f1649f40bd8369257e560491594e704ca15bc4e4417b931611144c440f982f600ca01cd19b1b82275c2ba8b64806725a401988230dde0af48cd89a10c0a29d43228e01131900ce4b48039057200cc35c889911a203e2019c9690d7200cc155403992d21a8481b94e7057e466c4088fad12c211c47c5803902c229242a39105132a19144bf42bf93b21bac4e142bd8dde466c4d0897906ce36e215cc2ad14ea150c4f8903923350ab628282810c0a208cabb42ab8d7202f44b382a585021e7a151cf7b12c50a6e40e882b1f110a5e3e4881d11b506660b086ae82af171c016869f123e0c9c8d68fc303324974164833f02ae0e642104199832a136201dc25f277e0d440cc8195026e4eac7ec803b0baa48ec27285a9121a4b2a149c17b07ad00a67e18028851b079405140518a720142037c50f00dd0a2e2fe916a851336e441191e920e23e22141c5050a12065a00bc6d5002d0a0681486ef11b501ae0358dd084db0dbc9fc40fd820609b432c86d51f2a0afc07e82810b7625944b089670776258a140c6d5057e25ba081c4c5020509ee2ca810284db1b5415f80fe82071b54081852084a719ec1ff40a5814a4a2a128c63514a5093e34e942902e2185c30f81d101c614b2083c31b058e0e24100828f020d093614f9448849702040f5423f801a08fc7b24249918a25a2122c94706f9090e2f8824183d6001211fc5191ed108ee0758d332869022638582b104da221c044423986ea4c8211bce01165508d68cd8a18811b1a448bb402180420232044c021011100be010802e803b008400e422b80425722088c0210221089601094f08447008484e404d80420132110c0210a29086e01094b482af00840ab421980425422109c02129c1083e01094f28413008485c420780424232102c021217907ee01090ac83ef008484c41f5804230520f9c0210fd107ae01086de83bf008464c41db804232aa0eac0211629074e0108b50839700845a341c980422a620e3c021156107160108a1e8383008454641bf80422e120ddc021181d06c60108ada8357008464041a980422e6a0d1c0211591067e01088bc833b008445d419b80422e920cbc02118b9064e0108c8c8323008453f418b80422d6a0c3c021160105f60108c9c82ef00846524167804228da0aec0211661056e0108bac82a70084633414f80422a8a0a6c0211861052e0108a6e829300845dc414780422ad20a2c0211835)) (q (ReplayFast.packedGroup 6 0x1a6c07f896508e611d44b181ef01520e5c4af90a112d502de002835b12b2005c05b80590cca03fc05e89670d2218dc150896508da09948a28817282e44ec4b640bd802e259c05b80ff22fa0d8c081896921b225841238503052e41e419c89630b0e415205bc0ff002e02dc4b982eb0bb620dc327818d12e603fc05b82eb06ce15140a380fc816f016400b80d112e601064b480ff06ce18144bd863705420a2491a864d016d005e07f8041002e25cc6da80a18066259200bc0590cca010407f80a10b760a8431b80bd2246058400b896908a63d6c4af40bd86c60d0499083d881430a6407f80a103d225a2050c041054203fc31b8333017a36e441189731b6a539c4b0819912c9010602c804101422564322808081430bac020c05901fe32e44088fad008203ac2c7895901a60d8c1d280a0808303fc65c88111ee6256402c83330c8a0d6c069800506c61b54a2c8041201640dc29b40eb81fe32e44088fad10321f442dd80eb0142180431986350672256412b835b0d66275a075c05906c62564069c69d0c8a0d6c192862e814302844ac896901fe32e440b87a500b20d6c8d6810523a2258a050c05912b219144b2405981fe0bb407c895b06ca0a9c17886a50c061abc40b881102c21d6402c84d1002e25a44ac803f9f5a41bc12d91930eee1d7415383650d220c6c7d3809b049a0b1c1fc838901a603ac11e81690e6a1ce439b871f0eaa043414a80a108ae48347f8803f05e50166178833305ee01644b442f781f225644ad80ff05da03e41b291930eee0a9c35786a510223eb4837825704b60be440b87590eba0c6c7d3809b058e0fe41c48201047a0a3c801895f01a6114c28e844f23160bdc22c42f981fe1a9440b875912f620f441f831b1f4e026c12682c70712034c0758201047a0a3c0b490030e6a26d4227846085e30bc44ad419983323e2a07cc95b01fe0bb4a45835b000a51644b482f106b600141998241089603e44b042f181fe0bb4a45897285df03fc31a8ade85db03fc31a896285d707a407f423981fe00cca2c40fb8be203ea076c5f101d900ee2f8803a80d717c403540038472000a0f4c1e900050226044800280330064001415782ae000a040c0810005015e2f88056804317c401042e79b12000a15dc2bb0005020e041800280fb01f4001409d813a000a017c02f000508ae2f8822a80c3018400140018002000a170c67300050b6eac68002810f021c00142d98852000a16bcb0d00050b564718002843717c410d42d38ef2000a0bcc17900050b161d480028583439c00142b98886000a152c3b500050a7ea80800285334e4c001428b8fc2000a13ac5f122a109b685b800284cf3fd400141ed83da000a132d05d0005093e2ba800283d717c40f542498ade000a120c6d3000508fe36e8002846b17dc00142278bce000a10ac5c9000507c62e38002830b15f4001417f8af6000a0b3c299000504be55680931535041e9e08054813f14141524055825e57040b78101013e31f4840805506c605fc40b8811103a1d647b986f302ce288451c8637020d05fe8b6823482cf059cac092a929061924160879882cf28bca738a26825f027c36e82aa823307647d34101a1020dc40c0836d02ce19441b1825f013e07c4ad2812f029604cc080814f2886172c0e48abd03810406222814a813f42049e0835501da09040b780030202176c1b68363287a027c0b381c503924afc14f831b1046328c81480b3221a0464099862d0bf207048d78190813f02cc2dd85db02fe28445168a250c6e330c817903b013e28aa0bfd3a3257e18dc4118a150dde46ca080c0ed06da0d8c0018181147205bc9e08a210c6e48e48238355102e0764002875903d6148ca7c824c813f289c04f8a3281f703ec0808147806603fa080c0ed12e503ee076897301da03ec07ec9730a1e259207dc96712ca142428989692ac62582076c0fd007603b4979800281db0dc4076403b85a600ea023ca9114d25454542403b81fa19641aa812f0156414438582e5247600ec02340ed86aa03b2078ca1b0896285a076c0ed228604ba076c3411c7e0d2c001816f25ed03a61dd8a7681bb0a8407840c789f2031a06cc6d52bb5032e36a8764806b0dac01a40c38c1a03b204ac621012901562e48054815f172c0bf402d86a600b2054c69b01d1021e13a8266806b1d7484a8f8d104a3fec2c795728007000c53e401b812e1a4406c880110220a2a001c96f00362a5c01a80870006051c3028ab6810f051c8cd88110f7e02a400d80cb0069006e01a801b01524664202401b80062adc0a380350c6a1a944088fad1ee60d9cabf94e7206e14245578a8b0dd629b2001c01b02c2000c04380af1351021e00180871fde01da001c087028e00d431a800313522e8c05486a5170653ec4084003810e445400140a188ca4aca001c087003605840a380350c6a27cc5b28467102e20443df822712c209b41aa800324ba02849df89808143265c0a3869123824acc502949513cd021e03b80350a2e0ae200dc0350a2e006c0f5800506aa01da00dc087003600d428b80a91fde46645b54087908e006e54b80870036119c0a380350a2e18d435288110f7e463c11380a103d6167c11f8004814302a4536401b828e2a5c7fb80350a2e26a400d89bc810f2a5c0a380350a2e04dc04389a900372d9440887bf231e) (q (ReplayFast.packedGroup 6 0x5c015801301ee2a42009c017002600b48a280b1117100b622380fd015602c40098017005a175440e86f310223eb43df88170eb203b401e80cd145e3dac1b9812d14ee16a4a068161005e075c77b81a700d500f600b8a85002e16ec074402d81ee286a00bc44b002e114c07e80130baa02ac2dd86a7102e204440e87591f5a1bcc105821d01da175c0628f6b019a289a00bc45301fa004c07680170baa02ac28b8d2f043a16ec147802d0cc6285c91b8817102220743ac8fad0de603345138f6b06e6325c09680950b5617a418b8831050d00b600980ed043a00ac533807714ca285c770846d0c6e0a8414b8a6305be41e415f9026802f114c07e851700260874076802b0b76005c225803d051e00b482780f114ca3b8412b807714c60afca15403d802e08742dd8c3503b21a9c40e86f3071a0d8c8578ae9041500b632c80ab209e374412e8261292e33c47f981c32add005e342800480270d6c00286d5043a2be4076807705ca02ac2dd86a710221efc1ad80050daa0b0c10e80ed005602840098489025200b453b8a69145e2a74233820d281a1124226836504ae005c14793aa805b02ac2dd86a7103a1bcc4088fad0f7e112c5318a2701c2119c83782570b2e4eac26a828f19c1004e050804708962994531801325cd00ae02c802d00560164019c35b048500ae02c802b01da0222015cf5b00b204341218033034e00aa019c0fd088e114c02c8171285e52bc243805f159a36d4603402b80b204340f58f5b01fa114c015824302e213442dd81af035a1a9c05b8819006600f4003826904f2045c10540339c8a37946bd8e49249e00ca01ec29101fa114422a84530b761a440338ded070e0e140a18df71bfe4d9c12a803d0159019e2f9828f01fa115420d841910c63a3c689929b23f216642e78066822f1a742eb85b7081a2292086c0590059040eae08222819b18dc03b9419022d02260f582aa80230604066810300220222081c27b019b003c0ee80cc81ff114c07ec13301fe03f453040ff8532003c10e8a5101fe01642258a5881ff09448a288110f7e294c07b8a591fc2295a07ec00f020e003c07e81e501fe028c52a40ff81fa01640998a53290e295a07ec07706ce03f200dc6350c9e1194284801a81fb03f403b8133053641e4abf882d104503f607f8a5501fa2964282850b001e294c081810d04522942086cbc11f322f6a081c13302f601da07fc0ff0a12296207fc13314a6193caab86be81fb289403b813304a2522a07dd5c100ed03e62c4800e81ef02c414c40eb845a0ddc11740e39652111459940d3864e0abc04082b305ae222a066c135043502f6a67800e805b3d6c14c802d15f20a6205bc23114ed016602c80b729ba003a05bc37d003e13c405e80b7001e05c40e79301017e06dc0d9806d06b6091205ec00f016e13c40b880bd25220d6c19a40bd801e50a430f869d09e214b430b80e306fa02dc0b884e90b6a18b40e6830703fe0844066827d056d02de186800e81432a442258a6681130c24007407b89f2087a009d0732502004a030c171001d01660f2800e809f03dc0274041a782003a01dc363210203fa01cc107001d00ce35588170f4a1202018cae7006100be0e8800e805b08740074021a406378a00bc6ab103a1bcc1c6814125b2390a009c6352abe44a48e8400f80b2003c0108292801f005c007824f0025003e07f801703d225a400782ef006625947c389668027008400780131535008614c8017802e016407689df045600141aa8058802f03fc00b80210c6e332432780a08043003c4ac401781f60162007c059001e03fc1a9800528b208e401080170d3e00b403d802f14ea278431a864f254a0d8c9418284805f03fc1a980050042003ca2c8239005e37048cd835113ad00be2ed88111ee622b44b2402181fe07a4007c353000a25a400780211e7e14747594021a77e062434384ea802f159c007c0591dea03fc00b8059001e00bc3218353000a00e401989df0042197416488111536119c0b080890f7e2bbc26b402f8562190c33180ed007621e40174017801e08e4068400f81fe003c02c8353000a149c01b400f8082005c161800f01fe25a403089a3134a0a043ea80450072268440b88110c6a1e943df91d125ca1f7c054c401047501861a98005026e00ec010815722de06540c782d109d5010627884f3008101660078076802f016400b81a7031e068400280610d0e0ad2030c059002e069c0028527026d016600784f309f225a487295a3007700ec030401786b6001400b86d5008304dc0078ef500ed005e00780171dea13c44d1854b1359005e07f803721c9003e0078041016e03fc11c945900de2592007c041001e02dc00b80ff15360d9c11c8a7513c218d432792a503d101060078973016e003c00b805901fe0104019824a801f005c4b380b70daa25a402c866505d203fc05480bd055e184c231800f12c24a642df85bb054a25aa007c463058603fc14b907905021eb42f6932106c6203c40b88110f4a1efc86884d512be165c1fb800f0672258c4b2860104b102f605b86d512d2256405e89610896090205ec0b701fe0164054829720f245b440887bf0cca4c841b186d10b2e0a8a054c6d512d203fc332850312c24c841b180bd12b245b44088fad0da2090412b80a925d902f636a89690c26140c4b085ed0a02) (ReplayFast.packedGroup 6 0x51744119572806b0c6c328875f05ea1d7401a84d30f6d012e0058001001d012613682b8805700cc005814f0056012c2ef8048809729dcaac864d0093092454f4033802e003a015c0271549008e2e18a1d23090076005800f003a00060b88000803b002c127803300460fd476b803b026e03f401c868b279e002c0138223003a0ddc195401d8102007402e83a703be235c0984023809200cc01d81370072009c11182771e56002c0248273049e00cc13b826b001e05b410a8039004e088c01d813701fa36948dd82270d160ddc040801d0056012c04782cd004616c421d404b830e235c09d402b8cbe04dc113817f03da133c76b85b70cfe05642058e47079e00aa024c033007600e40058027044605fc09b824f279e369434584cf1dae05640dc8e4706b609c4024932b04920b82024cf451cba044201dc00b049e00ea01ec00b049d00ee201800b03e2089c160933d01560b3a019c00b00fa08fc089800e805b012c007402b80921872014c123024e047c0908b8d03b5009e0058298802b04dc79f40138996020a005c00b001d0046206878c8017002c01e8013002a05dc033835b002200eca09401580160054009802700524f0405995c1030e03f409f80590276119c46e813d10c200b40d84029804e004c0e280330052002c01e8015002600ac1b3804f03d6054c003864f2016209403188dd01fa0b940ef920b04ea014426791950315018e005801302a6193c01481ab1eb601ac07e404f86ce01640318197009e193c035c5bd1bc5018e1b3806323ea03f446e81c080c701640f988a9009f03f43e5803b82d6031a015c5db02b606a402c8465033600ac28788dd104603f481487cb23ea05849fa81be80670a340058013004e00f40198186804f002c01e8015002600ecae0802700b2056c15e82431bf6036c0a940278026072400a800b0026053c013804f182e0702027c0fb0075009e031801500765704014803d0026009c0df81032ada20ac3798389025a0c64262804f0bf1009e233863d0bb60d9c150860f0c9a071c096814b098a4e9c28891db004e0c6469f4063802a119c01d95c10c7a002c01e801300d6056c15e8c170542183c0a9864d025a018c0be406b802a004c8fa80fd11ba01aa01dc06f00160054009818b00b2074c03b803b07b603f445488dd0a22072c016815c80ef062c0f281d5182e028c0e5406f8bb64c7c014c02900cf002c01e80150026005c0c0814f038a079460b806e805300f400981810016004c0a7806706b60054009805900ee072446e80fd064e13e4014407783ca004c037c0a3038101ae14681c080cf4f04147800b007a004c1ad814f06ee0794060402b833622b40d4400b8026002c01e81808017005400b83670a2e019c009800b040e559c4119029104e1c3c0158fe1039100ae28b820706ce051446b805701fa161401b81b106b60b94093863920fa05748c882012191002e01e851700d6002c0d382428017005c01e851703d60054009802b00de002c4ff406f8382305c107402b807a00aa035d44b01fd019e8cc80fe80bf3d6c07e405788ce176201ec03d0896004c07b814e807b004c10e814a806f16342cb82a106ce211419c402d82da05bc886865d098a035a015c517048500560c880138056005401b914510223dcc01e93c1002600b453a80d52ad900b600a8037228a20447b9801320324f6401e802b0b76245401681e500ae028c59e405786b60c9c7e180c700cd00b6016803c802700f400980570456034202bc013150100f601e8013150200ac009803d153600dc8a288110f7e0054115940d02c2017c2dd846703ca015c25b8e43020a01ec033c44701f9017e2dd8a8120a62a9201ec037228a20447b98015085a00ac9ec901900be012c62694e72ada09fc59e84c50079017e8a288111f5a3dcc2ee842d0b76012c8958c4d2076539cab686070c96005c0108a95152230940b081e5015e1314401812d1896185c312862d274e06cc0de8026806f041c00a85bb0bfe00dc94c86350026017c1ad8a77000a019c07e902f1501019e31987cb05ca058406c80c9171d017e31b8635143100de31a802b14e900560158015006e017c009802b002a2a6c2dd914510223dcc9ec804b201640ec3278a95150608a4516405f80560054533404b820e035201bc63514e900861b3833a802b008400a8037007b079405d403783ca00dc0b7835502e64f049f081b48043005401081e5019601e2010c02b01aa176c00a81e50b7600f48fa8021051e005c4708257209e400c1ad8201142e18dc91c82a1224e205c0b08759059601ea010d1f501aa079400b80a30bb616ec4708a65184a193cad480c3004100f62d780fd0bb6330c00a81e5007a028c532403d851e16ec353881101aa3dcc81b85db198607941468a890ae602ec0528182802b005400bc10700ed005600985bb0666005c0168015290a00f450d8aa50c6e393481d8a2f04522a7a01eca8500de2a9200ac02d002e004c302803d009628e45108015151d012e00981eb0486002c2dd86a7066620743798a39144208b408c80ea807b004c0f5816d048600f4335812d001612b415483cb0096011e20989fe807b16ec35388170c0a004c0158a21007a2acc2b6812e807b1a4431b82a12b662a3a016c0130065005e0098a710c0a29a2009c21d002e004c0588a688027)))) (q (q (ReplayFast.packedGroup 6 0x1e4015801f0c6a466c40b87a50f5e00bc03d84b908ca4744ab5824f146243dc07e8031058647240199199018900ce005849b049202fa018c093006a031a017c01f001a00bc02a800b00f2466c40b8759102218d434880b7006232d4232806f183a093c0364031801601e4015808f01420d9430186af007e093c049806a805f007c006809500f232d432b80410016001401580792336205c3d286352ad60e8c12791d1020a1194161881b0de220443df806d21ee3ec407e829d005e00ac06380b10fbe4b9c02280a8805f002c34e868709e6101c17182d927ce09ba006c0050062031c019800f005e12dc344800d003e002c12480790d2218d48cd8467102e1e9423f8483074604147ef824f007628c402e808d22e2155c061403b801601e40158093214212d407e80b904cd00ce01c8079005600c406380850a0600ec0518033009d00ee3d5802a806701e41af801e806319742688471001e05c4a36953506b203f401c8079236620447d688170eb2033401580110112020403880430c0600fc8b24011888a00aa003c4152366111440880071ee635cc06583650101001e4088f731212032c018809d196a0202002c007001e002c000800b005600cc01c80110092001c025824f000a00ec07e91b31032204483b8f73008e09242e280211529011e00580468097002c1279195008f00b404f824900c900160078005001a011a024c011005600cc010800b0066004401c92af14ea466c4088f73206e09242a38b4c8023001c008800b005600cc002800d018e00ec07e8d5d0092093c03540499b8220443df90a1018100460058011009100ce0078033096e011e005802b02fe06140234033809601e401580070066016428281c880b3002c7b384c9009100ce0e08079005a002c025800700b203f4201822700f200ac284864f00661afc41288230f5e3e3402d846d09320efc21d405b801604ec0f6828b04ae097c368819a80b3012c0158079002a210c019813b0072066c60b8a74806700cc003800b03da0d6c02480d7065e3f0c04390be8097012c0034015805a01e2004c00b001208fc015868702fe0614342823506b6003c20980d3015a13d2004c00b0012031c127809300cd00260058015001208fc3438249049e08d401c835b05663f0c02d8a7523362064408800f0e1e3dcc06980590a8e28c202dc35b1f860acc01c81310326066c2ef864d06ce4024413870f14ea01660058fb70c7203f405594ff01220b9c10083a30a9d00560058009047e00ac3438685046a0d6c1598fc3002a02ac827809105ce16cc02d80ad09ea00ce02c800e802b002c1ad823f0056141400a4021805a027a004c00b049e0924034823f0056141401c82ad001204e4524803706ce015c08e4009801608fc0158249049e01a401c82ad014a00cc005823f00561414833882720ee15744118f8d0e1e2094326824f049208241b381c5220a0a840b281630256480c8198cbb0c7615342378021001101a601680390392019654a8065206e36042c3882315e230dc5d040658c9a177c8958d8123a900be017806503c6003a032c00b00220ae2017c0bd01b6002c008813705a6093c15c9363014e0a7a008c02b005e0194a62840d23e2533ca4c8011024a2cb403f80e480cb002c017807500e603f4032815100d2093c713890d096101a600582c5034a0a7a032c02f005601cc07e800b03e2197411382c104ce186c0348437011613bc13181f903fa1fec02880bb00c901ce0158415026e02bc474402f80e601d401580d101fa036406e8413005d037606880d9026e036e474802a81b3002c03a869d081a003ca9a86170c5a187c12490c705b5035e197811506b60b72068c00b007a07c403a80ab059e0b02057c07500e6104c007402f80f2031c05790df1aba00ba05ec40d017901dea9a800e80c7093c713405980160162026c1f5009a01da003c02b00c6001c4ff402986ce0d94021850700f5009e0138028819b009c49a40cb804e038a064c0270495031e0138a9a818b009c07a40c3804e03ba049c027012503060138216817f009c119404d804e013205dc027045902de0138ac28167009c5b940b1804e461a057c027214d02b601393c2814b009c10240a3804e2cea050c027173902760138c10812b009c547408f804e2bb2044c027166502160138a708103009c5c3407f804e0de203dc027169101e6013818080ef009c0a44071804e2b72037c027159501b60138bb280d7009c6374067804e2ab202ec0271951013e0138b948063009c601402f804e30fa00fc0271501001e013801f005e00e45b98007009d00be00f805d0016131c00684c9026e02ac0bc8030803f018c015801f001a169200fc0270016003c0b8800700c6369415c815502b253dc01782030211001e031800f0016197c0038171062a019c34582b902aa53dc18980bf003e0b5a033c00b1b4a09242b5400780ba001c6d2806d00e2002c0068137014e059c018cdd10139001e005800709920ae2003c02716e6002c15c807302be05540ac8f25049e009c005808116e60ba40318ecf00620e1c768800704e205d2031c08500bb003c005802b2b8a01660f081e3057101460138376809f009c03f403587460e9c91780fc8043194401a824d01ba1d5c2c785931ee63eb437f86c309a6008201ac651006a3584287846d01e6) (ReplayFast.packedGroup 5 0x93c03240078016003c0028001001a00ac238802f28da54d407e91b310223dcc2228b0f0492151a000c011000e03f4006802b236620447b980010a1200b482b400180220034015802100022a0a008c00701fa0004006802b0022065c08d802d11ad004600380fd000200340158017002229d200bc00d000200ac1418007026e03f425c8445002e051400e8f62802f00340158011805a210a003c039001a0354003800f002e0004059800d0056027c14d8a7520f2466c0088810802f000400380b3001a00ac109904d104a1ebc0e0864f002e3ecc53a95430215005e0058249043100467b991e9002d001e00581f10156513c03182c08003017c01c8007000246cc4088f73001a29cc2ce8032800f0644000c0050d0e00047ad80fd0022006c0038101001d001e00286870002001c7ad80fd0022006c006802b088a006403b80308037003401585090c9e18d42e1801b230a025c14e83630f5e231c8ba40198016001c0068f5b01fa00ac00884450a1211dc23c803d03de0b5400f95910061004601e80112b222a1a008c023002200640dd40238016093c5438023002201dc0dd402380460034abd8811001e3dcc7d6957f002d008e0158061001a480405a401f8016001c00680270492466c4088f7320ce29246358db516090006005801f007a38ac007922f000203f40058035007a001c0068029049200448cb80228033002c23b8227081a00649b0843a806b033c00fc00f007200ec01a8007001a00aca9a91490ada03f400f890910461bbc3f58445006100ee006802b00722cb4a9a91491326111407e4023803e008c0184035800e003406f800f2a6a452407e8029002200c43f588111ee600cc6048541165500ce029802a806306fc0dd8c17036100a6006802b088a264a003c0050d3a00a400382b10cd9001e0148077000d00660058248800f1a74014891f00560034003850b0a1207ec11b9596800f002c124869d0052247c01e801901fa001c0058005001a00f400c80fd0d3a00a448f91970c7217041d3803104021a1c11a8f26806334e42a8804d1b9a0892014c031001600a401e80192432187c07e85b5081a039c271910b0492007cab480068063002c014803d0032486407e8ef5006200d412482db0066007c1d39591009a3d1a01ac00b08ee09249b040338016092416d801f000f00ac0088007024d00c677a8051005303240024019a57a002c27984071c56006200fc00d0056142c28481fb16fa302c014863520c9003600480790056007c8cd88170f4a18d401e800d2ad600d4033400d812a0034004c00900090036002800d001e00be9db817104a50036007800b001a)) (q (ReplayFast.packedGroup 3 0x342828191006e015a007c00b0056001c002819b001a003c0038014801f14140d1819f033a1dbc3e382491492043c32680570c7a463ca9c8024800b001c0078001000a00ac2688471005e51b4a9a804d01fa088401581f7002211140d84011805600444128823105642547c686f3220a0ce412d844500021224006802b02ba026c32880988023002c006802b29ce40dc124814c800f003c0028001001a00ac003801108e200bca36953501fa38042228a268023001c008800b001a00ac302824915e619342ef955914e90046005800d0056001c30283671b72208c81b82491529001e0058007005600340108249005a) (q (ReplayFast.packedGroup 1 0x1a2c03e81790005001e000800b0105001600084cd001600040f382ba800300e400280010cba03e40044005801a003c1b3800f000a001c0e481c50056) (ReplayFast.packedGroup 0 0x2002c0028013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31428 : (runProg 6 (evenMask 217) (s31428,get4 s31428 0) p31428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h40 h46 h64 h78 h86 h87 h96 h104 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31428 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R Z5045 u15 15),Z864,Z864⟩,⟨(R u53 Z1891 53),(R Z5715 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2918 57),(R Z6859 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4245 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1121 86),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2158 u46 46),Z5821,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u116 Z3093 116) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4553 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,Z5401,Z1377,Z1377⟩,⟨Z2402,Z6214,Z2402,Z2402⟩,⟨Z3359,(R Z7672 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z639,(R Z4948 u15 15),Z639,Z639⟩,⟨(R u32 Z1611 32),Z5535,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2721 53),(R Z6532 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R (R Z5207 u23 23) u87 87),Z941,Z941⟩,⟨(R Z1971 u104 104),Z5733,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2938 121),(R Z6982 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4344,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1242 57),(R (R Z5294 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z5848,Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7431 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z523,Z4604,Z523,Z523⟩,⟨(R u32 Z1406 32),Z5447,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6309 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3417,(R (R Z7727 u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4969 u15 15) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z5560,Z1706,Z1706⟩,⟨(R u117 Z2740 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4092 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5226 u23 23) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5764 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7052 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z332 u87 87),Z4417,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1282,Z5325,Z1282,Z1282⟩,⟨(R Z2267 u60 60),(R Z5990 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3235 u64 64),(R Z7464 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4677,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5475,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6382,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨Z736,(R Z5001 u15 15),Z736,Z736⟩,⟨Z1782,Z5658,Z1782,Z1782⟩,⟨(R u53 Z2759 53),(R Z6652 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4210 u23 23) u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5257 u23 23) u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u40 Z2056 40),Z5796,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z3036 121),(R Z7155 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4510,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R Z5375 u106 106),Z1337,Z1337⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨Z3317,(R (R Z7631 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R (R Z4926 u15 15) u23 23) u87 87),Z599,Z599⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5499,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u116 Z2645 116),(R Z6454 u30 30),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3582,(R (R Z7831 u64 64) u111 111),Z3582,Z3582⟩⟩,⟨⟨(R u78 Z785 78),(R Z5021 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5686,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2818 53),Z6740,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R Z5050 u15 15),Z888,Z888⟩,⟨(R u117 Z1907 117),Z5719,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2926 57),(R (R Z6878 u46 46) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4250 u23 23) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1126 86),(R (R Z5280 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u124 Z3097 124),(R Z7352 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z456,(R Z4564 u106 106),Z456,Z456⟩,⟨Z1386,Z5407,Z1386,Z1386⟩,⟨Z2407,(R Z6232 u64 64),Z2407,Z2407⟩,⟨Z3376,(R (R Z7684 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z679 78),(R Z4954 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5542 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z6538 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R (R Z5212 u23 23) u87 87) u106 106),Z958,Z958⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R u121 Z2942 121),Z7009,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 Z270 86),Z4368,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u57 Z1250 57),(R (R Z5299 u23 23) u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7440 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z532,Z4624,Z532,Z532⟩,⟨(R u124 Z1429 124),Z5453,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2499,Z6332,Z2499,Z2499⟩,⟨Z3424,(R Z7736 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z695 78),(R Z4975 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1734,Z5566,Z1734,Z1734⟩,⟨(R u117 Z2744 117),(R Z6598 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4108 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5230 u23 23) u87 87),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u40 Z2036 40),(R Z5772 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2981 121),(R Z7081 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4476 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u30 30),Z5338,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2278 124),Z6010,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3260 u111 111),(R Z7482 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z563 4),Z4692,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,Z5480,Z1496,Z1496⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3493,(R Z7788 u111 111),Z3493,Z3493⟩⟩,⟨⟨Z743,(R Z5007 u15 15),Z743,Z743⟩,⟨Z1792,(R Z5664 u106 106),Z1792,Z1792⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6680 u111 111),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1104 86),(R (R Z5261 u23 23) u87 87),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u57 Z2091 57),Z5801,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3040 121),Z7189,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4517,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5383,Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z6134,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3323,(R Z7640 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4930 u15 15) u23 23) u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),Z5508,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R Z6489 u64 64),Z2659,Z2659⟩,⟨Z3591,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z799 78),(R Z5027 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5691,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2843 117),(R Z6778 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z895 86),(R (R Z5193 u23 23) u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1914 117),Z5724,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2930 121),(R Z6900 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4273 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1200 32),(R (R Z5285 u23 23) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2198,Z5834,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4584 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1390,Z5423,Z1390,Z1390⟩,⟨Z2415,(R Z6278 u46 46),Z2415,Z2415⟩,⟨Z3384,(R (R Z7694 u30 30) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),(R Z4958 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,(R Z5547 u106 106),Z1659,Z1659⟩,⟨(R u53 Z2731 53),(R Z6550 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3971,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u87 87),(R (R Z5216 u23 23) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u40 Z1984 40),Z5745,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2946,(R Z7021 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z303 u15 15),Z4380,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5305 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z5871,Z2239,Z2239⟩,⟨Z3206,(R Z7448 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z541,Z4649,Z541,Z541⟩,⟨(R Z1441 u96 96),Z5462,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6346 u64 64),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3441,(R (R Z7744 u30 30) u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4992 u15 15) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1741,Z5575,Z1741,Z1741⟩,⟨(R u117 Z2749 117),(R Z6614 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4190 u23 23) u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R Z5247 u23 23) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z2042 40),(R Z5784 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z3012 57),(R Z7114 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4489,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1322,Z5356,Z1322,Z1322⟩,⟨Z2295,(R Z6028 u64 64),Z2295,Z2295⟩,⟨Z3293,(R Z7511 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z577 68),Z4716,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1531 86),Z5486,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2585,Z6418,Z2585,Z2585⟩,⟨Z3505,(R Z7799 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5012 u15 15) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1808,(R Z5671 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2787 117),(R (R Z6692 u46 46) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4222 u23 23) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1113 86),(R (R Z5267 u23 23) u87 87),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u121 Z2121 121),Z5807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3085 124),(R Z7234 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,Z5391,Z1361,Z1361⟩,⟨(R u78 Z2378 78),(R Z6168 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3337,(R (R Z7651 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1595,Z5525,Z1595,Z1595⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z6493 u30 30),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3596⟩,⟨⟨(R u1 Z828 1),(R Z5031 u15 15),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1859 68),Z5697,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,(R Z6825 u46 46),Z2859,Z2859⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z908 86),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u40 Z1928 40),Z5728,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2934 121),(R Z6958 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4300,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1224 86),(R (R Z5290 u23 23) u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2210,Z5841,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7416,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨(R u40 Z2459 40),Z6294,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3390,(R Z7702 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z687 78),(R Z4964 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z5555,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R (R Z6557 u30 30) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4084 u15 15) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5221 u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2022,Z5752,Z2022,Z2022⟩,⟨(R u57 Z2954 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z322,Z4405,Z322,Z322⟩,⟨(R u121 Z1276 121),(R (R Z5312 u23 23) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z5970,Z2243,Z2243⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨Z546,Z4668,Z546,Z546⟩,⟨(R Z1469 u30 30),(R Z5469 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3447,(R (R Z7759 u30 30) u46 46),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z704 78),(R Z4996 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1762 u106 106),Z5586,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2754 53),Z6634,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4198 u23 23) u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R Z5251 u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u40 Z2050 40),Z5790,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7133 u30 30) u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4500,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,Z5366,Z1330,Z1330⟩,⟨(R Z2319 u46 46),Z6070,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3301 124),(R (R Z7565 u64 64) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),Z5490,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2613,(R Z6446 u64 64),Z2613,Z2613⟩,⟨Z3566,(R Z7824 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z758,(R (R Z5016 u15 15) u106 106),Z758,Z758⟩,⟨Z1816,Z5681,Z1816,Z1816⟩,⟨(R u53 Z2807 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4230 u23 23) u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1117 86),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2128 121),Z5816,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u116 Z3089 116) 124),(R (R Z7253 u30 30) u46 46),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4538,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5396,Z1370,Z1370⟩,⟨(R u78 Z2389 78),(R Z6193 u30 30),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3352,(R Z7659 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4942 u15 15) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1602 u96 96),Z5531,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6506,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R Z5036 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),Z5703,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2909 u104 104),(R Z6839 u30 30),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R Z5046 u15 15),Z879,Z879⟩,⟨(R u117 Z1900 117),(R Z5716 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2920 57),(R Z6862 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4246 u23 23) u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1123 86),(R (R Z5277 u23 23) u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2159 u46 46),Z5822,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3094 124),(R (R Z7291 u64 64) u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z436,(R Z4556 u106 106),Z436,Z436⟩,⟨Z1379,Z5402,Z1379,Z1379⟩,⟨Z2403,(R Z6218 u46 46),Z2403,Z2403⟩,⟨Z3372,(R Z7679 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z640,(R Z4950 u15 15),Z640,Z640⟩,⟨(R u32 Z1612 32),Z5538,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2722 53),(R Z6533 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u23 23),(R (R Z5208 u23 23) u87 87),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1972 u104 104),Z5734,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2939 121),(R Z6991 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u86 Z264 86),Z4364,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u57 Z1244 57),(R (R Z5296 u23 23) u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,Z5849,Z2224,Z2224⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7433 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z526,Z4608,Z526,Z526⟩,⟨(R Z1418 u60 60),Z5448,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2492,(R Z6310 u30 30),Z2492,Z2492⟩,⟨Z3418,(R (R Z7729 u46 46) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z692 78),(R Z4970 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1712,Z5562,Z1712,Z1712⟩,⟨(R u117 Z2741 117),Z6570,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4096 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5227 u23 23) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5766 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7064 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z333 u87 87),Z4419,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1288,Z5326,Z1288,Z1288⟩,⟨(R Z2268 u60 60),Z5994,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3237,(R Z7467 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z557 4),Z4686,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1474,Z5476,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6386 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z737,(R (R Z5002 u15 15) u106 106),Z737,Z737⟩,⟨Z1787,Z5659,Z1787,Z1787⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4211 u23 23) u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R (R Z7169 u46 46) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4512,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,(R Z5380 u106 106),Z1338,Z1338⟩,⟨Z2339,Z6126,Z2339,Z2339⟩,⟨Z3318,(R Z7633 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),Z618,Z618⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z6462,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3585,(R (R Z7843 u46 46) u111 111),Z3585,Z3585⟩⟩,⟨⟨(R u78 Z786 78),(R Z5022 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1827 4),Z5687,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),(R Z6744 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z889 u22 22),(R Z5052 u15 15),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u117 Z1909 117),Z5720,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2927 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4251 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1127 86),(R (R Z5281 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2194,Z5827,Z2194,Z2194⟩,⟨(R u124 (R u116 Z3098 116) 124),(R (R Z7358 u30 30) u46 46),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4566 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1387,Z5410,Z1387,Z1387⟩,⟨Z2409,(R Z6253 u30 30),Z2409,Z2409⟩,⟨Z3378,(R (R Z7686 u64 64) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z680 78),(R Z4955 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5543 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2727 53),(R Z6541 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5213 u23 23) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1976 u104 104),Z5739,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2943 121),(R Z7013 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4373,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1253 57),(R (R Z5301 u23 23) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2236 u111 111),Z5862,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7441 u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z535,Z4636,Z535,Z535⟩,⟨(R u124 Z1430 124),Z5455,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z6334 u46 46),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3425,(R (R Z7737 u30 30) u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z696 78),(R Z4977 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨(R u117 Z2745 117),(R Z6600 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4116 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R Z5231 u23 23) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z2038 40),(R Z5773 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z340 4),Z4477,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),Z5339,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2285 124),(R Z6014 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3261 u111 111),(R (R Z7483 u46 46) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z564 4),Z4696,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5481,Z1497,Z1497⟩,⟨(R Z2581 u52 52),Z6406,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3495,(R Z7790 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z745,(R Z5008 u15 15),Z745,Z745⟩,⟨Z1796,(R Z5665 u106 106),Z1796,Z1796⟩,⟨(R u117 Z2784 117),(R Z6686 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4219 u23 23) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1105 86),(R (R Z5263 u23 23) u87 87),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2093 57),Z5802,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3041 121),Z7191,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z5388,Z1347,Z1347⟩,⟨Z2346,Z6138,Z2346,Z2346⟩,⟨Z3325,(R Z7642 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4931 u15 15) u23 23) u87 87),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,Z5521,Z1566,Z1566⟩,⟨Z2665,(R Z6490 u64 64),Z2665,Z2665⟩,Z3593⟩,⟨⟨(R Z809 u96 96),(R Z5028 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u68 Z1848 68),Z5692,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2844 117),Z6781,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z897 86),(R (R Z5194 u23 23) u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1917 117),Z5725,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2931 121),Z6904,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,(R Z4275 u106 106),Z225,Z225⟩,⟨(R u32 Z1202 32),(R (R Z5286 u23 23) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2202,Z5837,Z2202,Z2202⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7396 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4585 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,Z5424,Z1391,Z1391⟩,⟨Z2418,(R Z6289 u64 64),Z2418,Z2418⟩,⟨Z3385,(R (R Z7696 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z684 78),(R Z4960 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),(R Z5549 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z6552 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4054 u15 15) u23 23) u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z5217 u23 23) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z1986 40),Z5746,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u57 Z2951 57),(R Z7028 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4381 u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R (R Z5306 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),(R Z5914 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3207,(R (R Z7449 u30 30) u46 46),Z3207,Z3207⟩⟩,⟨⟨Z543,Z4652,Z543,Z543⟩,⟨Z1447,Z5463,Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6348 u64 64),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3443,(R (R Z7747 u30 30) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z700 78),(R Z4993 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨(R u117 Z2750 117),(R Z6618 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4193 u23 23) u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z5248 u23 23) u87 87) u106 106),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u40 Z2044 40),(R Z5785 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z3013 57),(R Z7117 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4490,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5359,Z1325,Z1325⟩,⟨Z2308,Z6042,Z2308,Z2308⟩,⟨(R u124 Z3295 124),(R (R Z7527 u30 30) u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4718,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1532 78),Z5487,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u116 Z2602 116),Z6422,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3506,(R Z7800 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5013 u15 15) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1813,Z5676,Z1813,Z1813⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6698 u46 46) u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4224 u23 23) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1114 86),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2123 121),Z5810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7237 u64 64),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4529,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1362,Z5392,Z1362,Z1362⟩,⟨(R u78 Z2383 78),Z6174,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1598,Z5526,Z1598,Z1598⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z6494 u30 30),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3613⟩,⟨⟨(R u65 Z840 65),(R Z5032 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5698,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u40 Z2869 40),(R Z6828 u64 64),(R u40 Z2869 40),(R u40 Z2869 40)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,(R (R Z5201 u23 23) u87 87),Z914,Z914⟩,⟨(R u40 Z1937 40),Z5730,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2935 121),(R Z6970 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4310,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5291 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2212,Z5842,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7424 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4593,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1395 32),(R Z5444 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2461,Z6298,Z2461,Z2461⟩,⟨Z3412,(R Z7704 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z688 78),(R Z4965 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),Z5557,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R (R Z6560 u30 30) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5223 u23 23) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5757 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2955 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z328 u87 87),Z4413,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1277 121),Z5315,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨(R Z3232 u64 64),(R Z7457 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4671,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1470 u30 30),(R Z5472 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6361 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,(R (R Z7760 u30 30) u111 111),Z3469,Z3469⟩⟩,⟨⟨Z732,(R Z4997 u15 15),Z732,Z732⟩,⟨(R Z1763 u106 106),Z5654,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2755 53),(R Z6638 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4200 u23 23) u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5253 u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u40 Z2052 40),Z5792,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7136 u30 30) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4506,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,⟨(R Z2320 u46 46),(R Z6086 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3302 124),(R Z7577 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5492,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2634 u52 52),(R Z6448 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3570,(R Z7826 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5017 u15 15) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1817,Z5682,Z1817,Z1817⟩,⟨(R u53 Z2808 53),Z6716,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩⟩,⟨⟨⟨Z175,(R (R Z4233 u23 23) u87 87),Z175,Z175⟩,⟨(R u86 Z1118 86),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2131 u106 106),Z5817,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3090 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4540,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5397,Z1373,Z1373⟩,⟨(R u78 Z2390 78),(R Z6194 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3353,Z7662,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),(R Z4944 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5532 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6514,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3620⟩,⟨⟨(R u65 Z851 65),(R Z5038 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z5704,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u22 22),(R Z5047 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1903 117),Z5717,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2921 57),(R Z6868 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4248 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1124 86),(R (R Z5278 u23 23) u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2161 u46 46),Z5823,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7306 u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨Z440,(R Z4557 u106 106),Z440,Z440⟩,⟨Z1381,Z5403,Z1381,Z1381⟩,⟨Z2404,(R Z6222 u111 111),Z2404,Z2404⟩,⟨Z3373,(R Z7681 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z641,(R Z4951 u15 15),Z641,Z641⟩,⟨(R u32 Z1614 32),Z5540,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2724 53),(R Z6534 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,(R (R Z5210 u23 23) u87 87),Z945,Z945⟩,⟨(R Z1973 u104 104),Z5736,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2940 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4365,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1245 57),(R (R Z5297 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2225,Z5852,Z2225,Z2225⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7434 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z529,Z4616,Z529,Z529⟩,⟨Z1423,Z5449,Z1423,Z1423⟩,⟨Z2493,Z6318,Z2493,Z2493⟩,⟨Z3420,(R (R Z7731 u64 64) u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z693 78),(R Z4971 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1717,Z5564,Z1717,Z1717⟩,⟨(R u117 Z2742 117),Z6582,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4103 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5228 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z2032 40),(R Z5767 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 Z2977 121),(R Z7067 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z334,Z4472,Z334,Z334⟩,⟨Z1302,Z5328,Z1302,Z1302⟩,⟨(R u124 Z2274 124),Z5998,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3246,(R Z7473 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z560 4),Z4688,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1478,Z5477,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R Z7772 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z739,(R Z5004 u15 15),Z739,Z739⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u117 Z2781 117),(R Z6676 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4212 u23 23) u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R Z5259 u23 23) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),Z5798,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3038 121),(R (R Z7171 u64 64) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4513 u106 106),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1339,(R Z5381 u106 106),Z1339,Z1339⟩,⟨(R Z2342 u111 111),(R Z6129 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3319,Z7638,Z3319,Z3319⟩⟩,⟨⟨Z619,(R (R (R Z4928 u15 15) u23 23) u87 87),Z619,Z619⟩,⟨(R u32 Z1554 32),Z5504,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u116 Z2648 116),Z6474,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3587,(R (R Z7845 u46 46) u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u78 Z788 78),(R Z5024 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5688,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2834 117),(R Z6747 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z890 u22 22),(R Z5053 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u117 Z1911 117),Z5721,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2928 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4252 u23 23) u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1128 86),(R (R Z5283 u23 23) u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2195,Z5830,Z2195,Z2195⟩,⟨(R u124 Z3101 124),(R (R Z7361 u30 30) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4573 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1388,Z5413,Z1388,Z1388⟩,⟨Z2412,(R Z6254 u30 30),Z2412,Z2412⟩,⟨Z3380,(R Z7688 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4956 u15 15) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5544 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R Z6542 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3934 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z5214 u23 23) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨(R u57 Z1254 57),(R (R Z5302 u23 23) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u111 111),Z5864,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3200,(R Z7443 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z538,Z4644,Z538,Z538⟩,⟨(R u124 Z1435 124),Z5457,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6338 u111 111),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3427,(R (R Z7738 u30 30) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z697 78),(R Z4978 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1736,Z5570,Z1736,Z1736⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4119 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R (R Z5233 u23 23) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 Z2040 40),(R Z5778 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u57 Z3010 57),(R Z7091 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4480,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1317,Z5352,Z1317,Z1317⟩,⟨(R u124 Z2287 124),(R Z6018 u111 111),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3263 u111 111),(R (R Z7485 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z566 4),Z4704,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5483,Z1498,Z1498⟩,⟨(R Z2582 u52 52),(R Z6409 u30 30),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3498,(R (R Z7793 u46 46) u64 64),Z3498,Z3498⟩⟩,⟨⟨Z748,(R Z5010 u15 15),Z748,Z748⟩,⟨Z1802,(R Z5666 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2785 117),(R Z6688 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4220 u23 23) u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1107 86),(R (R Z5264 u23 23) u87 87),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7201 u64 64),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z5389,Z1349,Z1349⟩,⟨(R Z2347 u111 111),(R Z6154 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3327,(R Z7643 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4932 u15 15) u23 23) u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1591,(R Z5522 u106 106),Z1591,Z1591⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6491 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3594⟩,⟨⟨Z811,(R Z5029 u15 15),Z811,Z811⟩,⟨(R u68 Z1853 68),Z5693,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2846 117),(R Z6792 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z5196 u23 23) u87 87),Z899,Z899⟩,⟨Z1924,Z5726,Z1924,Z1924⟩,⟨(R u121 Z2932 121),(R Z6916 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,Z4288,Z228,Z228⟩,⟨(R (R Z1205 u22 22) u23 23),(R (R Z5287 u23 23) u87 87),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4586 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨(R Z2426 u15 15),(R Z6290 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3386,Z7700,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z685 78),(R Z4961 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),(R Z5550 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2734 53),(R (R Z6553 u30 30) u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4080 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R (R Z5218 u23 23) u87 87),Z970,Z970⟩,⟨Z1995,Z5748,Z1995,Z1995⟩,⟨(R u57 Z2952 57),(R Z7030 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z311,Z4392,Z311,Z311⟩,⟨(R u121 Z1271 121),(R (R Z5308 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),Z5958,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3208,(R (R Z7450 u30 30) u111 111),Z3208,Z3208⟩⟩,⟨⟨Z544,Z4656,Z544,Z544⟩,⟨Z1461,(R Z5464 u106 106),Z1461,Z1461⟩,⟨(R Z2506 u104 104),Z6350,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3445,(R (R Z7750 u30 30) u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z701 78),(R Z4994 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1760 u106 106),Z5582,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R Z6626 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4194 u23 23) u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5249 u23 23) u87 87),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u40 Z2046 40),(R Z5788 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z3014 57),(R Z7127 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4494,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨(R Z2316 u46 46),(R Z6061 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3296 124),(R (R Z7530 u30 30) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4720,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5488,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2606,Z6430,Z2606,Z2606⟩,⟨Z3550,(R (R Z7812 u46 46) u111 111),Z3550,Z3550⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5014 u15 15) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6700 u46 46) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4226 u23 23) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2125 121),Z5812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7244 u46 46),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,Z5393,Z1364,Z1364⟩,⟨(R u78 Z2384 78),Z6178,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3341,(R Z7656 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z632 78),(R Z4938 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5528,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6498,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3614⟩,⟨⟨(R u65 Z843 65),(R Z5034 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5700,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6829 u30 30),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5202 u23 23) u87 87),Z917,Z917⟩,⟨(R Z1949 u46 46),Z5731,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2936 121),(R Z6978 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4328,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1235,(R (R Z5292 u23 23) u87 87),Z1235,Z1235⟩,⟨Z2213,Z5845,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7429,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4596,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1396,Z5445,Z1396,Z1396⟩,⟨(R u40 Z2463 40),Z6302,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3413,(R Z7708 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z689 78),(R Z4967 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z5558,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4089 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5224 u23 23) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5759 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2956 57),Z7038,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z329,Z4415,Z329,Z329⟩,⟨(R u121 Z1279 121),Z5320,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z5986,Z2264,Z2264⟩,⟨(R Z3233 u64 64),(R Z7458 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4672,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1471 u30 30),Z5473,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,(R (R Z7762 u30 30) u64 64),Z3470,Z3470⟩⟩,⟨⟨Z733,(R Z4998 u15 15),Z733,Z733⟩,⟨(R Z1764 u106 106),Z5656,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2756 53),(R Z6642 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4205 u23 23) u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5254 u23 23) u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u40 Z2053 40),Z5794,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7141 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4508,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z5372,Z1335,Z1335⟩,⟨Z2321,(R Z6098 u64 64),Z2321,Z2321⟩,⟨(R u124 Z3307 124),(R Z7585 u111 111),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1544 86),Z5493,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2635 u52 52),Z6450,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3574,(R (R Z7827 u46 46) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5019 u15 15) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨(R u53 Z2809 53),Z6733,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4234 u23 23) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1119 86),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2151,Z5818,Z2151,Z2151⟩,⟨(R u124 Z3091 124),(R Z7274 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5398,Z1375,Z1375⟩,⟨(R u78 Z2394 78),Z6202,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3355,(R Z7663 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z637,(R Z4945 u15 15),Z637,Z637⟩,⟨(R (R Z1604 u87 87) u96 96),Z5533,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6518 u46 46),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3632⟩,⟨⟨(R u65 Z854 65),(R Z5040 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1885 53),Z5707,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u22 22),(R Z5049 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1905 117),Z5718,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2922 57),(R Z6877 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4249 u23 23) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1125 86),(R (R Z5279 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2162 u46 46),Z5824,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7342 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨Z450,(R Z4560 u106 106),Z450,Z450⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨Z2406,(R Z6230 u64 64),Z2406,Z2406⟩,⟨Z3375,(R (R Z7682 u46 46) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z651,(R Z4952 u15 15),Z651,Z651⟩,⟨(R u32 Z1623 32),Z5541,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2725 53),(R Z6537 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,(R (R Z5211 u23 23) u87 87),Z947,Z947⟩,⟨(R Z1974 u104 104),Z5737,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2941 121),(R Z7008 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4367,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1248 57),(R (R Z5298 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7439,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z531,Z4620,Z531,Z531⟩,⟨(R u124 Z1424 124),Z5450,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2496,Z6330,Z2496,Z2496⟩,⟨Z3422,(R Z7734 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z694 78),(R Z4972 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1729,Z5565,Z1729,Z1729⟩,⟨(R u117 Z2743 117),(R Z6590 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4106 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5229 u23 23) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z2033 40),(R Z5770 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2979 121),Z7071,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4473 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),Z5333,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2276 124),Z6002,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3258 u111 111),(R Z7479 u46 46),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z561 4),Z4690,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z5479,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6400 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7773 u111 111),Z3489,Z3489⟩⟩,⟨⟨Z742,(R Z5005 u15 15),Z742,Z742⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨(R u117 Z2782 117),(R Z6678 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4213 u23 23) u87 87) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1103 86),(R (R Z5260 u23 23) u87 87),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2089 57),Z5800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3039 121),(R Z7187 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R Z4516 u106 106),Z387,Z387⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,⟨(R Z2344 u111 111),(R Z6130 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3321,(R Z7639 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4929 u15 15) u23 23) u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),Z5505,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u116 Z2649 116),(R Z6478 u46 46),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3589,(R (R Z7847 u64 64) u111 111),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z797 78),(R Z5025 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1833 4),Z5689,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2835 117),(R Z6763 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z891 86),(R Z5056 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1913 117),Z5723,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2929 57),(R Z6898 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4268,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z5284 u23 23) u87 87),Z1182,Z1182⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨Z3105,(R Z7376 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z464,(R Z4576 u106 106),Z464,Z464⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨Z2413,Z6262,Z2413,Z2413⟩,⟨Z3382,(R (R Z7693 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z682 78),(R Z4957 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5545 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z6549 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3958,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,(R (R Z5215 u23 23) u87 87),Z967,Z967⟩,⟨(R u40 Z1982 40),Z5742,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2945 121),(R Z7018 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4375,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1265 121),(R (R Z5303 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u111 111),Z5868,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3205,(R Z7444 u30 30),Z3205,Z3205⟩⟩,⟨⟨Z540,Z4648,Z540,Z540⟩,⟨(R u124 Z1436 124),Z5460,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2503 u111 111),(R Z6340 u111 111),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3430,(R (R Z7740 u30 30) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z698 78),(R Z4991 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1738,Z5571,Z1738,Z1738⟩,⟨(R u117 Z2748 117),Z6610,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4120 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5234 u23 23) u87 87),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u40 Z2041 40),(R Z5781 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3011 57),Z7107,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4488,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R Z5353 u106 106),Z1319,Z1319⟩,⟨(R Z2290 u106 106),(R Z6026 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3291 124),(R (R Z7487 u64 64) u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4708,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R Z2584 u52 52),(R Z6410 u30 30),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3500,(R (R Z7795 u64 64) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R Z753 u111 111),(R Z5011 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1803,(R Z5668 u106 106),Z1803,Z1803⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6690 u46 46) u111 111),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4221 u23 23) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),(R (R Z5266 u23 23) u87 87),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2100 57),Z5806,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3084 124),Z7220,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z404 1),Z4527,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2376,(R Z6166 u64 64),Z2376,Z2376⟩,⟨Z3331,(R (R Z7649 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4933 u15 15) u23 23) u87 87),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1592,Z5524,Z1592,Z1592⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6492 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R Z5030 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5694,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R Z2857 u87 87),(R Z6805 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z901 86),(R (R Z5197 u23 23) u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u40 Z1925 40),Z5727,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2933 121),(R Z6945 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4297,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1221 86),(R (R Z5288 u23 23) u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2208,Z5839,Z2208,Z2208⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7412,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4588 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨Z2454,(R Z6292 u64 64),Z2454,Z2454⟩,⟨Z3388,(R Z7701 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z686 78),(R Z4962 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4081 u15 15) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5220 u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u57 Z2953 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z316,Z4397,Z316,Z316⟩,⟨(R u121 Z1274 121),(R (R Z5309 u23 23) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨Z3209,(R (R Z7452 u30 30) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z545,Z4660,Z545,Z545⟩,⟨Z1464,(R Z5465 u106 106),Z1464,Z1464⟩,⟨Z2507,Z6354,Z2507,Z2507⟩,⟨Z3446,(R (R Z7753 u30 30) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z702 78),(R Z4995 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1761,Z5583,Z1761,Z1761⟩,⟨(R u117 Z2752 117),(R Z6628 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4195 u23 23) u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1023,(R (R Z5250 u23 23) u87 87),Z1023,Z1023⟩,⟨(R u40 Z2047 40),Z5789,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z3015 57),(R Z7128 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4497,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1328,Z5362,Z1328,Z1328⟩,⟨(R Z2318 u46 46),(R Z6062 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3298,(R Z7535 u46 46),Z3298,Z3298⟩⟩,⟨⟨(R u68 Z586 68),Z4732,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 Z1535 86),Z5489,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2611,(R Z6434 u46 46),Z2611,Z2611⟩,⟨Z3563,(R (R Z7814 u46 46) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z5015 u15 15) u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨Z2806,(R (R Z6706 u64 64) u111 111),Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4228 u23 23) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1116 86),(R (R (R Z5270 u23 23) u87 87) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2126 121),Z5813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3088 124),(R Z7245 u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4536,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,Z5395,Z1367,Z1367⟩,⟨Z2388,Z6182,Z2388,Z2388⟩,⟨Z3351,(R Z7657 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z633 78),(R Z4941 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5530,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6502,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R Z5035 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u116 Z2903 116),(R Z6838 u64 64),(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u23 23),(R (R Z5206 u23 23) u87 87),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1968,Z5732,Z1968,Z1968⟩,⟨(R u121 Z2937 121),(R Z6981 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 Z257 86),Z4340,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u57 Z1239 57),(R (R Z5293 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z5846,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7430 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z517,Z4600,Z517,Z517⟩,⟨(R u32 Z1399 32),Z5446,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u40 Z2472 40),Z6306,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3415,(R Z7711 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z690 78),(R Z4968 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5559,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4091 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2026 u104 104),(R Z5760 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7042,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z330 u87 87),Z4416,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1280 121),Z5323,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u60 60),(R Z5989 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3234 u64 64),(R Z7460 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4676,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1472 u30 30),Z5474,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6370,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z734,(R Z5000 u15 15),Z734,Z734⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R Z6650 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4206 u23 23) u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5256 u23 23) u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u40 Z2055 40),Z5795,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7148 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4509,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5374 u106 106),Z1336,Z1336⟩,⟨Z2326,(R Z6100 u64 64),Z2326,Z2326⟩,⟨(R Z3314 u96 96),(R (R Z7596 u30 30) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),Z5498,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2639,(R Z6453 u30 30),Z2639,Z2639⟩,⟨Z3575,(R (R Z7829 u46 46) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5020 u15 15) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1822 4),Z5685,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2817 53),Z6734,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4238 u23 23) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1120 86),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2157 u46 46),Z5819,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z7286 u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4552,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,Z5399,Z1376,Z1376⟩,⟨(R Z2395 u106 106),Z6206,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3357,(R Z7666 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z638,(R Z4947 u15 15),Z638,Z638⟩,⟨(R Z1605 u87 87),Z5534,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u116 Z2715 116),(R Z6530 u64 64),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3633⟩,⟨⟨Z859,(R Z5041 u15 15),Z859,Z859⟩,⟨(R u53 Z1888 53),(R Z5713 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2917 57),(R Z6855 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31428 ok31428)
