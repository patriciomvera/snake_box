import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 1144008873956327468) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 6051252713483388846100) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 140754333843470) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792662171752) (lf 828750298675085344) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182836929063844724740) (lf 12080685108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 9371927873127721943092) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1022420480646676518) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 846773493277622320) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776339) (lf 119855827861588) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 139650460008506) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105505) (lf 127558583386206) (lf 2105505) (lf 2105505)) (node (lf 3326223) (lf 104459913625662) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 1026920781202620470) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681115943860034904068) (lf 9372026978707803340900) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 7231970434992514236436) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 94568604278828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288653839) (lf 112161729380396) (lf 3288653839) (lf 3288653839)) (node (lf 13758980293) (lf 1022405086409916438) (lf 13758980293) (lf 13758980293)) (node (lf 958515) (lf 6789149506826970382372) (lf 958515) (lf 958515))) (node (node (lf 100615985504407) (lf 12214255621) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 8486421108292781178934) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 96763667775536) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131196) (lf 972874282710007856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684796045) (lf 14362386518) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 8855473095452583051340) (lf 8389107757) (lf 8389107757)) (node (lf 107598382910851810972958756) (lf 6789149493632830849036) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3178785))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 113260301549646) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1022399588180606988) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501005) (lf 828744801116946454) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 1294471) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 9298239971626505338924) (lf 7583703057) (lf 7583703057)) (node (lf 16040714439) (lf 1022421579353014298) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 140748494962724) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 1044959920468590648) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106302) (lf 8560145035292481929272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014031999119) (lf 1135032459483644004) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341883) (lf 126457662455886) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 1153003977508569102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522861))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1144031963700510806) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 140747823874074) (lf 7584211023) (lf 7584211023))) (node (node (lf 1450129) (lf 11543085061) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 1080977173958426768) (lf 1044959918857977888) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 138554908639412) (lf 1153025969352065062) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7969822190145161576596) (lf 1080976069681348684) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717040857240) (lf 8043744288718243676218) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020317460381850) (lf 124807723843652) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 1153025970828460092) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796011678) (lf 1144039658134208596) (lf 139650796011678) (lf 139650796011678)) (node (lf 62129454227529) (lf 8560117990604973473806) (lf 62129454227529) (lf 62129454227529)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 927840489888661556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 9371972930014716657754) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 6789140490831622602772) (lf 909411) (lf 909411))) (node (node (lf 5033385995) (lf 3473789) (lf 5033385995) (lf 5033385995)) (node (lf 130303739076749) (lf 9297969755648862617644) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 1022408384810631188) (lf 13893197963) (lf 13893197963)) (node (lf 17248952559) (lf 1153024869437767712) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268876947) (lf 1135006070465789959) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447573) (lf 126455917625396) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1022435873809694758) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7305766433879904206896) (lf 2056411) (lf 2056411))) (node (node (lf 120409073901723) (lf 1089620) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 981896874993287244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 6493893502061884063756) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 140750642446404) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 927843788423544890) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 131956831289446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 855765299235373076) (lf 1859755) (lf 1859755))) (node (node (lf 11610988683) (lf 102265185689658) (lf 11610988683) (lf 11610988683)) (node (lf 2886000655) (lf 11543412780) (lf 2886000655) (lf 2886000655)) (node (lf 13758931085) (lf 1022420479572934678) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 1135007170716205110) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 981884780365381686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 124806381682736) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 140749300269104) (lf 2089087) (lf 2089087))) (node (node (lf 103364831690892) (lf 1080983766396960858) (lf 103364831690892) (lf 103364831690892)) (node (lf 139100906021045) (lf 139651667968076) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 1153018271025725452) (lf 134705812644005) (lf 134705812644005)) (lf 3359011))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 13825720398) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 1022408384273760268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980517101) (lf 1153030366324899862) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731789) (lf 810742499986800684) (lf 2214731789) (lf 2214731789)) (node (lf 131953275011240) (lf 9372080991117006307372) (lf 131953275011240) (lf 131953275011240)) (node (lf 1071970524325265550) (lf 1044959918455324698) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1728691) (lf 7010555472807673069606) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 1080966174210916410) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651826838) (lf 112162668904506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52233044189211) (lf 1022424880169648188) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304359002353) (lf 8560172056890246201400) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 855771900802154638) (lf 15435874309) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228341815) (lf 9372081009808703979598) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288199) (lf 1153009475066789902) (lf 135805324288199) (lf 135805324288199)) (lf 3457327))) (node (node (node (lf 1187973) (lf 3457393) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 1135026963469008986) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 1022407284896333838) (lf 1646789) (lf 1646789)) (node (lf 909415) (lf 6789149504627947126816) (lf 909415) (lf 909415))) (node (node (lf 1812127763) (lf 1135001673158066220) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9298086853637220974644) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1022418281489170468) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6936804530807277813808) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574753816586) (lf 1135019265209892940) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 9371909862027747311674) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 1022435875957178438) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211529) (lf 1153029269363392572) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 17046741118) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 16107044948) (lf 4228325425) (lf 4228325425)) (node (lf 128108608659625) (lf 1153025967741452302) (lf 128108608659625) (lf 128108608659625)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3539277) (lf 548899) (lf 548899)) (node (lf 6912663591) (lf 12080889908) (lf 6912663591) (lf 6912663591)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 7010555462912068419604) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 837764094328520748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1022424877485293588) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 7305793446681575456800) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 837769595174993974) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 140752723427366) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 8560145030894435418160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805797005) (lf 139646433132549) (lf 10805797005) (lf 10805797005)) (node (lf 4094124085) (lf 8486466156383682871372) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 7969660049559096819724) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 140750776664134) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 12483543098) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 138554572243056) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 6789140491931134230550) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 117658348478550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567661961230) (lf 117659287601196) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 52232104534087) (lf 124804636835862) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023669) (lf 7305739405685070168100) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 918836587625283642) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505339063) (lf 1144014369366638646) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 1022420481854636088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 7231970454783723536440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615247) (lf 1135026961925505114) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685058221) (lf 1135020364117213262) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 1153022669072302092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941))) (node (node (node (lf 139271) (lf 3424615) (lf 139271) (lf 139271)) (node (lf 368683) (lf 125354929586260) (lf 368683) (lf 368683)) (node (lf 8486466157489704943750) (lf 1022421578413490188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 7010510430214329516058) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 918828891043889196) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 9297978767246163886132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1974479) (lf 1022418281220735008) (lf 1974479) (lf 1974479)) (node (lf 8389566549) (lf 6936804525309719674918) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 113262180548666) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 124807186989116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304291885296) (lf 1153030368606601272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805829785) (lf 1135033558995271782) (lf 10805829785) (lf 10805829785)) (node (lf 105015911309471) (lf 1135024762163740756) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 7305658328797149446158) (lf 135805189808295) (lf 135805189808295)) (lf 3473717))) (node (node (node (lf 1253521) (lf 3391859) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1144039660281905252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1908937) (lf 1022421578547707918) (lf 1908937) (lf 1908937)) (node (lf 16175194343) (lf 7969786161343779700768) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 918833289090400308) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1080962874132299828) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 1022425978070679588) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 828759094768107568) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 113258758045774) (lf 10671579275) (lf 10671579275)) (node (lf 32439015923739) (lf 9371927876426256826426) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 140752723689542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 103360401997884) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552483) (lf 810742501530304556) (lf 95119098552483) (lf 95119098552483)) (node (lf 4094107681) (lf 1144052852273938516) (lf 4094107681) (lf 4094107681)) (node (lf 132506789388457) (lf 8560181040999756775438) (lf 132506789388457) (lf 132506789388457)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 927841589400289334) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056429) (lf 7969822183543728963604) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 3288686631) (lf 8855274919476792344620) (lf 3288686631) (lf 3288686631)) (node (lf 12249124504285601153092) (lf 124804502634516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9445818464107210014896) (lf 972865486751203360) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777044238889312262) (lf 981884783251111990) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759956) (lf 102266795671606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1022421580829409328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088509751603462204) (lf 882802290296651824) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12684845197) (lf 981902375571374166) (lf 12684845197) (lf 12684845197)) (node (lf 68723570860085) (lf 9371927886321861476428) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 6789122472035066576908) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 140751984640088) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 981896879556739148) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 124805710831654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 1153018271696814102) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600770206283894702214) (lf 131951999623280) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 401453) (lf 125355869110316) (lf 401453) (lf 401453)) (node (lf 12322920488879339946054) (lf 1022408385213284378) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007219) (lf 846766896207855652) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 102263641767994) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 1022425979412856888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358953151) (lf 1153024871048380472) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282383) (lf 15301910628) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 119860592590926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 140746884349964) (lf 1892455) (lf 1892455)) (lf 3375405))) (node (node (node (lf 335897) (lf 3359083) (lf 335897) (lf 335897)) (node (lf 12550774955) (lf 138549069316180) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 124803965747212) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 792718203121172506) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (node (lf 1679505) (lf 1022425977802244128) (lf 1679505) (lf 1679505)) (node (lf 7852433461) (lf 7010609516003201613862) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 112159246417996) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974313) (lf 1080966172667183162) (lf 101717107974313) (lf 101717107974313)) (node (lf 137453652033738) (lf 1022424880303865918) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326211) (lf 101161378742328) (lf 3326211) (lf 3326211))) (node (node (lf 87650737709102135901454371) (lf 16107233392) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015844192414) (lf 1135026961187029076) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870067985174806694) (lf 7010555459613533536270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473719))) (node (node (node (lf 1646745) (lf 3252619) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 1144046257351671920) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 124804099964942) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 6936804522011184791584) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 981883683873701940) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 117659824472116) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 1044959919126413348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 7231970450385677025328) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 13825515598) (lf 14698111123) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 9371972912422530613306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576329145188302926) (lf 140752723837016) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3162383) (lf 140750105591868) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 981879287370694700) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441185969646010400) (lf 125358687682646) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1049465172316979368) (lf 140747018584078) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 819754098831573044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 9372081014206750490710) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 6789122476433113088020) (lf 1007725) (lf 1007725))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 810742496564248620) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 1022399588717477908) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1153022670414479392) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981044251920580612) (lf 12080021511) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 8486529193584326639668) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1022421580158320678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 8560136023695180660784) (lf 1007675) (lf 1007675))) (node (node (lf 120407194820755) (lf 125353251864660) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 9372080998813587701818) (lf 105015911211163) (lf 105015911211163)) (node (lf 17181638816) (lf 17181728862) (lf 17181638816) (lf 17181638816)) (node (lf 3178773) (lf 1044939574134685758) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1035927980457377846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311491) (lf 138553766936676) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 7969840197942238478356) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 94568604295212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485351) (lf 9371864818334892130348) (lf 7449485351) (lf 7449485351)) (node (lf 13758980237) (lf 1022407285433204758) (lf 13758980237) (lf 13758980237)) (node (lf 1007735) (lf 1153012775078117412) (lf 1007735) (lf 1007735))) (node (node (lf 118208171548823) (lf 12214902838) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 124806381666352) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975676) (lf 972874282844225584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701211852940) (lf 14362402902) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570810925) (lf 126457528238156) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 6936768482219049484300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211553))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 963883580558852174) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 1022401787203895308) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 1153022669743390742) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 138549069389948) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833321) (lf 9372026947921477763116) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893165199) (lf 1022424877887946778) (lf 13893165199) (lf 13893165199)) (node (lf 2056371) (lf 140748494979108) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 140749837197368) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619838) (lf 1153025970560024632) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 720663361889681550) (lf 1144039658604183652) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359023))) (node (node (node (lf 1253511) (lf 3375473) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1035947771666677850) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646791) (lf 1022399588314824718) (lf 1646791) (lf 1646791)) (node (lf 925807) (lf 6789140497428692369440) (lf 925807) (lf 925807))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 9298077846437966217268) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 140752723378208) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1153030367398641702) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 13690830853) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 8855401027962940342330) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 124807723860036) (lf 51133398294605) (lf 51133398294605)) (node (lf 3547567) (lf 7969876248729490063420) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (node (lf 1144019321196298398) (lf 15435874388) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108807456308923179341512744) (lf 1153022669206519822) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 8412526040113757855876) (lf 98966650388532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 738671708923527188) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 1022413882368851988) (lf 14698504387) (lf 14698504387)) (node (lf 16175194289) (lf 7969849211738563002400) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147925139) (lf 1135006071204577332) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721043) (lf 124805710577702) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056379) (lf 7969849220534656024624) (lf 2056379) (lf 2056379))) (node (node (lf 120409073868947) (lf 688135) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 1026932871938080844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 6789041407241773760524) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 140750642462788) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 102265185271866) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878448541828) (lf 138553901154406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056363) (lf 8560145015501272629268) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 112160790339660) (lf 13758472331) (lf 13758472331)) (node (lf 4228177935) (lf 1135001672419541036) (lf 4228177935) (lf 4228177935)) (node (lf 15906480269) (lf 1022424877619511318) (lf 15906480269) (lf 15906480269)) (node (lf 811059) (lf 792723700679311396) (lf 811059) (lf 811059))) (node (node (lf 118209782145171) (lf 1144014369836744758) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 1035927976699134006) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108004270019068102) (lf 1044959919931719728) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975096895) (lf 140749300285488) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 103364428988556) (lf 14630469637) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107373) (lf 9372081008709192351820) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 7305739392490930634764) (lf 128108474179749) (lf 128108474179749)) (lf 3457315))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 1144027565653999694) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1022413881831981068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 82469681070102) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 819749699107340332) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 7527091336166825705524) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1695949) (lf 1022407286104293408) (lf 1695949) (lf 1695949)) (node (lf 9224480056518695862450) (lf 792724800056721446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 12482723845) (lf 5973155865) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 9371864826031473524794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 1022425979681292348) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067261) (lf 1153029269094957112) (lf 17249067261) (lf 17249067261))) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 981902372551442516) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 6789140487533087719438) (lf 135805324288167) (lf 135805324288167)) (lf 3522863))) (node (node (node (lf 1253509) (lf 3482023) (lf 1253509) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 1144034162723766362) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 1153012774809681952) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 1144008872278605868) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9371873829932193398836) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 1022420480512458788) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 7010591507102250238000) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265106) (lf 1135019265344110668) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638710399003) (lf 8855419042361449857082) (lf 34638710399003) (lf 34638710399003)) (node (lf 1567303803656110156) (lf 124807858061382) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3227913) (lf 1153030368875036732) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 17046683655) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 1144046255204073556) (lf 4228325409) (lf 4228325409)) (node (lf 132506789404873) (lf 7305793436785970806798) (lf 132506789404873) (lf 132506789404873)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1144013272002838580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150531) (lf 138553095848026) (lf 55530505150531) (lf 55530505150531)) (node (lf 109412288176133264657432618) (lf 792714904452071444) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3408255) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 7896044227642150830124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1022425976996937748) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 882793494069411872) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10256632912558071889926) (lf 927841587722567734) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1022418282294476848) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675216444) (lf 1153025970023153712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12684894363) (lf 139646903238740) (lf 12684894363) (lf 12684894363)) (node (lf 4094124077) (lf 117661435084876) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 1153002877862707212) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 140750776680518) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1135009371282964538) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 139654083887216) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 6936714444521079078934) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 119857371365381) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11142328850567661928462) (lf 119858310889516) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 43435743043599) (lf 124804636852246) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056437) (lf 828752497564123172) (lf 2056437) (lf 2056437))) (node (node (lf 7896026202252887867526) (lf 927843786745823290) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270018969750) (lf 855785090914435128) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902398014) (lf 7305757431078695960632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282395) (lf 1144034161046044762) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 1144027563506171982) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 846753702068322316) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709))) (node (node (node (lf 204817) (lf 3457383) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 126454441230420) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 1022424876948422668) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 6789194537325686030362) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 927836090164428844) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 7527109350565335220276) (lf 1466419) (lf 1466419)) (node (lf 1695889) (lf 1022420480244023328) (lf 1695889) (lf 1695889)) (node (lf 8389566517) (lf 7231952430489609371686) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 3825655849) (lf 9298086856935755857978) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 1044959920737026108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 972878680756518968) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 1144040758115811430) (lf 1319065) (lf 1319065)) (node (lf 140200551866551) (lf 1144031961552699476) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 747675609643401230) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869))) (node (node (node (lf 1384593) (lf 3424627) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 1080990365010231398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638143177) (lf 1022424877082640398) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 792721501521838112) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 98965106884660) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 12080283700) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1022435873675477028) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 8560118009296671146032) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550660251) (lf 963883579015348302) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 8486529196882861523002) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451407) (lf 124809066020952) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 1044938474623041596) (lf 3244301) (lf 3244301))) (node (node (lf 99517145063587) (lf 837764099294576684) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094042145) (lf 119861129461846) (lf 4094042145) (lf 4094042145)) (node (lf 1080992019110461640) (lf 1153030365788028942) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 819747502366670982) (lf 100066162016310) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926090784102505085681668) (lf 9298194966416557129828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 828743701471100948) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228259883) (lf 102266124582956) (lf 4228259883) (lf 4228259883)) (node (lf 12249124496039062568972) (lf 1044959918052671508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974965) (lf 87967239208992) (lf 974965) (lf 974965))) (node (node (lf 87421443301523) (lf 1035927978779656246) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 9371783759039157452854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1022424879364341808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 1153029268558086192) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805747853) (lf 1026938371845161046) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 8855464088253328293964) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328208785445) (lf 720652912367501324) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195163) (lf 17180639324) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1035940075085283404) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 127558583541864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501029) (lf 6936804516513626652694) (lf 8389501029) (lf 8389501029))) (node (node (lf 927820697673220230) (lf 131951999639664) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703085) (lf 126455380754476) (lf 7583703085) (lf 7583703085)) (node (lf 12322920488879339945998) (lf 1022413882771505178) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023651) (lf 1153024869706203172) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 1022435875017654328) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 7969849224932702535736) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421577519247) (lf 15301640199) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564735) (lf 9298140911126400680014) (lf 1564735) (lf 1564735)) (node (lf 65428391796839) (lf 1153049057351761932) (lf 65428391796839) (lf 65428391796839)) (lf 3391789))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 139648580960340) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 124803965763596) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1153018271965249562) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 981879285827190828) (lf 1187981) (lf 1187981)) (node (lf 12282405043) (lf 9297996781644673400884) (lf 12282405043) (lf 12282405043)) (node (lf 16174915729) (lf 1022435873407041568) (lf 16174915729) (lf 16174915729)) (node (lf 16980549861) (lf 1153024869840420902) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 963882479503720524) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974297) (lf 12482936890) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453652033690) (lf 1044959920871243838) (lf 137453652033690) (lf 137453652033690)) (node (lf 3416479) (lf 140749837140024) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1135039056419192944) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044470) (lf 1144034160575987796) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 792711605917188110) (lf 1908841) (lf 1908841)) (lf 3522871))) (node (node (node (lf 1646761) (lf 3449251) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 16912728188) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107553867) (lf 124804099981326) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 7010591498306157215776) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 1035926879402246196) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 9298122882434240004148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076869) (lf 140752723410980) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 7305757426680649449520) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 1135020364855738446) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145188270158) (lf 15234482268) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3211535) (lf 1153049060572987452) (lf 3211535) (lf 3211535))) (node (node (lf 99517413531813) (lf 1080958479173025836) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969645944864) (lf 126458199326806) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1080992019110232232) (lf 1153049057485979662) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260741))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 837768497341087796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 8486529214475047567450) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 6936696429023057936404) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 1022405086275698708) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992432) (lf 846764697050382368) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840614172431630340) (lf 12080701492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632852) (lf 1022424878693253158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072827) (lf 1153024870511509552) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776331) (lf 125353386082388) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 113263388508236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 140753059471464) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 140750239809598) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 12215107638) (lf 1384489) (lf 1384489)) (node (lf 918844288368394372) (lf 139653278580836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 846758099980615700) (lf 1958059) (lf 1958059))) (node (node (lf 9887797121270128132100) (lf 98966650789940) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228259855) (lf 113261241024556) (lf 4228259855) (lf 4228259855)) (node (lf 112713566560397) (lf 1022408384944848918) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 6789194542823244169252) (lf 974947) (lf 974947))) (node (node (lf 118209782161559) (lf 12214919222) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 113261912113206) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 96765278388272) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606910140) (lf 1153040263674527792) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87971266199692) (lf 1135024762902249558) (lf 87971266199692) (lf 87971266199692)) (node (lf 103916399665325) (lf 131955086458956) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132933) (lf 792710506405560332) (lf 130307766132933) (lf 130307766132933)) (lf 3244321))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 981897979068366926) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1022405085738827788) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 1153024868766679062) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 138549069406332) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 138550008840236) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714383) (lf 1022425977399590938) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 1026922978682372154) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 140752723574840) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118554302) (lf 7969876246530466807864) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771900802187414) (lf 1144039658738401380) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341879) (lf 138552290541646) (lf 8523341879) (lf 8523341879)) (node (lf 131407277777095) (lf 6493974567954688507918) (lf 131407277777095) (lf 131407277777095)) (lf 3408175))) (node (node (node (lf 1384583) (lf 3408241) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1080983767940464730) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 1022401787338113038) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 6936714450018637217824) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9371864822732938641460) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 1022408385884373028) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 91265774092326) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 13691297868) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040758936) (lf 117660227125306) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725718605909) (lf 1044959921273897028) (lf 68725718605909) (lf 68725718605909)) (node (lf 3383707) (lf 882808887232200764) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358193) (lf 1135033558256894036) (lf 4228358193) (lf 4228358193)) (node (lf 132506789404901) (lf 1153024868229808142) (lf 132506789404901) (lf 132506789404901)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 963869286907691060) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 9298194960918998990938) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 8560027921910960783380) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 1022418280415428628) (lf 14698504331) (lf 14698504331)) (node (lf 17248952557) (lf 855771896305139744) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147957909) (lf 1144013270325116980) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 124805710594086) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 855780692398161968) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 1106004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227823600260169882) (lf 13690896460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 1152999579327774732) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 1153049061109858372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 981886983952089146) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878649892996) (lf 139653412798566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 140747421220884) (lf 1663147) (lf 1663147))) (node (node (lf 11611021453) (lf 113260301967438) (lf 11611021453) (lf 11611021453)) (node (lf 7449600039) (lf 1144008871808499756) (lf 7449600039) (lf 7449600039)) (node (lf 1062962225558880396) (lf 1022425977131155478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 1153018272636338212) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 1144014369970962486) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 1080963973643927606) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 140752723509296) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826438225983) (lf 1153049059767681072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103364831641740) (lf 14630821978) (lf 103364831641740) (lf 103364831641740)) (node (lf 139100906021037) (lf 963883575726997582) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 828739303558807564) (lf 134705543946405) (lf 134705543946405)) (lf 3178789))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 117658348077140) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 1022418279878557708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 140747555438614) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 837764097616855084) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011216) (lf 8043600170231632674868) (lf 131953275011216) (lf 131953275011216)) (node (lf 16174932173) (lf 1022408385615937568) (lf 16174932173) (lf 16174932173)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 12483338298) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 8043708259921224646714) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1022435875286089788) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067249) (lf 7969885253729721565240) (lf 17249067249) (lf 17249067249))) (node (node (lf 158331889188880) (lf 15436144742) (lf 158331889188880) (lf 158331889188880)) (node (lf 8523341883) (lf 1026938369496236116) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 1153011674090078222) (lf 128108608413863) (lf 128108608413863)) (lf 3375413))) (node (node (node (lf 1384581) (lf 3539313) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1035953269224816740) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 1040495) (lf 6789194540624220913696) (lf 1040495) (lf 1040495))) (node (node (lf 10403094675) (lf 837768495663366196) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 981883680853753908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586579) (lf 1022421580024102948) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 7969822198936891752496) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064576834265098) (lf 1144026464464650316) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638576115739) (lf 119859250413626) (lf 34638576115739) (lf 34638576115739)) (node (lf 1567320846287716436) (lf 124807858077766) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3260681) (lf 972880879779774524) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 17046757502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 16912449620) (lf 4228259873) (lf 4228259873)) (node (lf 132506789404841) (lf 8560172033800502018062) (lf 132506789404841) (lf 132506789404841)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 100616656707747) (lf 837769596852715574) (lf 100616656707747) (lf 100616656707747)) (node (lf 46734412161093) (lf 139652607492186) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958125) (lf 1153018271562596372) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458688525) (lf 1022435872601735188) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145137) (lf 8560172043696106668064) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256777027746147745798) (lf 100064484294710) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 9372080995515052818484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470535) (lf 1022420481317765168) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020088513050138345532) (lf 7969876242132420296752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10403094669) (lf 139646433132551) (lf 10403094669) (lf 10403094669)) (node (lf 8389107771) (lf 8412697194487219961932) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 6789077436038792790028) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 1153049061244076102) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3195229) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1144016570537721914) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 9372081028500401651824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 6936768487716607623190) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 119857371365383) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567259275278) (lf 9298140892434703007788) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 52232104534031) (lf 1044959918186889238) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007267) (lf 1153022670682914852) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551489900678) (lf 927843786880041018) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 119858981978166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1022421581366280248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544365527102) (lf 846777891189915704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357582479) (lf 1035953267547095140) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 117661569302606) (lf 16980091061) (lf 16980091061)) (node (lf 9003056068993060733092) (lf 1153024868095590412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861))) (node (node (node (lf 335889) (lf 3539303) (lf 335889) (lf 335889)) (node (lf 483371) (lf 131951999451220) (lf 483371) (lf 483371)) (node (lf 4899528773) (lf 1022425976460066828) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 6936768489915630878746) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187983) (lf 963864887183458348) (lf 1187983) (lf 1187983)) (node (lf 3691421747) (lf 837768492375031860) (lf 3691421747) (lf 3691421747)) (node (lf 1679561) (lf 1022421579755667488) (lf 1679561) (lf 1679561)) (node (lf 7852564565) (lf 8560118003799113007142) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1144016568860000314) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 9371873833230728282170) (lf 3825639449) (lf 3825639449)) (node (lf 104576584816600607743361050) (lf 140752723607612) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 972878680890736696) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 1144040758250029158) (lf 1319057) (lf 1319057)) (node (lf 140200551866527) (lf 1026940568519524436) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1153012773601722382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183))) (node (node (node (lf 1646737) (lf 3473779) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 15436333158) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1022425976594284558) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 792721501656055840) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 963869285364187188) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 1135006070466052148) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 124805576359972) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 1153022671488221232) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698143899) (lf 981897977524863054) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550665754) (lf 8855464078357723643962) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 124809066037336) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 140750105575484) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 94568603877420) (lf 99517413499043) (lf 99517413499043)) (node (lf 3825606689) (lf 9298140915524447191126) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110461608) (lf 1153040261392826382) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 963870386419318838) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 9371981942711529554020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 8560117993903508357140) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 1105925) (lf 1155085) (lf 1155085)) (node (lf 3288686607) (lf 9297996777246626889772) (lf 3288686607) (lf 3288686607)) (node (lf 12249124504285601153036) (lf 140752723279892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958563) (lf 140748226527264) (lf 958563) (lf 958563))) (node (node (lf 100615582834835) (lf 1080963975053443126) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 7600977392753112088630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1022425978875985968) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224653501) (lf 891809489551409200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684894357) (lf 1035945571099918422) (lf 12684894357) (lf 12684894357)) (node (lf 4094074925) (lf 125358016593996) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 738667311011233804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 140753058463836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 13691502668) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1022395190134030348) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693645) (lf 7305739397988488773654) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394321764486) (lf 1294341) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 925745) (lf 9371981911925203976236) (lf 925745) (lf 925745)) (node (lf 13893198023) (lf 1022418280818081818) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 855774095328395300) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 963872583899070522) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322647) (lf 9371972910223507357750) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549287205854838808) (lf 124806918537272) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140204310388927) (lf 855785090444673080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031895) (lf 15301927012) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341815) (lf 125358150811726) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (lf 3440941))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 981902377114878038) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 1153022670011826202) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1080958477495304236) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 1974473) (lf 124805307924512) (lf 1974473) (lf 1974473)) (node (lf 16980549813) (lf 855775194840023078) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563942553) (lf 981896877879017548) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 1135009369000935482) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 137453651968154) (lf 1022425980218163268) (lf 137453651968154) (lf 137453651968154)) (node (lf 3449251) (lf 140749837156408) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 1135039056553410672) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298398) (lf 15301640276) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454243941) (lf 1153018271159943182) (lf 62129454243941) (lf 62129454243941)) (lf 3227961))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 17046945918) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 1044959917650018318) (lf 13893214411) (lf 13893214411)) (node (lf 1144046262788341966) (lf 7305739403486046912544) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 1080962875676033076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 119858847760436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076821) (lf 1022413883576811558) (lf 51133264076821) (lf 51133264076821)) (node (lf 1024123) (lf 7969840213335401267248) (lf 1024123) (lf 1024123))) (node (node (lf 14698111115) (lf 117656804573268) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559979) (lf 131953878499386) (lf 105016045559979) (lf 105016045559979)) (node (lf 2105561) (lf 127558583386204) (lf 2105561) (lf 2105561)) (node (lf 3244303) (lf 891817185998585918) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 11544018988) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441185969377509408) (lf 131955757547606) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1080992018976014504) (lf 5903633724897170210836) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 918833290633904180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 125358956118106) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 720657310548230164) (lf 892971) (lf 892971))) (node (node (lf 2885902347) (lf 3441021) (lf 2885902347) (lf 2885902347)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 1022407285298987028) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171696) (lf 846764697184600096) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10182981059645284720644) (lf 1135006070465789957) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 9371972909123995729972) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1022425978204897318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 7231979457584931782704) (lf 2089211) (lf 2089211))) (node (node (lf 120407194820747) (lf 688133) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 963882476215369804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 5903597691702104670220) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1153030369411907652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1144014371514466358) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 9372081021903331885156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 1153024868632461332) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270329483268) (lf 98966650806324) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449485327) (lf 1080958476085788716) (lf 7449485327) (lf 7449485327)) (node (lf 15906480325) (lf 1022413882503069718) (lf 15906480325) (lf 15906480325)) (node (lf 974931) (lf 6936768495413189017636) (lf 974931) (lf 974931))) (node (node (lf 100615985488019) (lf 1135007170581987382) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 9298086854736732602422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 96763667791920) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703804) (lf 96763332231216) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364831690900) (lf 1144031962022789206) (lf 103364831690900) (lf 103364831690900)) (node (lf 12685107381) (lf 138552156323916) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644037) (lf 792710506539778060) (lf 134705812644037) (lf 134705812644037)) (lf 3277089))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 1035941174596911182) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 1022407284762116108) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 855766398747000854) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 139649520484396) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 124804905287706) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 6936768496512700645414) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 1080966174076698682) (lf 3825475609) (lf 3825475609)) (node (lf 9076626847213796245654) (lf 8043699252721969889338) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1022421581634715708) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678910) (lf 882806688208945208) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771900802187406) (lf 1080990363466727526) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1040447) (lf 139651802185806) (lf 1040447) (lf 1040447)) (node (lf 131407277777063) (lf 6789122473134578204686) (lf 131407277777063) (lf 131407277777063)) (lf 3440943))) (node (node (node (lf 1646727) (lf 3441009) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 14631026778) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 1022405085873045518) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 1153011675298037792) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 1135001673023848492) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 113261777895476) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1022413883442593828) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 140748629180454) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707979) (lf 13691314252) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716906541208) (lf 9298122885732774887482) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718605901) (lf 140752723673156) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 882808887366418492) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 17046683653) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358177) (lf 1144040757645852756) (lf 4228358177) (lf 4228358177)) (node (lf 128108608659657) (lf 855762000700489742) (lf 128108608659657) (lf 128108608659657)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1035926880945750068) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 9371981937213971415130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 6936768486617095995412) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 7600896322462261133356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 1022420479438716948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177905) (lf 1153025968949411872) (lf 16175177905) (lf 16175177905))) (node (node (lf 810731505810817156) (lf 1144013270459334708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 9372026952319524274228) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317923927) (lf 1044959919260631078) (lf 65427317923927) (lf 65427317923927)) (node (lf 14020088513050675347548) (lf 855780692532379696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805797013) (lf 138547525812308) (lf 10805797013) (lf 10805797013)) (node (lf 1548349) (lf 1144026463994544204) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1153040265150922822) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1080966175754420282) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 9372081023002843512934) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 6789122477532624715798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758734477) (lf 10604306516) (lf 13758734477) (lf 13758734477)) (node (lf 11142328850567661961254) (lf 8855401020266358947884) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1695823) (lf 1022435872735952918) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7231952429390097743908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6715326495144419672198) (lf 918836587491065914) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 12214501430) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 140754334122032) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544902529118) (lf 7010609525898806263864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357615255) (lf 14630838362) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091067) (lf 13825114190) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 8560117989505461846028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 119857371365460) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 1022420478901846028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 140747555454998) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 131953274978448) (lf 100067638165556) (lf 131953274978448) (lf 131953274978448)) (node (lf 1695945) (lf 1022413883174158368) (lf 1695945) (lf 1695945)) (node (lf 8389566565) (lf 1153018272770555942) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 12483354682) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 8855364999165921312826) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961290) (lf 124807186972732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050865) (lf 891813887597920312) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319071) (lf 1135033558861054054) (lf 1319071) (lf 1319071)) (node (lf 8523341879) (lf 14362001492) (lf 8523341879) (lf 8523341879)) (node (lf 131407143297191) (lf 6789149494732342476814) (lf 131407143297191) (lf 131407143297191)) (lf 3424565))) (node (node (node (lf 1646725) (lf 3359091) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 15302115428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777865) (lf 1022418280012775438) (lf 1777865) (lf 1777865)) (node (lf 909391) (lf 6936768493214165762080) (lf 909391) (lf 909391))) (node (node (lf 12013707411) (lf 918833288956182580) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1026919677798547508) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1022424878559035428) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 828759094633889840) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579283) (lf 113255335444487) (lf 10671579283) (lf 10671579283)) (node (lf 34638576050203) (lf 9298140900131284402234) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1044959921408114758) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1153040264479834172) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1144052852743716988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 17046683732) (lf 4094107697) (lf 4094107697)) (node (lf 132506789388489) (lf 1153029266276384782) (lf 132506789388489) (lf 132506789388489)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 918834390145531958) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505183301) (lf 9372081016405773746266) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941731) (lf 7231952420594004721684) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8486340038001930223660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458639373) (lf 124804502618132) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952497) (lf 8560181050895361425440) (lf 17248952497) (lf 17248952497))) (node (node (lf 84023517546404981246148614) (lf 963870384741597238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 8043618185729653817398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1130506872374657072) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852565098911132447113276) (lf 882802290162434096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684845205) (lf 139647037456468) (lf 12684845205) (lf 12684845205)) (node (lf 33539064504365) (lf 119860458373196) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430971941) (lf 6493974566855176880140) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326231) (lf 140751984623704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 112160789921868) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 139654889193596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 7010555464011580047382) (lf 7584194637) (lf 7584194637))) (node (node (lf 711647915559436422) (lf 119857371734106) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 1022405086678351898) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007251) (lf 846766896073637924) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 102263507550266) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 9371927874227233570870) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1022424879901212728) (lf 1777753) (lf 1777753)) (node (lf 115457101795695841518534718) (lf 846777891324133432) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282391) (lf 15301640197) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091053) (lf 9298122896727891165262) (lf 16980091053) (lf 16980091053)) (node (lf 9003074083391570215076) (lf 855760901188861964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 1294420) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 1022435872064864268) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 7010555466210603302938) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 963864887317676076) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 8043618184630142189620) (lf 3959857203) (lf 3959857203)) (node (lf 1974477) (lf 1022424878290599968) (lf 1974477) (lf 1974477)) (node (lf 7852564533) (lf 1153022670817132582) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 112159112200268) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1026922976333430842) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825607806998102042) (lf 140754334220348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 1153040264211398712) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833759) (lf 14630469716) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076843046387410583718) (lf 6936768483318561112078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424567))) (node (node (node (lf 1384601) (lf 3539315) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 16107421808) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 1022435872199081998) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 1153018272367902752) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 981883683739484212) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1144013269855010868) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 124805576376356) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7010609521500759752752) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 13825064965) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 125356808634426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1576312102422495310) (lf 1044959922616074328) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3293453) (lf 1044938474623057980) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565667) (lf 963864888861179948) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441185969646010416) (lf 8486529212276024311894) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8855486620552901755048) (lf 140747018567694) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 981884784928833590) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 131956697071716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 1153022669609173012) (lf 1958115) (lf 1958115))) (node (node (lf 42334217707533) (lf 1089543) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259879) (lf 8043699245025388494892) (lf 4228259879) (lf 4228259879)) (node (lf 100344827939107644646129676) (lf 1022401787874983958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958547) (lf 140748226543648) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 1080963975187660854) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 8043699250522946633782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1022435874480783408) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 1153030368069730352) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12684894349) (lf 14362001413) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 9371972922318135263308) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 1153011673955860492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277083) (lf 140753058463838) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1135019266887614540) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1022398488668962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 7969822184643240591382) (lf 7315693613) (lf 7315693613))) (node (node (lf 927828394254614662) (lf 1294469) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703085) (lf 131952938975276) (lf 7583703085) (lf 7583703085)) (node (lf 13893197967) (lf 1022420479841370138) (lf 13893197967) (lf 13893197967)) (node (lf 2023603) (lf 8560145024297365651492) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 981886982274367546) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205720621080) (lf 124806918553656) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1153061709118619886) (lf 855785090578890808) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 105014032031887) (lf 1135032459349426276) (lf 105014032031887) (lf 105014032031887)) (node (lf 516155) (lf 9298185947122674466894) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798918) (lf 7305586271203111387150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3539307) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 14362591318) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 140752723214348) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 1153024869035114522) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319057) (lf 1080958477629521964) (lf 1319057) (lf 1319057)) (node (lf 12148170915) (lf 918833285667848244) (lf 12148170915) (lf 12148170915)) (node (lf 1974417) (lf 124805307940896) (lf 1974417) (lf 1974417)) (node (lf 16443547829) (lf 855775194974240806) (lf 16443547829) (lf 16443547829))) (node (node (lf 14564139161) (lf 981896878013235276) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857256) (lf 1144016568389894202) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126020317460381850) (lf 1022435875822960708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3482023) (lf 855787289467928636) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 1144046255673950320) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044446) (lf 1135032458745249876) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243913) (lf 6936804512115580141582) (lf 62129454243913) (lf 62129454243913)) (lf 3359035))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 6862999537914772619308) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 140752723230734) (lf 13758980291) (lf 13758980291)) (node (lf 1974385) (lf 7969822190140798730272) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 9298140896832749518900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1022418281623388198) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 846773493143404592) (lf 1040507) (lf 1040507))) (node (node (lf 14698373275) (lf 119855693643860) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777825) (lf 17181728860) (lf 1777825) (lf 1777825)) (node (lf 3260687) (lf 8560181067388035842110) (lf 3260687) (lf 3260687))) (node (node (lf 125906229469349) (lf 1135001674701570092) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441184869865881632) (lf 138552827412566) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 909421) (lf 6789077440436839301140) (lf 909421) (lf 909421)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p34164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c44b875b0ebe1f8442d87c906e60abc35582b70c26417c54383b705222c44057864115c1419e14d8afd07562a1c10687010cb6416e12883c720b5419639b9063a06a0aba830c613105e21ac42e505f84a21c0482f505984a2196c82c8ad920bf0f3482dc737112e1d7c3e482b9055d41663128621070a0f44508503387a20e122e3c0af05290a6e2e781df03b60a6c58485c70cf219dc10c8ae720662c4a82bc2d906e540ce311862120b22b3c37486ff20be196c31186210c3e185439b88930eb61f84438905709c61adc2d88af3160a1b542c386af05b22b64819855ca0af2b3c31186210ac2058c2588ad92067062450844b184aa0b641bd429b8b9e00b448285b905361b8c37686e50dd62b3c5898af90cf613bc258844b08ca40cc29744b18dd62be43769063159d0a6e2dc85cf005a2414832829b161a19cc33a822116262b9c2ba8af914221bec277812d20c214bc232844a8537415c58885b90b9e076c33f829b20ce1b34367905b16090a6e82b8b1120ca18d437e85890b9e077c32d820d1102220c3b2875b0f86213442c888f10ca170c14d8b1320be1cc214dc5890cb6083433d8ae7096e12c4343861305360aca833c5b920ae2c4431a867f0b12173c0ed865b041a419c82d8b050bba170442687651082218c83650698d6e156282dc61f0c2a416a832c5b90b9e076c30f861520ca41bc58290690bf611b483385b6a0df415c5889065161a18d42c485cf03b6196c10685dd0d9e170442687651082218c440906d8b3e18d437e865b0c4a18543888683071e098c15b906b851e2a1a834c5cf03b6187c30a85b120cf1adc8295065a0ae2c4437e85b90b12173c0ef865b041a2414339867504422c4c573905f0e6e22543ae88510b8610bc83250578b12173c0ef81db0cb6083482b85c10bb6413458285dd20ce2c32826c61f0c2a4132833c589041a196c2e781db03be415c2e1842f0b72241433a822115ce41962198af920c72844830c4ef0df604b429a505f8c4a188482f50578cb61894310884d10a21d943ae889520ae2c343398b130dfe417439b905f87760f345088ad903120e3282ec67515ce19cc58986230c4241662ba8af909de1562397c6ff0e5d415e33f85b90c3e185482b9059160a416e2d88fc30b6d4166431865b20a9415e431865b0db62c1482ac5dd0c661a02829c6230c421562828cfaf15e540c637f9030a09f139c579504d8db616c2825c56315e541264148891100d40fe0af8366a06321443ae88950e5d173e482821b043a173c37c86790cee2b9c589903f206215cc2ba8afd15f213bc29a50318cee2c4c3388b0d041a40c48248a108567196c15e82b2a09318943109049079a2b64171903ca093196c37f82bd0e6a410e44788970eca1d7c43187c9055e181c34350318dfe196c10683bb142240c41dd83d1208d410639b88970ebe1f24821503f8cee2c4c37f867915ce19c4586865b041a0cec19c903315f21b9c2ba8a11207e1cdc44988970eb61d7c41587c92082411e56c904584aa410e15e82aea08319e45738677162615d437f86250c420e340c4816315fa13a423d8556a07f189431083cd15b240f60b9838ca07720a481cc891110140de43587c8a06b1f244358896a06704b450850318f921d7c44b8734a05f176c20885990b662c12816c0eb021d40ae026821aa05321843b650278806112a18fc03d0476076c1034315862a1ae418f5025809a08f410d433186620d92811c785204321fc3d1416d89de156a0b5c16d000e05aa077c0f101de1b2a80fc2dd0709407609786fb0261406e35f86c90a5540462e68467202140660ed8204a02f0c6418a86df048e17e274bc04f081211f42244e95847a08ec1474e919d223a5c22a8e949d23116422e8e90a02b1c2c12c862e851300e414484ab016140460269010a027013411f807ca023087c016844ca01f013c233807ca01b0a04168500b831e064c18e50098336067c18e50078d260d9403c85faa00b11c434885fa8f5f21fc3d750038476400a000c009000207ac31f81eea00701340ed821ea003013411e82208fff21f43ff4fff89aa01f27fec1cf0b053fee382864f0db61c827fcc47100f93fde7f987171feb22043b287df10de0dcc30786ae9fe7180430386af06e63f5e439887b0fc5061e3848fd68307060c0c3802e9fe322443ef4fef8dfe0b64374837b1f9e1cc27f6c75b11253fae36485609fd31bfc1e6866d04aa1cd47e783769f93161c36b863f1f910fe61a783f89fcf04b429745af8b1a16ba7f2c6ff0cd611ec39786a70a9d3f8e382865509021c9c7f0c6b70abd1fc63b187f09fbf195c3934fdd8e2a181c1b94fdb884600ba7ecc70909de3f5e24385589fab121c2b04fd38da6190c1d187109fa31bfc39987350d3617fc3884fc586ea1a847e24fcf91263f3644287e09f970b5c1b94fc983d2168a7e3c4191ec93f161bb86070e213f0e23685fa9f831bfc414882b0eca1d6c44088930e1e17fc3974fbf84b20e227dec2e307c13eee27785609f731bfc33682510e623ede3098fb591260d86442885a86bf0d8403b835e9f670b641bc4fb185c60ba410f4faf8e02139c2b2854e9f5b0ae433683c707ee1cc47d5c7ed1f5322444474fa78c860e8438a4fa582fe3e8e2af86c907153e862af84f509ee00ba2fac6f50e8d17ce2f9807b0be9) (ReplayFast.packedGroup 6 0x1c3c44087651052223c7f24fed8ae611ec33586ff0d361a7c39786850a9d173e442882a843724042e781db0476080c1d5821b0b9d3766246840c831702640c5840d891600ba10dc1d1063e076c480823b0406376412c858d0e16241410e821b081a1be417185a90716174c04c840902ee00ba23fc48308fe00ba7d2c72f0d0b3fb4415440d8e16087410d86f905c60e2c3658099081a03ec01745cf841a1a142e7824f0c5a0964543865f0dfe3e945709079078e1cd481a881c9f4b0aec31c865f0dfe1c2c23b868710c61d9442c888f0c261a94508851d0e5d173e342865f0dfe41dc543908715c218dc23b85cf15fa15cc7d2876510c6220434382b720b22c4478485670e5e1a6c3875059875a195c1474fa5911e41ca2e7c6850e16173c2ba907515f1173e8438ae10c6e41dc543865f0e16074410685cf20b2376480a8b050cae2c443678fa50dfe0e3c38888831fda41ca82cc20d0b9e421c570863720ee2a1c32f86ff0c3641cc447876510c6220434086870bb60adc147838f075a41645885087a0ee2a1c32c83ab0b8d41de83b8684a10b0afc34145cf8cbe16142c6858f160a2c2437285dd0b9d420e8238894a10305cc508507f8d4e1cba83ec5910b2600ba83dcaf30caa2c443688710a0f31c2c2b98afd1422120428e50778c72197c38582bf0d0e218c3b2888f20e22be4839857315fa41d650884ef0312156a839c6ff078e1cd2838c6e70aea1cba835c889101b21ac406505b8caa1c9282cc4b30e211d7631886370c5e11f45704685a0b62b9c3ae8b090b1e197c37f870b03a2083415e83c720b21a6c37186e70dd22be4567844705c6174c2ed8685150e09641c2838f075a2c4431a87110d06418e441888510c941661e382bd0cbe1bfc1069058a0b7197c37f820d077628441e88acf057a1ba482c504d9f52218a342c6390d0a2072817c65920293f8623c86ff1e113ec627385630a9d3c761d787269e13224c3ad882b111e1d9444085670e1e1a7c2a74f078cbe3a5637f87308ebb1d745084851a0c61cc23aec9050b721d744288fb10e1608740ee903c90a30f44110475d8dca16e42c4865f0dfe0834482823d047e09041e38e9507a2088c0ee8731112a225c3ae875f10a21f242e0881d0bba2a1c582865307560a3a74ac9050b723a54372865f0dfe1c2c1068f07049e1874314862d04b20974543822305760acc788906515f217742b88b0515fa16c40c48fe09e0f24142dc8e950e1640f274ac1df05c6088a6ecc58d0ca64052310c2bb0d0d0ace37d812d068907461598b13078e074228ec5730aea2bf457c81891f75074630a81d104761474588823d0c4a18843218641150e2b84426c0af05211f8681c888e8c43185430f81d1048208ec28e8b1109660acc58990410dfa08f432d86250e62223c3b288810e220e3c14783a1150d12ce36686cf0b622c12159c51d1622074411d8241047e08f403d80730cb6189430a820d120a19ec339867715ce2c34584863505662b3c1118025005a02ec22583c309662b6431087cb87aa2842310c673161a19ec57382bd1bb23c2425b8f0e89671bb437e825505b20ad41b9838f073641aa15ac5890fc21f943ad875f0f8a213c42e82b50966170a159c677161219cc586867b15ce189431089050dea0acc1dd82bd077e2b6450882e3071a0d140c4812d15fa2be4227856f08663c72259c4b30c250ace3398b0d0c6a19dc584867b15ce1bf432d86250c42187c30a8905057a213456c83d305c60e147888ea9071e17748178b051e0e3c3c2d890270d9a3c2438884b7111a0acc3b1c7630f95213637e839504aa0abc3e187c50eca1d6c44087e10e221a841b9451d8c2a18940e8851d150e0edc74a451d83a2213428e8b1320831b943748b09042e2b3a28ec84d0dc6074411d8241209a2c1431f865b0ce619dc5868b090576147482086858d0a1f0a820c673161a188482083bb0e961d0a426c1d1047609048268b050c7e161c32d820d20b62c4c3398677161a2c2415d851d0b822134342c76510c61a1282dd05b20ba2c3437f865b078e1cc444b875f0f92410282dc65b041a1bfc82d506d87de0c9a82ec67515ce19cc589857320ba2bf2833c7c7208f21ec428504183a2196c3128615041a20745438e95075a411a818c255055d207612882bb055d173e81885c08a3b176c2ee904d16090d861b08612853710cc2e141d18b9e00940ef829b15fa4104589867b120a19dc11090671612196c1068a110dea1624573890507ae0744088812d15f21bac21984e90b861474429886b1039419e37a8ae7120a15bc57c8a11025a0f5c0e8c34506ce01c40e880bb0391410614d8afd0e02173c1069067208215cc5738675161a0af41e3905f8cb641668218730a083173c833829b15fa1c040ed865b041a41645738675161a41b482f8611078e4102836cb0d0cb6189430a906d078e1cbc44b875f0f9241c282cc5cf20ce1ca414d8afd0e02077c0ed86250c2a083448284af08f6417c83982210cfa4164543868b051d41ce14d8afd08f6173c833905f0e02076c32d86250c2a08343388219161a2b3c1e78737112e1d7c3e4906d20e30abc1288a87051e0a54837c0d9059d41b63128615056e0aec83550678dca1ba45848219159d417e1c7829b15fa1c042e781db0cb6189430a820d20ce2b6412a83cd0e6e)) (q (ReplayFast.packedGroup 6 0x74457e83810eb71c2c0bf855d0ab618b4364838c87030e04508454b8eb6220a259c70b0aba156c30d86b71e390e061dd81d115fa062c38583d503120f445898acf0dfe19b4840888f0eca218c440838116221d3c2ae8b0d09020af457086370d0d0e060e88afd03121c2c2ae855b0c5a12043648ae107162bcc3208569071e1c52159c2e3056507462598b1303a2058c380818b0e160e0412c83ab07160e2435c82e307762b3c8408fdf1622152c57084d70ea1152e38084790c823c221c0c4b316261c040c58a8707022b8423c86450f922c442b3854b071e1c544408765105241423e4c4790e02062c3a78b0d0cbe2bcc83f86851f61152e0c583a11ee10e0625983810caa192c3a84381950e12cc58987010cda152c1c08b110c860e8484a907e8703062c3a78b0d057a0e022a5c4b3162619b40e881630e021c2c2a58e590e9e0ebc586872720fe18e435c86db11260e2c582875b049e161c42d8612896707440b1870103162414480874d0e962c3458886630c6a0af43e485670a962b8476f8a8705920e841288d291a4e184c42c87650f72218c440826d0d0641ec38881e30bb612ca76fc70b04b20eac32c838907161cec36382e905d611fc31747c98e9a2c340e88163057a062c38589051dbe09643e483ab07120e2c1e982e905d62b3c1af8f27204a3fac7ac8ee51d360c8c0e990a69dbf2c3415e818b07030b2479341d183a23f54589874d161a062c1d582bd14220e0476f4fd5a0be1ca47ea505fa0be2c343a78e58a0bf1ca40e8867f210e40ce3868750843705cc42841d195e607442b2856316222b843a5874f0caa2c4c586865f04360af483f888f11261d943ad8863105640ca0e8c1d103163f547f5cf7107ce0fc47c090b31eb107460e88feb0e96396683b8b1087030e041648e5887ff19641ff4feb96263fac588874f161a0af432f907f11261d6c415888f0eca218c10d83af206618c434350338e02062c385872715e61ac435a86db09ce2c142ab863308f61a0c57385db0bba2c2433c85d49fd741dc0e847cb84b20eac1ffc0af052507460c58feb162240cc3ad87ef20be1c047ea87cb0e9a2c3415e818b0e163e041e18acf05c617d437a86150c3e188c31281d121460d0c1c7834d07fd413e44888289fab062c7f58b1120be1c04589904f10521d94440907f0bfe3f5283fc18b20e5413e38085530aa2182c83f50338e0220ac44190329fd71c040c5874b0e9e2c4c586865f04363fac449875b1056413c2a84feb83161cd439783bb078a1b9c5088acf1fd62be2859c3d306bd42c637f8734a15f19ac39a50a383161c2c1c2862f0776196c39d90a2a15b19cc3a250ab8dfa190c1d082b90e2a0fec854c883110a1fba853c12f1c95428e39a8b12a1031ba4399505f8dfa223c44987650eb622044159032a07b17d456750338aa61544302869f0e1d3b7e0b987c983161c2c1ea838d0d7e0b8c1668acf03a219dc3e48b089ca31c2c171903290a31c2c17183d1070d1f2610883c31dbd0b3638583d50e8d062e0c5825f04ba18b4385890512020b3457e817f1f410b360c58259150e0ae41668b13078e18a431285730ae22b9c5088af910a2394458682c904363b243e48acf1fd70b8c2e14e51859a2c4c2b984d115cd21461668b130ae22be4508857315ce062c12c8a8705720f1c33686ff0c52189412783d1159e1ba43e48850859b062c12c825d0c4a1c2c3e58a87120a1d1c2fa87450de22b3c584822304221d3415c83c31d920b2616680730591062e728818b16261c2c50883d50e8e1afc81e4e519ca22be40c58b130e16188c33d8ae70ade2bf4508818907aa3fac1c64e519ca228427ead09b0e1d39460c58b130de61c2c1ea87470c46074433b8b091faa0b8c567821107861b240c58b1307aa1c2c0b985611ca22bf42a48edc9fab062c589870b07aa40f22e1c6fb025a0d2a0c5ca110e16170c0c5903c8a67218c343452d8a661af4296475f8cda147637f86e9079e1cc20c5c90512020ba4175851d0316429457e875d8ae62b9a28ec70b0eba2b9c28e8a108ebb0b8c56786c7078a1d722e1c70b21021d7c35f86c905d20b8c1758acf0b862be42ba857115ce3f5457e45c3942219b437483bb0dfe241448090a315fa15cc57390a520be10bc2238b090b1208442e190830e61417e37483bb0dfe14d40e084c90cf219d482f50a58912121401750a38e16062c7dd509f8dfe1c3c84ec7e120bb1bfc37286650e611d76374866d0dfe1c2c398888f0eca218c3ae905d0cf2417e5868b09057a084482f50998b12170a3aec4d1161a1d7484bc2bd0d0d1f261068211213e2c223afc70b071628441dd83d1159e0e3c33686e9212e2b9c37f870b0e62223c44b87650ebe22043e4909915fa15c457c909d16220eb4543825105720abc1068211161242862c78679213f111c37b85d8a13b41dc38987150d9e190c31a8641160a2a1c5868ae10b1a19d4817c47d205d426e3688af2a133121c2ae47198c821b4438c50978e1615cc2ba8afd02da2be284ac7e10e29062e245848d0e162414480818b005e13dc2ad50938e921d02848c241047616c2847cfb70e5d42363b288590c25422e30982af10b622143e250898c26220444888589063163c2c9821c8ec31d844185087875e2c4283cc6410ace41d283bc56515e541d62b986ff1fda) (ReplayFast.packedGroup 6 0xeac14a50d390d6211a3b5c8790ed6017a820c05f208207aa868c84510f6221a867c15100f9433629181c8a197207c3c6c87d0f1921c644288710d5d1db63b6805ea19307347c5cf8b0f21431e863810310421e1643f8784a18f116c29f50c5a1661da2861c0e5022940860a9812e8ee340843b850c1889a132285fc4df00f942f619488950faf21ec3eb50bb8dae21ce43d88730d5d42d63d0877990fa1de2411c8231f1721e43d24bf5a16a3e2c5fa50b58ae215d45dd50b390fe1dc2853c12d068d428e06e807ca10f0e6c1cc88c6a0f70e4c1c888e90402242a834c0df00f941063d787688edb1db408188610f0d40a602f9029104940f612482c68f6321e43d84fbf9386271403e4fb581aa01f27d5cfab07ed3ece0af807c9f1715cc5db4f8984a60e6c1bb4ec39f5e1b44302870e9cb313bc2058448911f1c242ae855b0c46421a42ed0510abe18bc27b84f504b6216612b802e905305cc40dc3ab1f7d1cd617582e908fd0dbe1b7818b15b11cc643d881a8c33184c7da907286df42d41b78b110caa2b8423c8657150e094c3278b050b0e192458687030e6a18c430c86150e621774584885915f220a458986f10e7d21661b78b110c922c343278b050e62177458485db0caa1cd430c86170c2a240444186f7162617542e9831f088e111421f8ae7084e15cc7c585991d851cc61b78b110caa2b8423c8657150e094c3278b050b0e192458687030e6a18c430c86150e622be44418b130cbe184c42c889110c64212398c36f1622195457084790cae2a1c129864f160a161c3248b0d0e061cd431886190c2a20a4589873f0e621bc43f28b0910d6197476f48298cbe15c4373908e8e630dbc5888657150e094c38187350c3218543a2873f07761bd456782d907260dca2b0c0e100f90dc63f987e886df3964543865915c21c0c2b08b1320d240f44408891111e0dbc1b890a315f90dc63268b0d0cbe1964570907915ce41cc2b88af920820f1c398436f9cb22a1c3268b0d0ac22c4c32c8ae120d240f4440889110522224435885d0cbe194c58285870e061cd431884e31f122bf483c847915ce184c2aa854f06e20dbc2b88fb320822be27c4cb0515c2240427a8af3085610647c450418dca2c2437186170c2a111c83d90410bb141ee32686530c2e185422385d308e217f27d9ce59150e193458685611626197c38187311cb22a1c3298b050d9e161c32c8ae10e06223c44a889110f62204439903d0d5e138c7d94561872a1582429c7d910d6214a2b0ce59150e196457087350c32185439f86bd1f661bd456782d911062be437187450776194c58286cf0e0618c430d87171fee2204274889115fa1f7c85385609f67186c30c85670ab22bf272cc7030c620e6c72c8fb2a0af1c0c1e590569fc30ae41584fb394221f7c129839b0e061cd430c86151f662c4c3a2907f0776415c5674fb3879a094c1cd866d21711cd63188fb316261bfc0c58ad921662bf439a8b0d0c961934324864715c22a1c5888b0508f2094c2b38587207a2224435885d0cda184a39acfb31626062c56c86ff0c621cd44478891110241ec39a888f1122220485d8b050b0e225c435885d1f662c4c32f90b315fa062c56c86ff0c6211e43098253150e195c7f050bba1662bf40c58ad90ca2193c5708fe19622159c81e47359f662c4c39a90b315fa15c457c857315ce28441e3865f0dfe1cc482e86e916122b3c223812d0afa14b239acfb31626197c0c58ad90dfe3f841e087349fc33ecc589818b15b21bfc318888f112222047f0907b95c2196432a907b150e0e6c5884fe1912e21ac42e8fb31626197c8598afd03162b6437f863108f23f84588864f0cae2c14543858704a6184a85cc88f0fbe42de37f87310d520dca7d9cfb3216b2bf4859d081142139664488e58a14f058c1ba50a38c3618642ac50959fe22202843c6bd0e8d420630d861902ea157283fc6190c2a41fa7d9c18b15b2186430a8fb30e962c4481e888111221f7c1ca8a1104aa41dc567907f87ae17d283bc703077a415a81ec7030c621c3c38a86cf07362c143298a869f67062c56c87030c62186430a874d0e962c3458883950ace2b8432c907b150e0ee44448881057e094c43588910f7e1f7c137809d1422073c0d4816306ee3ecc1dd903c8537162414d50698ad22bca82fc0d30171414631386c50abd39664408e588b7f10cc2df4feb8bba1a0a7efc24906cd3f561d082b907f53e86236807c9bb31c2c3ee838b1f460ba41758dd89eb31e843ccc87d0f313c763a78b109e1340a402f47dd8e1618b412e825f1f411f260e683570f4a103643c87dc83a3091c2fd418b8f922c442068afd03a2062c83b8f9a8a3713a428d4ee58b9a17e23b2c7650f711f261d787c89dbf2174309485b8ce61cfa3e4c40d15fa07440c5870b20b62b8457985631f3512ce8348722881b05fc385840d091a1572206c4b31622216c2408ae10c82240448283810e1610341c5838f0f921d9444086fd1cb3426c38847c990b6121c5738623120224141c0870b081a0e341dd84b316221bf40e8818b111e1f2457c8883215e2c4a441c6f30e7d1f26447885b0c46240448283810e1610341c683bb09662c440e8818b0f922c4c39f86bd0ab5216e385855c8f931bf43738732881b1c2c316825d1f410e0638586c905d20bac206856083a3))) (q (q (ReplayFast.packedGroup 6 0x3e2637e8fdc9dbf0124891448980361222761c6fd1d85180e3018ff291231bf47e248858dfe3eb22dfc6eb0b7d12ce38484b290ff0e5483d487d8492401a43dc70b1f4521e62b98fe490ef0f2c7f748758df63f9a437c707217121ae3818fca90d3010c86145518dfe1542430c7031f11217e37e8fa6903b198c40e45c78cb2171a42bc707212512c61e484b0908b1c047d8484381b240321bbc70306ed16762c3859c820300cc08041ed806a07b20f7c03503dd07ae01a81ea883b00dc20e441b806e106a20fc037083d029601880a4814300c405040a38062028a053c031014d045e0218116822b010c08a411980860462089c043022504160198104816701040594213808a084a083c033020d108601b8420820700cc0814437808e10da21cc047087110d602384348877011c21d47338dfe1cca3ddc8850f7520264428808907f2214421476991221da23b3c8910ecd1d5e43087568ff721843fd47b390c21eca3bac8610ee9200e43088568eff21843bf47f990c2200a3f9c8790ff11e4643c87908fb71fcc3ed47d38fe61f4a3e0c7f30f81206641f8818901f20fc407483d90d63b7a0ecc86b03b120ee43588688f9f21ec3e7481590f6205241cc87b10891fae3f5883c906f1fac41b47fd8fd61ff2413c7eb104d20163f588048f6b20ec3da475590fe1d5241ac87f10691fde43f87f68f3721fc3cd475390fa1d4a3dbc87d10711eae43e87b68d5f21dc35747a990ea1aba3b4c86f0d5d184e42f861283b31eac0ec47678f52076202fc76900bd1d663b3805e80271d6400947578eae004a3aac7550025449e20c863d0daa127c04e829503c6168a415c893110a20ac2ab50af8dfe42ba1b9c70306e50dee381837a86eb1c0c1ba43798e060de2387c6fd0e1d1c5e37e87168e2b1bf438a47378dfe1cda2a9c7010aa5155e38085568a9f1c042a745558e0215522cfc5870b3d16862c385a08b47161c2d1510f809e443a888c04f22214436024910ca043012c81047418e0e1d0282fc04920bd43762c790dc8f9719643e54e59809e396240dc70b103520a63858828a15b1c1c856485b8e0e216a441c70711054076025901ca24b08ec81550918b1a4242816c03b2059409e0279026a0b3096482c505b8e0a416a838c66b20e13eee3848fba82db1c240b6501f8e16407a80cc23b2031404612090108513036c1445005849a401210ec04d0439087e026821e84470134111444d809e1132228c04f08a1112e027844a8893013c224444f809e113a3a1c7070e851d1638387448e7f1c1c39f47478e0e1d1a2fac7070be908860268220840b00f4102455d8e1215722adc7090ab50e36385838c8ab31c242ac455f8e12157a391c7050e4507862c981e0881f164420740bb809202ea05fc049017d17662c785d88263012c0984133809604ca09ac04b026902f602480bc816f012405b40b9809202e2058c0390161043e01d810e825f012c09745b18b1a16c22dac58d0b69175e2c785d68bab163c2ea45d38b1e174a101c03d0405082e01e820a840f00f41034209807a0822213c03f084d109601f8424885700fc2154429807e10a2216c03f08590e163858384870f1c2c1c343898e160e221c5c70b07153f4e37e8fd28b6716342d945b78b1a16da393c7050e4d1c9638287248e431c14390471f8e0a1c7a889c0492225442e37e910a982f1bf460b50ef807a43ba828c70920a120c602688309b3f099c1318d9e8ea71d4c0095123816e025404b862e95830af415c8ac0a2430af4618511f889a164420586caa23b1b2c07e809aa23718a412f825d0d96446627884f3005d026e314809aa18f051401b90c68137189c04d907ca22f3b1c77483231c6944567448f3907ea3c12758c02b0046123a750c1ad034e02340584847869e211c0f48eb10b7a3a82889c0d5097e4432888c4bd221f1024225510d812e02e2885c7010e062dba884c63f03d209b22e1c2e307a2170a60bc7010dfe305a860c04f0a593a7e7ae83f51d3d3b866f482a11dc1122601384892181441e12c83ab03220a4a05ac489016a026a877c065003e081a1a5c04b009a0d2a3f4c7e90fe643ba882cfa9108117062c486690dda1702881c25522030f3488045c184221702880c66d20731bf481c47df925e15a449b47658eca1f7a833d067055d1f36367863b0b0e1bf442087cd1102168c17f85010e2d43fe367863b0e231bf438847bf90d61efa87ecebb1c4e0bdc79c50fb88f63eba769c3c305aa0d3c2c386690dda084476983270bb61f6c2e087f310a943e612a90768e271bf43894fcb84aa3f2a13ac2750c5d43de3388698a1eb0ae40f48eaca1730f4c3a0455189d215c42a850398e2240e485c481390d6204a879c5710e5d43c644687f107ed427637e909d0e21431e27f90c6908f07a442350e983d243a2877c89b20b9214e42990e4a1ab00e401e90d4a1db00ec01e82dd074e0c72423c63f0b0e1b5c1ce82d5069e167c17d87d1908e21ac3e850eb84a60e4c83b50e98dae161c31f82b904a20e742cf826d21cf211443d87bca1b30ae486c50e585aa0d3c19350e3a06e1f927ebcfd70d5d1f0e44887c2a1c3089c68750c580be431405350d584b2435286fc06900da0b1a3a0c6730e813b4e01e803f1d423b542cc8ed2a1bb19c42ea50db9fe21fb286cc251055d435e1718342a1ab) (ReplayFast.packedGroup 6 0x1bdc29550f38dce43ca968c54b0e214b3e1b8889b1d294b362ee865d21094b2e12182c6a5930b84077831ca58f3a543068372a58b0afc136438585c60e12842c63921094b0e3398882a583125413752bf907a1ea2917d22f05aa1f4a95ed165084a100c29552bba1a620ba95cc59d256f126495ac80f10914ace123820aa5631d3c85c52af8cbe4ab61e0923ea557204c25c50dba1b60fda954c7070dea4a9e16d86caa54b0afc1fb52a384a60dca950c6f90d9520fe41f8864a53f3ea474a529d852e0a4c0fa825b005d4a6e2ee859ca5331b4c1cc8710a52f4134397529582e644fa8d5c65323554a4e368870ea52304c41eb8132a4c7498c21252098052008c08f9208a3e30bdc0f54e97889a112474b91f0a51f03dc07a86ca8f0320143c0528d82a6148c098528b89fe0394082528985d209741c5528788aa100408187fd08354a1632985b0a507054411f833306c517163c68112898f1714263844a8a431724290844ca5030324018804301ca1db293fc30b021d079e0f3841ea4fb1b7c2db527b900a1e5a93cc4ff0802106a93bc6770e8d2c6e1e383bf07862c6a93ac07b240947a603b91e8a4e7098416447fd8ffa1e2a938c5dd17f549be22c876aa4db01ec16743f987f242a4935c6350da60e7c38852698c3618b414752678cae12ae36e87268693128c255862e86830d2435f8340a4cb008403e522b819e48aa931c4cb0891498606a925f898602ea92ec247005203bc18987898b52081a3bbc05b00ae01740f587b50f121ddc92dc101000e0282922d24503d549663da8776a4af16ac214525581ce040a929c095017549463c787850205493e2a48790a49b112c2f284e0a497001c051524981ca040c3c1878d10d149163da87888ef702043bd51f3820247cc08a479d85ee04043c387750f66028c00481ee8ef702cc922877a8f2303a40b481150f221e72923c5a70851491685980a2a487022c06780b8a16f3ea47f890b6a4831b1c35d8346a47f1c0c91e883d0fca225c85b523d8d4a1aac91dce9524733f3c1b95237890e157a91ac243040d48ce85291f0a4630914102522f85aa0d3c17d477d8efa1e4408a522d83ae07bc10985950b7217e27d0c03f1f412a2656d839315112a761ce8391153948ae04580b0a4231b5436b8af2a41f483c908522989d213945ec52278bfe3a527ebcfd710d54896868859ca4471aa41b95221810a02ca90fc66d04aa40e290ec1570639486e6b48d090b7a35da90cc4fd0205485e05782c6a42b05441b252138c861b443885211872a2a6a907c3a107262dfa906cb130db22fba905c7eb0f2d482688c852ea40f03f4017520580f20d927d8c4611f61480e0eb81eaa40309fc10251ff81a60b1a53fc3a1072a0e7c53f51fd84b20e228fdc6b9071547e60a78134a3ef19e410c85d8a3eb04048f9c7850f1d47c633c862ea3df18741c551ed85aa468a899c6d12265471e31e91c6a3d70b5c1c88374a3d301c416751e788f2127a8f2c6410e29478e079813086530d3c16a8328a3c309641d583849117226444590b10e6617fc34d870ea3bf18941c651dd8cae1c827d3c66d1f4d476e33c86f7088e174a8ecc4730bf9475e0f486d70b3d47561cc886aa3a719b485851d18da21c4a8e7c6dd0e41473636f86caa397032405351c983d20bea8e3c4190b454716100831ca3870f848df51c1874e407a8dfc3a723410fe61cf83f8883b165420e51bda14a18ba8ddd11b0715463e3a187450d7e463a8dcc6f70d9546de36f85aea34b1b4c32191a4a36b176c2e051b3811600ba8d8c6ed185146be3209134a35b053409751ab840216c28d4c211055d469e37b85d4a34b0e8c38b51a38b121bb443951a185ba0e1a7e2c66f1f89467e2ed85d4a33b1b445f4519b8da22aa28ccc62d0525465e16c8374a32b054c09a47d38fa61aba8c9c23f044146462ed85b0a31f18941c24ed984223b628c6c2b907ed462e0ad8364a3130b7418c513f875644fa8c3c14f025d461610091838ca616da8c0c3a90e4d45fe0bf8dd8a2fb195c8bdc3b70e4d45e61c9825306ed45de12c8384a2eb12042af51738ec2226439951719126152c387516f8c761b3c38740bf812a02fa8b6c259203d45ae0fa828ea2d3139c8ad5167890215628b2c4070849458e37886770e7d458632183a10e213f067e0854f0c0a182c38787e10e5d457e36c8872a2b71b442b28ec31f82153c449915aa2bb3ea42a7915b8c161cba8acc17f0715455e3f08710a2ab206444551538e2242541ba51518832140c24c880d102d453e120902aa29b03cc80e514b8b9e153a8a4c64f0db61c7a8a3c093016d4516079914382a204ba8a0c24d0bed44fe12c838aa27b09342fd482d874e0e2a28cc5190e6220b289dc093017d44e674f8f2a9fcf18f47f351379126173c4225135a0761c5a899c6430e2d3b0e2e7854b1d8544c61d783d8a25f045c3c68758a25b024c05c512b8c361c7a894c59d0a06206442451238c821c3a862d03b0e1d02f606a80bca18719ec44150b98caa1c7a849c4e90ace41ee23c854ea0cb188c39f500d8486082a803c4e71fef11ec2a74ff381e604ba7f7c4ef0ab13f9e20c859c9fcb18ec38b4fdd849617ea7e5c67b0e7d3f16128883c9f63100c226484588f2211215ac66f05693eb601890c490bb1c2442e4fa78dfe41927d1c6fd1fed)) (q (ReplayFast.packedGroup 6 0x1ac418c8151066e0d929f3c0f700524a3c1868788a7cb087c76353e3884a3be29f0c2db23994f7e201846108494f761208342a7b7020c05153cb82824f2a9ecc13b219204529ebc24d00f94dae09c925126d54f560d791e2a7a7020406180b2a7a3089419083531dd24f3e0af8364a79b119422453cb81ca408a9e4c4010a2e10d29e3c0eb038204c29e2c57d1e094f0e123900ea7831bd43a153bf8cf61d129dec24d06cd4eee11582271dd20c2c753526f808e49ba9dcc017003a01f200ac015003601f2186c30d06021b2a92dd0b324b54ede24b80a2a76b09342fc53b3821e0c0c18786caa76319e42ea525582824952047c08f012218ba92bc46d24ad4bee11d92faa75f01cc03d80b1004e10923b6c0330ed910de20085bd086d4eb60df9146a757054c8f153a98072035c03e53a7897e131431753a587220efc43553a38782094c85b4fab8dd20f141a78fab1d29499e1d99266a743101c21552598a260452251c0db0946024405840a5814a4964901427381ce0bdc080426b84d6181c139539f88ce1734887539d89fa208e0e688230a714e6e2d4831ea73301dc03d84290056043a9cbc02d040d4e5609d80e92192044a9c9c0e7028a13f49c8d02502054e3e0799020a71b009c05d538b844e075c0f75249827249229c4c07100ea15129c3c64b0959408e0e6902302054e160708ff8883b11c427085f7092210729c1c03708b63c229c0c6dd0db6081a9bfc51319694df61f683e71a294dee9bd8d1507ea34c29bdc3f107e6344a9bcc09320f94dce3149372a6ef012c0269240942b285451a83bd144d28561e083c51429281650283c114254dd66478ce91a620be46465373852a4d641495371990a051466d517b8cae1ad48bd536f85ea050c080536d82724dae0728112a6d3163c9a08419174a4d562ee8ba2a1c34d548708cf8a6cf0be490153658292050464a53638666087a9b0c0cf011602da9afc03d00720a529aec0c926b7020c05053598b1a164c91a52718b1a163c5fe927117f14d5e17c8aee991f4d5c64782f3190d4d5e17a82f719d548761af921d06c94d56119822d19c941060eb9040a4b71e1492d535386164cea9a8c08b01754d3e9a78d2b0452343a9a7c237045a33f29a6c7930229450634a9140a697324c2898c82a693203424e534780f201ec1b353458b021c7a9a1c54919614d062c6858f17d24cfe5ee85dd17c54cf609f85112197045486585388ee302843b881cca67716342c99312a673130c22553378b32335a99ac13b02294cce0a893318d761b14297532f8a022bba996c4730bf14cae3088554a65316342c98247040d44a631e841922514c9e6b384ff1af14c9666b84ff19b54c8e2c6859108514c861a683f690a71bb41e185c10422214a98fc32319414c2601d9308a63b33e464d82f71a814c6e2c6858f17c22fac2ee8be6a633224c7e683748fd30f343f4886aa62f35041fa8d2a9a7b337469e83f51a454c5610e8346a627091410353118dae166417d530f99c635141fa8d2ca61b35b46ba851319654c2e11e821ca61303b4046907ca60f1d2442d52ff876e46ae36d8726a14705f40bc802ea05319ec2fa4ee58dbe46aa4ddc4671dc90c4e02183131b81262e814853885db115c20084ff087214ec3fc882483bf077c17649038ca616ba19cc1530a4604ca189c0471be60ce448186df190237d44c5846708c237ec1898dee93171b7c0228dd5008e37cc8018def1dca37ec189c9bb1316373427f83131b79240e0238df3120632046fa4903a05a36f40238df3131613fc6f78461205a36f40238df30806240a812c78b104e14e2772c2411dc9400e20184289bd31fec4124903867201146ea92831bc6262c48184ff05ee37bc6e685ad085132060a98c7f8a46227e23285448ba3174410f4339867237240a780451baa011c6f9804b190231fc80192ff0ba24a3c099812f087e06dc6f490252316378c1f48ddd113e428a97fc0451baa011c6f98c8118fe4bfc015802901ea087c294807b08994bfe0a780451baa011c6f98c8118fe04cc0978529036e077c6f4821f204b08f411f8ddd07d2378a801c0451baa0cec19f8de90e860f1c4f54339808a37540238df3190231fc19c85292006409419d83331bd20fac6f15025808e37cc63f8339190201146ea85d10d96102c947852925fe04cc6f1807907ea11246ee84d123d114a629385290d950ce60228dd5260e0ce40ef9025242a378a812c3f5204a3772983c23d047e4c166ee83f51bc54c0e3d193018f0a040297fc151250604cc17080f70d95400e0228dd5008e37cc6408fb11bde4bfc80190111b9a16d46fd89bb8b3226ea97fc04b067e0ce4231911ea5fb08fc10f502d829a40b297dc1db04054be611e824b0bad0d1617186f90689453e2ec914f0ba54bde2db82470b5d4bd632884230b6d4bce32c82949b6736cc75c82651e014bc60689146a5df1a3c345862ea5d706241c092eaa5db12042ae52eb83121f741c643818d920e02974c4e90aad4b9e1e985f4a573106495c515b89ce15cc8ad52e58dd23a52971c24504154b863bf879ea39f19241d491cea35f155c3b0889920e1424e8498567235d4b7e8ab872ea45f07a491745bf8b1216fa96ec14f02614b6e81d8554a5b31c3c81d8ff6a5af458483190848703157c2468380a5ab13bc29552d3888e) (q (ReplayFast.packedGroup 6 0x375c26183498a8611220b0c1e71df603c477c8e0f0222005c77e84ff06a61e241a484c7201e074c0b05017a4be375a263c4ff0272010c02c80e301821db21a4c029040604e4021805901c61db423380170056345468b80c1201e056c73780c9018a368c6eb82790986131c1a4924c8f130d4c2d485951c1e079c77d80f11df213fc09c804300660164011801705de0b84100928b06321e1c3fd8f0908420304248900f0162056c6d180c91cdd0d4e0f38efb01e23be42338e0f0272010c088803300b2038c014820705de0b8494587830f0e1e347848353202e173488b811286a7005c060900f0052081c233802b1a2a345c0ad8e6f0bf203142e48dd7061a130c279844883cf383c015833f03ce3bf49f9813901c600a420084ff083a4a2c17782070b2a107c1a987f4883b038c3c183538f1a49620f3c33f03ce383c23980f11df210741908111003a005c01480c106a601f220ec401064204e402181110066016401487590ffe10743c4821f06ca445a3c4c4730b7210e42e5c5090a891076190811106a7057c8159116867f11540788ef883cf383c09c803301e23be40f383358a2e3c020f3c40100860164071811703ce1e3c3c985b90fee1fe47848435018212bc20e86911e090bb6239804300b2038c0af93b926020304284912e83cf045c07ad27b087103c6015925680b3079c77482391e0611c40f38ee904723c0c1188ea704563b1c1128d151a2e0164078925d0d620cd202ec01d002e033c084807c80b3079c774822b1d8e0894014821d0056079c77482311d4e08e478192571df2383c1158ec701ea38d402c85b90b9a3bec02e8efd0a260bb202ec02b03ce3ba41188ea704723c0c92b8ef904563b1c2e68efb080200a4112833f0b9616e43c480f51c6a015468a8d1700ba15140ae8e6f207e1b2c07d8e5506a64e5281fc0f51c6a015407c8e5527a24e5202ec0f51c6a017402c80e30a1210e44028797022940960ae93a8867f00ac0f38ee904623a9c11c8f0324ae3be4707822b1d8e03d471a805d00b2015407182ef05c2405c2dc85cd1df610048128efd067e142490a8438867f15140ae8e6f1dfe14049e54335805240ac10e82e725410c3e2d585f883cf079c07a8e35044a00ac19a8efb207e0bbc170833f061e383c981831d24ae4b22981c30f1c1e0cfc81f82ef066a3bec0f380f51c6a089401586df27e24b2677c9025279e3bf2187c33f207e0b840f382250052345468b80f1061e4eec3658ec70b96087a812c51300ba016494584ff204937a66f48538a07f079c1af45d18b9a087a19fc1e7044a00a4781822d27350cd60f3805900aa08940718335067e383c8c5835f1cde0bbc2d6d30303990cfe0f382250052345468b815701de0d8c9dd85d11d8d0cd60f3835f0d6e1ac468a8d17061a1b7c753822704663b1c4dd8f0283cf008c00e8017005200ac68a8d17067e3a9c11382331d8e3c0c19a81e70b9a40fc88c89bb27c216b4863c15f277916b668b8d15067e3a9c1138ec7066a0b9c0118029002e007401582331e06079c2e6903f22321b2c4dd85a71df24f8407180f51c6a0c8402c85090b5a045a0f3cefb067e3a9c1138ec7066a08cc78182e7064203d471a805d00b208940718023003a005c014802b1a2a345c0f3815f08e64c042849119022e1b2c3c992470ff23be420084390b7217e49f093bc83cf3bec77e80e301ea38d419080590a26045c3c787f70f0a0cfc75382271d8e0cd41198f032592431c77c840127da017402c928b09fe079a863c02b1a2a345c23684290b4e03bc8638e0ea5930cfc75382271d8e0cd41198f0301ea38d402c802b1a2a345c17792c90dbe0c3c707928b1df24fc62368428867f0c8407a8e3500b2038c015833f0df20cd437d8ec7045a3c0c9808efd207e3bec28981170f1e1e143fb93f105de0c2c707928b27e7495c77c53f180ba089401482070b2a16ac77c8401083e13fc9f6ce0f02ae4ef281fc467089916b69f88efc867f345c68a82e7067e4fb43658225061a0c8407a8e3500b2038c81f8efd022600a411282070b5a3be49f8c78f0f0a016407193f11c1e13fc08153f1844a055c1b353ed864203d471a8059044a038c01486b701e213cc70781130f1e1e148638efd27e24fb41018903040d4fc60af93ef88d615129f6c2ef0201431e86393e989fa3bfa863c0f51c6a038c9b5433fa18e0cfa980c15f2601431e68a8d1724ba383c190802b05de0c341ad84f324ae3be48638efd260311cc2a250c781ea38d402c80e3251617143c1433f9a2a345c92e8e0f064203d471a822501c600a410385ab1df20cfc0af8efd09fe4daa19fc22506cd03d61128d151a2e03d419f8ee906660cdc763822d044e3c0c9f38ea6867f03d48638d151a2e08ac11882391d8e3a9c781833f260103d611293e91dd2054407a835ca7d7007400b846920d14fa6112802904564e6e8158ec6a6034e6c9475215a6022002863c0eb01ea0c5401592151e06495c77c8ee904563b1c707811d06763bdc86383eb1cdd431e11280e326c611cc8638efca6c7007400b906881eb485478180f5044a345468b936306661be476393e7044e3a9a9b1c151044a0d9290ac225045a08e47638ee90666485207ac225005203d4781822d04723b1c9b18ee881eb089468a8d1701ea4a3c36f84710bf103d607580f5044a) (ReplayFast.packedGroup 6 0x17402b811d095e130c7808efb086a002c9278efe823b00240398023017503c6062805d81c64f62004c0f11cde00241a48efd02b2047402e8dd701d638d407185cb06a703149ec4349823a03c4737805d1bae00240758e3501da39541a48efb018a04ec071802b039a4f643d085090ef211242579220869303c4737805d1bae031400480eb1c6a04ec021805901c6496422b87931e124e0c0188ef91b46036c1a4411d81e239bc02e8dd7018a00240758e350276010c02c80e308c611bc2348efb1dfa3be492c93830f25017600480d506923be41b18efd08b60d4c6d184150f1e1fdc20b8efb08020174238811d1e05105e231805c882b002406a83631dfa03ac71a80f11cde04ec071811f02290d4e00480eb1c6a03c4737813b01920d4c0e64363803a005c0ac846f00f90d4e1a48ef9006e00240758e3501e239bc09d804300b21e943d3876b2706114c77e815927710d26004846902124ee219fc46500f909e62a48f0081e300240aa80eb1c6a007400b80f101be4fac77e807d1df204fc229847108c63c0c77d8513080209e43fa811d823a13ec77f4279801203ac71a80e300521ffc3c68439022e0c8413c411d801200a420f85950b323a9c085820680134f1477e8e0f27d2047470780e30206002478193c51dfa117c08e83358f16209c29f430d88c6130c22442ed9e12209429e429788d20a36254842484f316e42de93e482c33c243d381cc82bb1244212411d9c1e05040a28e6f1dfa03c623782ec8013383c00e800901e205040a28e6f02c23bf2078c00901e23a9c707801d002e047477e847302ba036c03e415d803a0584737847300b2038c014815302be38d477482f702021e0c3c3878d0f561ecc2638efb02ba09e4190902a84f3038c08087830f1a0cd408b415d9d8e445c916411d80120474707805901c6005c9f481030f061e1c3d587fb01b6057424884a91df2116c9c192790842106c77d85950022119c80789bb0bf23b1c2dc821304f239bc0628dd709864d4213cc14f02b6445a0aec0091c1e04749f480db01c6040c3c3805908e24ee40ae8ef92706074c73781a7018a05bc8a38dd682bb00ac212411f8a223c02004ce0f023a368c146800902ba3bf40a2847101c6040c3c386b100b200ac13c811f052e1db49c184571df23bec2d384490bfa13342134297a7723bf40a280c9018639bc6eb814f061a0cfc77d411f8a12368c14680e31c1e00240ae8efd028a040c3c1878d04f24ee408f81151c6909e6071814502061e1c08e8059005603049c18ef90b4e17f426d842682bb038c0158473248e3be413c8e350272040c3c1878d02ba151428482ed266a39ba0aec13900b205743c48e6f1df61154940427988e6047402c80e3003a005c0a9807d018209e43b6845519023bea13cc47302820bb473740099c1e345468b8009027205140a18e351dfa3ba413c928e8013368c1468e0f01c6007400b802b0206002406080c9018639bc6eb847105da01f477e814f067e3bec261829706190cfe20e8e34861b007400b802b0986482422440099b460a340718e0f023a03c4753805900561db4229800909220c3422d93e2861b383c0788ea71b460a340048491023a038c02c876d08a6040c3c1878d00563bf49f1845301c600ac68a8d1708aa3bec29082ed251e39bc71a84c7266a142498040fb8922114c2ca8417084e3be2004c11d01c601643b6845302061e1c3d987750046007400b802b1a2a345c05180090106020472a8dd701e603ec07c8e350d960c3477e85211df64a1c77c82ed01aa39bc03e815f1dd20bdc1f581ef1dee16540df85fd084e133405c430d81c601643b68453020600ac20e8efb09860a5e2e4844a851b383c14693e91df90476021811d1c690a36707802b08e63bfc2808ef9248e10a42128595092211cc0788ea71c1e01640718d151a2e0a3471a8139052e05740af8e6f1dd203243ce429788e613649dc428d82a60a2694785250a890586239902482370a3430e829681e3383c078802b24ae079c77c40f19c1e058471a8289023a046c737814f01e20164071801d002e1db40608ff88513345468b814502863bf477493e704f31494980411d805200ac023804505123bec763812b08ce1734226411b80564fcc70781611c6a0504078805901c6008c00e8017005209e4238807d02a6046c08e8efd09fe0a243b680c5016e375a144c047008a3bec2e88ec684f3383c07880c10282016407180d51bae01043b681e78a023bfa078c1611c6a00ac229833f1df603c477c845b1dfa054c29193b909a611220b0ce0f01c6008c0f38efb08ce03c477c816108b63bf41768e6f06a6405c09c845b1dfa005c071802b08ce0bb47378353201e1e243c9877f0f1e148402b80230052345468b830d1b460a241a484af097a1304910862f1caa09e407d80f9040647341024349802e403c233802b06910c36040830c86a7015c09c80d501b6375c6d18081061a1e8c0e6430d80ae42cc3c280a3082a040a176c15d26c505860f38efb08ce383c09c80430066016401581610a420d4c03880c10eb21e3417684c701be39ba176c023003a005c0148d151a2e0bb4980832122320c341b143538272010c0198059002e00ac80787890f260d4c784478982ba39bc0af84c781c6044499a81130a120c84808911686a705747378467018a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b12945c3950e2222047f883c10dd241dc3069156a07f2204306903e9fd70af47f552818cd217742e5527f89de459a93cc2e3071548d632c92f3246a0a4a325d1e9059e043c32544b38e4a186c25952778746094415d8fd3221249963e0888ca2af455c74a50bf89ba42fa931d299212a47522e0c5dd0b810e5e16b839725453ba61718ee8a467163c91951bb8e1646ea7dbc6ff1f6d1cd631a8734a22f18d488b47f3807e1fca530c14114c11e0622d8780a4bf05249ce40a5844e029292ec157276549662319262a2371c2c88d511f809e447a82bc6e920ad436e1c890da84b70ec412d45d18c6a17422e5c6350b95494e1c993a286a703a41a9524d81d24f62923c13b039948f6304923ca41f1c3490752458cbe4b9220dc45f08352f360a18bcc949711a4525478980961e2220bc3b7082d09ce0a18272886f117421b522d827e49628f8c22726cd1dee061877a9d8708c48f8458b8aca3b0a0ecc58b03b11d9e2c58766a433194497f500f81b2403a77dc1531df50c3e123830e9a2f091c68b45a588e21692412c471104912ae1da84aaa42b05349e35203844e480a904c64f25fd480630b9372a3ef055c93f45bf8cce16fa8e6c6f923ed46de121920090d304e443448578ce6215a258c7030961210e124884290df1bd443751ab81a6494a189c0410625400e2309002819f033c9a8502987ae40a28cbc6f124ed461636f9184a223118c888512583b64492813c461204d406601e9018a0af0f2c96790569f6f16247db905ca2e30e4415e90da8feb0f4c1c24735a2e24b92170c2e10fe911fe23f873502ee0e2a88bd15725c921760a2939090b302bc2c6848110ba12b4317817902fa108c42c50db877e436c9d25069876e1c92831c371111a1c4a81fcff106e5096e36f82010b8e4bd412d8257005e0b84085831c8aa715cc2a950258d0a1cda811c5ff0c0e48ea80bc6f90bb13ece1248fb2a023109c01380b0a01f090c13f82d09ff3090c1014f0388e21a5477ec24b0bf93bee29281328fab21c43ea83269df311bc2a24ee9a27e0b1a737c6550e4d0c3e236830e9c6b06ec8a34e0f8dee175a6f4c203236e08126ebc22d0b32368e0eb81ec825f01340178219025d345e2d582068fe7135c26f9265084914fe07381452431106e0a5853e800b00dc3f9876b000a106a63fc6250c5a13225e6c2f7020d29862809022949700fc06d84a900fa008421345a5894e169421649bb81aa02ea094c0db025121de1259384904b1a547ee47f789524f7a3fac2df005d0b2e07082ca8c97037c0d6447d8cea11f4325862e8f3b190423c856709311e260a790688f0337a420d4759a27e4054351c17b02ee41f2309c4770931174615f91610b9b418c34345cb857a1a0a2e4c5910b1e1b1435d852b0a7b118c225452194c2292c2b78a6a89b71de43c680b3000e044a263c6a50d46184a260c3d1237d12f620e8c2488771adc393441d8c9e46aa20bd1e10cae1ae439344158c3a1c9a1a4c89b21610cd64498fcd232d0a3636992de851307dc0f0423b8c664a6a0f3c0d12259047631a929881f7095443b405d8ce2174a02dc1e91d4d0166072936a80230544197812e8013002403d8077002214240f3805d1c6a03ac707805927d2016a02cc45700b23bea02dc05b00ba38d40758e0f01c60cd4081401181f63bf402e8e3501d6383c9f480fb1dfa004477d805900b6017471a80eb1c1e038c9c841058b322f3207dc011023a3bea02cc05d1c6a002403d802b00b23c0c22f845d1dfa3be4291926280b300ac02e8e3500ae016c0758e0f01e63954004807300b2038c0118241048e09347638ea71dd20bdc08e8efd27d204143c387750f66480c9c5826101f64f6c22d8da31df204a625480b0823b01746408e348023017471a800900ee01ec0158d151a2e004422b845508b23bf477c8f03248e0a22008c05d1c6a03ac7078009023a3b1c11f8ee904763a9c17b805b01e6395403d8059005609cc3c187870ffe1ecc7808129086a0044200828d03dd04a60048073004612bc25b8dd7025202e208ec00900e6008c08e8dd7025202da146cef90b2a10a2094c05d1c6a06d402e8e3501e603ac0d3411d823a12dc780411d80ba38d4023805b01d6383c019805901c60474008843510021ffc3c28759018a39bc08193e90afe3bf208ec04700b6017471a80eb1c1e00cc0798e550012016408e843b086a16f42008f031df2091c1268ea71dd20bdc0948f090f0e09ca094c05b00ba38d40758e0f001201cc02c80e30046030c6d184a9016204041309244823b017471a80f31caa0214023805b01d6383c019800900f60164071802b10021ffc3aa87590802030c77c828d1b45016e02e8e3501d6383c0798e55001201dc039807b0046016c029814502863bf4774823f18fe09347638efb1e0616f42a2850902523c0405b8dd7010a12dc05987810875017602e800900f6142403b811d03cf151477e411f88924ec4226411d823e0172078c081023901760788efd027e017473781e71c1e03b40cd8e551dfe368c04182790f21079e0788efd027e038c9f481030f061e340788efd027e038c08a411d8186028a078c05d0afe39ba02ec05d1caa03b4707813b01c64cd43c7878d0f0a1e8408181e71df2002403d802b084a12a46d180c90399017609d80e3266a1e4c3fc80f11bae) (ReplayFast.packedGroup 6 0x43ac3f29037103a084461586770de212d63319037107620744369084868341843a6874b04f212d45bf870318622c4436c82d70b3a0f5c2fa91972242196c61583bf04aa45c49d28589069a1f943f19037055e08341a0812d17fe13943e1c6eb10e516765888e5722e112d63a6874b28421c0c618859d0dea0f5c814907f0bea465c5e291210cb630ac89e83bf04aa162461185f30c6617747f58f8310ca218c1b087c3096a0ac22cecb43077a30c44f189e50e0e448412a87c7185619dc378859d230a395412d825727be453a2cec66304aa0ef461186330b3a41dc3f2919fa06e20ec157868310db08348cf459d984618cc3318255077a0e3c2ce85db0baa0834157876310d9167631986d50cc61a0c433886510723f342ce84b10832058c9de8ba68f8f198c10893c7055e308c3e38ee5208e46d289ec2db0dbe080489e54278fca3fc481b87ed055e0fdc106834d068550960ba888ea83702bc776941aa6c70b7c9b154238cee1bc42ea54218e962dfaa0fc24f10793c9e23584248c97158c3254e5584b63952776c3b103a60434a034e179e4e385c776541d88f61552a0dc6590c4a4bcc9af81fb1ffd4d8e12b9362a82b186c31682949cab163432991851caa5052a0cc03d0072046a78ac57d1e29505e26a8428a82b4614772846d084928ce015818c93ff28cc1c989fea8271604a0351c58dbe47121f2c3f307ca3a32538c56314e1504603b8071058d09e613c874d281f1d3c61b540d81b202c2a05c19505290e161d382dd0e9a0f847778173039e0e2c12f81a909ae02c2154c1f5052909e61c282a904f13a6674d84fd1d313d160798010880b10142474f279dda13f42808f449c330b8c8f042a99e4e0aa270bce1709f63862a03c0af03593c9e1ea906085530aa43a5882914f53c8e1d2916c85531d2c56082a89e333c9c79184fb1e314fa623d8556a577198434342a9855205cc830c74b14f53bbe039807106c90aa63a582a907aa29ea72bcb11069e2d0a154c2c90e9629ec3a5875b18260aa47864d258ab61574364862d071507e636f81f8973f0e34312862d0e8e1af42af42a987aa3c3c2a48e5684f309e415487508fab162437682110fa929c636a84192576192e273864a85530aa412c83ad0cae1c9c35c838b02e629e2154d2670551192e23c8554855309641d68657083a1c9c35c838b055247a47ef817f02ee05cc5cf8a710c9601ec1218d25085a0a540c8890f175210647a383f11d25192e837864a9a4b01ec216890f1f8e2ea25cfc5c710a3090c07082ce855309641d686570e4e1ae41c58163083a4d7c82c8293063e43bc3e5910722fe05cc056914705520af44288b9f08322ea2604c83f0d052e7e4878e731e2e0fc421693471ddd21464878efe85532e7c4288c09057a198c31b8d251d96376c1549060a5774aec2d1427984f21d4272ac4050c5d212e42587c1254509e69f482c904f1394e124836484f309e40b98a7c921f30542b18ba890a330242b18b9e84f30ebca0383af04f22b1c1ce8b0f121a243c15f8dd91602394c4288a129ca70d7c7a68e531dde15247784279875e4a241048ac704f22c3c61081e927f63a9a13cc2bf1caa3bfc753940b121a243c6ec82791601502e0f48c24a8132144500540785ba1b7420ac415071550163318682a7d34fa420e8750a80706b406c8ea0a0c3139c2b184791a4241820fcc6510b5e07e42d85401880a10929ffc3e1070d38467868e1109fa3c2a9fec68304da176c0f185b0a7f70ae415e8ac2a7d30ebc3a84f4d96260d3c5a243859e9a4fa43a58384a7d33d349f453eb82b2043a222c04f088a00ba9f4d3e914f9016e1ce805aa7d30eec9fa82e327d54f9e03d85449e9b0ebc7a683bb27ce29ec9eec17327d24f8a830d0610aa93d361d58f4c9eab17746174f4d875e30d49ee83a71592309c7a68b149ea718cc2ee92cd107e475a7a6c2bf0c66198c95187c110db21b43434e7f82a604c2738ce7f07d20fac7384e3f9eaa38fc28b8f4c9ddb3d4c70d84ff1e8d39fe77683ed1cfd4f769f693dca7f3139c2aa53f7809601240e453f587862d129f9cc15178e15bc60053ed875e107297bd2f70bf616ba1c2c3bb0ea20e149f353eb82e60e1a1c2c38527d318942fa53dda7d229ea848c70109ce21c27e1d0910b623f0c2db513d8b6216dc2368fc3227a4f729f4c7511fb64f9e1e18b42a7cb0d9418d4fdba5ce1894790c17327c50e063ee8381071907e60fc8fda9c273c8470984ff1e2d4f8e17183d107194f863738bcea7b30f14922514ba1e613a42b8914b11251f6619382af206e1f628b5c25722d54f462ed8682a78f19a415e9066a78b03ac09853bd815e073c0d453bb8dd23ea47f88e950c1a41da9d9c6e9165d4ea631d86cf0b3d4e8e08881c28b97198c2e5539d89ea428c9cdc55b0aba13dc9cac48d005d4e4610c81e089eb13d42458558a70b1204057865909594dae12c82dd0b8e07d49b55373807a01b401d806b06ca0c529b5c2590f96171c32c8243059e00f4030847f0eb14d9e90e8316a6c707d40f0530387c20f6c980c17325ff0b7489f4fff89b23ffa97ac10b034d4b9612c828ea5bf1b3c5f650678422419c2e048578c92215c3588720a59f0e44319929b0eca0e5a964c65f073a0afc7d552a3873a0ae41289108a5430e5412a90ff212a41da94dc1e904a6)) (q (ReplayFast.packedGroup 6 0x2e642d6838504f21b44320870f1102413c325816305c60d043a6913f013e0eec53e81cf0b39027e17186d10c821c3c440904f0c96058c89f91a309ce22343f88887102a22243df8ac713d62c4c12882b9215609b41fb826f05ee07941aa809f0a0e14140e693830f4d16b61a0874d175209e41a0874d17321b44320870f1102413c2d683bb14d60eec3258163237e2e022d6c3410e9a305413c83410e9a2e641c2940917021b44320870f1102413c3258163111a1fc416d83a725fe20b49fa824f231a0d342d6540984f21b44320870f1102413c1a0874d071e0e845c093f58c96058c97f9408870b0e141a0874d27e929ae5b88a6b13b305cc8df438586821d341c2827917321f0c1a0874d17020d043a68f4d06be09e43688713111a1fc41fb83410e9a2764a0bc2b9158d27661d58f348f870e7c589438586821d345c083410e9a2ea413c83410e9a2e643e183a705ba27640b992ff237e20b41c2824f0b5b19043688713111a1fc4440904f110e205444487bf05de305456384e70c960ae47ea826d04de078c04f83170b5a1b7c28384191849276613c86d106821d345cc87c30e26220482783a705ba51149ff47c384f20d043a689d904f20e841a0874d17321b44320870f1102413c3e192ff158d1f0e0b1864b0f852e662b4856517313fd6a0b84ac8c070e5437e83bd05b21bbc3018ff50e21515e7f886aaa8ab189c3654ed985b21b4476c52eb87a24baaa29c18925d951460e381c5205a033c0d2544f87624ef2a26c0ff0349512e33c85d2a88f1b4437e84e507fd1aae30786ab06e53b662728ed8897b09bc25e826c8a1f143c43953f98aca4fe2a22c1630c9629aa416c2dd105950fe20c8612a3470e7c1d08a8aa2db058ca0e49d9873e0e845728aa313af4c0c791490f815e0b22430c419121d0d0613c834120651f0e1c7839f07422c0455b930322d90d0613c834123460efc1ca86d10f861c4c44488811fe2218460883950dfa0954a13837302c61aac9768ba50c82157423a8487107a19bc5e148619fe2413c1ca8a77039e0954a13907702c62d041eb902927322f0c5fe856f200d1f0e4ec89d70da215a42b28ba518224bb43e18163157e2184a1cd09522c14f7623b883ca38319bc41e51a384f20d0436883951f4718d4a1e87109db31bbc7d1475b809a013c2ec42c1858249321a0c27906822df43ad83d327ba29da3adc6d1287e2afc8b08887074250e476c875b18213b6636886fd09ce465c5a08c2923460b5458691c1074e097411183c31db150fea1c882914ed50e61ea8a7693f70ae44fd541d89ce507284bc3ab1a491ce623c849c868309e436883410e72465c5bd865d212e174454d5097868250e48cb8b7b0cba18d4368944b0e1e222441d90968e7309e41a094470e761ce41dd827906821b44a1f8a9b22c25114444543f84f250e41a086350da2512ca1f489f82b2227aa25c94f129a15a43e18b48a8730d04a1c544796320f5c5185445a06e207425a944184222deaa1cd44116d94dae4448e19907650ea1a0c3410c6a50f4a224341868218d4a1e86d10e1e45842b28ab286830d049b58e19069e3c8c4148a10a6d70d0439d83d307aa28941a783d50c6a1b441d594470e1e22048278a6714224bfc9b59438a88f0eac2b48565172e4dac57e434186821d6c31a9445111a1fc4a235449875645faa23c3bb057a510c1fb54458da21c44a21c38f1a490d06368944128862acc1a083c3166a3f6c5335443a88620a4533544387aa299aa20c6350da21594a1fc70f287b222441d863528770af433186869c3338644148a24a873058c3258a3ca86f0e9c8bf543587a63c8a1a0d16121520d02a19c17f25d950be0bf816c9a4b05fc69250b5a16a0732a07d1f5022516b607381410b594ff601980370a0d2a5e5498a9723b62a3a952c6510b6521461648efe8f930b8c1e991df25cd0d061d092a484f30d04a0782788f871964057938509b213548b3939d09ea10a435b825703ee0a442d8824b059d12f6118814701921f221ffc5890f8509e613c8341170250bc5898c33097a30dc32a83ff10a22b1c129863907220efc33193a5259e1f9461287bf10761b6c9fe43ff856e0afc1ff8ac6a85f0d0461984bd1f0630da25ec27906822e0425e8ba9057a2c4c31b942ea863121c2ae542f8cc64e943f2942990761a1a604c6d50c6e30247f3490f8a0e479c07f809d034512f615e827906822e04a1483b5097a499c2c38ac704a60e4c5d4870305923bfc1df890f1dee0f7c331863702ea157423a908d0a6550b620c84790ac618dca15c80d093150a61a08750a84f0efc12a8376a8431dec13752b5a56a479aa09c1750ab54f1e27786caa3cf158c8f35399825a0712173c2e7005d214632a83b7241202bc1ff885123d25054a0984ad08d213640879399277146d637c85d6a27b1554308837687ff19541db9209015e0ffc08d862d04ae12b4a099399040d41fe3088378a0c3058c0b64f838caa12aa72ac41101fe141a447c7bf04dd21b641f86808f8f05d4976459d838a071c816922b03490d0613c874b0e9a41841a087c707722dfc6188b11158a0e4415f859d07ae0b241df8ef68f8f2dfc6188ac50726094c15f87c70dea0f5c81482db0bea2f14164865b077e509c787917902c6073c0e2888f025a304c2b78bfe8f8f2b145bf8b43077a) (q (ReplayFast.packedGroup 6 0x11c49eb552d857e4aeaa95c3d7278154a6324871eaa4f1f84a4d55259f5251f2a91c1dd205541061139040aa4303240b0551f87da3d0aa8ec4ff0931546e1ce8f38a45f0e749175445a88a21eaa8cd5190aad07960f291e0aa33058c4164ff789d215bc7fb5517a75243448b750938ade424aa8ac0e50ed950e6a1c90eaaa2711e441e460389d2180aa53c58d294d54461d79488a9a31b9ca6851b98e1246e28e3c6d5238d526e368949a8b5b18a42d64fe78daa3f9a96fc6d525bd4e461729390a3af18fc8eb48578e92215aa7fc74b2a2121ee1d7817f07161ae4a7f887a8963095410884b0864f0b6419390f8aa23543c38f929f0d624192a87c6150c36543639f86bd0ab13b662b48ed8aa170954845550982ea44aa834c65720d153f603c94fcaa0f1b7485c54df876a537aa82c74b2291540e3278e5489630ad425855018bca16caa7fc61b0e4d53f603884e0a9f7425487c54f9810a1e42a7bc74d258553d609c91f2a9e705d40e153078e92192438f86b1260d47ce07291f2a9e33f34a77c25506e54aee31b92baa9db058ca5c54d58dee5352a75c6490e9e1c92a74c2572055539e2018426a99f073ca6746818cbe1a028dec6752379432e09f90caa9cb161c31e94e0a9c7188c25654e18e0619b412a883ca9bf1b7439154dd8a6e160aa6dc70304a618e441e5137a26e1cda963d4d30ae64b1aa6cc563131d533ea4994cea9af0dc444d87e70ec213a42b887370c16155aa6ac4470a69534e33585730e6d44ae2ad855d0d6e44aaa68c66b0aea1cda945c2d907964a2aa67c1752992160c0ac81a6a99b53240af8582a997186c3118698a9933be42c145eb81da4faa21fc5eb0dee19c421f85d2a98f40b40e140fb8cda03eaa5cd4b90351531637b852ea987053409954c184b20b1aa5fd02322ad18062738600a96b095430451b98b1e46e294fd4b50e3d110600e8440a44f193434c460986e6425438b46018aca489c3008609253e1c3a88bc65f222d52f631a870e8883018c087440f8882103aa5dc03f007212b2a5cc09d093946e627791b8a96f120473794b58d6e1562193c2110fc61f5c19354b382ea50c2a58c151026552be32f8734a6570954a50437ba6560dea909c2530736484c84a8372a95b0ebc69252278dfa21c44398893110e489aa55c68521e552a632f90f2a94f163c2f98d84a94b18cc15d91d721ce4422a25c6f92895528e3a4886ea4770f34336825524751c8636e83b50e41528633784772119470623d91c0a72b189414945af8c8e16ba245c6c905ce122c2af5227a44e1c3a880c4f5272a15620bec17d091a157a87dc39b04a6190c88050c5a18a43ea909c39b242521ae1cc886aa93f18cc41e549d82fe44faa4dc56922450b9e17282e6a92705d40b64fbba926220c0ba8fbaa93303140e654979fde188c4414fbb8c463eeaa4ac18902d9482e9058576a9270f64a2e54918c921d2438f548f8cd65192a42c645290952367388f3aa9173f343558360a353094415c91a8a91305fc1c5862d0abd521e01e803b063952163358477247d0e168548384a9073fc41cb53c5829a4f12a40c72913ad51fe22386f70cf2453aa3ec3c728d951ee3328fb6a8f344dc39954778cda3e92845c5890cd20844845541f82c6192a893c80d21a6161c31e941f224d3e967d28844a8eb17948ed41e583ca44faa39c17f27fd51c62b990068d5f1bfc357528ba0464a2aa37c3af0435503e31c8620a2e71c0c7e6940ea2d315c48b445518ae245cc2a8546d8cda3a52a35c6f921b951a632f863522ad4a7e94f8880a8cf0e7444252c78d0a3fda91ec7e324791abe30786af10e60dc491ec895258d183e307923ca0c707240e28093017521ae831886aa8cb190c1d09156898305cc260546382de03f2a30c0cf0385517e11e82c69fc70ebc0bf8fe2a8bb1bcc3a1526d80ea49b2a2dc65528b30ebc392544582fe1f723a0c6f507ae1d025cfc3d503122e7aa07c6ab10e10b3637982cca81305fc1e991be870b0e841c2447f87620b7412c87590b8e07d423f540588d210b22fac3d70be94fd60728139281d4f76222914ea2ef0eb48bb47f584b21fd28d1c2db021a0d6c18c511b857a5012855c46b0859395601f803d0b6d29ae1ea89d88347072c0d1434187aa20a213cc3d7025a072204fc34109ae027c1a0874d04f22ea472a8b81072a1b4432085690e1e22047f888890dfa0efc12a94270d56058ca188a6b178d395613c83410e9a027c72a8ac70da22ea432085690e1e222437e817f28622ea45e3847705723f1434b8d209cab27a44f6944894d719bc9ee488f8c86458415c8251111e222204fc34109ae0d043a6809f182912f637c8342813f09e4368809f072a0d043a68b990e2622047f890ab14d60c8413c86d1013e0e541a0874d17321c4c440904f110e2054444880d05de0b6c5d48a7d0c82192c0b181cf1caa2b1c129888d0fe222243df8395077e0ae47ea84bd07ed3956273864d076239544308c24a14f1bec8534e55840249f472a91c4a1574e945894a6b868209e4368809f072a1d345cc871311023fc487c8b4493d70f440e7817327310e161e1918c813f0e1404f45ad8d760b8c1e893e3030a0d2c0c0907c8b3b1bec88d438589ae0d021aac5370a0507960b983e0813f0d043a68ba906821d3460a83410e9a2e0413c83410e9a) (ReplayFast.packedGroup 6 0x1b7425a8b430dd209545bf92ff02c63c8c1dd83a5056a19345f6837b1826139c308860d049e1bfca0486b50d661554963847d105d12d636e825516fe3c8c1e88a7a88fb449c5e2847d174d0dee36e825516fe0e9c36e825516fe1ae41279158856b0dec15a84b517d22f5c32f880b0ba62d6c30993e1292a295a309cb5b28121b745f6863b131226343669157071e45fa2e9c80b056a12d4a0486dd20ce2fb225ac4b506f6184c5dc905520ee12d41bd9047166a202c3098bb9056a304432f940920aa18ec366916f213e22046058fa91d2a1b9c2e98bf2a0ef15a42658b96a08f202c25a837b1822415415a86cd295e15a483b8b968c270ad41e3837b096a502460890550c262e5c533904716da41dc2608b34a0ef0dec60882b50d9a207488b5047896a0deca048c11208e415236fc5dd14e912d625a86b70dbe504c52444b58d6e156435b8481096a504c51e44b5a812415435b8613096941561bd86dd0d6e304ca098a7a903b0e3c4d689af072a0e845b6847f1565202e1e382b48c2718cc2b484190c26526a36fc6b7030d12d6a098a7686f70ad4a0486dd0d6a1ac4405837b17da30c4319865f0dbe2ffc373857121e63e9444b8ba7206e20ec40e8c2b0cf244841e3911b096a176c56285d5205e08348188b7e903b4154a0446dfa8121b741bd8c31056a2fb439487511016207436f84cb174d1b7e27394090dbe1b3435b86b10832158c894853725a614ac2f990031f1920762ed85dd23b630aa1bdc2b510165024366863b103a15948b78889110220ec7d4837b229e45b483b93d91646174c9408ba2a2db221c40a8889101a139c5d28503883211e4283951d0a050dee15a881d22d250242b2916f11023fc47d4904f111220ec273863b1016161c35a86b117fa45b432f83c71fd60dec5fd8b650cf212d48178ab0a2d31b9c8b4516d97fa41dc5c9481d856a0f1c36682b510162fa440e8b2f0cbe502431d914f171a159c23c909f22962f8c2e98bcea29f132c405481d878a52bc2b384cb1719174e33c86df0d6e1ac496984470a8247342e9437b879a538474a90b10d5215341bd480b8dba502415a880b103a139c1e08587229e30c453d8bc50cc215cc23d90af112e224ca6d85cf158a21142ab8ba702c6513a8a7d409056a0f04833c6cd0c76453a40ec3c117da2ebc1ca8573215e1f8487f480b856a1b74366880b17da2fa452b8baf16b6198483c8b8d098205cc59793b3289e0f14a328aa890170ad437f94090b0e1b74273880b18622f145bf86330cc215cc23d881d112e224c41e85cf049e546240ec2b5078e42ba405c63b0aca41d48b78bc314922d4444488810cbe40dc7d490f327b22ed459283d10b863c8c1068aa5078e20722e0c65f21610ad683385c1056a292452b86b1013e3f2a2e0c80b056a1adc2e0916714cd170615a954314ae1594a04863b0b8245bc1288255110227f4518904f22da4bfa96cc4e70aca4b62aa1c2b50dba29eaa9cc1630aad202e15a86dd14f60ad44058a56a9f74dac8915435a4da41ae07084e08c2741ac309480b813e50d4833880b0ad2414c5cb480ba0ce1ac47e594fb286a502431d953917722e5c20c8613101620e47f385dd22c6302aa9cd05320cd53eea1a90671822027c8295435856a29dc2b29409147a45bc83bd42d1111419e15a8a7c90cf0ec47ba42b5856a30cc36e8c372812411c4338b80a08f18cc1ca936b21fd219e15a86dd186e1d4435c904707a230cc15e81e510cd411e15a8c33057a1b7461b87511e46219e56382c907420e9c78242b5a8121b7415a809f17da2fa44338a6b16b5219e1ca92a121fe2cbc44483d71076465c9408be28b831bf42c38565238222248b742b5a8121b743588fcb2a761d0c8b1873f2a560eec32d82b5178a17045e142b5856a17048908b7f18562d0c12a90668b8317045bd92a1167d17063198feb10ce2194823854b0b8243fc1ca8b18856b30c45be8c2916821bf431d839504aa46c410882b520ed21862738860a81354e436f943515720e84321954311023fc44449549184a53ec59d8bdd0dfa1ac41289409180e5534aa58b76aa9b0efc3558a6f238240a45de54098dbe50d455c82512a720e84aa188811fe2552461294fb16761adca048b77077e509c35581632a9950d636f954929f62cec5ee9539184a50d45bb83b1072a30941df8a6f07ae027c7b0554d8dfa45d45ce8641294248dc5de55438dbe552461294fb167654e436691612a862ae41ca943516ed552636f8a6f0dbe55245bb94fb09822ceaaa4c6df14de1b7c1e09539072a2f7436686b70cda095485b88810e261594a098c06a9f71b7ca9c94fb2a920e8455c92ff02e629baaa4c6df0d622f74a7d95492a971ca404f953b14dd552636f8bdd2a721b3461283c5222e307caa388812936135c5ce55479f521d7aaa2c6e9251553ee36f953916ee0e54a7d95438dbe2f74a9c86cd0d6e526c3898b9d0aca459c6034385870a45828a7c395243d174e2ec85d3229e085c2fe4fe9872a3fa223fc65908fd55060b1953e88cf119c12385fcaa7f192ca9ed03b293511fea0d847ea9131ae435b83a72911414e35b86b120a61cfa068c0d1016d1cbe33585730e5d54ee1ea8742aa731b7c36e8c22aa6f222441d85caaa6b1ca404f55338bba308a760cf29201a3b02a98c465089954be06e82d0a7af)))) (q (q (ReplayFast.packedGroup 6 0x4ef20efc5d91126173c44b90d31c6e2df42438c110e022e9423c85e7178621142b1857117fa077c61486651f6e2afc1db86572412449c60f4fb78cca094c3228fb68bcf15cc4228be883bf2e9471b91db17d2077c2ed8fe7183d176671b8487182241748e98c290ae215cc5fe8bc30dee132c33c844723b6176412081df099e17f20efc6790dee111c2ec91db0e0a1b6c32792090bce12ac0ef92fb22ca16da5cfce3716fa0f042438c11173e1f9c1b887611136474c2b98bc309962e943258be8973f0f048f59179173d38de71b83d1213230cc1e883c728de20a41648751157e0ae478952b588c6138271bce37256a30c45a08487182254942b98bc3283e132c5d2541f8ebe224c2e788970cda1c0423c941f157e0ae412886452a3a20f420e8587183d507e8fd941f17d15496a92954382e647eaa92c66d157e0b2415c951d1e020e7458691750c3a12aaa8ec38f07523eac58651fb8cae0eb412c91fb0e4d38de61983d5232e54943798e3717f94ad65a0866d079e05cc8ce8b410dd21ca4386875128ca2afc1d592ff161a0d7c1cf92b4a89b159c89150e5a72216a42ea4b9f957e499c586448794ee121c61981750aba05b42ad92ed2862186c3168bfd17d21adc5d28bc320e2224c2a5949b18621c9c1db8abf076a21ec5868b7d07824a3a258c343037a0d1a243c7292a3a53fc61890e509022e9432084871786188c37e873f0e8a458c35f86bd0dc61bd4614855b1682058c53b83bb173e12c45be50e58aba05d453b50998e521bd4a924f0fa33a1c4a764c09d289938de5a08c290dc619a41e1821121ca215484c9543157e0b2415c8f0f1d92145c28682231c6e3c2c0148efaaa871afc8f050e587861d8c3ed90e5161a3c8c86c8abeaa4b30cc3a1951d813e2fa291ec2ff0f9e48f2a8cc4630899182616b86d30c110a6e375829aa8ab1c24a2a855ea9cb139437386aea9b71af439f43278dda0c9a947c3971f9e53428afc4e722bd077e2c786f7088e19e4a6a86cb0bb204b494781dea93f161ca4f54bf815612b2a2bc7030e22222444094570ce942262c3863b211243faa50c4c729a552562c7858d0bf11ce632085670e71523eaa38880a913526c86891c6a473094c1cd83c1207340e4a4486a12471522674a869b207149161e59244a81318d438853e58c7a1b3c2b3871690671d8444c883306e2174a871c3c921f2084487182aea78f0ad4892902b047e0c5a995c24704094afe174825d0719487611f921ca3170ad418e8319048a462a845c2510572422a333c26518890a6e333829aa3231c748c886829f8313a42b886e71f81154e23d8552a56b0d3c79c5281811a00ba353c709278d1a7e35686a70d3e0e5491bc3c1207f408ca5f903f0e21488e4408710a3eb0ad401e803b063545d60b9882ca2df0ad4036803d007601ac9f2516da032176423385d49ec74254a774e239c4614047b15041808a4102426c659109942a635685569fab45848548fd4a2bb05cc52d4fa78b0e3e9a8acc7032655453e31d92d8a2533c6c2cc8eaca0ef08f416750758d6e1ac42a181230a5d41ce069945e83cf06c40f35067878a523a82ac3cf295d411ea928880a05f41e45205025949e15c45264fc5839e071a7d7d04f22b91b761e686dc9f4f18fc7e2480b82c6470a36ec2551f4d174e1e0860c8a0719b483943618fc242c21aac25106c10ad6a048355056a174c28188930a9645bc26b84b48a07174c1aa85030dba502431d82b510162d6c2b2907509a22d42405c5d30a060ad440584d12049222e2b28faf0ec2222a812c355281218ec3668e5114924b6452b4e518ae62922405c5d30a060f1c336875f216215cc40584c11649202e26882b48ba7174c28186dd16da0d54a048bd7101622047d48a67098220763af8b34901743fca4d881d172d174e36e94890d6e504c51845038dba174c4f489ed1702140ca1b8c148a07174c36e8b8114fa0d542e98bef0aca502431d82b50d9a1ae426081e5158e0e8428191328dbb174ca0483550c760ad436683950dba202c5f78c150aca1c5c281c889110e203440a84e709ae140c5d4480b86aa0e54a04863b0d9a440a306d0b10e66183491146dd877e0d54a04839521fe22047f885d30c761bf42c386cd0d6e095490f942702c645d45d494a1246e2f1a33ac2552381174e15a86b106f512d62b2856717190d5636e86b1056a0d5461b837b8e9a216a1aac6dd06aa0f3c1e68a7b168613045bf43558dba29ec36e85d318260d545bf866d06f62fb415a94090d6a12d45e286751016133436e8bed0cda0dec37f94090b0e2e9c20c856308f242344038498901718f431f8ba7205e2b1225ac4e70dfe161c2b9847b101620f431f8ac504b24bfc1d28e5102c612d45a1480b8ae6225c39b86e909822d0a2e9c6dd06aa2dfc4f189e5286d0d5636e8a7b0dba19b41bd86ff17da50242c386cd0d6e0d545a186e905b2202c5d3863d2826304c2738479257d0d5615a84d70dba1adc81286dd17da50245d384190d9a1adc27385d30ac611e42b894e517fe205c1aa8874a04b504c609480b89ae0ad2359c6b70d6214d2309c0e5027247d2308c573215d174e23c85630c7a1064422942b105d0dee36e837b04a22b1225ac5570dd2409223ec419256a471a1bdc6dd06f6304c5f689e313ca09545bf83a508fa158c23f8ba688fb) (ReplayFast.packedGroup 6 0x1ad4a0f93770cce0c6c243809d0b5a00e42c98591158e0f7c054802f024e223e04f8a5a8b5b0e3c2d6888f21d2309a447c6d3111d16b65838b150d9e223a243c8310d8e1ad4a0f89c326ee1d6403a866706364c6c314861705220ee42d68c4d090e333c6738c8b07d60bdc66a83d1142516b647585ad1401243604f8aac8ccf4c6c3148617007606848288d3d0522199c5648ab70ace135c5514667a61e313424386911a55121e1fa866719950f7e36286290d8e185c2c98591052206840548199240d01d63ac89c3283e01d41ef8ce10d26338a1efcd8307e235043498d4480eb01d41d586c70d76507c03a8831050255241a183bb2482189c362858f1a620f7c8fa89ef121a274c4aa812d0dfa1b4c8ea82d70ab2269c3f18487136501d6920883126ee1aec36386b500ea0ee48fa831b032e042c0d0809b20e6552c1a14075a1be49044189377138618a42c6858f074e33ac9f18fd5058e47fc03a80d9013603ac2fc8ee89fab092c8168ee9a63a284a675d3770d761b1c1bf86a3068601a4a2f47598b1e164c675930b0eb1360e6a986931aa91d66675924101ba20c49bb89c3283e1aec30f86270c521b1c30b8343036e360c77483df058e4d7c3ac4ee9a48206dc06e81931dd20f7a6c1c3bb039618a4363858d00da0b0c12583df0d460e2c416819d263a2a2c5838b150d9e3f52675d41f0d76189c36286c70b024c5c6758347036e15fc26885590b92360a98bc6bb0d8e0d0c675c61f0b1a185c2c7869908e209042fc4c4d9a2633a41328c4c9063270ca0f883126b24ca498b4831807a4ddc35d861f0c4e1b1c2c686170b264cac9208243040a20c41a18ceb025a4e6a995c6c70d6a4ccc18c89c30c52163430b859326f64de4995537b9a8234ac1f78d52a667270ca0f858d0b264bec1d8932b262f4c5c67091ad8c3e185c893c5810d3133d62c785910a461132675c58f0b264c2c92093770d761b1c2c686b526b24bec8db831901d64f1490a84b10135323e67285991a092e6613082c6938b163c2c9930a93874f0c4e189c5248227a49bb941f0d8e1ad45cc935925f6090c18c814d217d2e666478c3713861b1c35a8b99062e1f0c6754b99991e30dc4e189c513d24ddca0f86270d8e163430b85910d6a449c69883b9063606845f78ff519ea41445cc512793d216b453e4c8f93864ddc36386b503c6323c8d689e90c3e189c3638617162607a43ac8ac6991f16640f18c371386271492089e926ee507c31386c70b1a185c2c886b517020e546478d3107720c6c0d0905117de3fd45cc842b1ac134c69bb86bb0d8e0b0c140883126f60d0a647c1e313d218a436386170d6a0c5c6988b1303d2323c56380eb224e0a524e2d41f0bb6185c30f89c49387176ca0f861f0c2e270c4e2d5290d31270e61b9529138627b41249333138a3552999d2fb19f616646b3911f88d24c8a4e2d41f0d8e1ad41c7839f16260d6ca4390be938754a4124858d0b1e164c60e89c31ae216f410e8d10938716344e289c301c2092435d86c70d82163c35a84631f7e3ecc999911eaa9f16344e289c30c3e189c3638617072a1d645bc554d8d460e2a920c58f0b264c2c920554b83820f7a99bd33719954dee35d86290d8e185c148954905860d1c1ef937b024e070404d55498c52185c14882c310613d567aa8c26a97f189c30b94bea0a3164c2c89050aa8f185c35a871ea83f077ca0f9529813e2fbaa92c2d707320beaa8ecc8b09fe346aa6bc6170d6a067c39354bb99f6351417b8c9c9b0714846c1541fa94e163ca0f54a5813e2f82828d0a320a1507e9e185dd18594f0e2c68c2497b72f4c5d9856f17b54e6e3ac83dea6f71aec363858f0b2608741a184b107bd4de6149819b26374dec6698cd107de333a97dc58d0b2609f48d8c243040946b61d38316a24f02a483e50e381e64de284cc09f2635335669a8d1907ea335280bc679088e405a75bc2f505ee3ada836c251294940e623894949fc3187431286989f6f097c0c293e29f6b037481e4f0f88de3ed22e1c02d0432112a159c06b0b860f44159823f09820d9a727c3950e2938de35886b717d130cea9484e0985310cc1088ee2983f19dc378875a90bf018c0338544830713d40c1939a86ab190c1aa4449807a4f0a19cc4650672148c01584488d4b094432183c70cda1bfc2b3847910be2224440883d1f521a94a364c1184a23f825fec2b91f552fa6025804f0a692f0e37d82e50d952df60bf94309683027c52a48558a1a144c727484f827e1e423edc3f307da3d823b1c0eb23590cfe027833e853719bc16c83bd0dde084414d884f10aa3f343b187db21f241b48184b0d8c5a1874a5d4abf8cae1c9a53bcf651c4a13fc7b6476587820e5a2ecd3a50eca4a8a243c4e907fd077e53b8e3716fa077c619848716820ef46198e3716fa121c5a082d90bb230c43a5916329be41a461491b1161a2afc12a82110cd20d3c15c87d88bb338dc5be83951c6e2df4619848716820b642ec8f631e1d2e9633490e2890f0f5c84c41df83be30c42438abf0c8638dc5be8b9f8736094c1e688678cda40e22f3c6e729ad121e0ef8c311c6e2df42438c110782179c58686d317d2159443545e78e52077c3a88c311c6e2df41ca88670bb3121c608856517d1077e5cf81631c6e2df41e085d911263f345f481df1f062c341cb8abf076e)) (q (ReplayFast.packedGroup 6 0x8dc69684fd2a2a262c3b68cab0a120fb4071815102660cbc6ac422f81020282102c22f0a9a1e142c68593040a314c01c808d236e06646778d4905f2064466b81410202038c072907d009632aa102c54d2166121c1028c7301020a040504205890e0bb4117854d0f0a012410280930d46335c0a0925b0202098407190df20f91a8e36386b502b6402c7ef448785da0384117854d0f0a1aec36280530192030c0808cd718e6038c072815b0362024c65580b9026215fc261852a85db08bc177933b19de0be46a482ed0192114e0c98cd685db0bbc99d8cef189a35941198d631fbe2af4019813702be05446af8d2d19563074176428184c20a02117c48708a6335c2a690b3198608bc62986a31a36039c3c2887d0201121e2a690b3198608bc62986a3090e346a43ec05326b609847da46a38196274c9ad448788a6335c177815b1fbd114e661822f18a61534859935d04c2274c68d82818492038416886971acd08be66180e7157a15343c286a319ae050408082ef267633bc2298281045e08cc68d8c4d1ac9114e2c7859108a6015c2438d65125a116443e8d5d0f26112c3bf84af098648846394abd808a2af456e8d048d472c2c68d8c0f0d46039c2a6878502020bbc17c933b19dd303e0ad80db007215343d781450272357c655846f20261e24682824519de067c6a4826323e12c2e01c80e70a9a1e141248b0b0202051409c8d5f195611bc3c44b0b8b2616348db8cef05f21a8a140ccc301ce15343c28cd702820404177933b19de0be46a48b0b0502346a585c03319ae0504066816093a716342c9826104ca48c46774205809209242a690b30b1a164c01e933b040a46dc177826118a6496c9ad81391986438c655454d8f1e15346078adc8a9b1534655878f10d230746b1487d9956163c2c88453090e359422c8d5d089a1424434454d90fa153468d487d90fa35644e980c1019603340638c5319ae31cc04581b7016d274e682822910fa35645858d05008a00cc2c6858f13a6017c2298c2e93a718a40a0814519ae357c0db938f07b220b41af487d82a22c2c682829f1ca6346a2a6cd6704922c2c68280450066163c43e854d1aca4f3c1168d5f028a017c06089d296172c2c1978d590d76187c3a383c700e930be49693b51ac92c2e190878f16153076284858f0b22144428b8d5f2a623572607c33306422c2e9b68caa96030114116805e957b01140218d05066632aa4e9c697059d15362c6858f08a624b42a68d64925b114c696845919ea3572495c6c70d6a4bec18c93588f8b335c3acc5811acd1a8e0cf8d488a9b092c34985f6860f0fd468d409b8096026a157c26924050a9e0b8907c854703140668c6c830b17740ef4181994e03ac645407580ea0f0c0c2407580ea24ac4968185077618a43638b1b071a0604513418580ea06145a2429d8b1e164c11e821e837306e466840ed8076164c2c8809301da00ba14ccca5196a16f465641b9a63e33320c2c0750b1e164c11181b907b6340c1089441030a351c1ca8393185e45ec55e41858b1e164c03a822303720f6c6818211030a34d41a78b0b05320ed461742998b1e01d42c9822303720f6c681858d042230749509440837318a436381b905320e2c97d829d0422163c2c68c1d0d8e18a41c58185074e44fc5858abd069e07a4674429d8d8e18a414c838b071e06e415b858f0b2601d411181850b1a33fc1a783af074e44fc5458b0b160e2c541288669055e1d643e242998b1e164c03a8223030a0a6467f8d0307c20dfc0d98d0107e2333214cc0750b1e0c1c10889d30d4506e60c280750b1e06e4183821113a60a640c083e119aa346497882a118e10a662c7821100ea061431486c7071a0f8414c8d13069e45d458542998d8e18a41c5838f0b1e16341088c1d030a1aec36286b505460a6415c8abd22f64bfc6178b0b0dfa0d3c65e8d3f28aa153460741b98b1e164c03a82231a0633f41f08d3d071e0dfc2c7859300ea088c65c8c39030a33fc35d86c50d8e163435a834f07ea0ae466681b918d63434a2a829d054e2b1c8bd92ff160e2c54580854d8a9a422269ec18519fe0fbc6804d319a6233620c2c18500ea49d49914d31999a16f46704d2d88ba117c6af4add8b1e164c97e49d59aba166467843df98a6315c27f8c3e830b54a44ea818515ba01d430f86170d32394c0ab83df17dd27560c28add00ea187c30b815f0afa394c34c4307925a08444ea41858b2616340c28245040a45ec56e83070ea23612183c5930b1a0614122820522f64cec183803d0b1e077c84c8d2d1aaa0e54aa785dd13aa339c5bd4d2d8b1a163c7aa41859a5a185c35a87270ea20612696c1850ea201d41da835e9a574c946424b3d9b0a359c2cc8cfa830b06142c780750b26092410f8add0b1a36146b38cfb1a22166460e82111679308699b8ce0830b2b742c68d851ace33ec6968599057a30820c0c181030a41f2675d51d1a3d339e31486c72a9931362c6858f08e2450256ec58f00ea09342c692050bf101d603a941f0e9e2b72613c47313852b76aa38074956f187c30b8699090e4c3a4e1c24b2929269e2c68593236120c6667826319a51d662a590fe8ccf0e445c145ad873e0e5456e407580ea270ca948d8485030364140903c80eb01d4243c24d20710f7e9938c9c80eb16344e188310eb201d498d930f0d8e) (q (ReplayFast.packedGroup 6 0x356c03a872b0e5a361434b829902021e0c3c387ff0f321d4c3d984350112021c000938b0a2a15c441e859b02d60db43d442999936164c2c691b719f20be498e88431aa502de0c0808b03d6130c06080b7138a1aec30f86290d8e163c65c8c9f198a1e542de8747071a33041768b7a816f164c0c0858d236e0d8c0458049007241f407181eb095e130c2af86c70d6a1aec3629455138a030414c87950eaa02da3cac1c1016d0a6604d858d0b1e328c14c8599268630123aac593030216348db83630116012401c907d01c607ac25784c30abe1b1c35a86bb0d8a51544e281cb00a6187c3148747038a0e3403a85f70eaa324c6838cf11ae21a5c3ca87b30f0e040413982f91a72210c6a54795813649cc6eb4755809200e4045907d01c606044e285930b1a46dc028805300ae026c20087551912344434b87950f061ffc21a850d0afa34223cac9c50b2616348db8ce5009200e4045907d01c6040413982f919fe210c6804755813610042c785bd086e2dec4008755079a33b23aac09b006e16342c781d70b321d540b38c048abf1b1c35a86bb0d8a51540c089c500a2026c01b86290b1a163c6868cf7198e32cc6b68d8103ae10042cc85bd086e29b4602880103821d541c6816716e50d8e23889c283d706040458049007241f436286c7022203f40d085930b1a46dc071855f138a014c02b80c1013602ec25784c303d6343468384010a2e0a8e151811483d71b14363811101fa038c0c08053018207ac99a811305260c8c1b182491a7e145c69c41eb8302015c02a87950f1e1e4c3da879b0ff22a045768d6d19e2352c2a481d702d60e4c1c881ea95db044404d8401086a10dc28b8293184e3602540c09b198e4f246624a4f880210d22afc0c101760d5e088805300ae026c25784c306ae35ac08a840105471e4c3fc84348303033469180cd05462a040c080490072022c83e80e300a6026c2af850119164c2465d8a4f095e130c6948d1d0a92145c9058114949f2a0415180c126a1157e06682a31502060408886bb0d8a157c92181870996130c527922b146e34a468e85350ace45ec28b8bd08abf04440248039011641f431386c50d8e185c35a8b291a3206fc65d80fd0abe34a42a481a102161c9c68a8aed073e2f62594d37d165206846454b2982221b1436380ff28c506060248039011641f435d86c50d8e1ad40c08ca7021232eca2a8d29181e49543c187991a461524527816b024e070459483bd1a31303e0248039011641f40c0809b0a02348a2a6c58d0b1e1532585c4591e112b762c68593269e46dc8704abd849a3e82542c4fd10ba4e4c0718207199117de02585f68137447c04d4a81819a03246254a698a26262a4e9c047008a341a4d3c3c1259d114e2298d6a925b54d43a8487d828e34ea3bbcd7726fe35ba3b8c4c3204d1d660e78a5c87970f2c03a42a782de0a9a243c5490a2e1e42229cd730a2632c2206c63b0d9e42721abcd7b1ad6145c65842ed879a01d2149d30d052614342888cac852735a428b8cae840b053c9ea4109809603cc10340b58b0235fa04dc09b0afa359a04dc205192200ec2c985910eb2335c04d81a11a9202d46558771019a031468d8c730092022c01783f10212042c7ef8d36816b0814648809b0076012c075907d011631cc3ac8cd7018a0a4c6618d5f029207343d08779244212bc6b185c9096e114a04dc2930eb2335c1028c910076314c0648771195603ac04d820519221d6414981a90d8a335c62980c90ee232ac81683091a6e0bb43138617095a330c2af84ab1ac218a441687c505de03ac6af8149039a1e94206803b009241f46b180b50382121c2a485c91ab20d5c1e48b608ee30a4c661875919ae357c3bb924c8527357c3ac8cd70292081464880ed032e06546398d4918a6031414980810ee11f163e2887d14b2159c527487d8ac615a453447c5947e28e42b28a368eef142428984528edb0324926476b8d761b14025804f0a611b06032806729291a8e02491b28bef03ac83e454d8d2217ca076c04901d9121e284850d08a73574183c58f0b225462149c26104d2099c67789a71a35081e2c9859100724a02102c20501fe1b1c35a8207063624ac68d8d3707ea1f12103c2051a6e1d6466b83070526330c07382051a6e050c10381010f0e1ecc07f892b19de163c2c98d670d2e4c2c1648d0504c2480a103c2931986081469b82ed028603fc01986bb0d8a1b1c360858d0b1e164c2c886b505ee0bd46778d49007a24ac103932921de082418f82871a3601ec6b282611a0a314c065804526b61dcc3b5926f125a357499c911c8527081469b848719ae0a4c17a81931a910a4e10280ff0c4e1b1c30b85930b221ad42a68c53052633bc18d84531a92480413488c9118e428c6b084ad150a2a0c2b18a808527121c66b854d040a03fc314858d0c2e164c49585f70412064c14945f7840a1b1c07f86b50632114e24384528a9b121c0c88cd6890f081469b814301fe121c06680c9018a346c6298c73125600e40cc804921c64dd46b18cab183a47ca243c2051a6e050c019858f0b260fc41fa8d671a92346c34b92fb03324c2c6778c531a0a0bdc0eb82c904c21ddc82042ed8b1a163c1128239046a359468d869508e217da140c4af086908166b382051a361d6466b80cd02822af4019858f200a15f46b28d5f1ac2) (ReplayFast.packedGroup 6 0x18d438a436d83724dca1b5ce6305f239e21b1c901069e248a1abc587211a1ee488442ed889614d2151c6fb056a0b6c353429988323f22140c635213d068e1e081a2840f1b6ca8141b9856a0b6ca4341a38aca0e5474a87e123a106064588575115903f606a80fc820b1184a7340fd88c6130c27040ed81aa118c261938d089501660d281a7051602c2029c6f51f95014631e92b88027000404d86c50d8e16342c986b500260144650819b0322067c6588c8301fa32a428081a318c6031c0298ca7196a46dc65190090b324d5a029c051018e0d8c65340518002004c028819b00b2065465b8cdd01da319c04281050002014c1838509249e337a082c01300a2066c0008cdd032a32dc02c80ed18ce02140298cd9090e337a076c5930b1a46dc04d841103360d8c61086c7032a18a40d0838b19a6185c35a87270b1e27140d180891a62042c5bd8b030732306a02cc01300a20654000819b0d8e18a40d0838b0c2e1ad43938cdd0136333c0638c6703460224085805909f6336c2be8ce280b3334c314861700b20a3c665883115062aac1cc8a9080b31aec363858d0b1e4d4c18f9329068e06e46988b2a80a3004c01c800100a6015c04d8051032206646428cdd01ca140408187830ffe016466780c718ce012404482a719b2337c92184010a2e0a0202cc00119a63214009809b08221b1c2c685930d6a46dc665831d0301014602880130002026c20886c50d8e16342c980fd034603b463380c7199e11bc8db8363184203040098039040e0004642809b0b1a3374280898500b23ecc0dc40ed8afe0146363801300a20a640cf86b50b2616348db900901360d8c0768d77192a33cc6a68d730b320be499740ed8b26004c2c691b701364cc4183836301da325c643934b193613ec08240ed813610442c684ff01da35bc6a58cf113aa4d5a076c0e501d90a6600080530136336c64284ff01ca040c3c19331060e1e349168cd883030be45778363184101460008051199e336c64280c701ca319c0448cd901db144c0c0405180261b14363819101fa068c076829918ee144c02842998a12031c68f83070a263472028c05118e903b602b80ed018e3184072818118ed068e01c85930b221a8a0c0c057013613fc42e40ed8136104468f8c8b19d602de072885c8027004c06580c30002026c20886270c2e163c05b80ed0afe0c1c6508ccf19b2337466f8363138a145c24b8d31095a2e42076c6bb0d8a15fc63380890a6902de35d86c50a5e004c065809b060e06040d180ed052602dc65841a38136163c68f8363138a0a4c6b9921b092e2e420c0c09b082203d63138617095903b6065800100a6015c04d858d0b1e03b46678cd906c6271420085131a6210e45c88bf70ffe106440f853881db026c2c082931afe02de24b84fb170d004e0008c45002631542bf8051a6620c1a009cc410026316c28b8c3f0136000462284110afe0f7c9244013988202dc0098c5b187a10bc35d861f0c4e1b1425b853509922ed2009c001188a10bc35d86c50d8e1ad40768c4318b614d4a2a809b18b215fc2a48c5709f62f2a000c057013603240628181000230f41b189c518ba31240448c55080216f40098c4100a2310c07480f5087249ec99a40f58112315405bc51718b5014604d808918aa10040768c3f18b6145c07a886880270324000818106c631740628c3d138a31240448c550b7a014402490e30025014604d858d0b1e00f405b89b4802700040648181018a30f44e28c4906c631740448c550b7a012404d86bb0d8a18a4363858d0b1e310c009803b029a0144627838b16f60dac62881c1242a14ac787824314da02de2cc8c4680a300040648181018a30f44e28c4906c631740448c550b7a026c2c6858f25f6311c2cc8051038229b2028c6bb0c3e18a4363858f18a20e345bd874705d9004e0648001188606040628c3d138a31241b18c5d011231542de80490182026c35d861f0c521b1c2c6858f03464bec6238599002626d43ca907d18a20e345bd8a6d024e1d1c1e58b38802700040648181018a30f44e28c49188e075c04d836318ba30fc073808918aa16f4200805100ae00dc03f80130eae20143cf8437087205a42b78c5a8003164c0c0858f2616031400080b718ea026c0c0836318fa164c2c691b718d2166463585bd0b1a163c60c4207809a0a747d9924083d7014c02b82a2816f026c0c08363018a000463e85930b1a46dc634859901820c1c231808718f6013c04d858d18f23f6405b810919ea319463b854909f62f5205bc03903961aec362858d18c614bc7d9924118de0a7463583231442070c0b7820680030004044c4c3010d000630b81810002066435a87270136012498486c50c4e15640848039011641f407189c506c6164c2c691b700a61aec2c78535011212bc05b829903d6320c64c8c871912324c2cc85bd0a2e2fda14cc357196107ae02980570136163428081030f061e1c3ff87fb03d62f545ef8567084107ae04d841113aa10dc64740b7996a33e46c08c9b1aa635bc28b82f923e502260c080490072022c83e816f20bd000604580c1000202ea043c58f0b2214f2000c1eb009200e4045907d01c606044e283630b2616348db805100a6015c02a80c1013600dc35d861f0b0a12bc261855f016e35bc65a8d0f199233e461d84010bee1e540eb8c9b0e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1244270403b8076005c4ef820713de18d4331803f0872222441d899300d615a42b2896d13664e1431088ea80d700ec00b89df1202081c4f786350da601aca7d896c887300ec00b89df040e27bc935890086fb0df401d89e880d700ec480820713de005c4ef926b11023fc49d28955111220ec2e585db0f7e01ac034806d00de1ea421c8fbf254623aa1bec37d057a12b21bec4ad056e005c01c803d06fa0ae446e811b0abe240400b820713b600e401e92630c6219041488b0d12c10df600b83c306f9157e1d58946895b240400b820700d601a403682cf06c6276c256902906ba249c1a783c31dd60f548b88950895b081c1b188c286fb247481488b886c7005c0ef8901287a49aa00bc901007627a401e803f002e157c036806b06ce125400b83631396006410e89b90c763b4c491837d129a0efc931437d8dea0f4c86b4363873e19cc00c806d0b0a1bc486e89b9205643fc4408ff1274a4b9c4a6401780da01ac1b38495073e00e401e85db002e26e4874837d21fe238c1b188810c9a3fc49d2894d04b221bc3498290802f01ac00b8019007a00fc03686470b0a16dc10e89cb0d621ae44298923068e0d0ca7b929086fb0e7c1be88e30c9a43fc4408ff1274a43544a64495840e278a1bec03d04c20ae40f490df1d490db67828da904d23ab21abc25517490ace36b91c8840f00ec103874b013e264a103c2071372537c480906921be238c01e90f4837318fc1ab403b80da0acc037803b040e17f40ef89b9078e124c4e581b928fa170437389a123b625e42b989ad292622fa0dcc03b040e26e4034806d05660b3c01e88970f7e06e44a6905911c64a8c48083a906d906e615981df057a00ec10389b900d201b4167803d007e18cc44b883b223644a44498fcd0f7e161c12a93a529c224040dc836d11c60e3c38e837d04dd124e31983c70cda3fac826905c807700ec4f1442f807a00fc72a85b50c624f421d9c2d724750e6e85b87b886fb11d401c803f095a0df424a84930b350df61da88ee85670acc01d89e312020ed41b642b38566098486f82b9078e0944336803b0dfe00f41ce839b0dca278c38282070c9226e44e5863f0bb207a42c7867106ae25347538ea908ea0df4317439b856600eca3e88970f7e4a8c4f1820713710ace01d82b313c619241cd88e326be09644a6439b91c60acca0c836d12020adc1e6803b13c6081c33682d707224e9491d87e50dc61b9481b89cb2062083478190dc856700ec4f183b711c506e6034806d07660b3ca0c403b8e6a0e6c01d83a7037100ee01d87e1085e197c2e882b28f5300f401f92a4856710bc33f803b073610e446382b30fbe224a159c42f0cfe00ec1cd84390566235483884cb11a50ace217867f00760e6c21c8735056622821cdc73500761f84217863507361fec3da87a911991ed6217803b0fc21ed41c78fa28f6b196401c803d007e5054256439b8e6a00ec3f0842f0c6a197c01e803f21f60aec3fd88ed073649dc4448943107619449e885b28e6b1ed421786350e6a200448847358e6a10ba3dac03b0fc210bc33f84390f6a232c39ac2bd0e691f8636686d10d9e1cac4c147b5885e197c2e84735885e18d432f875f2852225a21cc069007200f4036865904b20b3c148403b878e26244b2803b0f6a10bca4d88811f523c1c37387e0807710e4491881f0f6a10bc32f803b0072445c39a838f0ad21594418895c8873207c3da842f007600e44ab89150872445c402838f106305fc0d5481f8da2262221cc42f0c6a197c00c856720f210e484f94af1226245ca3f891a900b10bc32f891912fe15a439a47df8a9649aa3dac42f0f6a201449b87df12221b4482a4805885e18d440047b5885e18d43da8801872a1d523dac7b50fbe0f1c2178937293622047d4888910761b4431a909f1e0e2dec373893b057a172c95d85db23b624ca3fdc42f0c6a06e41c7894d0eab0f343aa47b5885e18d449783cd0eaa498c1c781b911dd1ea68439102885f10bc4c4475787620db23aac25510cd16163238756885f077c21789230f521b441e3894d0cda09541ca921f216e1904440896523a216143aa47a985c61ed40dc91f5074a0e3c1a687a9111a1fc447183c723191ea636891610f511ed617183c70f6a222444090d31f5251b482e89cb0ff61b9c4bc89a1099a476ca3a89650bb63f9c4dc47fba0e21f8645f82b313411ed63688039007a526c8b087a9071e0e7c47788c704b24bca3d4d49b23a2159426b895d293a233a3abc03d007e5402217c7570da21a8c3d4875f1126152ca4d866d079e1ba419094650f6a231c21788cc8f6b1b4435187b511de24bc1d2836c8f6b00fc9c247a98ebe224c2a5949b007e3f4c4b2938511c51e7e1cf91568eaf1e7c3ab86e90da20f143d487b511ee19b41cf94651f56236415b83ab28311ed61e286e90da2180416982d5114a19b4a329295118d1ea637486d111da24fc16a86008f3f1ba436882b50eae0f143ca893f0cda1804a3282d3119a0ec4a434795856a43b23abc6d10d451d562b289ac8e8f0b541ef472daa7a2112395c03d007e19442db46a38dd20e5494546838cbe1a0a2cdc03f1e2d161601c803f09024e1a2afc6470b65145678a8f1a87373f4c388839b11d910e623c8567229510de021912e885f0b748b7442183d2545a1efc5872175099e1338eaa8797) (ReplayFast.packedGroup 6 0x27c6dc423b902e261a01cc6e5047626ac44e8039071e0e541cf894b11fe4bfc23f816312c654fc4c3403984d625dc26589630c82159c01c849e84d7456c4c3423b8cca1b9444e893b12960e541e089691d2a26dc4498fcd0a961dfc44888ff02c63b94a18816d0bb625dc2df899e806b261c4e489e1006e09c44d5826b11c20e6c372803520d21d3c0ef9209099626dc4bb823b220a1cba01ac9c913c209c44d5826b11c200c401a8963079248244db439b813e41a2135c271135600c401a80370736027c1d681df057e18e413589630792479c4db88111ff61f043f1426b806200d401b905b22920e3c4db826b21ce08ea1d6c9e7075a135c4b143ad806200d41e49505136d0e6e3328271135600c401a80370736077c3a7849b12c619141e491e7136e201c7fd92530759126e3a7849b20b50e6e3328271135616844db86db0736258c737849b871e126c1d6c3af12950e6e31c8031006e158c23c91e72296201c45e899f1f52494c9ec894b13d62482138c2710cae192432788e103be16844db4271a9fe279c33283ad11c21d944b18271083a1c944db874f0b42077a138c645006200d41c783af1296094c1e0839b04e11d96a7f89e70cca52dc1c7849b1fc6252a24dc03504a61d9447f82b52562077c92987b9103d0eb6a7f89e70dca1bfc2c480350066499c47f86d90936258c93f899f09ca52dc1c783ad12960b5c3e982fe893753fc4f3803512fe10743928727136e1d3c35b91c703be061c4248977101e126a4bfd26711fe1b6401a8033071e0eb44a583c105ae48f241fc3c5258d16862d0883f2599168631985a084771b5411d4979878a417224dc031006e11dc31b849a8b7f16fc84190708fc70e3c13540ef81de4faa24fc031006e11e42b3849e8b4300d401b85dd0b411d9612982d7006200d4019876507821f943f187bf0f9e09c417f869b204525b627393fc92d318ec87f8965a1a2259201cc80d0071205e368856509ce4ff440b880d006200dc32091e692cb00d401b86cf0b4525861cf839515a50a9e8f882f90f661e1c3ef4017802e0a9a2fbc0170bed257600b8f0e92af005c6734955802e414219fc017067d0e0600b83808307005c0c14951802e50da23fc01708fd253600b9444928f005c8de4943802e4f72173c01705cd24fe00b91008917005c245459d802e167249dc017289124de00b92ea888b005c22241f9802e07e2499c017280524be00b939c924f005c85f4789802e1e2212dc01704b504be00b812e85c3005c1704923802e3eca42cc01710b1247600b917e90ef005c43b491b802e4a7248cc0172465245e00b91ba922b005c88c4913802e3a823eec0170fb9244600b8dd89203005c85248f7802e41f2477c017202500be00b802e80fb005c03e48ed827e29a2475cdb504ca3aea473c099091d238e3678fe485d3005c36182eb05d209648de48718b0e1b5c16a887086c30d84a0448dd8cee08722b0c01708de158246cc07b09524ebc0fe842c91ab1c048af406f85ae01ba469c0c9248d18261cc8608919f00d482048cd8c7a50fa465c6d5229d19d63808674918f1b4496c485d8c7e2172461c6d32a4911f62c98bc2879318f423e432787920c9a45fc63d14e122e615a900a8fbf04e43ef45cb81aa172a452c455149d103e278840e91430ad48d1486b856a4622433c2b525510c5e15a8316863b0ad418e4319856a0c62370c2b50dc106c60d892f08c031b44300485d87224a6a429c2b52011210e369886a90631c048e0481f8c724b12402c3b128351fee1e293ba8fe713743f947f9a6d2026a3f0c40324b11f7e07281008f770ccc8a147b58272039428b843526991ea64ff8395074227ca3cace8907d63ce23bfc54b1f9a0b5c94c860706e51d5ea4791228e6b1b9c91b472b834a018400d83b701611c7628080e502724a1a298c6b10d6e14c2349c64f09550c6e15a831a8c6317b487b400588b613ec0024621802e4f5a2e8c517249910d63bf87f90166002c21a441f8802115420f45cb898602e22dbc15927dd16d63728c0a8b371b445eb45858da6426a2afc57514b912b613480a4892b03249ed4483854a0a8476e442f9bb6374c14f8de686fb17645f0436386c63a3c1f48e8286c70fd4a8f4355837a3d12169c13f0229081e3f383710ec222342aa86050e2901b66e38e69054239b2035c0171ffd01a69858346807f005c02590ce807b1b442b2913527f100ee01384831fe9005e00b875711c600ec01e83bf129900f601d894d007a094415c8495074200fc87f89b8807f005c440888d1fe21fc41b983f705a60d348fa403d807a0efc034403d807a00fc00b82b50b6a176c93e86470e56094415c84950742190c01d86fd128e24bc331842f25ae219434e854b0f760d54960871480d300f401f801724fa191c15c84950742190c034806b28721c4448e888d05b61fc499091f480d700f401f801724fa191c8ce849480d300f401f8017056a16d42ed82b9092a0e84331842f25ae219435094f080771e5400b403991121c5200cc6f506f5005e103801900da005c480803b00d601a42ed836313b625a43d48039137e239c2ee85d9139e2544a11902b1fb6230a034c01703be2404103843913c500e6034806d002e0b3c01c803d06f910e6a9b926a86fb1964586829080df1b4c1cc94b480d701a4037801706fa)) (q (ReplayFast.packedGroup 6 0x17ec0d684d9099602ec063846502de05cca95853713d2217c5ef94c9299a088409b85df189654140fc842307722b4c148802e93d300cc01889e8950349bc7a88a8114492726237906a920727244814c4d98b215f47e586f5277e15fc62981ad189a069262cc67f08de4e2427047458e7e1d1437a8c4d86fe0f623a1cc4d0e85314e2be867f2712458c5ea81cf08de13840d293bf037e3be4a958bdf044212bc09b93cf018e310c0e687a10ef24c149e98c51857a36a2622c0d509c1177e063867f0be627545958c4302c207342ef87a11bf636ec7ca8f9f0ef23112627c3d52a7631363a286bf23bd311625b93d29503311477140c7818e2a02625c9d51442310c0b08c4b1f1a11547ca4c4b88ba11647c34c498282051c70f4c47818a03246c64c4586463922621ce771b920a847354c4184f618ba61fcc3f1e590fae1f58ef4818f03340634c3f9d9e16f478f42918cb2095c1484c3d8c2a538a61dd4e9224a0a4261cc67f17a930863e28c20985f0d3c86d4aed87e23d6a534ca6915d930862f08f9c980b3ca470a85011e350c9619293f489073d640b4442f890610bc6028f0c983b1ca41a84c1b811a02c2607c51729e930161558eca961b03aca6149c997ee27221a8c09f14ad044e0e687a30f0a1e843c680e502261f7c5308351161928860218a2097ef11aca004bdf80f62f7a39dc73b0cf6418a5f0c2df063517ee23985fb17bf01dc2a24bd9a7ce4f3a5ead26d23d2151236fc4f50dbd0a0e0a989ee84eb0a0c13a4bc38ca64bda069c24b01a5120e241842e974b09dc142862e973f0cec10f4b918c3646625b9c61527292b2e1ea81c894672b2c519446588ca113a5b8c34f164906369dc8015031926164c28ebe86d70dac7008e0305e6381259cd53318552cde36994089657011c02280411ba12c1e0128b2a83a311cc0e84ad382e605bc1dc81f7005d28860238a2094672c1c6fe813d1c050fb656983ed07ea3d0236fc0271465178636f8a6e8bbf17842ef8c18965700a40c64b29819e40a49b04acb82822b2a586cf4904663aba11ec04d047a01f2585cb0b1c620be471d436b86d60bd417b8e64847308e470e82331c1108e611882391c192c2e17a82f71c652c1e0a18141027238ba069c04901a52c0e00a80b095db39dc78283f11de92a065408dc50186365a56bc5490ad52b4e77983eb1e212b2e0a3813b1bfd04a62348128950303240628d8883ab074c0ea807c94e33bd473b83eb1e2504a606d812894db43fc367922494d30adc88a83f307de3a0a230c04f08c201f252ec0e92679293e13280a6944301046df40c7818e032c6c3411781ca045a476c04311d900fe01f8359026504a600a812893ff011c58549f3819a032c6cc49ef81e604ca4f4cd930afa36421a1c6f505b60d0a4f3c08502d1278e1e683cf162d27865b883bd166d0cf619e8efa93bf3a0473a83ef1d0d276e13f940c93ab27544ed823704523b524edc9d51d8a08b477949d5845608e411a8ecc93733b5c1148ef48ffb0cbca58441f8ffa107a475c153067d1676171859c8f6b12dc3da44b9896e26e21b6c36d1b3e23aa218c4310971146627485191fed10ee21d818690e31ba44388892939f160c4e5c15b01be18824e4c58d0ca618ba4e1c643173d26fe31686252a192576024895c9373030c3da48238292208a4dbc0e10d2a11c427049b581ca4cd24d9c54310ed1cd616b83910da61cd24d6c2b5230126ae0f4910921ce471a4d0cebd1e7a0bdc714499f95960b6456940d381a601f24c9c04d048201f24c4c65f0dce44da267c4d3099e01f23e8c61b0c2a012402784c884cf1b5436c8b0684c736cc133826304d2369a133c2671b390ace15987d11f91261e2cc8ab886fb2bdc556837d16bd261671582f71e81105656b82d5162d0ea615a82dd075210524c1c6d307325512390c6490e9e1c823eec17f0fba0e324bfc3cd108525de1e993c086ef09541e6837692db0b5c1c8837292d34aac4174335866a49124b2c74f239d258e39187250d7247ba4a5c65f128f0afc929853292771b6416b94e492431d6c4e6491b87823a547e791ea9203484458286d917b90a2612b828891ff0924122811a91c700c40658f0891c30e2c94486c705d6251a3bfc3990efd22f60748168870305fc1c041db809a076c49744b1869a083425848118dce1b94408489d85b60c5a40bc243062d0dd63568374902329d44f58bfa820b04149d090ab0a55201e30a873e8ecb0efc3b247e38e52027c51547d388f251342b392da8f83027c52c47b984aa0e5433182bd0c6a467c3f2888929de1a84a044765872a515a278c4f11235193e086831a811f023c05845bf842e17b4a3545a1a3b6405c1208219088e1be433c875b0a5653540958153120225742644507874a4bfc12c82dd238a194c100940a893f18d49b5871489371c04a8943c987760e1a1d6c641093d0e6e06d84e084e309141ae426b872a0f0474a88931f9a152c38986a11f1108ee31d896511c500e61ea90ac806b00d401b8033007223841d088bd04d626aca0987c709c6258c4c385690da208ec283426b8742261c368856512da08ee8aa91328073227401a89c90072279c11d89ab1276252c1ca826b12c622f4a499425133e0eec1eb89871db22482135c23b13561f1c45e423b939200d401c80310476258c05789870aca) (ReplayFast.packedGroup 6 0xaac6ee4cad9dce3ca41508df6894b12942024b3f806600c46c749878dd22cfa131cf771d723d9c1318986851709ec145862e99570af40ef4ca78d621adc297450f8a1e2bca59fc6e5167d2dc664182330ae63d32119cb7115cd02ee03980ba846308c41198de09947403c6514ca584b24164651d07703c132861e286e9217a147264fc09f15ed2e46096946096e745ec12c865716e62e44317450f869e2cba285c50b0a1d32661a78b3299270efc5c04349879a0d24a774c918dfe19b4128908e8b3f18cc2cf491189d22442415c4e910552abe15c8aae991f0f1ca36903521b1321e3738c8688871b4c57c42198df2512c9d884430431322e1e186692351322615c825104d9321e3748b3298671b9c2b88c32990b197c48d4c8395fa0d3c59a426f8c720aec128826e98ef19243a7871e8fdb1b9c1e087ed29a10dd62b983748fdb31dc44944b182c60af41df94270fca3fc481b87ed208a12c41fb437588f60dd2618c2552559224659c8c3090671b9c5b2469f8da22d6a1bac833215231c2103c69f0782081c448903b06e91b6638182d70db23f5a63fd52720e12d5e3f2894a8d573fc41df86ab22b1239e36886cf16ad0a362ba828c8f730efc3dc44098812239a1bac375227931ee1a7946698f33dbc72285111ef131de2728c20905711ec4154c218db230823eac34f05aa0f0c3ea46ef8dde0b644394c73813a4d22638c3c1263242c253bc3bf00dd1e563ca8f6093bf277c53b8f3707ea3c0211ac22b046a3b3a637cc4701863722163c275058d31b61e591d114a931ae1a78a248be3091410143e587ca3c341f38e728bdf17c42f7807c98d311a48b24c6788d25002632c083010a363208fc8ef023d318e324872498c311b44c94c5988ae117c7bf4c53a91a39c474583f51e1531462e58027061929de1f983f11de10dae177836b13b609fc0128ff88fb71f6c78283e71e251b7e36f92e12441243e6288a76882b243c20a4c519c4613ec27e8e20885710b4215807b272d31367cb8e4d0a263e42625c4e908f646ba622c2b5254d310606d8c1a95df1b4436786d315dd30f635b8abe987307cc18b423f847e548a619c65f1f49244632f94ab0aad06260c4891098430b5c1c8917297b31b44a044aab95560e4c5ae4bd58c8648e25dac68917692f0e8169460976b1a3459ec0db011d2c1e23d882b29a52b4e06290b5244129c63448a70959b026c2088cfb1a2252ec59e938a9503026c20880af01e91a0e341845d08aa37c2538c68d0c5d29b65368e730196366a536c0cd01923692445c09b08ba11546b746018dd20f1416a86008b17222c2c5860b112642c21a4c3710691086610c802e858b0efc42142c385860b1403e483f8dd220fa527c565128527a6320875492970efca7749439fda1c4c440904f1f5221e2487c2d905ae2b32176c5d505d9173631a85cd07950a7e770829f054a3752481cf8b136922f687c8ace822b1e843d1878d2166492c08a448b81d24cd20bec17d09150d8615e835685d31b1c17440ab8cbe0d8201dc0ab007511fe1d8847e8993464c264486d8196293a430c63b14d9216631b894a8abf15cc2af41178272045a242c2271b45103e242840e904b18f443048078db646423dad0b91865194e32988588e8b0f0c845473d8dee250a391d16527be14d21b1c36314e10dfe1bf83da83bb3a5c0ee811e8dbf021445e46bd88b21ed2341cded08b237aa328d431221a15722cfc86d0b3d17ee9f985fb0ae615c45da45fb977215d45f945df9e0e41343414515a4f20f8219ec1c7067a070a264d12504460b7c18b44899c4a386c1798e0a88474a5c34343ed8c6618e455c43eb81aa451a173c1a114d10a469aa8b9c80b3016410ec1591df107e62ad855d0d7a41920e8c7230e4a1ac440340a388de3112046cb5307222ba202cc1db00b1022e2398fdc80b3074426581d10afa3f2c35e81870d62028c04580d903f2458c4128059011a066460d89db23ba4a14610405980b20746051808b0cfe243c148408b843a132c05181f9043a11bc2be8fcb0d7a061c35880db22c601640cc8c1b0e4607447d8936101150746358857d22c619fc5e185fb1841022e7e586b10e461af40c3867b22c61c1c33f84c918fe49a40e88903184101662be8fcb0d7619ec051857f01b607e438382e70116016476f42e78afa3f2c35f846f0dea19ec9df80a301b607e48b18489016244fc1ec421d8afa028c8b1853708ca0a442548491057a087470a42918146036c33f846f09c1087679485151e3e1c7471c41f9814619fc0fc8291121e0872148c15f0afa54ac5ec421d8afa073c53480a30332073c0fc80a30386132c06741f9839e15f4051870701b607e4067808b24563f2c9df867b0d7606fc02c81a7097e31020fcc57d0146073c33f81c303322f54a668a688147028c0edc1531df1028e61c857f03f219fc2be9163189a17ec29b84cb08ca217c5ef81a5035a27a426584d9225a53343a280a30522185431186df1fe9028e3a28c3d08461944a648137299a132c26c912d018e12448b1867f05220fac39e83d901460b94583834720a6076c7e140a3818e458c10e931518860b9c0e6807f0f4642cc0518c5087d7458c9e0822113aa310c1f681cd15021e92148d16312ee0dfc11083631e260fac62141f98cfe2f540e7857d189a06940b8867f22c6))) (q (q (ReplayFast.packedGroup 6 0x2a843738f0710fb225c41d865f281d219e5708b9307221b9c1d947ef869e0e7c3698fab07ee17fc96887ee83eb0b7c0fa429f853e3c4a429c6430e21207e37c93b0900f207c0f18806904b04fc072886909fa4942411c5130a223d3a3fcc5731f09157e02c81de8a4354fc5f740138866004a145c521051614842af857114851ed615a93668eef193428c476b874227c2314c66d0c511d5e1ca89e88d971d5c34e8fb88d8f0f1450f408981120792362c2bd2a151b0604f8b8c83eb07d418b46bba08e526a35ac3a710d5194e32988448d4f476c5244685802e29e2329c76111321702317d541238518a61e791368c4f024c4dd428b8abe2912000c00105150b1e00082c68c3f00045d2461780022cf22fbc00114e117ce0008c448b9300045da41dd8002077213ac00104e9023e000808e81df000407742a380020a8a2c9c0010d4d164600093a68b1f000492e458d80024bba294c0010a51156600088668a9b000476f451980024052252c0010c5d128600086ca893f15cc80386850c21068e33281a288a70f1ca3244019022261a1a4c6d117dd0c1e079914d25aa04c2174d1d123ca2e3214eca5f20e22922149c729168104be311848d025e1752103c09f17d9067e3738a5e830b326457c417d8ae22442089c66d1861042e3368348821319b464740f5872a081a05ac6c902f900562be801481371c243294091813a31ba044c64d05d1021e04884a480eb128463340698282044a020c6d5104900fe38588e0802f0e5424f401588de1ed2009c56f0a310006000857f002600042bf8015002e255400081cf0136185c35a806900ea00fc27d899b18ae067424b872712ae010201fc0170002026c01f8b8c80eb176c00081d3002e1b1c2c6859329ae066c0cf87f9133646b48db88531fbe4dd45794069802a005c00081cf013601a46bb84fb00ea317424b8a3680eb005404d80691aee13ec22d80170002535c0cd8c9b150a14241838b0080d3005400b89550002073c2c6858f0d6a17cc63b87c48083353451f83950aca2d1a01fc4970b02317a00bc0010b0215fc26b895a802b02d4000c6bb0d8a000400a80138136163435a80170026135c4b3898d0ad2106463b89c08027005c360804f009a012c04d84110d76187c3bb80f515ba004c9a084fb24362482009c88b0026026c01b8d77196a23b46b740178ed61b04027804d0096163c6be8d0b1ad6114c4ce401597d2217a000c09b0822163430b858f0d6a0054393954718ee17cc2be801700024d044cd8041192a00fa020d3411336026c27d84970342315a000c09b19c235dc000845b09f6010408583068083026c6bb845b000236046b7850d1045005e35d86c50c2e2b345c383070a5e12ac8164015802a15f46718075002a010400b84d1010e222c2be86170c3e1a644e2892300d2249c1128d45028e31f2034c6bb0d8e163c2c9815902a624ac034829d13a5005e2c78591002e132c29e80170afa1aec04d84110d8a32e42808c9d02b23be429a94bf0bed005e2be86270d8a156400b40758b1e16342f980150afa309c55b4041802a15f46bf403f8b1e16341488b9b030a2e8200bc7f9294d005604d858300821d34044854d09be135c26884dd0d2e021c2e4801519b6336466f84fb0a1a2f3a00ac6270d8a156403a809b002e005427d85fb1ae900560008a89013600dc5e78b8d0526125c2fb814d01d640b400a803f044a21f498d81610342011c62a40179512189c3628559013633044cd8bcf171a0a4c24b8401002e04248128c5a8803069406780010c4e1b142ac809b006e163c2c98c750f8a05840e38225173e4d3a085c509104502262c180410e9a189c36284d10ab235ec2e485fa8083026c35d86270d8a16342c785f3080224b42ac810b060e021c04485090a5e132c0a687f9099e33846bb82250002116c27d81490081042e496840101361044313858d0c2e16444488ff5150252fc0ca81a111ee042c31448918c4e1b142ac858f0b1a17cc04d87f91aee13ec58047f98b1a163c44893410ff215a42b28b94970f35ec2c7858d0be635f46b986bb0d8a14ac6b5850d24e124b62c1858f0b1a17cc6be892d268110062c7858d0be6026c6608acd197a266c9a08d77193636045c38d6f1602100428684910f012e1e04d845b00020c1c284925e9603360431386c50ab235dc35d852b1ade14345c38bcb0ace2f42566c58f0b1a17cc04d8d731afa325c27f934092b7026c6bf8ca919711dde025804f0d821dac4ad87770b1a1fe44de49d3813600dc6718d851a222b3400089d308ba1ebc580492381c211bc4914cbd997a4d046704cb9a682529a63ec0011985010604d80371aee31f4020898a995313ec6bc48ed89f623b24cdc99b013532560d080f4991b15d42b8897493a705040a38c8c938b27144e9499b89f6140464a495b813616344ad897d0832266a314c6290d8e0e2c04d902d14fe353465f8ca91aa2353c22d84fb14b932ce1848440953b070c4584a899966026a53fca7f153a2a2243eccb910fa336a661c09b006e058263ac047008231d2660d36526e132f604d84111a5532ee12383169973052c0a48cd0996f09fc965499d8b7a26725f0c3c7077e2d2a4fdd12517c240aa4dcc2bd13f508d611a89b898d731ac5084cb388aa116c6b44cb1845a27fa158c66d056132be14f8f131d9e) (ReplayFast.packedGroup 6 0x3ca472d8f2b0a92208441a856b033636a424b804583fe3c6a021c471132500ae29b858300863ca429b800b1c72012c79589cf1e5a117c01585092726396c0798355035e1eec7898ecf05560fac6ee402b9e5a117c06f8f29001638e41028e5b0a7e039c2a493930f0614343cc8f1f08c600ac0da80748057054496e813500560cdc08f40439e5213f477a80430a7e396ca6e810705ea064c78240438a6e160c77a80431b523ca427e878b104e106c79687870f66002c71c814f01ae015c2388789132608941238ecf1d5a011417b938b2706480c2ca8f1b04c212a480840579dea010c6d4800b1c723ca427e878b104e106c79688370f0e1ecc3c1879900ae24ac28482051cb6039c06b800b1c72053c79484710f12264c79582471d9e152456b8ead0922099403ac9e71bb9010e79484fd0f16209c20d87850f4620dc3c387b30eea002c71c804300ae0324061892b1cee377428481b518a23cac2868f1e80873cb42388f29013a002c71c81cd1cee053c06f87890086264c79582471cb63b3c2a48ead15ae4d6c2b682f72716125c1348860808711c40a780df0f12264c1238ecf1d5a0bdc901819306d9003e06480c51b5248ac6ee400b801615fc7958f251e5204fc28880431e3613ec22d8a5d1cb6432c0078781092e06446d440439e5615fc79285111e52010c4128e148087010c201857f1e4a3cac06f815508c201d40c78771061a396c1398a5d08be400c2f48f2c80eb3cac2bf8f250a2204fc7948ddd031e396c2a494f880873cac2bf8f251e523c7c22b80431c2a063c795857f1e4a3ca4088852d0a22396c2a480750aba1d62021c511016d002e73b813b00863ca47958583001601fc6ee80d501fa3c6c01b80931c2a05640ca819712ba36a411280c911a6125c0b087a308ba11548598f2d1e3e472c224836c8127024c09d80e514c223b406487831b521e340cc88690a2e1f6c78f81bf0b9503f603f8ddd054203f40f589031c290a8628485171e3e100c18641eb81aa234c6d48199275a1f6a07ec07f1bba024c09d8f2902b206544ae8da9044a00c406488d30f4e498478f851713fe04540698f2c80ff04ec79480c529321e843d18779216601fc6d4808101e24f4c9db8491096e3c6c9ef8f1e80ff04eca4c87a10f1a03140ca8e15279621a460285170fee3c7a005ce5b01d239dc7948f2b0a92002c6d488d30106120a005cf291cb63cac2a48e77022201fc00592ed09ae132ca308a6500b20a2a005cf291cee396c2378f2b001613442a4807f01fa174478f844f1246458c2fd40fd9cee03140678ddc801715241cd84af0016174436f8f1f09863772005c0e9027603146ee80fd1e3e145c243800b03d501fe795813b0a12122c1a987910f2e377403f87eb0aee12bc4dd42739e52142479284fb1e3607fc71c8f2b0b0614b40c787f71cb636a42a48083109d07fe81694df056a0534075804b1a5e160c0e7818f230e066c0ce8469203a0b6c78292bd0be6245c3d484a709e105be21481ff113902de27e80b68183057c237816f01820324062827311de36a46ee82451d9e06540cc81bb037e3ab470a8f051c723c4c17c832482df05bc71c835503763c4c6ee928305563b3a0b7c15f02de043c09d8e151e564f2c0e68c050f421e344da85090a2e1f8478f4273818a25746ee424b8be640b2069c4910496093477a82471d5a090476781cb01a63c6c24b8da904ca1ecc3c382e71c2a30145e64265a45609840eb82731d863852069c49100f609940698595085909ce91581a104c23c14179920284cb092c1268ef5048e3ab4039807b0f661e1c21685a703da099470a82f704e61f7c72d8e351c7109961258d2f049a01dc03d81cb1e4e4fbc8b2802b0a12043c53481a1032e0c146d48e5b09421db42928e3883db072c2c140d38496093477a82471d5a090476781d7044a01dc03981cb03da07bc13082ef05ee48ac70a8da905420994630846d013a01240698abd06da39dc7678ef5032e051c72d902d021e38e401580e3064610942e284910ede1252150ce6713363ab41508dcd00922af41fa8eb48543266c7568c6105423a8a4cdc24b08823e82411c8231c7d171e1d582eb0f96171ca03810f09ae47a22e3c3ab04b2171c3e5824303a601aa175c2eb02ee44fa4adc20d0422428461547d984220ae412887d88e3315a438c49578c822bbc38b49558ad22602496c0d9196d24ae27e8538924739642ad49219baa0c8c6e049118cf6536c0c348f7a18601642c145dd8bba2dda476c0e50a02040a136c64310a6499413648e180964302468c889101a10643ce48cd85721a941d09420903744fc7de881a8ecb0e5412a87650d3a1a844188b5691230e545ec488b86e2131a43dd0491199201e1c8870304a60afc0dc47218c720afc3df883b100d12ee06284ba8a2b2c340d243df87be1c84591946f14790866a25804f04310f7e5c986e711160f1c78388950e420f7c12c887b24ce1b9c37f851509ca2b843a393ed1739145637386ff17122b7c274874727da2e2a1efcb9311161c849f683df09c61394274851515c24b24468894d153d145616e951117110f7e5c986e711160f1c78388950e420f7c57083a902e628f21efc2d50dfe0f7c9648ab8871314541c4488b8e42077c433c3af29d51c865a4888b10ce1c840ef488b9692219c1e38b9324ce)) (q (ReplayFast.packedGroup 6 0x17c177830b1b9a109413484910149017e22080479b1a0e3c0158de3009e37cc0268dd500963704031801f1b7a017c6e6804700fe43bc68b8ffb1bf616f413891b511f60e7c4e8407f8042019c2148dbd0096370417787df0f0e200c0268dd500be37340158de3060204e40188dc9071e013c6f98065062616548e285ab1bf608b42de845911c6178c005867f2a5d011e6c680311b92011c177807e808f012c6e0804d1baa017c6e6804721dd01fe0278df31bde11540258dc102721f7c3c588270afe37d428984ff0a75017e13482a6808f37bc0258dc1027203940278df30b2a011c20f810280630e3c0e5803100be11040d6405f8062017c6e68065003e080c13f83f30015017e018804b1b8201346ea806300ca017c6f7807f088236f41538261025101fe0268dd50062012c6e08d8d04d20a9c060405f809a3754113804b1b8204ec0278df30626115402f8d8d188e09a47d684971bed017e02f8dbd0062110202fc04d1baa012c6e0804f1be6018c030806500ce0a9c1308b03092201fa018c04f1be601346ea804b1b82018c030806500ce00c46de805f188e033400580911b9a0a9c1308129010a2c0a048c04f1be6012c6e080630036019413f89db025202162488def00ff1c746fb405f85de012c6e080311b7a1f7c3c38785006604ec0278df3009a37541898cb11bf601fc6e6809100be01340428dd48123013c6f9802108aa035a03fc2ef009637040188dbd0fbe1e1c3d980330276013c6f9804d1baa018c0328313044e075c15781ef1e1236342ca8455149637ba018c2ef0096370409d802b1bc6013c6f9804d1baa0084033830b1b9a00c403f8d8d04d20abc46787b108aa1dcc6f7815d014d01fe018804d1baa00ac6f1830b1b9a089c0258dc10276013c6f98021052e00446f740318056378c1858dcd05de013c6f9804d1baa012c6e0806300c201940338c47019a06540058dc300622c0c13092030f5a1e3424585171bf100c60308065242d00ae026804b1b82248406980e70056024c6de402b81fa363401880d3009e37cc031802100ca019c0158dc9012201fc22c84551bf637bc212925727e212446e685950fe602da03fc0d3009a012c6ea8dc1027a01fc07483f11b86065c6f2402b9b1a012c6e0813d009e37cc0c78dc31bee00ac6fc40fd8336068407e8dc881cf007c03282ef01ce37341018107050e09fc6f283ef0015041e03282ef003e039c6e6820301a6013402589211baa08ac6e0813d009e37cc1898d8d0062041c6de811705ea1e4c6f2827d0016032c47189ff08aa37ec68b8dee820f0bbc22040fd87e23792073c0d30096370417b82f31b7a37940ce81a1032e3724623924d1b85035e92b8dee81a7012c6e0804f1be6144c6fa850910bd03062208dbc816f01346ea804b1b8201840328921016e36f422082ef27161ec43b9886d01730b3c00540b785ee024e3098116810b0894114800b01c21a54167407f84560c8c21b40478a0237da022c68b058d00de0ac93c50ec603ac816901d0a3e17ca015c083090d0046023803708aa0582007c14908be0582005c00b1c72003c0228f25028a3854075814b1dea052473b802b026e043c8fb81cf03360674a6f83030236004478283870f510116007800b1c7234bc2bf8e77028e050477a8e1501d601fc007857f1cee051c77a800b1c72050470a80eb0ffa40b418487da805700ac0228e76805700ac0058e3901e6003c6978147028207b477a8e1500ff149402bc51f0b1d0116007818f1c2a0514022402b801638e40078137040a5322007c00b1c7234bc0158f2502a6015c73b800f1cb63cac03a8ddd018a52643d087a30ef21e1403f81bd1e2602144f78093095e12dc78f8465279a1be420585f301820d8a049d3d301660aac6d480071d9e06540cc83331c2a3c149b78ef4810b002c71c800f1cb601fc0de8f1300ae39dc0158f251e5601d46ee94990f421edc28490cd1e3e12dc1e3857a80ff002c71c802b1e4a003c72d8f2b00ae39dc79480751bba52643d087b70ef21ffc3d380c501e6054c8f1928d0a123c7c25b843527a622942bb84591b523c6c2a38f2d033212a43e285a50e4901d60dd83ea801f015c73b800b1c723ca4795854900ea2b4c6ee807f03823c4c042800f039a1e843cc87b702d60f042bc40859e5601d4794854902c6024c0b68bb8801f39dc0648da9001638e40e08d2f099612fc262800f00021f6a03fc02b1e4a002c71c815300ae39dc795807515a637744ae822501aa3ca42a481631a5e01fc32884cb098622cc45a8a391e3e034c796845902c2003c83487c480eb3ca40158f251e5615240b180571cee002c71c8d2f095e01d403f8ddd010a526425b87a11e3e1e6494680e302d101fe0a980d5248602e40118e7f204240740d2851f049501d62578f2900563c94795854908de058c02b800b1c72054c02580750382035403f809302da0d8c31088ef187e383c6054093801638e40158f2500ae054ca64407f8a464f34013926080eb12bc794802b1e4a3cac2a4816300ae39dc0058e391bba071c0429499096e1e8478f87990f56148c232833902d216e4190833b065e003476782350425015e01580458afe3c92015c00b1c7200ac70a94dd008a073c9e24045801638e40158e1529ba14dc139850900ae14e422d804480af002c71c818f04e6) (q (ReplayFast.packedGroup 6 0x22ac2b488ae854f0b8c1a542a1a592039a14bc8c5115e456c45b42738e52027c4b842718aca2632134c981115e0996024804b039e53ca125d27f12cd091e8b48970846b027c4cb40b98cfe018403282bd017108b63358bd4845306a42f581ac844f476c85082410dee19e43ad8543099d084e8ed90a10482238409284ce83ff45dc19d85d708e6476477e824720b107b616493fb001507ae1a780e683af0ed407341b581b602c20d0cf8301cd06760ae81df02d705740aa874b02d505761bd86b1292213440aac1df02aa05740cbc3950c6a4dac38886a1129638643f2415d832e057433d8883032f1ca4103418b995602920aac1550e522d6c04f816ba186057602c8ffc82ab19ec16683d520520d040b981cf038a071c58681a50297132c915413f9ea23d7428b8e42827b2c5408fc5ad0ccd045e2d68b14820f258457140fd9d1a06446db40e79422062c56c80b701ce2c448348a8704a64524582863f0b0e0dbc392838f2a122bf45798703020e158c07e4107839e039c58880b70b0614dc0c58ad920d22a1c1299149160a18fc2c3836f0e3e1b34392838f2a122bf4579870301e603f657084d70996077c573866108f620f495787e5162643aca958ace81e7139c23c915081cf02dc0738afd14221f1ca0994cf039e05d457084f70b060e3c579855d0c8215a49f5871908ea0694639888881cf062c56c80b701ce2c4c0798ae10c82159c50883951c9e22047f8952b117903ce0738b1303162b6405b80f315f2430c9618ae703be18d43b240f39422039c58980b70a12135c2af8ffc81cf062c56c8af30aca03f405b8f9b09961d72060c173189d02de075872901822a1c05b8ad901ce2bf448285c707562b84508821b01e62c443a8907901122b9a079c0c1150e02dc56c95431421030607981df01821d3458940c181e6077c78e8a1101822b840738afd0ace041c3228479016e2b6410d8acf0dd20f3c365410781822b840738afd020e1a945884107816e0ebc56c40c1820e0304589410781e61d340ef40f3942203cc08386390cfe098405b8ad904362b3c12886630576045c589875f112e2c4c0738afd01820b245708d210935045e07980b715b20aec10d8acf0cfe09843a583d516220b241d083c31ded03ce33f80b715b20ebc0798750820f19fc07980e715fa1d4408f80e720962bf205bc0e715fa045c05b904b15c102de0838b1101ce02dc57e41358fca225c3064117820e2c440738afd022e047e05b8ae0822f041c588874f03be039c57e811f071e2bcc20e8b05022e04a6a16882e822f0dbc0838b11023e0e3c39386b70e962c4c3a781df0cbe039c57e847922962be41e081171132491443c905d159e2b9c2d08b08823f041c588874b16261d3c0ef865f01ce2bf423c914b15f22164543849106de0edc393841d15e61ac458281051f8d045e407810716221d3c0ef863701ce2bf423c838f15e6192c5088163039e52e2083c39501ce2bf40798b1301822b8423c8641022503ce39480ea81cf039c075c09f15e5039e0738b1101d62b843208905020e2b6448e942f16fa0e041c78af915ce0eec373866b01e5041e0738b1101d603f63ab8ae081e716148ab40eb95e6030404f40e78e9e24144a68ad903be53fc58980c115c22164543917d0d6e504c50840c18e5203043a880e7016e2a1c57e9167076e30f2060c0c101e62bf2060c74f162203045438643074203ac321888911021efc81b8fa9078e0ae412882b10c222332079c7c7142103ae2c2871081cf1ca448281df0ea2035c05b8ad9129a2bf205bc0c1150e1d3c3a581df1626035c56c83af1cde107457986b909ce2c1454380d715b21c0426580b715cd035e32f80d38c72251a060c0d3076e030455f40d3962224142e38ad909962b9c1ca8af30aca250c04f40c189962b9c23d89050b8e2b6438d874b15e62c4c27383c10ae642bc44985cf0aae058c9de8a10816f11ec2b98fa7105e225c2ab85c102c60f22053c2bf014b0b240054093905e225c43c409184a21c82042cf630e2101fe31d880080bf11e40be405785720944136404781e6461a018c0eb02663bec02b402b806237940158de3008e32cc6de4047809637040158de300c60194023832127ea0bbc1b340478056378c031806506c900c603f839500fe017c0188dc9008e066c6de8191009a37540258dc107420a9c6e6808504024bfc05789451262522449c4085806237240238df7033636f40278df300963704031806100ca019c042407f80623724023819b1b7a012c6e08df7009e37cc031806100ca019c03f8261010b2c0c248871d025237ba03fc0311b92011c0cd8dbd0096370402f94df009a37540108067054e23a46e68201015e2704213896b1bde10644c7405f806237240238191033636f41c7802b1bc601346ea804b1b82018c00f806500be0a9c6e6820321de41a403f808510fe254a042d1fd227e0cac138407f80623724023819b1bee36f40268dd50096370402f82a71b9a019400f820320d202bc1cf890b11e215a4479405f80623724023819b1b7a0e3c0158de300c6018400f806500ce09842f88b031b9a416c17c83a11215011e02384411b1a00c46e480471bee017c6f78497031e370c632802b1bc601346ea82ef061612b46e6405f80623724023818f1b8631946c6802b1bc601346ea802100ce) (ReplayFast.packedGroup 6 0x7520c1c0151365060600a87dc82fb0054267403f802a00fa07ec0150ac102e600a8620813700540c1407d802a2542035c01508fd019e00a893e80cb00542ce4063802a24da030c01500d5017e00a8804809f0054497404d802a249a025c01504b5012600a82e0808b005404d402f802a21da015c0151231008600a8914803f0054017401d802a01f200dc65f0845005600a8045003600740e788b0803b01240258a9c8037006c024801f00560054022804f009614b42bf81c302da22bc45b88c50aca398474e83531c99006e00e801b003f15f4470401d802a268a00dc01b0c92060200dc04f00961c7c1588530802b006c00e85750dce0114024804b009a070c010801f002a3e6c462829725da0aba010c01b003a012c0228049009a070c83888930a96225c41d88af0cd612bc373806100ce017c27088bb25da503c14b88a3076e008202fc74f09ae2314a4d88aa809b006c00e85750afe160400fc04f00963e6442a8f92803b011402f84cb09a20114031801d017205f4087801f0e56069a00fc4d102fa1f44031804f009a012c03280670b024d148a490690d621ae41b385fd068e175c00f40b9899602e400d8045031a073c2bf858101f90636024804b038623144579169116d03f63e282f681f706d40d240b9808a50c402fc8ad0092012c0e781c2803f007c032820300c60d74027804d124a039c47289cd108e26f2022c01b009e012c022805f0a5a02e437389a28173011405c874f02fa03ec07e418180c2019c3e8865509c105f603080671f060c0425540fd82c6006c07e817502e626a447c8c85128103f60b1801b116e22ec453817f0cbe246c45440fb808a02e43a7804f0096017c2968163003603ec26583df08f2006c07e817d03bd03f6027804b0a5a268a07dc547008a02e43a78581009e012c02f852d02c6006c031806100ca019c2708f8300420ebc1db818d27ee0eec07d80fd134503ee2b8857312e50086032806300ce01842708f8306ce195402f801b0e52013400e802100961c9c20e8429021e1ac435c9407068e0b2c4c689df16e2385a05cc05f00c2019c2c181930e4a318c82d830080bf15f400a40458172017c4f28271008a03ec1348569049626ba07dc16300362664132817f030203ea022c4cb0366011411a856912fa3f644c0423592be092c5c941b3934a25ac7ec94d91361017e05c8163003606cc0bf824709a2132c11a89b113ba017c4b54235808a08d2123c1b302e605fc284816300361ca414588c504e6091c4ba4273803641c444b88931076173c13992e9116d09ce302847b08ee257c26b943b135106ce05c81b304ca09cc46282650a12006c0c081631fd222a2139c0b90366099426582af118906ce00d86e702c6018c030806500ce06340e793f7077606cc26582730ae213a439988930b9e155c23c896b1fd224c2139c9b1046b25544af41b3991a08d41e08fe9136206cc4bd42359282312c49a40fd81fa25d44a088f9251e236a07ec5e701fa24d40d9c82b29a103f68f59179119103ee49e8fe9134903d672b850f0aca320a05cc04f009602e40e5818f01ea03ec0d9857f0a5a160417b88b081f7013c024804b01fa38a47c08e471efa379c04080c301ca04e428b84b70efa02ca07ac3c7003502e64608173129e05d40b193f7077602e411a8371111a1f9c3b0801b01f6134426b80f51362257c3208e4e81eb154c07a40fb846a0dc4446801b0e5209cc3a880fa84e726c44d48395079508d600d804f009608d42be852d135e08444d14235802a160a05cd3f7077602e400d91eb22f223e446d926713620e541bb40b9817203ee00d8049009600ac74e8f9b1c9a03142b9813b039a1e8407d84da81eb03d44bd401580c20ac438f87d1002902e600d804f009615f42968211017247ac8bc88f524ce235a108c6e70aa102e607a89a48037006c11a801b0422099405c421180c2006c108874d009616043a58c1f11821cec0aa85f504e6027c4a78cab131e0e5415389c706ae247a153c6350eca26ba108c04b0092006c2c08acb0173027c457401b80c2013403289ed183e006c18180b9054e0b3c16883a705ce0bd44ee89c7123e237c10883a105723b1a173c30301720b441d3806100ca0b3c153806300ce1f2c97f84e10fa20d948838a6885a30c0c05c82a70036307c032806306ba0184167804d05a20b1c4e3891f11fa1bb41e1839f069e0b5433482110fb23b441d588de85a301344ee892912160d3c17982bd1d8902e61818305071e0b441738c1f0172271c48f894911fa0d3c19342d180c201941d882d1061a54ac16388ba861b018403282d1183e0b1c4e3891f1292237c87587e5206e322a182c30500362792182c30305ce307c02680b9138e247c4a48211072a3b6a173d52b05cd0c0e4608063039e53dca6440458ace15944ac401b80364efc029819d2262074200dc01b00c2019c27090b9008a0ac603180670561011600d806700c2138485c804d0d62019403194df06ce012c35c8347131a54140108429003a043c7fe806500c60d9c6358e16803753fca828c1f0e0e018400d802100ca019c26884d70ce61924631848f094a17e40228fe086031f4427040f38c7a03ca17bc04f0096313217ac06100ca0b4416342f393a2084449442e7817222ea153c6f507a60a9a163c2bd00150ac671b8544855f))))) (q (q (q (ReplayFast.packedGroup 6 0x2204134410382ca139c5c6863d08f226444ca84ed09d603cc16b86d70b2a161c38085471fe242340ec85670732182438b8379110e059c3e788c305fe050c08187830ea60ab43b3416581e60b5c36b85870e0208ec0b287688477027407985950a8e2104440823b238e09a60ec82578ace0e644ab423b971e08ec0158baa84770b5c1cc87cc82cb03cc16b809d1fe205940158bab073209a41b941658dc601442ca85870e02151c23c863d211a16ec0b281d90832158c95b91c683b3095c5f841658c7a1c042c38479211a196c079904f05ae01442ed86d70b2a159c1cc89570aaa08ec444888702ca059c86987cf238e168c17f82fb132a2f9c2098143020617543c1820d03b21d4a134c36917c102760798269013a2a8c2ec8b4a813b1654134809d06f909a61348ba8808307a42b18299117e21240b1880f10320102134c0f30a8e027455680b717e2159c8d288890f7e4a8a04ec09d158d09962b184190c7a1b5c1cf8717111220343ce409d81e6212c14c405180a203cc04e8265005610e45d54265a1d22a8a028c051013a03cc2a3859504ae10e45f84229844e4b4a04ec0f30dae08a45c6863d04ca2fc42b38421073e1c5c44490d32752078c5c68567073e1c5c4408ff1111220345f58aad0c9a4e945af825907560a5404e873884cb08a42ca854704af04d4015837c84532ea4028c0f30ac61b5c23c805081e72b9457b859504ce284c57b8c9f039e158c2c1853701e5085612982d708320a644d582b310820fa4a4141ff842a07820f8c6e918f504d609a83a902e607c205bc1f1026a02dc0ff8a6b17d507fe4b2813483e304d44b280b714a904d605b813510ce2fac52a8af1005651bc553866d165a0e745fe4135816e0ebc01581df0e92528c42b83d50a1e0d7c505951b13e902de01580b727da2f7205bc0b717de1d2c13840b797ae18cc2c38aa9016e11e409a857114ae2f3c4f583c727663ee209ac4790cbe18cc2c3870104a21862098c565252504a61e08a3081bb3a6470340ad84ae0aa2015d267005502a6196889c805704d414b8129002a0bac33f83b70cae037405680a9157e48248fd86b10d7205cc0f2802b25ca329493691e920ee3f7c00f842d068e04c42079434805700ac09483b7157e1ae40f291fb02e6037405694ad032a005420b83bb0d9a1adc35882970cfe482483480a904d20bac0f1892d085607c42be81ff0a560f7c31b865f0d02167c4318fa920ba30620ffc65f05224cfc15e8e130ac616d474a889721a6471c60341f18cae07c433e84090a3107c618f86b90d6207c49c0801f262601dc207826483e31ae401681f1045100ae09483b7157e1ae40f291fb02e61ac4904865701ba02a4056825905d60a5c33f8705051e416418f81ff103e00ac23391cc83ff04a400a82970cfe037405681ff268e13820ffd2090252005414b867f05d6096406e80ad01520edc55f86b10d7247ec0b981e5051e416418f86b7068e0a9c1578c8103fd0abe33f92b50a550a9ea7e8130851f47a4651906f20ee3f7c97c8347088a04c206ec12905d60a5c33f83b70e0a2dcc8f4810f24da096432b82950486007406e81ac84d304a432b945923f6027c8ae42298d6208a403c9347087a099609883468453007422681250a86329a09ac74b20d104a609490690e9654a2094c2a7076e04d45b68b5b24122ddc55f86b1025215cc2b88a3116a22d940e7907509962d24082856308323a4c7b283f307e23c5c7ef8f46825304d41538b6d24122ddc5ad829704522d240948844845304d41538b6d24122ddc5ad84e709962d4423d8503052e197c37f88971126527c2e7824f04d2155a09ac0e705ae0a9c14b865f076e2afc90486b10d6e1ae41c883c1026a2f5c533893b039e2fcc1328229166a0d7c6418fab066a32841608e788453073c073839110ea08a42588b9084cb301c5eb80e705ae132c5cb8105083209942d085b5247509961af8c831e6104d6073839124120a5c09a8bdd016e18cc23c8112826b039c16b81350ae60f041c883b7157e1b3435b872909ce1abc3748265015e132c2fd8a49164a21d40e7822884cb0b5c1db8abf0d9a0e441e084e70d5e1b9437486b7052e09945c283df174616845914265872211e431b8112826b0f040738391076e2afc36682d7052e197c32b85c118e204d444a889302c620ec3e78fcd12da093c3038265051e03fc0d381cf1ee2295c2b18a3c851f0bfc0f1828f056e1a1a153c297076e195c8be86b10d6e1b3436d90690876504c8b38a6f1462039c153816d020a05e452b80e70cfe0e442be94fd021e243a153c2d70b0e297c52b86ff0dce1394439889505390a5e0ef83b729d507ee1ac81fb113909ce37d85f2807f05cc12c803e84e319fc12dc2bd014902de5c680b72a0e039ca2d8270816f2e3412d8271016e2d6c93380d7155109c65c683c716b60e441d993a527c20dc4265927f11362ebc3088bd684d3058c132c0af24320edc91a81a9035600a40e9810e84b719544d680b7002a2aa49648b2f28de295a048c38f0121080e1018fe080d701ac00a424b8da619043cf424787a220a2109c447044e084c29641198276432408c40d58c4a187406a854c846b1dec60840a78cfe029a00ac0150b8d022600a8088840700544e541d5802a17ba0c4c015031106ce00a82c2816b005405a418d802a) (ReplayFast.packedGroup 6 0x1e44ec40df85ba038409c94c080f304ec038813d05ba0c5c12c811f01be0e0c03c40df8c4a18740db80df0a5a1124893413d856a0194312861d00e2394c1b2824d0d3216041c1825900f3097c09e407180e204ec0a0815b0b0501c6038807902760b7438586890d221a340a081570236054418e84d1029e17dc89291a70289053e0a8807704b2097411f8de9234e409c296414987c2407a0a3c25f003d0516888852c82830434435413b85ba04ec18c815f063a0914026413b82b2013416e8159028204ec2be8fe1049a32ea09dc15908de04eca7b8544827704ec16e838b203e063c0398159028211bc1f0811b0afa29a20a0c13901f904f626b81b5035104ee4ec83d107aa0b74385857f09ae45d40b981e50352187431286168273092440b411f81c24b2a08dc35906b6007208bc39f0005045650a8f3c82230efc51a410f9d6e3acc17c8f34820705cc0d441018ad2159c5eb40f7873e1d4400140f1873e039a077c8ff06c903a618a831d05b64f3a072c0ef0349038e0d9922681b715a45eb40d9940227e42b889f681ab1b9c2748faf11021c542ff86052295033622382270a59032651e872d205d030e1dc8a7f000502f61e09478807f0eac01f40b98e061bba059c6e920cd023e15e8aae810704444114075872a174a034c61d011d01560ce8a24806f0f143f740338c560352018c05500d100be08d8262801b00b40ee400781b2328a002c58d20ed000e0178003000e00147b7800d1c4d00160028e4500064924713402f800e001463c400d89fa3dd2003c57f1d1202f40028e450006389c0728139039a1e843c688690a123de47ba851714c23dac3f08f688007000c00380051c8a03a40068003000a39142bf8f6f18f20b4a006c78f0f36001472280e90006066c6da80831eea05a42a48f78800f063c72f40038b06000c2848f79000a391428b889f1ed5000e0028e451d1204ec05e81cd0f4642cc3d0878d0b0605649268119266a397c0718003000e00340ca8f751b6a4edc23781151ed21244793810f18d213d4177854509224f7c7b590ab1ff61654793802d0f461ebc3d280050a6a1bdc08b802f24de07bc7bd830f1d7500be1908225041e087c76d4005800a3dbc0a9802f1df1001600294dc805f00142c180051d1202f42848d570a4615047b58f75005e00dc06180051d12355c01b8e270282054c05e8033039a01d40d687a10f461e9c6f280db0ffe1de43c28435016600744528459000e3da47bd810111b202e487e402f82a6148c7b58509025a00bc0a980051d12355c0a381411e7200c471340bd819a032406280bd1e0a36d46f284cb027900be01980051d123de40e687a10f4e1edc2bb85491cbe06f40dd8f611bca10d422c82a51ef600bc78240339ef200cc07881030a4603dc7b584b71bca06ec0614103800a160a07bc03301e212bc7bc85231ed612dc6f29243227606aa078c0050b0600cc00280f12756069a078c005006612bc7bc80f1037a06ec7b08de5096e3dac231844f0b060a0c0d682ab01b63b6c10b88ea81e300cc061c005034d02f606480c51b6a033c6f24033800a160c8168033029a00147bc8d5719023dac25b8de5038225743ca8359006100ce6ab93c5095e3de405e8de5096e3dac2938148800b03dc284857f1ede053c7ba81031cbe06bc0c7914d1c4e0644019814509fa36d40028b8d092e3da423492bc800b3dd424880610996135411281e70626379407880c30ee600144c58f6908be115c08f84291ef63dac2f4844a820703dc0b1816d1eea3de42a4857f1ede040c713816517ae3dd42bf8f6f1aae13ec7b481cf08d245940a441659ef215fc7b780f71eea040c713816302da15240a78d5700c213548168bd7039e13ec0a487631ed2101c1ac816e8207058c0b6810281ef15fc7b78f79040a397c0e792dd278a03dc7138f750ab6040e27e810282934f140a4876282c30fd400540a784c2029a0a4c273205904f69158d5704ee0a142c880ce823f115c22d8f6b08063da208bc11717ae15a460641178ac6159c5f2408f8c4a09ec04741038a922f5a023c1af008d03ce2b1887b28e102de0b081490276146a02bc3c104a60e4ca42405180a2135c02b409d823e045a02bc09d00ae014404f81ed002a2e0204ec09d27f6015c04e80b701e62a2c04f80a681e70274563839105ae015c04e80b70b2a099c0f4885d0f7a20e43e78fc905fe140404f8ec0816f2c3c2ec8ac2813b165402b826700a202dc31d80f30aca0e5438b88811fe2413c4438815015e073c265809f020603fc0d28163013a507416b8aea8207159427394dd0a0903ce02b80b70aca1a1205bc02b186a18cc58a8369027a014402b858705ae00ac27384cb179211ec33083bf04aa252c44586d8813b41fc01e40578b2a151c0ec805716be2bdc36b863b07320b5c042c3bf0109015e57b809d0a8e02dc5f88aad074607a436b8056813b0054028c09d0206050c5af8051048e296a028c143171a040c5af805101e62cc416a8547016e2fc42b3863d08f20e7c1a793e51112221c40687cf262212620a1c09d005630dc07982651751040e0a180f300a2040c5d484790b32165c2ca854703b2159c12b942b1111050e07980510206165c2cc8ba90286158c23c8595093220344448257186d050e015809c8207095407985950a8e05942738b8d0206)) (q (ReplayFast.packedGroup 6 0x11e84084aa80271bac009403b804e1d42004c07d14f6011c53e802b13fa002406b8a30801301f453d8105295a299c0048a3d0ac604d2004c07d14f652b4533867f27da29bc1d7802b13fa0afc0238a7d0cbe1bfc32a8f8301ce00ec964839d1ea6289453a82c904a241b400481b90bb6086423d8a48820b01f453d867f008e29f40828a3d00563e0c4fe80e7057e035c1ce8a31075e2142082c07d14f6011c53e865f005627f442c8a3127da52b453384792296297c082889710764214a9685db0d4e1782082c07d14f6011c53e802b13fa216451894ad14ce11e432f914b14be19fc9f68a6f057e12449ec8a250df60b2452b8419020a3c5a03ec67f00a6011c819407588f253b4a9f405380a6039ca6f8a7b00ea0e9c03e800314ae299c1d089fd00d64bfcaa08a3c80eb011c53e865f00a6039ca6f8a7b14622f541ca89fd00cf0ec4001405380a6019c1d7802b00060e744fe406780a6011c02aca7d025228c48a48a6f259e00ac4fe405380a629ec31a804714fa01545338a3105ae0e6436981290e6a454c8308a5e80ab29ec518811d11023fc47d4804714fa260c51283990da618d4a548a5f025201d484e8e51042629d2029ca7b0cfe0e7c00183ab0315011e09d8a670e02009c8b18a750b12011c09b8a4909d2014c47b80550396019c53d810d027a28c430180998da2295a023c13b14ce009c23d81410b06016452b888309ce189404c8a7b0c6a1b442b280470e1e058c96d4099804e04ec533847b22c629d432e8098808f139c8b18a750b121c0431a86d10aca1c3c44488870cea04e45188a25105a011a0a0c13b14ce11ec013916314ea19740e5809914f618d4086813d0eca28c209ec67f0e861f240c583bb144a4bfc1fc80e6821b064c0c7800307420e541cf89fd1462039c3fa810c8277009c8b18a7503f2525c48884f502f2016452f8a4908a2160c2198f8f1f264b742888e48827325dc00b8a30826f29248618a5e822b094c23d86ff072e522c1b88893294103e61518034807b11e42b284e70da200f438b81631112221c4068815093a3b2428240998056537ca8289fd01ce07445378807075e28c2033cfcb0dc600aca6f950513fa039c5378901245d012636482e501f2019a023d1ed01cd00d6a498035027613bca178fef030e013c7dd816d09ea0f7430d862d0c46011c0a085410a8615fc0ef84df009a0124a6583630c6207549da4049830608f412182ed0d7e078201ad27f004e15f47ec816d09ea04f4a49914502721d3ca17803514f60f7408a8a3d0ad2295a01ac5810afa3fbca4991131fb213d409e81390d2e05b4013942f07ba54a41e386911fe604dc03b91450ec602643848509056a012418c89fb0a5246e40cc83b11656275401a80c70286384415c89fc8287314c62c898a822b31ac08a413b9fde524c889813b09de061c311861b09ea50bc33f927f027a15042be89c907361384441800b00e628541f182bb053e30ec4fe414189ea3f6409ec4ef298a14f4296413b8cfe524c09cd27f1fb205b4a7e8ff2808f011c9c78582811f023c005411b834e2f0c0d440ef8cd60dd2076c6fb0b250386057835f07623bb407740278e52027c01380e10e9a1d2c08d81df165e2d6c076836117c5046e3a6874b0e52027c07086770de2077c5ad87b9040d0446555839507422a42076cb5b072a081a05dc3b100c307ec7768060804f02ec0138138817702ec39480270e96065c3e040bb81c21f8c013c74d03be009c0b181cf07ae50942fa865b0e961d348cb815501c21ca404f80ed02222f945eb8bb101762f42076c163039e0f5ca1285f50cb603b4088c62704f103b631a8baf17ae03b43b28b7a81db02ec3b28b64817711ec219856f12d24ba2013c1cf07ae50942fa874b0e9a05540e381c527322ca409381a9034a40b42ac830909f20d0c013802d01762372072c3a7031e0432070c5810236039407081c71839039660e80e102761f243a6874b02aa071406785150e9a1d2c0aa80cf022204ec07091970de60b34312838d0d721b2407280ed0a550396379870701c904ee0b983ea8107020c71f8e410a1a38f209cc74d0525046e0b98c1c822330740b980e1237d043616e918a81c30f5460e40df8fa64b7c5ee40dd878e0442064d2b3201a1a6203cc25104aa2a6a038c143184900ce16f8c38805f4c0400a4021804201c401082dd09ba063409c80e107163f841018cba8043008434b8581005e01e401989df09a23494145402f805e01e626b85810e1605cc97f85c9035100be26f84dd0236135c26889650b021a3434886970066008416e82b527fe01e414580c9063a16c43da8195280a0f8401740c98b02259426b84df09ba00cc268813b00f2008414586970d120c2c06494010eee244a064c0c91e32243c1f980dc81932f5c44780c914b101e616e84df09ba046ca3980338e9a00cc038c13b0b0500ce1bd86f505ba462c0c7810d07164a2406f838725fe18741018fe1027a32ec0c64021a9ee01e40a082dd00660e2c038870b04e6051402681f300410516385827305ba0e2c80f80a903c200860bd8020828300cc0a44079a2ea00ce06f8079056a01941f08032827b01ec23884691bd20cc418b403384ba46840bf8079056a019401982dd278e259426b87c5085d00be4ef8245005e1f141f240e1831e22e4122831880f3) (q (ReplayFast.packedGroup 6 0x79e01393be817f02fc89d838c83bb07740f2c173004e313a0eec6f314bd01f601d807c836745841d082b921e1001e00380ac814b06cc05240df896a036c5cb400d801a037a083c00d020d03d600680f481ef003407b409d801a02720ecc00d12b5075e0068b1083ab003453f408d801a02320e8c00d0f89072e0068b38838b00343d441bb801a395a0dcc00d224106de00692288367003456041af801a442a0d5c00d182d06a60068bf483430034483419b801a242201dc00d007506560068b52832300345db418f801a2ba20c6c00d184506260068ac4830700345d3417d801a2f120bdc00d17fd05e60068b7e82df00345b34169801a2b6a0b3c00d182505960068b6e82b700345934157801a2d0a0aac00d186d05460068c02829f00345c1414d801a2f220a4c00d1591051e0068bba828b00341dc4143801a2b420a0c00d162904f60068afa8277003457f4139801a2b8a09bc00d156904d60068bbe825700345f64129801a2f42091c00d15e904760068b5c822b00345d84111801a1b82087c39514610436a7b81df039e0022066c0cd2142476c091824102f90416087848881fb03f42c140ed81da01e2079c04b14a103b60068a7b09ae53dc0138a5f14ae28f4a4d888722c6216c0768a750dea28c4a2382d9144903b60718a5701da134452440ed89ae28f432094f714be1394368802710de289437e847722c629d43a287d513fa039c1d2802081c7003453d40d7804e03260ba81f88087003402140c3801a044205cc00d018502a60068c2a81231b4c16b9236811f138c139407d8592023a03dc2311b9501c652489fd147a015c518405b89ca1b5405c4055a57e051c1c6405393c62782023c677004e220a00ec671003a17b407140438cfe00ea020c00d0cfe00ec053400d801a077c983804080570b244dc800a801b003401582708083003402083af00b653ac02981de808300ac021805509ae011c2a380410e1a01ec03881d880f7015426884d7008e010403d8b4916ee2d440798b5a80f70154a75838f09a2135c021804700820f04073807b00fa2a845c2863f0cd6045203ec07d155203cc552407d842a015c5d7407b973a2ae402b8bbc80ab00340c5404780aa011c5334055808e010400694df00fa00ac04880550c9231dc26884f5253e188c06494ad00f6160c054801f891a18b435c80350a8601342df91110d6604ac0ff801e81a736c47ad84971e9502a65188a4914be1fb452b407b801a44ac0c984b280ab011c02a407380f601cc270405583be52b4048800d00a9024600694df01cd01f653e8047808e016e00683af02e6258a023c00d29be016c020804700562acc07385d9180d016e5b68047801a5422021c00d29bd01068a4800d801a006e04f802717dd003602d80430e9e077c020801b001a1c6c1da80e725922c641e3887d1e0e1844419804716d901e600481de80b70ebc00640438e9e077c02082bf003600341c7802b004e0b2400483af16a20f1ca598b6d00b615c45b2807916f6084c11390a1019a476c1ed8b5b09a638440a6804280f30f1c32f905d0926225c0488b7680b718e415f865f078e09442818d27112e1efc81b849b046a09ba020c01b001a00ac1d78a9a80371d3c655874f03be003402080d707820e3c015865f04aa415c546801b1566016c35486e50dce0dcc55d8ab106e2084c44d86111549016e1e08f0711263f34349896d01cd006e3a781df001a035c015838f00360f0493f8aa9156224ec0eb401b84aa1d3c0ef800d01ae00ac550863707820e3c00d404782da0124076404180821d3c65540418e9e077c006802b07da0da41c780790782006e32f90b70a6500363a781df0cbe011c06981050e9e00ac0ef8009008e02a415f841d0e0a2ddc03e80e71ea62dec37c801b1692195473786b90592016c97192b32032082410591b5214e01ec006401b8e9e00ac0ef8009008e02a420e8b7700fa039c00d81cf00822d6a03ec74f0056077c0048047015210745bb810500360afc32f84ab1f0618545ad8b491812158c2ed85dd16f60b2403e83c71e1904163a7802b03be002402380a9083a197c08280e71f0604349ec88971076503a086cb1910b22c8a082d2c91676269c58c40a983be0afc20e821b02e60b241d4928901ce0824964805b1675006e023874f03be002400d8189043605cc59a83a90541006e023874f03be002420e801b29262db460383c110b24b3c0d08b9680371d3c0ef8047057e0024015841d07da035c5b694b316a22d9437385750035011e3a781df001200ac0828a8d28de2a6c02380a9156652cca498aa515621fb455440a980561d3c0ef8009020a2a34a378a9b008e0e4420e83c101522a841f6865f08f2095491f404780561d3c0ef800901522a8420e8ab901ce2aa420c80471566158ca0282c919563c5a082c02b0e9e107455c858703be002437f93d90dd22254449810501ce2aa425586d50c3a45d454d82d910e642442719413156504163a781df27b22254374802b083a2ae400486ff0e8e138ca098ab309ce2aa2054c02b0e9e107455c81df00121bfc7c187c701ce2acc55484e701522a3443893d8815300ac554874f03be00243e38ab309ce39bc35b841d1f06240407381cf28de2a6c1e0839105ae24ec3578ab10dca21d455d8227154a046c0b180ee80fb1be42ea916d0151) (ReplayFast.packedGroup 6 0x1c2078d02717ee0c1a00fc62d09de1c2423e82e50df616a400f81e1273e4b52070c62d005200b49c885a9025d007e277870908fa00b42d4801f00f10376311862d0df614d42978541221e170c87240d9a85e299a064c64100d628e2061ca6312f2287a056c9eb103901969ef86fb0a5a11ac391406180c2243402281ed00c30114013818a808b0194022890d00c101160038045151a030c056875e8187030c4fe404593fa0114061cab30f8e524ca598aa115522ac463f8aa480c3018403289fd158e030c5598045955227f42b29169008a27ac0728a9a8187073ca599493154a2ac4a6694c90aea504489c406180ca2a3456380611536466c3514061951a019456386e913fa001ca3e88930a9602b4559945323360182056c8930a96064c554406593fa067401394f70e8200e48b18a8d15362a94558829b15750186388864115410036823819280130f5c0604007874200240068ab300c20e8400680ad121a01841d0800d015a0e7c545800703de07b2030c00d000e0e84030817313f9018603083a1001a2a3437480c3154a456c5544061801a001c1c7821b05c60e2c03083a1000e0e3c10d83c70e52003400482b500ca03642c589f481870034076808f89a2077a006c39f01ce001c0069481018500360038009071e003410d8a66801b0034003838f01861ca410d881b02c601ac1cf8a072a7e282a006c007071e030c394821b1036058c1e3806b0e16141c25a8211147a54fc006808f1499030e0048007015a305403587c325fe058c2908ba8815b02fc0034061873e1daa02fc17725e90026a2180078012483c00383950192017c03080e11692036c0564061871e0e540788007241e0024064805f00c102b63208b6d16b6231c5a84061815a01845a480c301b72db45c0857316a1030e34f864116da2d6c8628b50815b030c05d80e080bf0e540038b81072a002402f84cb01862d24320869f16b602b4064909f16f62db407882b5071e45a401b90a1088e084c113901b243902b61ca920f09962d2400480f1040202b203ac64100e9032608781cf00be00241ca80db16da2d6c2c585650ae603245a884d10075036e0048007072a30545af809f0aca0322056c69f015a2db45ad88d116ed03265768e9c81872d2425a80da815b526ca268bd680bf0f9c0048007072a017c0e783c7182a2d7c04f85651d39017e00380dc8013001c1ca8b8100be0024078839509ae03e45a4949b11023ea401b907116a252cc518405f872a2d6a004c38f0076077ca67800880270f640604007800e03c41ca838f0182009c061805f169202b40e7819d07ae458c2c184c916f614dc9b1804f03be53dc2328013169a2d846148b1680270e542b38b51002604fa056c0c107b21bd4013873f072a001c3398a2e80bf030c013800701e20e541c7804b0cb202bc02f84cb015a220c02784d7169e2dd45b18b6b0ade001c1ca88cb16b1030e00383a1072a2a6406184d71691030e1d08395000e2a6406480c31529032601380c903b9030e1ca83a1000e2a64a7b8a93018615bc547815d0389030e39680c2800f03c41ca8007169207c402588e703cd07c633f802704b5079e1ca8007169203c431a838f03ce50ec432854b297a159432c80af015a013c5b641e781e20e540038b4900be009c44180591ffa28aa003c0f10c6a19fc1ca838f28762194404854b2936030c0f38bd7009e009c4df950f05be001c8b541e78f3a5134208918511cd016e2c3805a81ab15c406a41dd818200641ec40e5872a19b4072826b11021a6c38941938aca47420bdc77f11260e6430690951fa104ce0118fb70265045e0bd80e701da19fc01d81b90756045a0bdc0ed25fe05cc00440ed8cfe07ca01bc17b008a01f4600803713862d92022cab100fa300409f803716ca05ec076804503be18d43aa4045806e2d9403e8c0102f6039c221813f008a2fe431d8754808b00dc5b2807d180205ec09f804513d22e4a022c07d180200dc5b283c1006e2d9403e8c0102f60b5c09f903f0dca2fec3388045179e2fcc2b2884281db2ac403e8c01027e00dc5b2817b0eaa18ec32080ec827f00dc5b2839502f501f6013807c81db2fe40258b9280fb00dc5b2817b072a000c03e83b11562297c0768b33014e1d040ef40ed806e2d940bd82d9077a484c5e7407d806e2d940bd839522c62fec52f952b16660614193403781da30043368a5f02f60f1c01b930109822ac46438bcf0da2519201bc0ed180205ec52f80e7006e091c0318ab100fa2fcc35284d7172500de0768c0102f60f1c3368b33190e00dc0f8824b056e2ac43e58b9281db03041ea8a5e81cb09541e6866d216d030601390ad03be009ca2e80591ffa002205fc027018203b2041c027021a160a015c6f3004e00ac2c1805903be02fc1ea86f50de6009c0158583232a077437881ef06be13442328c6b027d00ae01580bf07aa1bd437991f903ba1bc426884dd0afe113c0f7835f18d6020a015c0bf00560f5437a86f323f2009c0ee80e506be31ac7218f5d0a2215fc7ab402b817e0f5401386bf227e00aa05fc6f5032602fc1af8eef1e4640f205fc6f50de2064c80086bf03ce079405f802723c20b240f78c6b1e86378c1558ed68327009c0fc836303261d0a0fcc0270d7e079c0f280bf0dea1bc48c98cae8327064c8c741f38076062a0f7c3a70041)))) (q (q (ReplayFast.packedGroup 6 0x40404b4099971a040409540978ac6059a033cb4905ae267a024c0d70009008601089bb012a06e2020c041028a24ca020c2750c3e06b201fc1cf000900ee00380aa8043025c25f89ba803f007c9808004803f00541a08004802b096400f8041212e008400a802d07560122010c015005a00ec0b3812b09ce00840ab883f02fa00fc002404182aa0eac12c8041212e30542b3801f009300d41af80071e69010600a83ab000e1b04001403b875602fc07380f704b2007c0209097002a059c0c181570092176c03385710ae6001401b817d105207648ed83bb022e00ec05440678dd2425c0b3865f00cd01260ab80410dd200540c1863700920012033cfa50255012641483bb022e177a020c0bf02a900b606f81670057060c2b1812a8043096400fcf21000900661d380208027197c8118686801b01040c44005800a28c405f802a800b00ac013800514ce00ac00686f502ba038c31a876501ba2922002c0e3000a004c93588811fe24e92002c0050027003400c802a800b003400f89fd005a004c38480e300ce013c07080f10092282c0028569140d019e07180671126152c4488a0a80cf038c31a8369000e284c5028f070d361aa4373915320c22832016c01701c5004e0718007003e27f41d8802c801b0da41ec80c1001a038c04c80072a8a29f2006c06701c6280c0098a270e6a003450e401386d2004a033c01f13fa019c0538a1b01320da40718007142a289c0068a1d0dce51a40798569021e285a079c0e501c5019e0718007004e019a053c0e30132001caa2801f13fa0ec41a8800281330264071401f8056009c0718643014e007c04787651491029e0158027014d01c631b86e9078a3c1c44b883b0cbe0fcc3434035806a31ac06b8c6b006a06ec2c280f503ca039c079871311023fc40f593a5163100d601a8c6b01ea01c42878c831e9a06ec2c280070e26293c44082331f5203344c3947c805b19fc0164045808a077a01cc03903bd007e00f81de814b19fc05240198032077a00ec01d03bd01ce33f8072804300840ef40f78cfe03da01fc03f03bd017602e81de837317dc0ef41b38b92077a0d1d22703bd067e33f906a811719fc04540a38cfe028a0c9cfe103bd062e21f81de830f16bc0ef418586f6077a0c0d4f703bd05de26681de82eb19fc0dc404d809a077a0b6c58d03bd057642d81de829f17940ef413f8d2a077a09cc69103bd04be34781de824f1a2c0ef41258ce6077a08dc64703bd044634b81de821f135c0ef410789be077a07cc4dd03bd00d607c8035030a06ec2c282330cde31ac0e780d7282605d47a686c9023651446438575071e0eec1ed80ab0e6e52740ef88930a96214c02240f9a96631aa079c007037503262b98b06816b009ca524079839e0322015c02b00f1017e1d3805e807f193401f408d800e0232024c049016901a6315806881e3009c4df40e1804e543a06ec0271f9503660138ffc8077197c821905c805b00ec0014005890200b405784d91fea07dc1448005109903260ba81c681871b9c01b402b8056038a050c141024604ec4c48138810302045cc80a08167531c0d240719e9a06ec641850f22d20612035c3bf078e053a031c10707222d22030c641007901560aa800700aa0d7c7a68061158e01ac84b83ab175230542b38f3480c301547a6826100e101560aa920d000e29f47908247049e0184a0b80ed04da214c0ef888700e2039c0aa824700c207a461281e3241a0d34178864705c6055437e817307a227ac0318037182a13a41ff8c2d0bca1be41a2805d0b66049c201805480e30554030920d00e20b8c0d983bb03023054a94815500c24834003941710a6094444480ed03be190c00594111fbe350c41884d1178d01c60aa920d168a3d341c2402b80e229f4268829d1126152c52b949b0055022632080070d56488a03ec007000501c60068a7c803f007c015c4d71479007e533801f0056000c53e80e30c8213445248071100228c2038c66b01c60e9ca1780e7006e067c146402b800e038a00fc0e3000e0064512837b005628c406083bb0ce6220c03e80e31db2295a006ca57003e00d40068071000e1ca42b281931286220450c904f1f521fec1e286010dd23a545148a090c16202c9fc4071800e1b1c50f8bd7148a1ba4368866b016655148ab89f9019228b2006c01f006a001c39480dd001a1b1c50f80c317ae224c368854b2a8a214c88b8a2d13f20224532400d81ba007c01a800700e203640068a2b143625e4449854b01c213340e882e881c3224c2a580070e52295459b8a0b13ae21f44fe400d8dca001c00640dd803e13442238227045214b427991870076160a038c01f000e1ca45118a53078a180437486d1141e51a4aa28a7316f613343178a3a803f001c00f80e1042603745298565032622047d480e500e22dea070c01f000e29244a1856514ad037606e801f000e0f1c82e88930a96064c63691e5099a2e3206ec01f01b21b942c4854703a21594515806b13fa190c06e8a410ae611ec64840dd803e151c06e40d98cca1b942dc854706d209ac06c80dd8996074206cc547000e03642b9894303a215945158a53078208b40bd840d13fa03cc50540d99452290452386e5034501c6408947c803f299c06c86fb0e1249fc277804f1fde061c23e816d0c36044406e812501c2007c07885b303ee) (ReplayFast.packedGroup 6 0x11c5c0407d808e305203dc04716f101e60238bee80e7011c5af4071808e2eca02dc04717a5016602383da809b0d7c026404f9c9a53d4716404d806a3d72025c56723ca40ec83d4049800e301c31d8084808700240474001801200040aa80c30085005e0048177002e00ba021c03702ce055c2b88628805f00240008154802f00ec0618017006e059c00ac57128ed002600480048027039c1c88178801b0ec44504009801200340268154801b01640048015005e197c15e80590012013c026800d0086066c0d08169027a009c1e084e50dce04ec7838571112e225444d80a1102620ec39887f10996004c23d80c90092058c9de838f07f60fdc25d80b704561b72021c00d00b2013c0268043004e059c1e0804b099600ec6198036809701c4013865f035206448588653112a00ec025813500b602ec0ad40438cbe05bc01384e502ca01cc2b88c33112600ec2e7944f0996058c9f48194801b00bc15e8059009e0134013804302d205941e38071032a132c066803b16f6003431b86e50bbd01c623d857309ce184432988930076173ca9c944e808700bc07380710782013401380590012010c03c816726061fe40be407980b23ff42a182bd00160ec40e781fb01f901c632f82bd00b2013c02684cb019a00ec021800d00163ff4604808b1dca0632017c027009a00bc0b3403185ae0e44085402f806201640178247009a05e416b8391021615cc0be4031809e139c02c802f048e002402684cb007618dc23c8c3300e201ac018407182de0e4412a92ae8063033401886e520ba224c610817880632dec1c88112805f00bc0268156805f0bbc32f82bd00b2013c02693d90dd20f141a78fab112e226c1c7839110761fc41fe8071007600bc013816509964ef4273803100250166021805880e70594879816e80b30134052401580b20052009c18f032a02341e082d70025019e0d4814d02a215bc60a406385ae0e440138bd70ae6042a027c12b009b018c0768073009e001c033866100f20ec403e804d0d9e001ca27804b02c602d407788e680f318d436986d10eca2b52039c067009e19840038073005e013601d82bd009901ce02c804f00ce11ec36986d10d3a1a6c023863515ee2a0c2b98c9080cf1b440138bd6809f009c027859b00c7001c7d1404f809e010c031807c80b34c04076404f809e011c0cb8b80809f010c163863510020adc003865f16a2132c01d804d8ace1732024c47b0861002602480088077011c01d8ba8808f009c023403b800a013402788930a96007c5c6803b03061b448b08044809f0134336851d28fa1b9c5c989eb164500ee1e38b8d007600140c186d100b2009c0274063875609c202cc1830da201342b885730aca2e4ca57828113d62c840668b1c809f01340c18007222e51a458f86e713d62e4a01dc1830da200ea026cb8d004e2d240c18b970aca0392023c009000101060ea8173009a073c02083bb038d01060ea821b00820134023804f01ce1d7c44a87d70dd2073c0b993a3065101360ea8041009a001402c80cf020501660a58102809f001c0a0839d029101360d881cf01a202541c44047800e2a341ce8142808302fc0ea403985c612f2019c00701a900c60b180c8804f00fc0138029a9260012013c027002e013c01289bb29e60012013c1db000a005c04d8583004a26ec03c8005037a1574316855b0d924bb404d80290ffa009c0128031067604840f08039205a0c4401981f501da013201cc1a5034e0a1c0da403187b62c340278025212e05fca1980fa802f52cc002400d8bb63b940e54009800a010400b8c0b017e2db40068009000e0d8459a4017801a00c401c804702d602fc00b8565175d011e31a847b008e1b44098856509ce221c4408815209e4fe4086808302c603b429b850501fe02bc0d240478c6a02fc3b28b5a806300e4020816b0012009c0068083096a1504039819f014608846564017802e2d42006c047001a018c0b380bf035e132c05480bf02fa11ec0028059001218cc0ab818d009600c2031c167017e06bc0c184790c6e001402380a900b302fc0bc80c100120eec3628156808f0014020c0470073016406c403181ce05e40ba8c2e80471ab420a87d300cd00462c287128003060400280d9043a00140138181039e53340008005004e060406081cf034a06fc0d680110762061435f831b023e031c1eb912505de06f4378819d01b2119401181611885008e51980231d0238bc73e8c0f1c05008e0e687a30f0a390c3ef8e1e802300140138039030203040e78001034a05c40df81bd01f2041c06c81850de21ac4087819d07ae01240928707006a06b40a28261146611945ef822100460044202842d00821654063806d039a1e8c85987af006212146d0822f1b9d00c60168eb2804709f40168cac802328cc8c1932d034600c4008807b004500c67408e2f1b32371c73e8e031d2212e2011cb3f1442004434195211b15004606281cd0f4642cc0408d8f1b2a36ac6d686bd1b5d000600280270072060406081cf020e0614378819d01b2119435f810f07ae01240928707019e53340118001037a06645198319006a029c04380e714d224b409f836b020a00c40318ddf1e663cc4062801080c7039c03180070722025c08e4031847200c458540a7808229a2000c33d034e3ac40004023983602c4011833c812f)) (q (ReplayFast.packedGroup 6 0x3c2c140118016039a000c00b01ce0004013800e800300441d8838f02b2057c35a81530a86074c0048537021e023c01d80270026000403080b08027002c01d809702562f5c03c804b009d00460ac815f03a601dc534831901d21b0c0d6827f0021002e013800a80230024011400b8012002c087802c80170024002801b002200fc009800b005e043c01d864114ed002e004802700fa0bbc0108051021e04b4032800b00f602e408d85b3030e041c0fe86b320ea0cfc6534013802200fc0178013058a0212009c00900220bbc01f809d005e1b4c013807d021e00ec3209093011e00fc0088039005d0046004801b000a008400580350012009c009804102ce010c02682ef0022043c440803b1f5219045dc90af1002029a020c041008605f4035849f00c60472020c0130086250c4bf8b508027001c00282ef00420e3c10d8012807f002400d80050042002c01acf2107a205cc047819323563f1200dc035078e006a01ac01b000a009c01882ef007e010400888811f520084a3680c313d60014013803105de00fc020801111023ea402a91d320ba3fc4005805301aa250c54b8643009200d202ac009000a009c01882ef007e010400888811fe20e5c0224053804e00c405a839700a500fe013801f007e013401380311086014e0138b6c809b0f1c03e403f803e00fc026809f077e01ca026c3c7007f007c01380310da600fc265803b0c82006c84f8fc1009300140138031006e03340378b7a807f007c01380310036001c4a180e516a100e653b8082806b009c0534025811201ca011c10f025e049c30b402180120084047862700120bbc1af8035004200fc0118199021e310400f8005004e00940de808b1e863cbc0038030804b007c02c81c880470024013810f00760bbc01a835f0046025c7ad4023800a0024087803b004e00c432086d302220084177803506be05cc00387110046223453689f30fe2159c02983f68047002401380310da600840b182ef021e05cc011803b0c8215f4043803506be002c38888870f9e0bf417d80ff03c606b404d808b1cf63cfc79d89a1130a34cc285845f24bd008601f80250042001417780b2804b00240108005007e00e404782ef006a0d7c0058049009a160c0e18339205a149402e80590012041c08781a700d21c2c00f84a3036a05b4012822300da378c72e8f5d1ea2312425b8ad2809b00240248005007e043c026801f036a015409981530b050156002803f0042070a026c0590071012601c80590012043c385801f03650086004808f019e012401f81a5000a00e40e082ef006a0d7c01085831cba3a0c7218db10b6e14243b64021804200e2024c0090072043c01d82ef006a0d7c06980218042016201cc03f00710086004808f0e16008201cc2ef0012023ca288004805313a42a7400b85de002c0148039005e015403e80810142210c2b280788073002400580290086176c17780390d521b94024816702fa02a42b9814f031a026400f90e90311012600480390dca002c02185db0092007c1e380451fa6222444090d31f52475c02686111782053c5de404d805202b40024049801200e4354869b001600a40268b6d0b6a053c024404d801200e43728043009a0f040bd85731782053c03f8bbc809b001c0634039801600a40218039009a017c5a88b6d22b62d6a02fc00701210136369801f017500e6005802900860bbc018816702fa15cc3978895007200144f5804c807300a40b382ef02f2004c16b83c10c1e2354095400b806e001401c804300ce26dc00581cf004e14241778583218e025474f4039801204e2018c067007600c400f805f005e003c0b380e7031211e432280051e4227ac1e883c7049e030ca33810928f60d341068039015100c60bc800f01ce0e4402f802f02ce00c42b88573006e05f410987e9015100c6018802e80bf00bc007805f02ce075c049815705aa02660bc80130215024e004802f0ae6023c0be405f800a019c01d801f001e00d401783c70082059c017866d08f2062415c8251110a19141fb87f1098d01061c78040801f003c0b3800f00be019c0154075878e00ba02fc005001e017c4ec806b008605f4017849f0255017e00283bb00be14240e7800f005e010c336801900b201d4190812d0ae611ec0498e9b1c96204c25d81188033002400c4075801e05f202fc00f005e02ac06192c7008605f2007c005001e017c260807d013203945b6405f8132001c007859b00be01f44f180b700b23d7a02fc00f00fa073c05b801f22ea05cc94480bb0c4a097c02f84010e7a030a007c01b016e002400380991286043c01d82e91112203400483ad039e023c09c81110afa1ce47b98eff00ea3a147b680cb046e25bc00740c796a2293c5ad40b7816e0ec400d80c58012011435280c1801202fe087803a817700243368453008902de1d383b1015e01f205ac009008902c603e8b6d156608b45dc40af96da270c559404b89d215c402540ab8a8e06dc273812880eb526c444880d0ad201d204cc02700ce00b204bc097004e0264033c009021d011e023806680d7011c0354055808e0152053c04701b5014e023805280a3011c028409d808e0272052c0471625028e02383488143011c649409b808e0dfa04ac0470bf502360238bda8117011c58d4087808e06aa042c04716d1020e0238b548103) (q (ReplayFast.packedGroup 4 0xc5eb8115005615cc7cd40038012000401783c7011e043c0b3817d0056127a000c005000e000403e8003001600240e7810f007619047fe85370079002e00480430002002c00c810f0076028c01280708017002c00080a48007002c00780ea8003002405f80070202001400680010022003c00183b10189000600480070c821c544408fa9078e023c00580090002417405680e7181602c4007818b020e0072006c0c1001a004c03e80c30d762f5a009c167001b0034033803b005e030c009807528f2010c023401382560036006806700761cb40218094801b03040048007020200340199079011e2eb2006c00902024794440904f08f2016c014808f0119000600d812b002605640af800d0d6a0004033803b004e006c0178543002e00540a3816500ae04da00ac0270026150c00d8017008e019c01d802f018601d4a3c400d8016019c01d801b004e004c2a1802f018604f409180150275000600580670076009c0098543003600bc0618001003e003409e8123027605a42b880bc8037009c004801b0022000445083b1008a004c0ac815f0d6a150c01b80af22d22d6c021822d175d006e0048011000222841d880450c86004c0af82db0c9e078c00380a300fa01e42b2871711121efc64440138016004c073400180220004009c1d3004e) (ReplayFast.packedGroup 0 0x138009000200c4047810f005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34164 : (runProg 6 (evenMask 217) (s34164,get4 s34164 0) p34164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h60 h64 h78 h87 h96 h104 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,(R Z4920 u15 15),Z908,Z908⟩,⟨(R u1 Z1663 1),(R (R Z5815 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),Z7068,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,Z5076,Z1116,Z1116⟩,⟨(R u117 Z1905 117),(R Z6100 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7441 u111 111),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4302 u60 60) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨Z2154,Z6410,Z2154,Z2154⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7649 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z637,(R Z4560 u106 106),Z637,Z637⟩,⟨Z1481,(R (R Z5585 u60 60) u124 124),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6702 u111 111),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3390,(R (R Z7791 u110 110) u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u87 87),(R Z4960 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1738,Z5859,Z1738,Z1738⟩,⟨(R u117 Z2743 117),Z7129,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4050 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u23 Z1135 23),(R (R Z5135 u60 60) u124 124),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u104 Z1951 104),Z6174,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2918 57),Z7490,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z525,(R (R Z4357 u60 60) u124 124),Z525,Z525⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2223,(R Z6477 u110 110),Z2223,Z2223⟩,⟨Z3206,(R Z7678 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4610 u60 60) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1515 32),Z5698,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2583,Z6807,Z2583,Z2583⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5002 u15 15) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,Z5962,Z1802,Z1802⟩,⟨(R u53 Z2761 53),(R Z7245 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,(R (R (R Z4112 u15 15) u60 60) u124 124),Z334,Z334⟩,⟨(R u32 Z1202 32),Z5188,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 Z2009 104),Z6258,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2939 121),(R (R Z7563 u64 64) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,(R (R Z5503 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u112 Z2273 112),Z6526,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3259,Z7703,Z3259,Z3259⟩⟩,⟨⟨Z748,Z4688,Z748,Z748⟩,⟨(R u32 Z1557 32),(R (R Z5744 u60 60) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,(R Z6916 u64 64),Z2635,Z2635⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R Z5028 u15 15),Z1076,Z1076⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R (R Z7394 u64 64) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4177 u60 60) u124 124),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1271 121),(R (R Z5360 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2079 104),Z6342,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7604 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z595,Z4498,Z595,Z595⟩,⟨(R (R Z1443 u96 96) u124 124),Z5551,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2347 u111 111),(R Z6614 u110 110),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3337,(R Z7740 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z859,(R (R Z4721 u60 60) u124 124),Z859,Z859⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5778 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2678,Z6990,Z2678,Z2678⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z4941 u15 15),Z915,Z915⟩,⟨(R u65 Z1698 65),Z5827,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),Z7084,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3877,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1121,Z5086,Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z6118,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u104 Z2893 104),(R Z7452 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u78 Z467 78),Z4307,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1326,(R (R Z5409 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7653,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z641,(R (R (R Z4578 u60 60) u106 106) u124 124),Z641,Z641⟩,⟨Z1497,(R Z5664 u106 106),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R (R Z7814 u64 64) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4968 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R (R Z5863 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),(R Z7141 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4068 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u23 Z1141 23),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u104 Z1963 104),Z6194,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2922 57),Z7503,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z532,Z4364,Z532,Z532⟩,⟨Z1364,(R Z5465 u106 106),Z1364,Z1364⟩,⟨Z2235,(R Z6482 u111 111),Z2235,Z2235⟩,⟨Z3211,(R (R Z7684 u64 64) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4636,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1533,(R (R Z5706 u60 60) u124 124),Z1533,Z1533⟩,⟨Z2601,(R Z6828 u64 64),Z2601,Z2601⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5009 u15 15) u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,Z5978,Z1813,Z1813⟩,⟨(R u117 Z2781 117),(R Z7277 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4128,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5192,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R Z2029 u111 111),Z6286,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2944 121),Z7569,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4408,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1392,(R (R Z5529 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2299,Z6538,Z2299,Z2299⟩,⟨Z3292,Z7710,Z3292,Z3292⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4697 u60 60) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u23 Z1564 23),Z5752,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2647,(R Z6945 u64 64),Z2647,Z2647⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R Z5034 u15 15),Z1093,Z1093⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6046,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7412,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4184,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5371,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),Z6358,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z7633,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4506,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,Z5558,Z1447,Z1447⟩,⟨Z2365,Z6634,Z2365,Z2365⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z882,(R (R Z4726 u60 60) u124 124),Z882,Z882⟩,⟨(R u32 Z1611 32),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2696,(R Z7008 u64 64),Z2696,Z2696⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3679,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u23 Z935 23),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1712,(R (R Z5832 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z7109,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R Z5105 u106 106),Z1125,Z1125⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u104 Z2902 104),Z7461,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z493,Z4314,Z493,Z493⟩,⟨Z1331,(R (R Z5415 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2196,(R Z6446 u64 64),Z2196,Z2196⟩,⟨(R Z3180 u64 64),Z7658,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4585 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1501 32),Z5675,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6743,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R (R Z7829 u64 64) u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4976 u15 15) u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1770,(R (R Z5869 u60 60) u124 124),Z1770,Z1770⟩,⟨Z2753,Z7204,Z2753,Z2753⟩⟩,⟨⟨Z277,(R Z4088 u15 15),Z277,Z277⟩,⟨(R u23 Z1153 23),(R (R Z5162 u60 60) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1988,(R Z6218 u110 110),Z1988,Z1988⟩,⟨(R u121 Z2930 121),Z7515,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z541,Z4376,Z541,Z541⟩,⟨Z1374,(R Z5472 u106 106),Z1374,Z1374⟩,⟨Z2239,Z6494,Z2239,Z2239⟩,⟨(R Z3233 u64 64),Z7689,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z733,Z4644,Z733,Z733⟩,⟨(R u78 Z1543 78),(R Z5715 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2608,(R Z6838 u64 64),Z2608,Z2608⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5015 u15 15) u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨(R u117 Z2785 117),Z7323,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4144,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),Z5325,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6306,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z2952 57),Z7578,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R (R Z5539 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2318,(R Z6558 u111 111),Z2318,Z2318⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7717 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u112 Z791 112),Z4704,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1591,(R Z5759 u106 106),Z1591,Z1591⟩,⟨Z2659,Z6964,Z2659,Z2659⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,(R Z5046 u15 15),Z1101,Z1101⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6066,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2833 117),Z7429,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4268,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1290,(R Z5378 u106 106),Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),(R Z7640 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4516 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1464,Z5565,Z1464,Z1464⟩,⟨Z2413,(R Z6650 u64 64),Z2413,Z2413⟩,⟨Z3373,(R (R Z7763 u110 110) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z891,(R Z4905 u15 15),Z891,Z891⟩,⟨(R u32 Z1618 32),(R Z5788 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2705,Z7020,Z2705,Z2705⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z4955 u15 15),Z958,Z958⟩,⟨Z1729,(R (R Z5854 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u117 Z2739 117),Z7123,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u23 Z1130 23),Z5111,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R Z1945 u40 40),(R Z6158 u111 111),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2907,(R Z7480 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R Z518 u15 15),Z4338,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1337,(R (R Z5428 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2210,Z6458,Z2210,Z2210⟩,⟨(R Z3184 u64 64),(R Z7664 u111 111),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4592,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1507,Z5686,Z1507,Z1507⟩,⟨Z2576,Z6782,Z2576,Z2576⟩,⟨Z3441,(R (R Z7847 u64 64) u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3750,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4994 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5903,Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R Z7237 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z329,(R Z4106 u15 15),Z329,Z329⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R Z5180 u60 60) u124 124),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z1998 u40 40),Z6242,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u121 Z2934 121),(R Z7528 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4384 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨(R Z2264 u48 48),Z6506,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3244,(R Z7696 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z739,(R (R Z4682 u60 60) u124 124),Z739,Z739⟩,⟨(R Z1548 u96 96),(R (R Z5729 u60 60) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,(R (R Z6880 u64 64) u110 110),Z2613,Z2613⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R Z5019 u15 15) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),(R Z6014 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),(R Z7340 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R Z5337 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6322,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2956 57),Z7588,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4476 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1422,(R Z5547 u106 106),Z1422,Z1422⟩,⟨(R (R Z2342 u110 110) u111 111),Z6570,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3327,(R (R Z7727 u110 110) u111 111),Z3327,Z3327⟩⟩,⟨⟨Z833,(R (R Z4712 u60 60) u124 124),Z833,Z833⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5766 u106 106),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2665,Z6973,Z2665,Z2665⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R Z5053 u15 15),Z1108,Z1108⟩,⟨(R u53 Z1879 53),(R Z6086 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),Z7434,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4284,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R (R Z5387 u60 60) u124 124),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z6394,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3040 121),Z7644,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4542 u60 60) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1472,Z5576,Z1472,Z1472⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6686 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3382,(R (R Z7767 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z899,(R Z4913 u15 15),Z899,Z899⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5804 u60 60) u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2716 u124 124),(R (R Z7035 u64 64) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,(R Z4937 u15 15),Z911,Z911⟩,⟨(R u65 Z1689 65),Z5816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),Z7071,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R Z5078 u106 106),Z1117,Z1117⟩,⟨(R u117 Z1907 117),Z6102,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7443 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4303 u60 60) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,Z5403,Z1317,Z1317⟩,⟨Z2157,Z6414,Z2157,Z2157⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7650,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z638,(R Z4566 u106 106),Z638,Z638⟩,⟨Z1487,Z5586,Z1487,Z1487⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z6706 u64 64) u111 111),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3412,(R Z7794 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R Z4961 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1744,(R (R Z5860 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u117 Z2744 117),Z7132,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4052 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u23 Z1136 23),Z5137,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R u104 Z1954 104),Z6178,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2919 57),(R Z7500 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z526,(R (R Z4358 u60 60) u124 124),Z526,Z526⟩,⟨Z1349,(R (R Z5451 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2224,(R Z6478 u110 110),Z2224,Z2224⟩,⟨(R Z3207 u110 110),(R Z7679 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4612 u60 60) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1518,(R (R Z5699 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2585,Z6819,Z2585,Z2585⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5003 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5966,Z1803,Z1803⟩,⟨(R u53 Z2762 53),(R Z7247 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4114 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1221,Z5189,Z1221,Z1221⟩,⟨(R u104 Z2010 104),Z6262,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2941 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,(R (R Z5506 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u112 Z2275 112),(R Z6529 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u111 111),(R Z7704 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z753 u111 111),Z4690,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R (R Z5747 u60 60) u124 124),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R Z5031 u15 15),Z1087,Z1087⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6034,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z7400,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z387,(R (R Z4178 u60 60) u124 124),Z387,Z387⟩,⟨(R u121 Z1274 121),Z5361,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z6346 u64 64),Z2083,Z2083⟩,⟨Z2999,(R Z7617 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z599,(R (R Z4501 u60 60) u124 124),Z599,Z599⟩,⟨(R Z1444 u124 124),Z5555,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2353,(R Z6618 u111 111),Z2353,Z2353⟩,⟨Z3339,Z7743,Z3339,Z3339⟩⟩,⟨⟨Z864,(R (R Z4722 u60 60) u124 124),Z864,Z864⟩,⟨(R Z1605 u87 87),(R (R (R Z5780 u60 60) u106 106) u124 124),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2689,(R Z6991 u64 64),Z2689,Z2689⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z916,(R (R Z4942 u15 15) u106 106),Z916,Z916⟩,⟨(R u65 Z1700 65),(R (R Z5829 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z7091 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3878,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨(R u117 Z1914 117),Z6122,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2895 104),Z7456,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z472 78),Z4308,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨Z2190,(R Z6434 u110 110),Z2190,Z2190⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7655,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z644,(R (R (R Z4579 u60 60) u106 106) u124 124),Z644,Z644⟩,⟨Z1498,(R Z5666 u106 106),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6720,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,(R (R Z7816 u64 64) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z4969 u15 15) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),(R (R Z5866 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2750 117),Z7143,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4076 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u23 Z1146 23),(R Z5155 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u104 Z1966 104),Z6202,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2927 57),(R Z7509 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z535,Z4366,Z535,Z535⟩,⟨Z1368,(R Z5468 u106 106),Z1368,Z1368⟩,⟨(R Z2236 u111 111),Z6486,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3230,(R (R Z7686 u64 64) u111 111),Z3230,Z3230⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4637 u60 60) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1534 78),Z5707,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2602,Z6832,Z2602,Z2602⟩,Z3483⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5011 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨(R u117 Z2782 117),(R (R Z7287 u110 110) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4130,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1231 u87 87),Z5315,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6294,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u121 Z2945 121),(R Z7574 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4409 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1393,Z5531,Z1393,Z1393⟩,⟨Z2304,Z6542,Z2304,Z2304⟩,⟨(R u112 Z3293 112),(R Z7711 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z758,(R (R Z4698 u60 60) u124 124),Z758,Z758⟩,⟨Z1566,(R Z5753 u106 106),Z1566,Z1566⟩,⟨Z2648,Z6948,Z2648,Z2648⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1097,(R Z5035 u15 15),Z1097,Z1097⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z7422 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4186,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5372,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6362,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3013 57),Z7634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4508,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1450,Z5562,Z1450,Z1450⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6638 u110 110),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3353,(R Z7753 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z885,(R (R Z4727 u60 60) u124 124),Z885,Z885⟩,⟨(R u32 Z1612 32),(R Z5785 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2698,Z7009,Z2698,Z2698⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z4951 u15 15),Z941,Z941⟩,⟨Z1718,(R (R Z5835 u60 60) u124 124),Z1718,Z1718⟩,⟨(R u53 Z2736 53),(R Z7114 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,Z5106,Z1126,Z1126⟩,⟨Z1931,Z6142,Z1931,Z1931⟩,⟨Z2903,(R Z7464 u110 110),Z2903,Z2903⟩⟩,⟨⟨(R Z514 u15 15),Z4326,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1334,(R (R Z5416 u60 60) u124 124),Z1334,Z1334⟩,⟨Z2198,Z6450,Z2198,Z2198⟩,⟨(R Z3181 u64 64),(R Z7659 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4586 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1502 32),(R (R Z5677 u60 60) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7831 u64 64) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4977 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R (R Z5870 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2754 53),Z7205,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4089 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1154 23),(R (R Z5169 u60 60) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1990,(R Z6222 u111 111),Z1990,Z1990⟩,⟨(R u121 Z2931 121),(R Z7518 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z543,Z4378,Z543,Z543⟩,⟨Z1375,(R (R Z5478 u60 60) u124 124),Z1375,Z1375⟩,⟨(R Z2240 u111 111),Z6497,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3234 u64 64),Z7690,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z734,Z4646,Z734,Z734⟩,⟨Z1544,(R Z5716 u106 106),Z1544,Z1544⟩,⟨Z2609,(R Z6845 u111 111),Z2609,Z2609⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z5016 u15 15) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u117 Z2786 117),Z7332,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4146,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5328,Z1235,Z1235⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6310,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u57 Z2953 57),Z7580,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1399 32),Z5540,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2319,Z6562,Z2319,Z2319⟩,⟨Z3317,(R Z7723 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4706,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1592,(R Z5760 u106 106),Z1592,Z1592⟩,⟨Z2660,(R Z6967 u110 110),Z2660,Z2660⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1102,(R Z5047 u15 15),Z1102,Z1102⟩,⟨(R u68 Z1864 68),Z6070,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2834 117),(R Z7430 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4276 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),Z7641,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4520,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,Z5572,Z1469,Z1469⟩,⟨Z2415,(R Z6674 u110 110),Z2415,Z2415⟩,⟨Z3375,(R Z7764 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z892,(R Z4907 u15 15),Z892,Z892⟩,⟨(R u32 Z1620 32),(R (R Z5793 u60 60) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2713 u124 124),(R Z7021 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u87 87),(R (R Z4956 u15 15) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R Z7124 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3886,Z225,Z225⟩,⟨(R u23 Z1131 23),(R (R Z5112 u60 60) u124 124),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R Z1947 u40 40),Z6162,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2914 57),(R (R Z7483 u110 110) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z520,Z4350,Z520,Z520⟩,⟨Z1338,Z5430,Z1338,Z1338⟩,⟨Z2212,Z6462,Z2212,Z2212⟩,⟨Z3197,(R Z7666 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z689 78),Z4600,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,Z5694,Z1509,Z1509⟩,⟨Z2580,(R Z6789 u110 110),Z2580,Z2580⟩,⟨Z3443,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4997 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,Z5947,Z1790,Z1790⟩,⟨(R u53 Z2758 53),Z7238,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4108 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1186 23),(R (R Z5184 u60 60) u124 124),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R Z2001 u40 40),Z6246,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u121 Z2936 121),(R Z7530 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,(R (R Z5496 u60 60) u124 124),Z1384,Z1384⟩,⟨(R Z2266 u60 60),Z6514,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3246,Z7700,Z3246,Z3246⟩⟩,⟨⟨Z742,(R (R Z4683 u60 60) u124 124),Z742,Z742⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2618,(R Z6883 u64 64),Z2618,Z2618⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z5020 u15 15) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),(R Z6018 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z7342 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4160,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1265 121),Z5338,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2072 104),Z6330,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2977 121),(R Z7596 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4480,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1423,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u111 111),Z6594,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3331,(R (R Z7729 u64 64) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4714,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5767 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2666,(R Z6978 u110 110),Z2666,Z2666⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,(R (R (R Z5054 u15 15) u60 60) u124 124),Z1110,Z1110⟩,⟨(R u53 Z1885 53),(R Z6090 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),Z7435,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4296,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,Z5388,Z1310,Z1310⟩,⟨Z2147,(R Z6398 u64 64),Z2147,Z2147⟩,⟨(R u121 Z3041 121),Z7645,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4548,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,(R (R Z5578 u60 60) u124 124),Z1473,Z1473⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z6690 u110 110) u111 111),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3384,(R Z7768 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z901,(R Z4917 u15 15),Z901,Z901⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5808 u60 60) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2717 u124 124),(R Z7036 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R Z4938 u15 15),Z913,Z913⟩,⟨(R u65 Z1692 65),Z5823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),Z7072,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,Z5080,Z1118,Z1118⟩,⟨(R u117 Z1909 117),Z6110,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2882 u40 40),(R Z7449 u110 110),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z464,(R (R Z4304 u60 60) u124 124),Z464,Z464⟩,⟨Z1320,(R (R Z5405 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2159,Z6418,Z2159,Z2159⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z639,(R Z4568 u106 106),Z639,Z639⟩,⟨Z1495,(R (R Z5660 u60 60) u124 124),Z1495,Z1495⟩,⟨Z2507,(R Z6710 u64 64),Z2507,Z2507⟩,⟨Z3413,(R (R Z7795 u64 64) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R (R Z4963 u15 15) u60 60) u124 124),Z970,Z970⟩,⟨(R Z1760 u106 106),(R (R Z5861 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7133 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4058 u15 15),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u23 Z1137 23),(R (R Z5145 u60 60) u124 124),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R u57 Z2920 57),Z7501,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z529,(R (R Z4360 u60 60) u124 124),Z529,Z529⟩,⟨Z1358,(R (R Z5461 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2225,(R Z6479 u110 110),Z2225,Z2225⟩,⟨(R Z3208 u110 110),(R Z7681 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4616,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1531,(R (R Z5702 u60 60) u124 124),Z1531,Z1531⟩,⟨Z2598,(R Z6825 u110 110),Z2598,Z2598⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5004 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5970,Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z7256 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4116 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,(R (R Z5190 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u104 Z2013 104),Z6266,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4400,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,(R (R Z5507 u60 60) u124 124),Z1390,Z1390⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6530 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3261 u111 111),Z7707,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z754 u111 111),Z4692,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1560 32),(R (R Z5750 u60 60) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2645,Z6934,Z2645,Z2645⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5032 u15 15),Z1088,Z1088⟩,⟨(R u68 Z1853 68),Z6038,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z7401,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4180 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5362,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6350,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R (R Z7627 u110 110) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z618,(R (R Z4502 u60 60) u124 124),Z618,Z618⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5556 u60 60) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2354,Z6622,Z2354,Z2354⟩,⟨Z3341,(R Z7744 u110 110),Z3341,Z3341⟩⟩,⟨⟨Z875,(R (R Z4724 u60 60) u124 124),Z875,Z875⟩,⟨(R u32 Z1608 32),(R Z5781 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2693,(R Z7000 u64 64),Z2693,Z2693⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4943 u15 15),Z917,Z917⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),Z7093,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3879,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,(R (R Z5099 u60 60) u124 124),Z1123,Z1123⟩,⟨(R u117 Z1917 117),Z6126,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u104 Z2899 104),(R Z7457 u110 110),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u78 Z478 78),Z4310,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,(R (R Z5412 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2194,(R Z6438 u111 111),Z2194,Z2194⟩,⟨Z3158,(R Z7656 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z651,(R (R (R Z4580 u60 60) u106 106) u124 124),Z651,Z651⟩,⟨Z1499,(R (R (R Z5669 u60 60) u106 106) u124 124),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7817 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4971 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1764 u106 106),(R (R Z5867 u60 60) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),(R (R Z7169 u64 64) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4080 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u23 Z1147 23),(R Z5156 u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R Z1975 u110 110),Z6206,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2928 57),(R Z7511 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z538,Z4368,Z538,Z538⟩,⟨Z1372,(R Z5469 u106 106),Z1372,Z1372⟩,⟨(R Z2237 u111 111),(R Z6490 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3231,(R Z7687 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4638 u60 60) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1535,(R Z5708 u106 106),Z1535,Z1535⟩,⟨Z2606,(R Z6836 u111 111),Z2606,Z2606⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5012 u15 15) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨(R u117 Z2783 117),(R (R Z7289 u64 64) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4134,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5319,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u104 Z2059 104),Z6298,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2946,Z7576,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4410 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5534,Z1394,Z1394⟩,⟨Z2310,Z6550,Z2310,Z2310⟩,⟨(R u112 Z3298 112),Z7713,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4700 u60 60) u124 124),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u23 Z1568 23),(R Z5755 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2649,(R Z6958 u64 64),Z2649,Z2649⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z5042 u15 15),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7423,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R Z5374 u106 106),Z1282,Z1282⟩,⟨(R u57 Z2102 57),Z6366,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),Z7638,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4510,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1459,(R (R Z5563 u60 60) u124 124),Z1459,Z1459⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6642 u111 111),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3355,(R Z7759 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z887,(R (R Z4728 u60 60) u124 124),Z887,Z887⟩,⟨(R u32 Z1614 32),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2699,Z7014,Z2699,Z2699⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,(R Z4952 u15 15),Z945,Z945⟩,⟨Z1723,(R (R Z5836 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u117 Z2737 117),(R Z7117 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z5107,Z1127,Z1127⟩,⟨Z1933,Z6150,Z1933,Z1933⟩,⟨(R u104 Z2904 104),Z7466,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4330 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1335,Z5417,Z1335,Z1335⟩,⟨Z2200,Z6454,Z2200,Z2200⟩,⟨(R Z3182 u64 64),Z7662,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4587 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1504 32),Z5681,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2560,Z6753,Z2560,Z2560⟩,⟨Z3428,(R Z7832 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3743,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4978 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z5871,Z1787,Z1787⟩,⟨(R u53 Z2755 53),Z7228,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z322,(R Z4091 u15 15),Z322,Z322⟩,⟨(R u23 Z1155 23),Z5170,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1992,Z6226,Z1992,Z1992⟩,⟨(R u121 Z2932 121),(R Z7521 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z544,Z4380,Z544,Z544⟩,⟨Z1376,(R (R Z5485 u60 60) u124 124),Z1376,Z1376⟩,⟨(R Z2241 u111 111),Z6498,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3235 u64 64),(R Z7693 u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z736,Z4674,Z736,Z736⟩,⟨(R u78 Z1545 78),(R (R Z5722 u60 60) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2610,(R Z6847 u64 64),Z2610,Z2610⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3792,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5017 u15 15) u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1822 4),Z6002,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),Z7333,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4154,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u57 Z1239 57),(R Z5330 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6314,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2954 57),Z7586,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),Z5541,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2320,(R Z6566 u64 64),Z2320,Z2320⟩,⟨Z3319,(R Z7724 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4708,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1595,(R Z5762 u106 106),Z1595,Z1595⟩,⟨Z2661,(R Z6970 u64 64),Z2661,Z2661⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1104,Z1104⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u117 Z2835 117),(R Z7431 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4280,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z5380 u106 106),Z1300,Z1300⟩,⟨(R u121 Z2126 121),(R Z6386 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3038 121),(R Z7642 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4524,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1470,Z5573,Z1470,Z1470⟩,⟨Z2418,(R Z6678 u111 111),Z2418,Z2418⟩,⟨Z3376,(R (R Z7765 u64 64) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z895,(R (R Z4911 u15 15) u106 106),Z895,Z895⟩,⟨(R u32 Z1623 32),Z5794,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2714 u124 124),(R Z7030 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R Z4957 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1735,Z5856,Z1735,Z1735⟩,⟨(R u117 Z2741 117),Z7126,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z3962 u60 60) u124 124),Z228,Z228⟩,⟨(R u23 Z1132 23),Z5113,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R Z1948 u40 40),(R Z6166 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2916 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z522,Z4354,Z522,Z522⟩,⟨Z1339,Z5443,Z1339,Z1339⟩,⟨Z2215,Z6466,Z2215,Z2215⟩,⟨Z3199,(R Z7670 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z690 78),Z4604,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1511 32),(R (R Z5695 u60 60) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,(R Z6803 u111 111),Z2581,Z2581⟩,⟨Z3445,(R (R Z7851 u64 64) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3757,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4999 u15 15) u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,Z5954,Z1796,Z1796⟩,⟨(R u53 Z2759 53),Z7241,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z332 u87 87),(R (R (R Z4109 u15 15) u60 60) u124 124),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5186,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u104 Z2004 104),Z6250,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z2937 121),(R Z7535 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4388,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1386,Z5498,Z1386,Z1386⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6518 u110 110),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3255,(R Z7701 u110 110),Z3255,Z3255⟩⟩,⟨⟨Z743,(R (R Z4684 u60 60) u124 124),Z743,Z743⟩,⟨(R u32 Z1554 32),(R (R Z5740 u60 60) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z5021 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),(R Z7352 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4174,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6334 u110 110),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z2979 121),(R Z7601 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4482,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),(R Z5549 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6602,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3333,(R (R Z7731 u64 64) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),Z4716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1602 u96 96),(R (R (R Z5776 u60 60) u106 106) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2667,(R Z6981 u64 64),Z2667,Z2667⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1113,Z1113⟩,⟨(R u117 Z1900 117),Z6094,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2857 u87 87),Z7437,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z436,Z4300,Z436,Z436⟩,⟨Z1311,(R (R Z5394 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2149,Z6402,Z2149,Z2149⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7647,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4556 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1475,(R (R Z5581 u60 60) u124 124),Z1475,Z1475⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6694 u110 110),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3385,(R Z7778 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z903,(R (R (R Z4918 u15 15) u60 60) u124 124),Z903,Z903⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5811 u60 60) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2718 u124 124),Z7038,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z914,(R Z4940 u15 15),Z914,Z914⟩,⟨(R u65 Z1694 65),(R (R Z5825 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R Z7079 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3876,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1119,(R (R Z5085 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u117 Z1911 117),Z6114,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7450 u111 111),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4305,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1325,Z5407,Z1325,Z1325⟩,⟨Z2161,Z6422,Z2161,Z2161⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7652,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z640,(R (R (R Z4577 u60 60) u106 106) u124 124),Z640,Z640⟩,⟨Z1496,(R Z5663 u106 106),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6716,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7802 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4965 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1761,Z5862,Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R Z7136 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4060 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u23 Z1139 23),(R Z5153 u106 106),(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨(R u104 Z1962 104),Z6186,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2921 57),Z7502,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z531,Z4362,Z531,Z531⟩,⟨Z1363,Z5462,Z1363,Z1363⟩,⟨Z2230,(R Z6481 u111 111),Z2230,Z2230⟩,⟨(R Z3209 u110 110),(R (R Z7682 u110 110) u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4618,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1532 78),(R (R Z5705 u60 60) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2600,(R Z6826 u111 111),Z2600,Z2600⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5007 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,Z5974,Z1808,Z1808⟩,⟨(R u117 Z2780 117),(R Z7261 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5191 u60 60) u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2022,(R Z6282 u111 111),Z2022,Z2022⟩,⟨(R u121 Z2943 121),Z7568,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4406,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1391,Z5524,Z1391,Z1391⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨(R Z3263 u111 111),(R Z7708 u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z755 u111 111),Z4696,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z5751 u60 60) u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2646,Z6935,Z2646,Z2646⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R (R (R Z5033 u15 15) u60 60) u124 124),Z1090,Z1090⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z7410 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4182,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5370 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z6354,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R (R Z7629 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z619,(R (R Z4504 u60 60) u124 124),Z619,Z619⟩,⟨(R (R Z1446 u96 96) u124 124),Z5557,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2356,(R Z6626 u64 64),Z2356,Z2356⟩,⟨Z3351,(R Z7745 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z879,(R (R Z4725 u60 60) u124 124),Z879,Z879⟩,⟨(R u32 Z1609 32),(R Z5782 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2695,(R Z7005 u110 110),Z2695,Z2695⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z4947 u15 15),Z926,Z926⟩,⟨Z1706,Z5831,Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z7108,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,Z5104,Z1124,Z1124⟩,⟨Z1919,Z6130,Z1919,Z1919⟩,⟨(R u104 Z2901 104),(R Z7460 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z490 u106 106),Z4312,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,Z5414,Z1330,Z1330⟩,⟨Z2195,Z6442,Z2195,Z2195⟩,⟨(R Z3179 u64 64),(R Z7657 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4584 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1500,(R Z5671 u106 106),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7826 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4975 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z7191,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4084 u15 15) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u23 Z1151 23),Z5161,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z7514,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z540,Z4374,Z540,Z540⟩,⟨Z1373,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1373,Z1373⟩,⟨(R Z2238 u111 111),(R Z6492 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3232 u64 64),Z7688,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z732,(R (R Z4640 u60 60) u124 124),Z732,Z732⟩,⟨(R u78 Z1536 78),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,Z6837,Z2607,Z2607⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5013 u15 15) u106 106),Z1023,Z1023⟩,⟨Z1816,Z5990,Z1816,Z1816⟩,⟨(R u117 Z2784 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5324 u60 60) u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6302,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z2951 57),(R Z7577 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4412 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),Z5538,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2316,(R Z6554 u110 110),Z2316,Z2316⟩,⟨(R u112 Z3304 112),(R Z7715 u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4702,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u23 Z1571 23),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2658,Z6960,Z2658,Z2658⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1100,Z1100⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6058,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7424,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4266,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5376 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6370,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),(R Z7639 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4515 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1461,Z5564,Z1461,Z1461⟩,⟨Z2412,Z6646,Z2412,Z2412⟩,⟨Z3372,(R Z7762 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z888,Z4730,Z888,Z888⟩,⟨(R u32 Z1617 32),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2704,(R Z7015 u64 64),Z2704,Z2704⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R Z4954 u15 15),Z952,Z952⟩,⟨Z1724,Z5837,Z1724,Z1724⟩,⟨(R u117 Z2738 117),Z7120,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨Z1942,(R Z6154 u110 110),Z1942,Z1942⟩,⟨(R u104 Z2905 104),Z7472,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z517,Z4334,Z517,Z517⟩,⟨Z1336,Z5423,Z1336,Z1336⟩,⟨Z2207,Z6456,Z2207,Z2207⟩,⟨Z3183,(R Z7663 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z684 78),(R Z4588 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1505,(R (R Z5684 u60 60) u124 124),Z1505,Z1505⟩,⟨Z2573,Z6781,Z2573,Z2573⟩,⟨Z3430,(R (R Z7845 u64 64) u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3749,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4992 u15 15) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R (R Z5872 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2756 53),Z7229,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4092 u15 15),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1182,Z5171,Z1182,Z1182⟩,⟨Z1995,Z6234,Z1995,Z1995⟩,⟨(R u121 Z2933 121),(R Z7527 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R Z4382 u106 106),Z546,Z546⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨Z2242,Z6502,Z2242,Z2242⟩,⟨Z3237,(R Z7694 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z737,(R (R Z4681 u60 60) u124 124),Z737,Z737⟩,⟨(R u78 Z1546 78),Z5723,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2611,(R Z6852 u110 110),Z2611,Z2611⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z6010,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),Z7334,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4156,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5332,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6318,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2955 57),(R Z7587 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4474 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),(R Z5545 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2321,(R Z6568 u64 64),Z2321,Z2321⟩,⟨Z3323,(R Z7726 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4710 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1598,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1598,Z1598⟩,⟨Z2663,Z6972,Z2663,Z2663⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,(R (R (R Z5051 u15 15) u60 60) u124 124),Z1105,Z1105⟩,⟨(R u53 Z1874 53),Z6082,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),(R Z7433 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4282,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5381 u106 106),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z6390 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3039 121),Z7643,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4541 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1471,(R (R Z5574 u60 60) u124 124),Z1471,Z1471⟩,⟨(R (R Z2423 u15 15) u48 48),Z6682,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3378,(R Z7766 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z897,(R Z4912 u15 15),Z897,Z897⟩,⟨(R (R u32 Z1628 32) u64 64),Z5802,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2715,(R (R Z7033 u64 64) u110 110),Z2715,Z2715⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z4958 u15 15),Z967,Z967⟩,⟨Z1736,(R (R Z5857 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R Z7127 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z244,(R (R Z3963 u60 60) u124 124),Z244,Z244⟩,⟨(R u23 Z1134 23),Z5130,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1949,Z6170,Z1949,Z1949⟩,⟨(R u57 Z2917 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,Z4356,Z523,Z523⟩,⟨Z1340,Z5446,Z1340,Z1340⟩,⟨Z2219,Z6474,Z2219,Z2219⟩,⟨(R Z3205 u110 110),(R Z7672 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4609 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),Z5697,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,(R Z6805 u64 64),Z2582,Z2582⟩,⟨Z3446,(R (R Z7852 u64 64) u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5000 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5958,Z1799,Z1799⟩,⟨(R u53 Z2760 53),Z7243,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z333 u87 87),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u32 Z1197 32),(R (R Z5187 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z2007 104),Z6254,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2938 121),Z7537,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4390,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,(R (R Z5500 u60 60) u124 124),Z1387,Z1387⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6522 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R Z3258 u111 111),(R Z7702 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z745,Z4686,Z745,Z745⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5741,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2634,Z6910,Z2634,Z2634⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3809,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5026 u15 15) u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),(R Z6026 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R Z7361 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4176,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1270 121),(R Z5353 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6338 u111 111),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u121 Z2981 121),(R Z7602 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4484,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5550 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),Z6610,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3335,(R Z7737 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),Z4718,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5777 u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2672,Z6982,Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z6098 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2859,Z7439,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4301 u60 60) u124 124),Z440,Z440⟩,⟨Z1313,Z5395,Z1313,Z1313⟩,⟨Z2151,Z6406,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7648 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4558 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,(R (R Z5584 u60 60) u124 124),Z1476,Z1476⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z6698 u64 64) u110 110),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3386,Z7780,Z3386,Z3386⟩⟩,⟨⟨Z905,(R Z4919 u15 15),Z905,Z905⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5814 u60 60) u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2721 53),Z7042,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34164 ok34164)
